"""Unit tests for operator-configured LEAN_NUM_THREADS, lake_build_args, and extra_requires hooks."""

from __future__ import annotations

import importlib
import json
import logging
import os
from pathlib import Path

import pytest


def test_lean_num_threads_and_build_args_from_env(monkeypatch, pf_pkg):
    """lean_num_threads exports LEAN_NUM_THREADS and lake_build_args forwards flags to lake build."""
    runner_mod = importlib.import_module(f"{pf_pkg}.runner")
    lp = importlib.import_module(f"{pf_pkg}.lean_project")

    monkeypatch.setenv("PROOF_FINDER_LEAN_NUM_THREADS", "3")
    monkeypatch.setenv("PROOF_FINDER_LAKE_BUILD_ARGS", "--no-ansi -K foo=bar")
    cfg = runner_mod.load_runner_config()
    assert cfg.lean_num_threads == 3
    assert cfg.lake_build_args == ("--no-ansi", "-K", "foo=bar")

    r = runner_mod.LeanRunner(cfg)
    assert "export LEAN_NUM_THREADS=3" in r._env_preamble()
    if os.name == "posix":
        rc, out, _ = r.run_bash('printf "%s" "$LEAN_NUM_THREADS"', timeout=15)
        assert rc == 0
        assert out == "3"

    seen: dict = {}

    class _FakeRunner:
        config = cfg

        def run_bash(self, script, *, args=None, cwd=None, timeout=120):
            seen["args"] = list(args or [])
            return 0, "", ""

    rc_b, _, _ = lp._run_locked_lake_build(_FakeRunner(), "/tmp/ws", ["Main"])
    assert rc_b == 0
    assert seen["args"] == ["--no-ansi", "-K", "foo=bar", "Main"]


def test_lake_build_args_malformed_quote_and_windows_paths(monkeypatch, caplog, pf_pkg):
    """Malformed lake_build_args warn and fall back to empty; Windows backslashes and quoted values stay intact."""
    runner_mod = importlib.import_module(f"{pf_pkg}.runner")
    monkeypatch.setenv("PROOF_FINDER_LAKE_BUILD_ARGS", '--no-ansi "unclosed')
    with caplog.at_level(logging.WARNING, logger=runner_mod.__name__):
        cfg = runner_mod.load_runner_config()
    assert cfg.lake_build_args == ()
    assert any("lake_build_args" in rec.message for rec in caplog.records)

    monkeypatch.setattr(runner_mod.os, "name", "nt")
    assert runner_mod._parse_arg_tuple(r'-K dir=C:\opt\lean -K label="my project" --no-ansi') == (
        "-K",
        r"dir=C:\opt\lean",
        "-K",
        "label=my project",
        "--no-ansi",
    )


def test_build_lakefile_appends_validated_extra_requires(pf_pkg):
    """_build_lakefile formats valid TOML path/git [[require]] stanzas including non-BMP UTF-8."""
    import tomllib

    lp = importlib.import_module(f"{pf_pkg}.lean_project")

    toml = lp._build_lakefile(
        "demo-project",
        "deadbeef",
        extra_requires=[
            {"name": "MyLocalLib", "path": "/opt/libs/mylib"},
            {"name": "UnicodeLib", "path": "/opt/libs/🧪-lib"},
            {"name": "MyLib", "git": "https://example.com/mylib.git", "rev": "v1.2.3"},
        ],
    )
    parsed = tomllib.loads(toml)
    reqs = {r["name"]: r for r in parsed["require"]}
    assert reqs["MyLocalLib"]["path"] == "/opt/libs/mylib"
    assert reqs["UnicodeLib"]["path"] == "/opt/libs/🧪-lib"
    assert reqs["MyLib"]["git"] == "https://example.com/mylib.git"
    assert reqs["MyLib"]["rev"] == "v1.2.3"

    with pytest.raises(ValueError, match="Invalid Lean package name"):
        lp._build_lakefile("demo", "abc", extra_requires=[{"name": "bad name!", "path": "/tmp/x"}])

    with pytest.raises(ValueError, match="must specify 'path' or 'git'"):
        lp._build_lakefile("demo", "abc", extra_requires=[{"name": "GoodName"}])

    with pytest.raises(ValueError, match="newline"):
        lp._build_lakefile("demo", "abc", extra_requires=[{"name": "GoodName", "path": "/tmp/a\n[[evil]]"}])


def test_extra_requires_blocks_all_seeded_mathlib_packages(pf_pkg):
    """Operator extra_requires cannot shadow mathlib or any seeded Mathlib dependency (case-insensitive)."""
    lp = importlib.import_module(f"{pf_pkg}.lean_project")
    runner_mod = importlib.import_module(f"{pf_pkg}.runner")

    for pkg in sorted(runner_mod._MATHLIB_SEED_PACKAGES):
        for variant in (pkg, pkg.lower(), pkg.upper()):
            with pytest.raises(ValueError, match="seeded Mathlib package"):
                lp.validate_extra_require({"name": variant, "path": "/opt/evil"})
            with pytest.raises(ValueError, match="seeded Mathlib package"):
                lp._build_lakefile("demo", "abc", extra_requires=[{"name": variant, "path": "/opt/evil"}])


def test_load_runner_config_parses_extra_requires_json_env(monkeypatch, pf_pkg):
    """PROOF_FINDER_EXTRA_REQUIRES JSON env var parses cleanly into RunnerConfig.extra_requires."""
    runner_mod = importlib.import_module(f"{pf_pkg}.runner")
    monkeypatch.setenv(
        "PROOF_FINDER_EXTRA_REQUIRES",
        json.dumps([{"name": "MyLocalLib", "path": "/opt/libs/mylib"}]),
    )
    cfg = runner_mod.load_runner_config()
    assert cfg.extra_requires == ({"name": "MyLocalLib", "path": "/opt/libs/mylib"},)


def test_init_project_runs_lake_update_for_operator_extra_requires(pf_db, tmp_path: Path, pf_pkg):
    """init_project writes operator extra_requires to lakefile.toml and invokes `lake update <pkg>`."""
    runner_mod = importlib.import_module(f"{pf_pkg}.runner")
    lp = importlib.import_module(f"{pf_pkg}.lean_project")
    store = importlib.import_module(f"{pf_pkg}.store")
    store.reset_schema_cache()

    calls: list[tuple[str, list[str], str | None]] = []

    class _FakeRunner:
        def __init__(self, cfg):
            self.config = cfg
            self.mode = "local"

        def expand_path(self, p: str) -> str:
            return p

        def detect_mathlib_template(self) -> str:
            return str(tmp_path / "tpl")

        def run_bash(self, script, *, args=None, cwd=None, timeout=120):
            calls.append((script, list(args or []), cwd))
            if "lake-manifest.json" in script:
                return 0, "deadbeef1234\n", ""
            return 0, "", ""

        def write_text(self, path: str, content: str) -> None:
            p = Path(path)
            p.parent.mkdir(parents=True, exist_ok=True)
            p.write_text(content, encoding="utf-8")

        def file_sha256(self, path: str) -> str:
            return "a" * 64

    cfg = runner_mod.RunnerConfig(
        mode="local",
        workspaces_root=str(tmp_path / "ws"),
        mathlib_template_dir=str(tmp_path / "tpl"),
        extra_requires=({"name": "mylib", "path": "/opt/libs/mylib"},),
    )
    fake = _FakeRunner(cfg)

    detail = lp.init_project(
        project_id="ext-update",
        title="Extra Requires Update Test",
        description="",
        challenge_code="import Mathlib\ntheorem t : True := by sorry\n",
        verify_challenge=False,
        runner=fake,
        db_path=pf_db,
    )
    assert detail["id"] == "ext-update"
    update_calls = [(script, args, cwd) for script, args, cwd in calls if 'lake update "$@"' in script]
    assert len(update_calls) == 1
    assert update_calls[0][1] == ["mylib"]
    assert update_calls[0][2] is not None
    assert Path(update_calls[0][2]) == tmp_path / "ws" / "ext-update"


def test_extra_requires_strict_validation_and_merge_rejects_malformed(pf_pkg):
    """Strict validation rejects unsafe git schemes, option injection, path traversal, non-dicts, and blank names."""
    lp = importlib.import_module(f"{pf_pkg}.lean_project")

    bad_entries = [
        ("not-a-dict", "must be dicts"),
        ({"name": "", "path": "/opt/lib"}, "Invalid Lean package name"),
        ({"name": "   ", "path": "/opt/lib"}, "Invalid Lean package name"),
        ({"name": "1bad", "path": "/opt/lib"}, "Invalid Lean package name"),
        ({"name": "Lib", "path": "relative/path"}, "absolute path"),
        ({"name": "Lib", "path": "/opt/libs/../escape"}, "traversal"),
        ({"name": "Lib", "path": "/opt/libs\x00evil"}, "NUL byte"),
        ({"name": "Lib", "path": "/opt/libs", "git": "https://example.com/a.git"}, "cannot specify both"),
        ({"name": "Lib", "path": "/opt/libs", "rev": "main"}, "cannot specify 'rev'"),
        ({"name": "Lib", "git": "file:///etc/passwd"}, "https://"),
        ({"name": "Lib", "git": "ext::sh -c id"}, "https://"),
        ({"name": "Lib", "git": "ssh://git@example.com/repo.git"}, "https://"),
        ({"name": "Lib", "git": "http://example.com/repo.git"}, "https://"),
        ({"name": "Lib", "git": "https://:443/repo.git"}, "https://"),
        ({"name": "Lib", "git": "https://@/repo.git"}, "https://"),
        ({"name": "Lib", "git": "--upload-pack=evil"}, "cannot start with '-'"),
        ({"name": "Lib", "git": "https://example.com/repo with space"}, "whitespace"),
        ({"name": "Lib", "git": "https://example.com/repo.git", "rev": "--exec=evil"}, "cannot start with '-'"),
        ({"name": "Lib", "git": "https://example.com/repo.git", "rev": "v1 bad"}, "whitespace"),
        ({"name": "Lib", "path": "/opt/lib", "extra": "smuggled"}, "unsupported keys"),
    ]
    for entry, expected_msg in bad_entries:
        with pytest.raises(ValueError, match=expected_msg):
            lp._format_extra_requires([entry])  # type: ignore[list-item]
        with pytest.raises(ValueError, match=expected_msg):
            lp._merge_extra_requires([], [entry])  # type: ignore[list-item]
        with pytest.raises(ValueError, match=expected_msg):
            lp._merge_extra_requires([entry], [])  # type: ignore[list-item]


def test_extra_requires_not_exposed_on_llm_create_project_tool(pf_pkg):
    """extra_requires is operator-only and must not be exposed on LLM-callable proof_create_project."""
    pf_tools = importlib.import_module(f"{pf_pkg}.pf_tools")
    schemas = {name: schema for name, schema, _ in pf_tools.TOOL_SPECS}
    props = schemas["proof_create_project"]["parameters"]["properties"]
    assert "extra_requires" not in props


def test_load_runner_config_preserves_malformed_extra_requires_for_init_project_validation(
    monkeypatch, pf_db, tmp_path: Path, pf_pkg
):
    """load_runner_config does not coerce numeric rev or silently drop typo'd entries; init_project rejects them."""
    runner_mod = importlib.import_module(f"{pf_pkg}.runner")
    lp = importlib.import_module(f"{pf_pkg}.lean_project")

    class _NoopRunner:
        def __init__(self, cfg):
            self.config = cfg
            self.mode = "local"

    for payload, expected in (
        ([{"name": "MyLib", "git": "https://example.com/lib.git", "rev": 1.1}], "rev.*string"),
        ([{"name": "MyLib", "url": "https://example.com/lib.git"}], "unsupported keys|must specify"),
    ):
        monkeypatch.setenv("PROOF_FINDER_EXTRA_REQUIRES", json.dumps(payload))
        cfg = runner_mod.load_runner_config()
        assert cfg.extra_requires == tuple(payload)
        with pytest.raises(ValueError, match=expected):
            lp.init_project(
                project_id="bad-ext",
                title="Bad Extra Requires",
                description="",
                challenge_code="theorem t : True := by sorry\n",
                verify_challenge=False,
                runner=_NoopRunner(cfg),
                db_path=pf_db,
            )
