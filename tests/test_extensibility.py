"""Unit tests for extensible Lake dependencies, LEAN_NUM_THREADS, lake_build_args, and custom comparator hooks."""

from __future__ import annotations

import importlib
import json
from pathlib import Path

import pytest


def test_lean_num_threads_and_build_args_from_env(monkeypatch, pf_pkg):
    """lean_num_threads exports LEAN_NUM_THREADS and lake_build_args forwards flags to lake build."""
    runner_mod = importlib.import_module(f"{pf_pkg}.runner")
    lp = importlib.import_module(f"{pf_pkg}.lean_project")

    monkeypatch.setenv("PROOF_FINDER_LEAN_NUM_THREADS", "3")
    monkeypatch.setenv("PROOF_FINDER_LAKE_BUILD_ARGS", "--wfail -K foo=bar")
    cfg = runner_mod.load_runner_config()
    assert cfg.lean_num_threads == 3
    assert cfg.lake_build_args == ("--wfail", "-K", "foo=bar")

    r = runner_mod.LeanRunner(cfg)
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
    assert seen["args"] == ["--wfail", "-K", "foo=bar", "Main"]


def test_build_lakefile_appends_validated_extra_requires(pf_pkg):
    """_build_lakefile formats path and git [[require]] stanzas and rejects malformed names or newlines."""
    lp = importlib.import_module(f"{pf_pkg}.lean_project")

    toml = lp._build_lakefile(
        "pi-e-attack",
        "deadbeef",
        extra_requires=[
            {"name": "Projective", "path": "/opt/libs/projective"},
            {"name": "MyLib", "git": "https://example.com/mylib.git", "rev": "v1.2.3"},
            {"name": "mathlib", "path": "/should/be/ignored"},
        ],
    )
    assert 'name = "Projective"' in toml
    assert 'path = "/opt/libs/projective"' in toml
    assert 'name = "MyLib"' in toml
    assert 'git = "https://example.com/mylib.git"' in toml
    assert 'rev = "v1.2.3"' in toml
    assert "/should/be/ignored" not in toml

    with pytest.raises(ValueError, match="Invalid Lean package name"):
        lp._build_lakefile("demo", "abc", extra_requires=[{"name": "bad name!", "path": "/tmp/x"}])

    with pytest.raises(ValueError, match="must specify 'path' or 'git'"):
        lp._build_lakefile("demo", "abc", extra_requires=[{"name": "GoodName"}])

    with pytest.raises(ValueError, match="newline"):
        lp._build_lakefile("demo", "abc", extra_requires=[{"name": "GoodName", "path": "/tmp/a\n[[evil]]"}])


def test_load_runner_config_parses_extra_requires_json_env(monkeypatch, pf_pkg):
    """PROOF_FINDER_EXTRA_REQUIRES JSON env var parses cleanly into RunnerConfig.extra_requires."""
    runner_mod = importlib.import_module(f"{pf_pkg}.runner")
    monkeypatch.setenv(
        "PROOF_FINDER_EXTRA_REQUIRES",
        json.dumps([{"name": "Projective", "path": "/content/projective"}]),
    )
    cfg = runner_mod.load_runner_config()
    assert cfg.extra_requires == ({"name": "Projective", "path": "/content/projective"},)


def test_comparator_command_override_hook_and_default_gate(pf_db, tmp_path: Path, pf_pkg):
    """start_comparator runs standard lake comparator by default and invokes comparator_command when configured."""
    runner_mod = importlib.import_module(f"{pf_pkg}.runner")
    lp = importlib.import_module(f"{pf_pkg}.lean_project")
    store = importlib.import_module(f"{pf_pkg}.store")
    store.reset_schema_cache()

    ws = tmp_path / "ext-ws"
    (ws / "src").mkdir(parents=True)
    (ws / "logs").mkdir(parents=True)
    challenge = ws / "Challenge.lean"
    challenge.write_text("theorem demo : True := by sorry\n", encoding="utf-8")
    (ws / "src" / "Main.lean").write_text("theorem demo : True := trivial\n", encoding="utf-8")

    r_default = runner_mod.LeanRunner(runner_mod.RunnerConfig(mode="local"))
    sha = r_default.file_sha256(str(challenge))
    store.create_project(
        project_id="ext-cmp",
        title="Custom Comparator Hook Test",
        description="",
        workspace_path=str(ws),
        runner_mode="local",
        wsl_distro="",
        challenge_sha256=sha,
        theorem_names=["demo"],
        root_lemmas=[{"name": "demo", "module_path": "src/Main.lean", "statement": "theorem demo : True"}],
        db_path=pf_db,
    )

    # 1. Default config (empty comparator_command) launches plain `lake comparator`.
    captured_default: dict = {}

    class _CaptureRunner(runner_mod.LeanRunner):
        def spawn_detached_bash(self, script, *, args=None, cwd=None):
            captured_default["script"] = script
            captured_default["args"] = list(args or [])
            return 1001

    res1 = lp.start_comparator(
        project_id="ext-cmp",
        mode="plain",
        wait_seconds=0,
        runner=_CaptureRunner(runner_mod.RunnerConfig(mode="local", comparator_command="")),
        db_path=pf_db,
    )
    assert res1["custom_comparator"] is False
    assert "lake comparator" in captured_default["script"]
    assert "[custom_comparator]" not in captured_default["script"]

    # Mark first run finished so we can test the custom hook cleanly.
    store.finish_verification(
        verification_id=res1["verification"]["id"],
        status="rejected",
        exit_code=1,
        kernels=[],
        output_tail="test reset",
        db_path=pf_db,
    )

    # 2. Configured comparator_command runs the operator wrapper and flags custom_comparator=True.
    captured_custom: dict = {}

    class _CaptureCustomRunner(runner_mod.LeanRunner):
        def spawn_detached_bash(self, script, *, args=None, cwd=None):
            captured_custom["script"] = script
            captured_custom["args"] = list(args or [])
            return 1002

    res2 = lp.start_comparator(
        project_id="ext-cmp",
        mode="paranoid",
        wait_seconds=0,
        runner=_CaptureCustomRunner(
            runner_mod.RunnerConfig(mode="local", comparator_command="my-wrapper --mode \"$1\"")
        ),
        db_path=pf_db,
    )
    assert res2["custom_comparator"] is True
    assert "[custom_comparator]" in captured_custom["script"]
    assert captured_custom["args"][1] == "paranoid"
    assert captured_custom["args"][3] == 'my-wrapper --mode "$1"'


def test_init_project_runs_lake_update_for_extra_requires(pf_db, tmp_path: Path, pf_pkg):
    """init_project registers extra_requires in lake-manifest.json via `lake update <names>`."""
    runner_mod = importlib.import_module(f"{pf_pkg}.runner")
    lp = importlib.import_module(f"{pf_pkg}.lean_project")
    store = importlib.import_module(f"{pf_pkg}.store")
    store.reset_schema_cache()

    calls: list[tuple[str, list[str], str | None]] = []

    class _FakeRunner(runner_mod.LeanRunner):
        def __init__(self, cfg):
            super().__init__(cfg)
            self.written: dict[str, str] = {}

        def expand_path(self, path: str) -> str:
            return path

        def detect_mathlib_template(self) -> str:
            return str(tmp_path / "tpl")

        def run_bash(self, script, *, args=None, cwd=None, timeout=120):
            calls.append((script, list(args or []), cwd))
            if "lake-manifest.json" in script:
                return 0, "deadbeef1234\n", ""
            return 0, "", ""

        def write_text(self, path: str, content: str) -> None:
            self.written[path] = content
            p = Path(path)
            p.parent.mkdir(parents=True, exist_ok=True)
            p.write_text(content, encoding="utf-8")

        def file_sha256(self, path: str) -> str:
            return "a" * 64

    cfg = runner_mod.RunnerConfig(
        mode="local",
        workspaces_root=str(tmp_path / "ws"),
        mathlib_template_dir=str(tmp_path / "tpl"),
    )
    fake = _FakeRunner(cfg)

    detail = lp.init_project(
        project_id="ext-update",
        title="Extra Requires Update Test",
        description="",
        challenge_code="import Mathlib\ntheorem t : True := by sorry\n",
        extra_requires=[{"name": "projective", "path": "/content/projective"}],
        verify_challenge=False,
        runner=fake,
        db_path=pf_db,
    )
    assert detail["id"] == "ext-update"
    update_calls = [(script, args, cwd) for script, args, cwd in calls if 'lake update "$@"' in script]
    assert len(update_calls) == 1
    assert update_calls[0][1] == ["projective"]
    assert update_calls[0][2] == str(tmp_path / "ws" / "ext-update")

