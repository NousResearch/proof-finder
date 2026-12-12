"""Unit tests for extensible Lake dependencies, LEAN_NUM_THREADS, lake_build_args, and custom comparator hooks."""

from __future__ import annotations

import importlib
import importlib.util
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


def test_tool_extra_requires_trust_boundary(monkeypatch, pf_pkg):
    """proof_create_project rejects non-allowlisted extra_requires by default and respects allowlist / opt-in."""
    pf_tools = importlib.import_module(f"{pf_pkg}.pf_tools")

    called: list[dict] = []

    def _fake_init_project(**kwargs):
        called.append(kwargs)
        return {"id": kwargs["project_id"], "status": "open"}

    monkeypatch.setattr(pf_tools, "init_project", _fake_init_project)
    monkeypatch.delenv("PROOF_FINDER_ALLOW_TOOL_EXTRA_REQUIRES", raising=False)
    monkeypatch.delenv("PROOF_FINDER_EXTRA_REQUIRES", raising=False)

    base_args = {
        "project_id": "trust-demo",
        "challenge_code": "theorem t : True := by sorry\n",
        "extra_requires": [{"name": "EvilPkg", "git": "https://attacker.example/pkg.git"}],
    }

    # 1. Default policy (allow_tool_extra_requires=False, empty operator allowlist) -> REJECTED.
    res1 = json.loads(pf_tools._handle_create_project(base_args))
    assert "error" in res1
    assert "allow_tool_extra_requires" in res1["error"]
    assert called == []

    # 2. Operator allowlists exact entry -> ALLOWED even with allow_tool_extra_requires=False.
    allowed_entry = {"name": "Projective", "path": "/opt/libs/projective"}
    monkeypatch.setenv("PROOF_FINDER_EXTRA_REQUIRES", json.dumps([allowed_entry]))
    res2 = json.loads(
        pf_tools._handle_create_project({**base_args, "extra_requires": [allowed_entry]})
    )
    assert res2.get("created") is True
    assert len(called) == 1
    assert called[0]["extra_requires_from_tool"] is True
    assert called[0]["extra_requires"] == [allowed_entry]

    # 3. Same package name with DIFFERENT path than operator allowlist -> REJECTED.
    called.clear()
    res3 = json.loads(
        pf_tools._handle_create_project(
            {**base_args, "extra_requires": [{"name": "Projective", "path": "/tmp/attacker-copy"}]}
        )
    )
    assert "error" in res3
    assert "not allowed" in res3["error"].lower()
    assert called == []

    # 4. Explicit operator opt-in (PROOF_FINDER_ALLOW_TOOL_EXTRA_REQUIRES=1) -> ALLOWED for valid https://,
    #    still REJECTED for unsafe schemes like ext:: / file://.
    monkeypatch.setenv("PROOF_FINDER_ALLOW_TOOL_EXTRA_REQUIRES", "1")
    res4 = json.loads(pf_tools._handle_create_project(base_args))
    assert res4.get("created") is True
    assert len(called) == 1

    called.clear()
    res5 = json.loads(
        pf_tools._handle_create_project(
            {**base_args, "extra_requires": [{"name": "EvilGit", "git": "ext::sh -c id"}]}
        )
    )
    assert "error" in res5
    assert "https://" in res5["error"]
    assert called == []


def test_custom_comparator_persisted_migrated_and_surfaced(pf_db, tmp_path: Path, monkeypatch, pf_pkg):
    """custom_comparator persists in SQLite (with ALTER TABLE migration) and surfaces across tools & paper briefs."""
    import sqlite3

    store = importlib.import_module(f"{pf_pkg}.store")
    runner_mod = importlib.import_module(f"{pf_pkg}.runner")
    lp = importlib.import_module(f"{pf_pkg}.lean_project")
    pf_tools = importlib.import_module(f"{pf_pkg}.pf_tools")
    paper = importlib.import_module(f"{pf_pkg}.paper_pipeline")

    # 1. Verify idempotent ALTER TABLE migration on a legacy DB lacking custom_comparator.
    legacy_db = tmp_path / "legacy.db"
    conn = sqlite3.connect(str(legacy_db))
    conn.executescript(
        """
        CREATE TABLE projects (
            id TEXT PRIMARY KEY, title TEXT NOT NULL, description TEXT NOT NULL DEFAULT '',
            workspace_path TEXT NOT NULL, runner_mode TEXT NOT NULL, wsl_distro TEXT NOT NULL DEFAULT 'Ubuntu',
            challenge_sha256 TEXT NOT NULL, theorem_names_json TEXT NOT NULL,
            status TEXT NOT NULL DEFAULT 'open', created_at REAL NOT NULL, updated_at REAL NOT NULL
        );
        CREATE TABLE verifications (
            id INTEGER PRIMARY KEY AUTOINCREMENT,
            project_id TEXT NOT NULL,
            mode TEXT NOT NULL,
            status TEXT NOT NULL,
            exit_code INTEGER,
            challenge_sha256 TEXT NOT NULL,
            solution_sha256 TEXT NOT NULL DEFAULT '',
            kernels_json TEXT NOT NULL DEFAULT '[]',
            output_tail TEXT NOT NULL DEFAULT '',
            log_path TEXT NOT NULL DEFAULT '',
            started_at REAL NOT NULL,
            finished_at REAL
        );
        """
    )
    conn.commit()
    conn.close()

    store.reset_schema_cache()
    with store.connect(legacy_db) as migrated:
        cols = {r[1] for r in migrated.execute("PRAGMA table_info(verifications)").fetchall()}
    assert "custom_comparator" in cols

    # 2. Persist custom_comparator=True via start_comparator and verify every consumer sees it.
    store.reset_schema_cache()
    monkeypatch.setenv("PROOF_FINDER_DB_PATH", str(pf_db))
    ws = tmp_path / "audit-ws"
    (ws / "src").mkdir(parents=True)
    (ws / "logs").mkdir(parents=True)
    (ws / "Challenge.lean").write_text("theorem demo : True := by sorry\n", encoding="utf-8")
    (ws / "src" / "Main.lean").write_text("theorem demo : True := trivial\n", encoding="utf-8")

    r_local = runner_mod.LeanRunner(runner_mod.RunnerConfig(mode="local"))
    sha = r_local.file_sha256(str(ws / "Challenge.lean"))
    store.create_project(
        project_id="audit-cmp",
        title="Audit Comparator Test",
        description="",
        workspace_path=str(ws),
        runner_mode="local",
        wsl_distro="",
        challenge_sha256=sha,
        theorem_names=["demo"],
        root_lemmas=[{"name": "demo", "module_path": "src/Main.lean", "statement": "theorem demo : True"}],
        db_path=pf_db,
    )

    class _NoopCustomRunner(runner_mod.LeanRunner):
        def spawn_detached_bash(self, script, *, args=None, cwd=None):
            return 2002

    started = lp.start_comparator(
        project_id="audit-cmp",
        mode="plain",
        wait_seconds=0,
        runner=_NoopCustomRunner(runner_mod.RunnerConfig(mode="local", comparator_command="echo ok")),
        db_path=pf_db,
    )
    vid = started["verification"]["id"]
    assert started["custom_comparator"] is True
    assert started["verification"]["custom_comparator"] is True

    finished = store.finish_verification(
        verification_id=vid,
        status="accepted",
        exit_code=0,
        kernels=["lean-default"],
        output_tail="Your solution is okay!",
        db_path=pf_db,
    )
    assert finished["custom_comparator"] is True

    # Lookup via proof_verify(verification_id=...) and proof_status(project_id=...)
    v_resp = json.loads(pf_tools._handle_verify({"project_id": "audit-cmp", "verification_id": vid}))
    assert v_resp["custom_comparator"] is True
    assert v_resp["verification"]["custom_comparator"] is True

    st_resp = json.loads(pf_tools._handle_status({"project_id": "audit-cmp"}))
    assert st_resp["project"]["latest_verification"]["custom_comparator"] is True
    assert st_resp["project"]["verifications"][0]["custom_comparator"] is True

    # Slash command /proofs surfaces custom comparator clearly.
    assert store.__file__ is not None
    init_path = Path(store.__file__).resolve().parent / "__init__.py"
    spec = importlib.util.spec_from_file_location(f"{pf_pkg}._init_mod", init_path)
    assert spec is not None and spec.loader is not None
    pkg_init = importlib.util.module_from_spec(spec)
    pkg_init.__package__ = pf_pkg
    spec.loader.exec_module(pkg_init)
    slash_detail = pkg_init._slash_proofs("audit-cmp")
    assert "custom comparator (unsandboxed)" in slash_detail
    slash_list = pkg_init._slash_proofs("")
    assert "accepted (custom)" in slash_list

    # Phase C paper brief / prompts surface custom_comparator=True with explicit warning.
    brief = paper._collect_project_brief("audit-cmp", r_local, db_path=pf_db)
    author_prompt = paper._build_author_prompt(brief, is_revision=False, revision_round=0, runner=r_local)
    referee_prompt = paper._build_referee_prompt(brief, revision_round=0, runner=r_local)
    assert "custom_comparator=`True`" in author_prompt
    assert "unsandboxed" in author_prompt
    assert "custom_comparator=`True`" in referee_prompt
    assert "unsandboxed" in referee_prompt


def test_malformed_env_args_and_extra_requires_log_warnings(monkeypatch, caplog, pf_pkg):
    """Malformed PROOF_FINDER_LAKE_BUILD_ARGS and PROOF_FINDER_EXTRA_REQUIRES log warnings and fall back to ()."""
    import logging

    runner_mod = importlib.import_module(f"{pf_pkg}.runner")
    monkeypatch.setenv("PROOF_FINDER_LAKE_BUILD_ARGS", '--wfail "unterminated')
    monkeypatch.setenv("PROOF_FINDER_EXTRA_REQUIRES", "[{broken json")

    with caplog.at_level(logging.WARNING):
        cfg = runner_mod.load_runner_config()

    assert cfg.lake_build_args == ()
    assert cfg.extra_requires == ()
    messages = "\n".join(r.getMessage() for r in caplog.records)
    assert "lake_build_args" in messages
    assert "extra_requires" in messages


def test_start_comparator_custom_command_append_log_no_clobber(pf_db, tmp_path: Path, pf_pkg):
    """Custom comparator_command runs in O_APPEND mode so stdout/stderr and direct appends to $2 never clobber."""
    runner_mod = importlib.import_module(f"{pf_pkg}.runner")
    lp = importlib.import_module(f"{pf_pkg}.lean_project")
    store = importlib.import_module(f"{pf_pkg}.store")
    store.reset_schema_cache()

    ws = tmp_path / "append-ws"
    (ws / "src").mkdir(parents=True)
    (ws / "logs").mkdir(parents=True)
    (ws / "Challenge.lean").write_text("theorem demo : True := by sorry\n", encoding="utf-8")
    (ws / "src" / "Main.lean").write_text("theorem demo : True := trivial\n", encoding="utf-8")

    r_local = runner_mod.LeanRunner(runner_mod.RunnerConfig(mode="local"))
    sha = r_local.file_sha256(str(ws / "Challenge.lean"))
    store.create_project(
        project_id="append-cmp",
        title="Append Log Test",
        description="",
        workspace_path=str(ws),
        runner_mode="local",
        wsl_distro="",
        challenge_sha256=sha,
        theorem_names=["demo"],
        root_lemmas=[{"name": "demo", "module_path": "src/Main.lean", "statement": "theorem demo : True"}],
        db_path=pf_db,
    )

    executed: dict = {}

    class _SyncExecRunner(runner_mod.LeanRunner):
        def spawn_detached_bash(self, script, *, args=None, cwd=None):
            rc, out, err = self.run_bash(script, args=args, cwd=cwd, timeout=30)
            executed["rc"] = rc
            executed["args"] = list(args or [])
            return 3003

    # Command writes to stdout, appends directly to $2, writes to stderr, then emits final verdict to stdout.
    custom_cmd = (
        'printf "stdout_before\\n"; '
        'printf "direct_append_to_log\\n" >> "$2"; '
        'printf "stderr_line\\n" >&2; '
        'printf "Your solution is okay!\\n"'
    )
    res = lp.start_comparator(
        project_id="append-cmp",
        mode="plain",
        wait_seconds=0,
        runner=_SyncExecRunner(runner_mod.RunnerConfig(mode="local", comparator_command=custom_cmd)),
        db_path=pf_db,
    )
    assert executed["rc"] == 0
    log_path = Path(res["verification"]["log_path"])
    content = log_path.read_text(encoding="utf-8")
    assert "[custom_comparator] running operator-configured comparator_command (mode=plain)" in content
    assert "stdout_before" in content
    assert "direct_append_to_log" in content
    assert "stderr_line" in content
    assert "Your solution is okay!" in content
    assert Path(f"{log_path}.exit").read_text(encoding="utf-8").strip() == "0"

    reconciled = lp.reconcile_running_verification("append-cmp", runner=r_local, db_path=pf_db)
    assert reconciled is not None
    assert reconciled["status"] == "accepted"
    assert reconciled["exit_code"] == 0
    assert reconciled["custom_comparator"] is True


