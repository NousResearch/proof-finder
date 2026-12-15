"""Unit tests for Lean LSP lifecycle, incremental diagnostics, LRU eviction, and stale-import restart."""

from __future__ import annotations

import importlib
import threading
import types


def _make_mock_session(lsp_mod, *, max_open_docs: int = 2):
    sess = object.__new__(lsp_mod.LeanLspSession)
    sess.workspace_path = "/tmp/ws"
    sess.last_used = 0.0
    sess._state_lock = threading.Lock()
    sess._write_lock = threading.Lock()
    sess._docs = {}
    sess._open_order = []
    sess._max_open_docs = max_open_docs
    sess._closed = False
    sess._proc = types.SimpleNamespace(poll=lambda: None)
    return sess


def test_lsp_uses_lake_serve_with_zero_report_delay_and_capabilities(monkeypatch, pf_pkg):
    """LeanLspSession launches `lake serve -- -Dserver.reportDelayMs=0` and requests incremental diagnostics."""
    lsp = importlib.import_module(f"{pf_pkg}.lean_lsp")
    runner_mod = importlib.import_module(f"{pf_pkg}.runner")

    spawned: dict = {}
    init_calls: list[tuple[str, dict]] = []
    sent_notifs: list[dict] = []

    class _FakeProc:
        stdin = None
        stdout = None
        stderr = None

        def poll(self):
            return None

        def terminate(self):
            pass

        def wait(self, timeout=None):
            return 0

    class _FakeRunner:
        config = runner_mod.RunnerConfig(max_open_docs=3)

        def spawn_bash(self, script, *, args=None, cwd=None):
            spawned["script"] = script
            spawned["cwd"] = cwd
            return _FakeProc()

    monkeypatch.setattr(lsp.LeanLspSession, "_read_loop", lambda self: None)
    monkeypatch.setattr(lsp.LeanLspSession, "_stderr_loop", lambda self: None)
    monkeypatch.setattr(
        lsp.LeanLspSession,
        "_request",
        lambda self, method, params, timeout=30.0: init_calls.append((method, params)) or {"result": {}},
    )
    monkeypatch.setattr(lsp.LeanLspSession, "_send", lambda self, payload: sent_notifs.append(payload))

    sess = lsp.LeanLspSession("/tmp/ws", _FakeRunner())
    assert "lake serve -- -Dserver.reportDelayMs=0" in spawned["script"]
    assert spawned["cwd"] == "/tmp/ws"
    assert sess._max_open_docs == 3
    assert len(init_calls) == 1
    method, params = init_calls[0]
    assert method == "initialize"
    assert params["initializationOptions"] == {"hasWidgets": False}
    assert params["capabilities"]["lean"]["incrementalDiagnosticSupport"] is True
    assert params["capabilities"]["lean"]["silentDiagnosticSupport"] is False
    assert any(m.get("method") == "initialized" for m in sent_notifs)


def test_publish_diagnostics_merges_incremental_and_skips_silent(pf_pkg):
    """Incremental publishDiagnostics appends instead of clobbering, and isSilent entries are filtered."""
    lsp = importlib.import_module(f"{pf_pkg}.lean_lsp")
    sess = _make_mock_session(lsp, max_open_docs=4)
    uri = sess._uri_for("src/Main.lean")

    sess._send = lambda payload: None

    def fake_request(method, params, timeout=30.0):
        # First chunk: full replace with one error and one silent diagnostic.
        sess._handle_message(
            {
                "method": "textDocument/publishDiagnostics",
                "params": {
                    "uri": uri,
                    "version": params["version"],
                    "isIncremental": False,
                    "diagnostics": [
                        {"severity": 1, "message": "first error"},
                        {"severity": 3, "message": "goals accomplished", "isSilent": True},
                    ],
                },
            }
        )
        # Second chunk: incremental append adds a warning without dropping the first error.
        sess._handle_message(
            {
                "method": "textDocument/publishDiagnostics",
                "params": {
                    "uri": uri,
                    "version": params["version"],
                    "isIncremental": True,
                    "diagnostics": [{"severity": 2, "message": "unused variable"}],
                },
            }
        )
        return {"result": None}

    sess._request = fake_request
    res = sess.check_code("src/Main.lean", "theorem t : True := trivial")
    assert res["error_count"] == 1
    assert res["warning_count"] == 1
    assert [d["message"] for d in res["diagnostics"]] == ["first error", "unused variable"]


def test_lru_eviction_closes_oldest_document_via_did_close(pf_pkg):
    """Opening more than max_open_docs evicts the least-recently-used file via textDocument/didClose."""
    lsp = importlib.import_module(f"{pf_pkg}.lean_lsp")
    sess = _make_mock_session(lsp, max_open_docs=2)
    sent: list[tuple[str, str]] = []

    def fake_send(payload):
        uri = payload["params"]["textDocument"]["uri"]
        sent.append((payload["method"], uri.rsplit("/", 1)[-1]))

    sess._send = fake_send
    sess._request = lambda method, params, timeout=30.0: {"result": None}

    sess.check_code("src/Lemmas/A.lean", "def a := 1")
    sess.check_code("src/Lemmas/B.lean", "def b := 2")
    # Touch A so B becomes least recently used.
    sess.check_code("src/Lemmas/A.lean", "def a := 1")
    # Opening C should evict B, keeping A and C open.
    sess.check_code("src/Lemmas/C.lean", "def c := 3")

    assert ("textDocument/didClose", "B.lean") in sent
    assert ("textDocument/didClose", "A.lean") not in sent
    open_names = [u.rsplit("/", 1)[-1] for u in sess.open_documents()]
    assert open_names == ["A.lean", "C.lean"]


def test_stale_imports_banner_restarts_single_document_once(pf_pkg):
    """A sticky 'Imports are out of date' diagnostic triggers didClose + didOpen on that document alone."""
    lsp = importlib.import_module(f"{pf_pkg}.lean_lsp")
    sess = _make_mock_session(lsp, max_open_docs=4)
    events: list[str] = []
    calls = {"wait": 0}

    def fake_send(payload):
        events.append(payload["method"])

    def fake_request(method, params, timeout=30.0):
        calls["wait"] += 1
        uri = params["uri"]
        if calls["wait"] == 1:
            sess._docs[uri].diagnostics = [
                {
                    "severity": 1,
                    "message": "Imports are out of date and should be rebuilt; use the 'Restart File' command in your editor.",
                }
            ]
        else:
            sess._docs[uri].diagnostics = []
        return {"result": None}

    sess._send = fake_send
    sess._request = fake_request

    res = sess.check_code("src/Main.lean", "import Lemmas.Foo\ntheorem ok : True := trivial")
    assert res["ok"] is True
    assert res["error_count"] == 0
    assert events == ["textDocument/didOpen", "textDocument/didClose", "textDocument/didOpen"]


def test_check_code_close_flag_and_build_closes_open_documents(pf_pkg, monkeypatch):
    """check_code(close=True) closes immediately, and _run_locked_lake_build closes workspace docs before building."""
    lsp = importlib.import_module(f"{pf_pkg}.lean_lsp")
    lp = importlib.import_module(f"{pf_pkg}.lean_project")

    sess = _make_mock_session(lsp, max_open_docs=4)
    closed_uris: list[str] = []

    def fake_send(payload):
        if payload["method"] == "textDocument/didClose":
            closed_uris.append(payload["params"]["textDocument"]["uri"])

    sess._send = fake_send
    sess._request = lambda method, params, timeout=30.0: {"result": None}

    # 1. Explicit close=True closes the document right after checking.
    sess.check_code("src/Lemmas/OneShot.lean", "def x := 1", close=True)
    assert sess.open_documents() == []
    assert any(u.endswith("/OneShot.lean") for u in closed_uris)

    # 2. _run_locked_lake_build closes open workspace documents before invoking lake build.
    sess.check_code("src/Main.lean", "def y := 2")
    assert len(sess.open_documents()) == 1

    pool = lsp.LeanLspPool(max_sessions=2)
    pool._sessions["/tmp/ws"] = sess
    monkeypatch.setattr(lp, "get_lsp_pool", lambda: pool)

    build_order: list[str] = []

    class _FakeRunner:
        def run_bash(self, script, *, args=None, cwd=None, timeout=120):
            build_order.append(f"open_during_build={len(sess.open_documents())}")
            return 0, "Build completed", ""

    rc, _, _ = lp._run_locked_lake_build(_FakeRunner(), "/tmp/ws", ["Main"])
    assert rc == 0
    assert build_order == ["open_during_build=0"]
    assert sess.open_documents() == []


def test_load_runner_config_reads_max_open_docs_env(pf_pkg, monkeypatch):
    """PROOF_FINDER_MAX_OPEN_DOCS overrides default max_open_docs and clamps below 1."""
    runner_mod = importlib.import_module(f"{pf_pkg}.runner")
    monkeypatch.setenv("PROOF_FINDER_MAX_OPEN_DOCS", "2")
    assert runner_mod.load_runner_config().max_open_docs == 2
    monkeypatch.setenv("PROOF_FINDER_MAX_OPEN_DOCS", "0")
    assert runner_mod.load_runner_config().max_open_docs == 1


def test_get_goal_touches_lru_and_holds_sync_lock_against_eviction(pf_pkg):
    """get_goal updates LRU recency on reuse and prevents mid-query didClose under max_open_docs=1."""
    lsp = importlib.import_module(f"{pf_pkg}.lean_lsp")

    # Part 1: get_goal(text=None) touches LRU order so A survives eviction when C opens under max_open_docs=2.
    sess = _make_mock_session(lsp, max_open_docs=2)
    sent_lru: list[tuple[str, str]] = []

    def fake_send_lru(payload):
        uri = payload["params"]["textDocument"]["uri"]
        sent_lru.append((payload["method"], uri.rsplit("/", 1)[-1]))

    def fake_req_lru(method, params, timeout=30.0):
        if method == "$/lean/plainGoal":
            return {"result": {"goals": ["⊢ True"], "rendered": "⊢ True"}}
        if method == "$/lean/plainTermGoal":
            return {"result": {"goal": "True"}}
        return {"result": None}

    sess._send = fake_send_lru
    sess._request = fake_req_lru

    sess.check_code("src/A.lean", "theorem a : True := trivial")
    sess.check_code("src/B.lean", "theorem b : True := trivial")
    # Reusing already-open A via get_goal(text=None) must move A to MRU ahead of B.
    g = sess.get_goal("src/A.lean", 1, 1)
    assert g["goals"] == ["⊢ True"]
    assert [u.rsplit("/", 1)[-1] for u in sess.open_documents()] == ["B.lean", "A.lean"]

    # Opening C now evicts B, not A.
    sess.check_code("src/C.lean", "theorem c : True := trivial")
    assert ("textDocument/didClose", "B.lean") in sent_lru
    assert ("textDocument/didClose", "A.lean") not in sent_lru
    assert [u.rsplit("/", 1)[-1] for u in sess.open_documents()] == ["A.lean", "C.lean"]

    # Part 2: Under max_open_docs=1, concurrent check_code(B) must NOT evict A while get_goal(A) is mid-RPC.
    sess2 = _make_mock_session(lsp, max_open_docs=1)
    events: list[tuple[str, str]] = []
    in_goal_rpc = threading.Event()
    release_goal_rpc = threading.Event()
    b_finished = threading.Event()

    def fake_send_race(payload):
        uri = payload["params"]["textDocument"]["uri"]
        events.append((payload["method"], uri.rsplit("/", 1)[-1]))

    def fake_req_race(method, params, timeout=30.0):
        if method == "$/lean/plainGoal":
            in_goal_rpc.set()
            assert release_goal_rpc.wait(timeout=3.0)
            events.append(("plainGoal.done", params["textDocument"]["uri"].rsplit("/", 1)[-1]))
            return {"result": {"goals": ["⊢ True"], "rendered": "⊢ True"}}
        if method == "$/lean/plainTermGoal":
            events.append(("plainTermGoal.done", params["textDocument"]["uri"].rsplit("/", 1)[-1]))
            return {"result": {"goal": "True"}}
        if method == "textDocument/hover":
            events.append(("hover.done", params["textDocument"]["uri"].rsplit("/", 1)[-1]))
            return {"result": {"contents": {"value": "True : Prop"}}}
        return {"result": None}

    sess2._send = fake_send_race
    sess2._request = fake_req_race

    sess2.check_code("src/A.lean", "theorem a : True := trivial")

    goal_out: dict = {}

    def run_goal_a():
        goal_out["res"] = sess2.get_goal("src/A.lean", 1, 1, include_hover=True)

    def run_check_b():
        assert in_goal_rpc.wait(timeout=3.0)
        sess2.check_code("src/B.lean", "theorem b : True := trivial")
        b_finished.set()

    t_goal = threading.Thread(target=run_goal_a)
    t_check = threading.Thread(target=run_check_b)
    t_goal.start()
    t_check.start()

    assert b_finished.wait(timeout=3.0)
    # B finished while A was still inside plainGoal; A must NOT have received didClose!
    assert ("textDocument/didClose", "A.lean") not in events
    assert sess2._docs[sess2._uri_for("src/A.lean")].is_open is True

    release_goal_rpc.set()
    t_goal.join(timeout=3.0)
    t_check.join(timeout=3.0)

    assert goal_out["res"]["goals"] == ["⊢ True"]
    assert goal_out["res"]["hover"] == "True : Prop"
    # All three RPCs on A completed with zero mid-query didClose.
    assert ("plainGoal.done", "A.lean") in events
    assert ("plainTermGoal.done", "A.lean") in events
    assert ("hover.done", "A.lean") in events
    assert ("textDocument/didClose", "A.lean") not in events

    # Once A is idle, a subsequent check on B reaps the deferred eviction cleanly.
    sess2.check_code("src/B.lean", "theorem b : True := trivial")
    assert ("textDocument/didClose", "A.lean") in events
    assert [u.rsplit("/", 1)[-1] for u in sess2.open_documents()] == ["B.lean"]


def test_doc_version_strictly_monotonic_across_close_reopen_cycles(pf_pkg):
    """doc.version never resets to 0 or reuses prior numbers across didClose / didOpen cycles."""
    lsp = importlib.import_module(f"{pf_pkg}.lean_lsp")
    sess = _make_mock_session(lsp, max_open_docs=1)
    sent: list[tuple[str, str, int | None]] = []

    def fake_send(payload):
        td = payload["params"]["textDocument"]
        sent.append((payload["method"], td["uri"].rsplit("/", 1)[-1], td.get("version")))

    sess._send = fake_send
    sess._request = lambda method, params, timeout=30.0: {"result": None}

    uri_a = sess._uri_for("src/A.lean")
    sess.check_code("src/A.lean", "def a := 1")
    sess.check_code("src/A.lean", "def a := 2")
    assert sess._docs[uri_a].version == 2
    assert sess._docs[uri_a].is_open is True

    # Evict A by opening B, then reopen A.
    sess.check_code("src/B.lean", "def b := 1")
    assert sess._docs[uri_a].is_open is False
    assert sess._docs[uri_a].version == 2

    # Late publishDiagnostics for closed A must be ignored.
    sess._handle_message(
        {
            "method": "textDocument/publishDiagnostics",
            "params": {
                "uri": uri_a,
                "version": 2,
                "diagnostics": [{"severity": 1, "message": "stale post-close"}],
            },
        }
    )
    assert sess._docs[uri_a].diagnostics == []

    # Reopening A must use version 3 (not 1).
    sess.check_code("src/A.lean", "def a := 1")
    assert sess._docs[uri_a].is_open is True
    assert sess._docs[uri_a].version == 3

    # Explicit close + reopen must use version 4.
    assert sess.close_document("src/A.lean") is True
    assert sess.close_document("src/A.lean") is False
    sess.check_code("src/A.lean", "def a := 3")
    assert sess._docs[uri_a].version == 4

    a_versions = [ver for method, name, ver in sent if name == "A.lean" and ver is not None]
    assert a_versions == [1, 2, 3, 4]
    a_methods = [method for method, name, _ in sent if name == "A.lean"]
    assert a_methods == [
        "textDocument/didOpen",
        "textDocument/didChange",
        "textDocument/didClose",
        "textDocument/didOpen",
        "textDocument/didClose",
        "textDocument/didOpen",
    ]


def test_lsp_close_terminates_whole_server_process_group(tmp_path, pf_pkg):
    """``close`` must not orphan children of the wrapper (``lake serve`` spawns ``lean --server`` workers)."""
    import os
    import time

    import pytest

    if os.name != "posix":
        pytest.skip("process groups are POSIX-only")
    lsp = importlib.import_module(f"{pf_pkg}.lean_lsp")
    runner_mod = importlib.import_module(f"{pf_pkg}.runner")
    runner = runner_mod.LeanRunner(runner_mod.RunnerConfig(mode="local"))
    pidfile = tmp_path / "child.pid"
    # A wrapper that ignores stdin EOF and TERM itself, with a grandchild that also ignores TERM: only signalling
    # the whole group (finally with KILL) ends both.
    proc = runner.spawn_bash(
        f"trap '' TERM\n(trap '' TERM; exec sleep 300) &\necho $! > '{pidfile}'\nwhile :; do sleep 1; done\n",
        new_session=True,
    )
    deadline = time.monotonic() + 10
    while not pidfile.exists() or not pidfile.read_text().strip():
        assert time.monotonic() < deadline
        time.sleep(0.05)
    child = int(pidfile.read_text())
    sess = _make_mock_session(lsp)
    sess._proc = proc
    sess._own_group = True
    sess._next_id = 1
    sess.close()
    assert proc.poll() is not None
    deadline = time.monotonic() + 5
    while time.monotonic() < deadline:
        try:
            os.kill(child, 0)
        except ProcessLookupError:
            break
        time.sleep(0.05)
    else:
        raise AssertionError(f"grandchild {child} survived close()")


def test_lsp_close_does_not_hang_when_server_stdin_pipe_is_full(tmp_path, pf_pkg):
    """A wedged server that never reads stdin (pipe full) must not make ``close`` block forever in ``stdin.write``:
    the write is bounded, the group is signalled, and the server is gone afterwards."""
    import os
    import threading
    import time

    import pytest

    if os.name != "posix":
        pytest.skip("process groups are POSIX-only")
    lsp = importlib.import_module(f"{pf_pkg}.lean_lsp")
    runner_mod = importlib.import_module(f"{pf_pkg}.runner")
    runner = runner_mod.LeanRunner(runner_mod.RunnerConfig(mode="local"))
    proc2 = runner.spawn_bash("while :; do sleep 1; done\n", new_session=True)  # never reads its stdin
    fd = proc2.stdin.fileno()
    os.set_blocking(fd, False)
    try:
        while True:
            os.write(fd, b"x" * 65536)
    except BlockingIOError:
        pass
    os.set_blocking(fd, True)
    sess = _make_mock_session(lsp)
    sess._proc = proc2
    sess._own_group = True
    sess._next_id = 1
    t = threading.Thread(target=sess.close, daemon=True)
    t0 = time.monotonic()
    t.start()
    t.join(30)
    assert not t.is_alive(), "close() blocked on a full stdin pipe"
    assert time.monotonic() - t0 < 30
    assert proc2.poll() is not None


def test_lsp_spawn_checks_runner_signature_instead_of_catching_type_error(pf_pkg):
    """A ``TypeError`` raised INSIDE a group-capable ``spawn_bash`` must propagate, not trigger a second spawn."""
    import pytest

    lsp = importlib.import_module(f"{pf_pkg}.lean_lsp")
    calls = []

    class _Runner:
        def spawn_bash(self, script, *, args=None, cwd=None, new_session=False):
            calls.append(new_session)
            raise TypeError("boom from inside the runner")

    sess = _make_mock_session(lsp)
    sess.runner = _Runner()
    with pytest.raises(TypeError, match="boom"):
        sess._spawn_server()
    assert calls == [True]

    class _OldRunner:
        def spawn_bash(self, script, *, args=None, cwd=None):
            calls.append("old")
            return "proc"

    sess.runner = _OldRunner()
    assert sess._spawn_server() == "proc" and sess._own_group is False
    assert calls == [True, "old"]


def test_lsp_serve_wrapper_starts_sandbox_launcher_directly(tmp_path, monkeypatch, pf_pkg):
    """The serve wrapper's background job IS the sandbox launcher (no intermediate subshell), so its TERM trap reaches
    the server directly; TERM to the wrapper alone (no group signal) ends the server."""
    import os
    import stat
    import time

    import pytest

    if os.name != "posix":
        pytest.skip("POSIX-only")
    lsp = importlib.import_module(f"{pf_pkg}.lean_lsp")
    runner_mod = importlib.import_module(f"{pf_pkg}.runner")

    def exe(path, body):
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text("#!/bin/sh\n" + body + "\n", encoding="utf-8")
        path.chmod(path.stat().st_mode | stat.S_IXUSR)

    sysroot = tmp_path / "sysroot"
    info = tmp_path / "lake-info"
    exe(sysroot / "bin" / "lean", "exit 0")
    exe(sysroot / "bin" / "lake", f'echo "$$ $PPID" > "{info}"\nexec sleep 300')
    fake_bin = tmp_path / "bin"
    exe(fake_bin / "bwrap", "exit 1")
    exe(fake_bin / "python3", "exit 1")
    exe(fake_bin / "uname", "echo Linux")
    exe(fake_bin / "lean", f'echo "{sysroot}"')
    monkeypatch.setenv("HOME", str(tmp_path / "home"))
    monkeypatch.setenv("PATH", f"{fake_bin}{os.pathsep}/usr/bin{os.pathsep}/bin")
    monkeypatch.setenv("PROOF_FINDER_ALLOW_UNSANDBOXED_BUILD", "1")
    ws = tmp_path / "ws"
    ws.mkdir()
    runner = runner_mod.LeanRunner(runner_mod.RunnerConfig(mode="local"))
    script = runner_mod.sandbox_shell_prelude() + lsp.LeanLspSession._SERVE_SCRIPT
    proc = runner.spawn_bash(script, cwd=str(ws), new_session=True)
    try:
        deadline = time.monotonic() + 20
        while not (info.exists() and info.read_text().strip()):
            assert time.monotonic() < deadline and proc.poll() is None, proc.stderr.read() if proc.poll() is not None else ""
            time.sleep(0.05)
        server_pid, server_ppid = map(int, info.read_text().split())
        assert server_ppid == proc.pid, "an intermediate subshell sits between the wrapper and the launched server"
        os.kill(proc.pid, 15)  # the wrapper only, not the group
        proc.wait(timeout=10)
        deadline = time.monotonic() + 10
        while time.monotonic() < deadline:
            try:
                os.kill(server_pid, 0)
            except ProcessLookupError:
                break
            time.sleep(0.05)
        else:
            raise AssertionError("server survived TERM to the wrapper")
    finally:
        try:
            os.killpg(proc.pid, 9)
        except OSError:
            pass


def test_lsp_serve_wrapper_removes_seccomp_filter_and_scratch_on_exit(tmp_path, monkeypatch, pf_pkg):
    """Review r9 nit: the serve wrapper's EXIT path runs ``pf_cleanup``, so the bwrap seccomp temp file
    (``$PF_SECCOMP_BPF``) and the scratch directory never outlive an LSP session, whether the server exits on its own
    or the wrapper is terminated."""
    import os
    import shutil
    import stat
    import time

    import pytest

    if os.name != "posix" or not shutil.which("python3", path="/usr/bin:/bin"):
        pytest.skip("POSIX with python3 only")
    lsp = importlib.import_module(f"{pf_pkg}.lean_lsp")
    runner_mod = importlib.import_module(f"{pf_pkg}.runner")

    def exe(path, body):
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text("#!/bin/sh\n" + body + "\n", encoding="utf-8")
        path.chmod(path.stat().st_mode | stat.S_IXUSR)

    sysroot = tmp_path / "sysroot"
    exe(sysroot / "bin" / "lean", "exit 0")
    exe(sysroot / "bin" / "lake", 'case "$PF_TEST_MODE" in sleep) exec sleep 300 ;; esac\nexit 0')
    fake_bin = tmp_path / "bin"
    # A bwrap that accepts ``--seccomp 8`` (reads the filter) and then runs the command.
    exe(fake_bin / "bwrap", 'case " $* " in *" --seccomp 8 "*) cat <&8 >/dev/null ;; esac\n'
        'while [ "$#" -gt 0 ] && [ "$1" != -- ]; do shift; done\nshift\nexec "$@"')
    exe(fake_bin / "lean", f'echo "{sysroot}"')
    tmpdir = tmp_path / "tmpdir"
    tmpdir.mkdir()
    monkeypatch.setenv("HOME", str(tmp_path / "home"))
    monkeypatch.setenv("TMPDIR", str(tmpdir))
    monkeypatch.setenv("PATH", f"{fake_bin}{os.pathsep}/usr/bin{os.pathsep}/bin")
    monkeypatch.delenv("PROOF_FINDER_ALLOW_UNSANDBOXED_BUILD", raising=False)
    ws = tmp_path / "ws"
    ws.mkdir()
    (ws / "lake-manifest.json").write_text("{}", encoding="utf-8")
    runner = runner_mod.LeanRunner(runner_mod.RunnerConfig(mode="local"))
    script = runner_mod.sandbox_shell_prelude() + lsp.LeanLspSession._SERVE_SCRIPT
    for mode in ("exit", "sleep"):
        monkeypatch.setenv("PF_TEST_MODE", mode)
        proc = runner.spawn_bash(script, cwd=str(ws), new_session=True)
        try:
            if mode == "sleep":
                deadline = time.monotonic() + 20
                while not any(p.name.startswith("pf-seccomp.") for p in tmpdir.iterdir()):
                    assert time.monotonic() < deadline and proc.poll() is None, proc.stderr.read()
                    time.sleep(0.05)
                time.sleep(0.3)
                os.kill(proc.pid, 15)
            proc.wait(timeout=20)
        finally:
            try:
                os.killpg(proc.pid, 9)
            except OSError:
                pass
        assert proc.returncode in (0, 143), (mode, proc.returncode, proc.stderr.read())
        assert sorted(p.name for p in tmpdir.iterdir()) == [], (mode, list(tmpdir.iterdir()))
