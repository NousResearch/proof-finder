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


def test_lsp_uses_lake_serve_with_zero_report_delay_and_capabilities(pf_pkg):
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

    orig_read = lsp.LeanLspSession._read_loop
    orig_err = lsp.LeanLspSession._stderr_loop
    orig_req = lsp.LeanLspSession._request
    orig_send = lsp.LeanLspSession._send
    try:
        lsp.LeanLspSession._read_loop = lambda self: None
        lsp.LeanLspSession._stderr_loop = lambda self: None
        lsp.LeanLspSession._request = lambda self, method, params, timeout=30.0: (
            init_calls.append((method, params)) or {"result": {}}
        )
        lsp.LeanLspSession._send = lambda self, payload: sent_notifs.append(payload)

        sess = lsp.LeanLspSession("/tmp/ws", _FakeRunner())
        assert "lake serve -- -Dserver.reportDelayMs=0" in spawned["script"]
        assert spawned["cwd"] == "/tmp/ws"
        assert sess._max_open_docs == 3
        assert len(init_calls) == 1
        method, params = init_calls[0]
        assert method == "initialize"
        assert params["initializationOptions"] == {"hasWidgets": False}
        assert params["capabilities"]["lean"]["incrementalDiagnosticSupport"] is True
        assert params["capabilities"]["lean"]["silentDiagnosticSupport"] is True
        assert any(m.get("method") == "initialized" for m in sent_notifs)
    finally:
        lsp.LeanLspSession._read_loop = orig_read
        lsp.LeanLspSession._stderr_loop = orig_err
        lsp.LeanLspSession._request = orig_req
        lsp.LeanLspSession._send = orig_send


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
