"""Unit tests for lean_attempts, multi-line lean_goal traces, code actions, and UTF-16 positions."""

from __future__ import annotations

import importlib
import json
import threading
import types


def _make_mock_session(lsp_mod):
    sess = object.__new__(lsp_mod.LeanLspSession)
    sess.workspace_path = "/tmp/ws"
    sess.last_used = 0.0
    sess._state_lock = threading.Lock()
    sess._write_lock = threading.Lock()
    sess._docs = {}
    sess._closed = False
    sess._proc = types.SimpleNamespace(poll=lambda: None)
    return sess


def test_utf16_column_roundtrip_handles_astral_and_bmp_unicode(pf_pkg):
    """UTF-16 column conversion aligns accurately across BMP math symbols and supplementary plane characters."""
    lsp = importlib.import_module(f"{pf_pkg}.lean_lsp")
    # '∀' is 1 UTF-16 unit, '𝕏' (U+1D54F) is 2 UTF-16 units (surrogate pair).
    line = "∀ 𝕏 : ℕ, 𝕏 = 𝕏"
    # Column 5 is the space after '𝕏' (indices 0='∀', 1=' ', 2='𝕏', 3=' ').
    utf16_pos = lsp._codepoint_col_to_utf16(line, 4)
    assert utf16_pos == 4  # 1 + 1 + 2 = 4 UTF-16 units
    assert lsp._utf16_col_to_codepoint(line, utf16_pos) == 4


def test_lean_attempts_evaluates_candidates_in_memory_and_restores_original(pf_pkg):
    """try_attempts probes multiple tactic replacements without disk writes and restores the original doc."""
    lsp = importlib.import_module(f"{pf_pkg}.lean_lsp")
    sess = _make_mock_session(lsp)

    synced_texts: list[str] = []

    def fake_send(payload):
        if payload["method"] == "textDocument/didOpen":
            synced_texts.append(payload["params"]["textDocument"]["text"])
        elif payload["method"] == "textDocument/didChange":
            synced_texts.append(payload["params"]["contentChanges"][0]["text"])

    def fake_request(method, params, timeout=30.0):
        if method == "textDocument/waitForDiagnostics":
            uri = params["uri"]
            txt = sess._docs[uri].text
            if "exact Nat.add_comm a b" in txt or "omega" in txt:
                sess._docs[uri].diagnostics = []
            elif "sorry" in txt:
                sess._docs[uri].diagnostics = [
                    {
                        "severity": 2,
                        "range": {"start": {"line": 2, "character": 2}, "end": {"line": 2, "character": 7}},
                        "message": "declaration uses 'sorry'",
                    }
                ]
            else:
                sess._docs[uri].diagnostics = [
                    {
                        "severity": 1,
                        "range": {"start": {"line": 2, "character": 2}, "end": {"line": 2, "character": 8}},
                        "message": "tactic failed",
                    }
                ]
            return {"result": None}
        if method == "$/lean/plainGoal":
            uri = params["textDocument"]["uri"]
            txt = sess._docs[uri].text
            if "exact Nat.add_comm a b" in txt or "omega" in txt:
                return {"result": {"goals": [], "rendered": "goals accomplished"}}
            return {"result": {"goals": ["⊢ a + b = b + a"], "rendered": "⊢ a + b = b + a"}}
        return {"result": None}

    sess._send = fake_send
    sess._request = fake_request

    base = "theorem add_c (a b : ℕ) : a + b = b + a := by\n  -- target\n  sorry"
    res = sess.try_attempts(
        "src/Main.lean",
        3,
        3,
        ["  rfl", "  exact Nat.add_comm a b", "  omega"],
        text=base,
    )

    assert res["attempt_count"] == 3
    assert res["best_index"] == 1
    assert res["results"][0]["ok"] is False
    assert res["results"][0]["error_count"] == 1
    assert res["results"][0]["goals"] == ["⊢ a + b = b + a"]
    assert res["results"][1]["ok"] is True
    assert res["results"][1]["goals"] == []
    assert res["results"][2]["ok"] is True
    # Original document text was restored as the final sync.
    assert synced_texts[-1] == base


def test_lean_goal_range_steps_and_lazy_code_actions(pf_pkg):
    """get_goal supports multi-line end_line step traces and lazy codeAction/resolve suggestions."""
    lsp = importlib.import_module(f"{pf_pkg}.lean_lsp")
    sess = _make_mock_session(lsp)
    sess._send = lambda payload: None

    goal_lines_queried: list[int] = []
    resolved_called = {"count": 0}

    def fake_request(method, params, timeout=30.0):
        if method == "textDocument/waitForDiagnostics":
            uri = params["uri"]
            sess._docs[uri].diagnostics = [
                {
                    "severity": 3,
                    "range": {"start": {"line": 2, "character": 2}, "end": {"line": 2, "character": 8}},
                    "message": "Try this: exact Nat.zero_add n",
                }
            ]
            return {"result": None}
        if method == "$/lean/plainGoal":
            l0 = params["position"]["line"]
            goal_lines_queried.append(l0 + 1)
            return {"result": {"goals": [f"goal@{l0 + 1}"], "rendered": f"goal@{l0 + 1}"}}
        if method == "$/lean/plainTermGoal":
            return {"result": {"goal": "ℕ"}}
        if method == "textDocument/codeAction":
            return {
                "result": [
                    {
                        "title": "Try this: exact Nat.zero_add n",
                        "kind": "quickfix",
                        "data": {"id": 42},
                    }
                ]
            }
        if method == "codeAction/resolve":
            resolved_called["count"] += 1
            return {
                "result": {
                    "title": params["title"],
                    "kind": params["kind"],
                    "edit": {
                        "changes": {
                            "file:///tmp/ws/src/Main.lean": [
                                {
                                    "range": {
                                        "start": {"line": 2, "character": 2},
                                        "end": {"line": 2, "character": 8},
                                    },
                                    "newText": "exact Nat.zero_add n",
                                }
                            ]
                        }
                    },
                }
            }
        return {"result": None}

    sess._request = fake_request

    src = "theorem z (n : ℕ) : 0 + n = n := by\n\n  exact?\n  done"

    # 1. Range mode skips blank line 2 and returns steps for lines 1, 3, 4.
    range_res = sess.get_goal("src/Main.lean", 1, 1, end_line=4, text=src)
    assert [s["line"] for s in range_res["steps"]] == [1, 3, 4]
    assert goal_lines_queried == [1, 3, 4]

    # 2. Single-point mode with include_code_actions resolves lazy edit.
    pt_res = sess.get_goal("src/Main.lean", 3, 3, text=src, include_code_actions=True)
    assert resolved_called["count"] == 1
    assert len(pt_res["code_actions"]) == 1
    act = pt_res["code_actions"][0]
    assert act["title"] == "Try this: exact Nat.zero_add n"
    assert act["edits"][0]["new_text"] == "exact Nat.zero_add n"
    assert act["edits"][0]["start_line"] == 3
    assert act["edits"][0]["start_col"] == 3


def test_lean_attempts_tool_handler_registered_and_validates_inputs(pf_pkg, monkeypatch):
    """lean_attempts is present in TOOL_SPECS and rejects empty attempts cleanly."""
    tools = importlib.import_module(f"{pf_pkg}.pf_tools")
    tool_names = [name for name, _, _ in tools.TOOL_SPECS]
    assert "lean_attempts" in tool_names

    monkeypatch.setattr(
        tools,
        "_resolve_workspace_and_path",
        lambda args, runner, allow_scratch=True, kwargs=None: ("/tmp/ws", "src/Scratch.lean", True),
    )
    missing_code = json.loads(tools._handle_lean_attempts({"start_line": 1, "end_line": 1, "attempts": ["rfl"]}))
    assert "error" in missing_code

    empty_alts = json.loads(
        tools._handle_lean_attempts({"start_line": 1, "end_line": 1, "attempts": [], "code": "def x := 1"})
    )
    assert "error" in empty_alts


def test_try_attempts_serializes_with_concurrent_same_uri_sync(pf_pkg):
    """A concurrent same-URI sync_document cannot observe or clobber an in-flight try_attempts batch."""
    lsp = importlib.import_module(f"{pf_pkg}.lean_lsp")
    sess = _make_mock_session(lsp)

    first_candidate_entered = threading.Event()
    release_first_candidate = threading.Event()
    events: list[tuple[str, str]] = []

    def fake_send(payload):
        if payload["method"] == "textDocument/didOpen":
            events.append(("open", payload["params"]["textDocument"]["text"]))
        elif payload["method"] == "textDocument/didChange":
            events.append(("change", payload["params"]["contentChanges"][0]["text"]))

    def fake_request(method, params, timeout=30.0):
        if method == "textDocument/waitForDiagnostics":
            uri = params["uri"]
            txt = sess._docs[uri].text
            if "cand1" in txt:
                first_candidate_entered.set()
                release_first_candidate.wait(timeout=5.0)
            sess._docs[uri].diagnostics = []
            return {"result": None}
        if method == "$/lean/plainGoal":
            return {"result": {"goals": [], "rendered": ""}}
        return {"result": None}

    sess._send = fake_send
    sess._request = fake_request

    base = "theorem t : True := by\n  sorry"
    concurrent_text = "theorem t : True := by\n  trivial"
    errors: list[Exception] = []

    def run_attempts():
        try:
            sess.try_attempts("src/Main.lean", 2, 2, ["  cand1", "  cand2"], text=base)
        except BaseException as exc:  # noqa: BLE001
            errors.append(exc)

    def run_concurrent_sync():
        try:
            assert first_candidate_entered.wait(timeout=5.0)
            sess.sync_document("src/Main.lean", concurrent_text)
        except BaseException as exc:  # noqa: BLE001
            errors.append(exc)

    t1 = threading.Thread(target=run_attempts)
    t2 = threading.Thread(target=run_concurrent_sync)
    t1.start()
    t2.start()
    assert first_candidate_entered.wait(timeout=5.0)
    # Give t2 time to block on doc.sync_lock before releasing t1.
    threading.Event().wait(0.05)
    release_first_candidate.set()
    t1.join(timeout=5.0)
    t2.join(timeout=5.0)

    assert not errors
    texts = [txt for _, txt in events]
    # Exact serialized order: base -> cand1 -> cand2 -> base (restore) -> concurrent_text.
    assert texts == [
        base,
        "theorem t : True := by\n  cand1",
        "theorem t : True := by\n  cand2",
        base,
        concurrent_text,
    ]
