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
    # Column 4 is the space after '𝕏' (1-based: 1='∀', 2=' ', 3='𝕏', 4=' ').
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


def test_try_attempts_surfaces_pre_start_line_sorry_and_error_diagnostics(pf_pkg):
    """Diagnostics anchored before start_line (theorem-level sorry / by-anchored errors) are never hidden."""
    lsp = importlib.import_module(f"{pf_pkg}.lean_lsp")
    sess = _make_mock_session(lsp)
    sess._send = lambda payload: None

    def fake_request(method, params, timeout=30.0):
        if method == "textDocument/waitForDiagnostics":
            uri = params["uri"]
            txt = sess._docs[uri].text
            if "sorry" in txt:
                sess._docs[uri].diagnostics = [
                    # Unrelated non-error warning on line 1 (outside [3, 3]) should be filtered out.
                    {
                        "severity": 2,
                        "range": {"start": {"line": 0, "character": 0}, "end": {"line": 0, "character": 4}},
                        "message": "unused variable `x`",
                    },
                    # Theorem-level sorry anchored on line 1 (before start_line=3) MUST be included.
                    {
                        "severity": 2,
                        "range": {"start": {"line": 0, "character": 8}, "end": {"line": 0, "character": 12}},
                        "message": "declaration uses 'sorry'",
                    },
                ]
            else:
                sess._docs[uri].diagnostics = [
                    # `by`-anchored unsolved goals error on line 1 (before start_line=3) MUST be included.
                    {
                        "severity": 1,
                        "range": {"start": {"line": 0, "character": 31}, "end": {"line": 0, "character": 33}},
                        "message": "unsolved goals\n⊢ True",
                    }
                ]
            return {"result": None}
        if method == "$/lean/plainGoal":
            return {"result": {"goals": ["⊢ True"], "rendered": "⊢ True"}}
        return {"result": None}

    sess._request = fake_request
    base = "theorem demo (x : ℕ) : True := by\n  -- body\n  sorry"
    res = sess.try_attempts("src/Main.lean", 3, 3, ["  sorry", "  skip"], text=base)

    cand_sorry = res["results"][0]
    assert cand_sorry["ok"] is False
    assert cand_sorry["sorry_count"] == 1
    assert len(cand_sorry["diagnostics"]) == 1
    assert "sorry" in cand_sorry["diagnostics"][0]["message"]
    assert cand_sorry["diagnostics"][0]["line"] == 1

    cand_err = res["results"][1]
    assert cand_err["ok"] is False
    assert cand_err["error_count"] == 1
    assert len(cand_err["diagnostics"]) == 1
    assert "unsolved goals" in cand_err["diagnostics"][0]["message"]
    assert cand_err["diagnostics"][0]["line"] == 1


def test_try_attempts_normalizes_trailing_newlines_and_goal_cursor(pf_pkg):
    """Trailing \\n / \\r\\n in candidates does not insert blank lines or misplace the goal cursor."""
    lsp = importlib.import_module(f"{pf_pkg}.lean_lsp")
    sess = _make_mock_session(lsp)

    candidate_texts: list[str] = []
    queried_positions: list[tuple[int, int]] = []

    def fake_send(payload):
        if payload["method"] == "textDocument/didChange":
            candidate_texts.append(payload["params"]["contentChanges"][0]["text"])

    def fake_request(method, params, timeout=30.0):
        if method == "textDocument/waitForDiagnostics":
            sess._docs[params["uri"]].diagnostics = []
            return {"result": None}
        if method == "$/lean/plainGoal":
            pos = params["position"]
            queried_positions.append((pos["line"] + 1, pos["character"] + 1))
            return {"result": {"goals": [], "rendered": "goals accomplished"}}
        return {"result": None}

    sess._send = fake_send
    sess._request = fake_request

    base = "theorem t : True := by\n  -- target\n  sorry\n-- after"
    res = sess.try_attempts(
        "src/Main.lean",
        3,
        3,
        ["  trivial\n", "  constructor\r\n  done\r\n"],
        text=base,
    )

    assert candidate_texts[0] == "theorem t : True := by\n  -- target\n  trivial\n-- after"
    assert candidate_texts[1] == "theorem t : True := by\n  -- target\n  constructor\n  done\n-- after"
    assert candidate_texts[-1] == base
    # Candidate 0: single line "  trivial" on line 3, cursor at col len("  trivial") + 1 = 10.
    assert queried_positions[0] == (3, 10)
    assert res["results"][0]["goal_line"] == 3
    # Candidate 1: 2 lines ending on line 4 ("  done"), cursor at col len("  done") + 1 = 7.
    assert queried_positions[1] == (4, 7)
    assert res["results"][1]["goal_line"] == 4


def test_invalid_line_ranges_raise_value_error_consistently(pf_pkg):
    """Inverted or non-positive ranges raise ValueError across get_goal, try_attempts, and _replace_lines."""
    import pytest

    lsp = importlib.import_module(f"{pf_pkg}.lean_lsp")
    sess = _make_mock_session(lsp)

    # Inverted end_line < line must raise ValueError instead of silently falling back to single-point mode.
    with pytest.raises(ValueError, match="end_line must be >= line"):
        sess.get_goal("src/Main.lean", 5, 1, end_line=3, text="a\nb\nc\nd\ne")

    with pytest.raises(ValueError, match="line must be >= 1"):
        sess.get_goal("src/Main.lean", 0, 1, text="a")

    with pytest.raises(ValueError, match="col must be >= 1"):
        sess.get_goal("src/Main.lean", 1, 0, text="a")

    with pytest.raises(ValueError, match="Invalid line range"):
        lsp._replace_lines("a\nb\nc", 3, 2, "x")

    with pytest.raises(ValueError, match="Invalid line range"):
        lsp._replace_lines("a\nb\nc", 0, 1, "x")

    with pytest.raises(ValueError, match="goal_line must be >= 1"):
        sess.try_attempts("src/Main.lean", 1, 1, ["rfl"], text="a", goal_line=0)

    with pytest.raises(ValueError, match="goal_col must be >= 1"):
        sess.try_attempts("src/Main.lean", 1, 1, ["rfl"], text="a", goal_col=0)


def test_try_attempts_isolates_per_candidate_timeout_and_restores_original(pf_pkg):
    """A TimeoutError on one candidate records timed_out=True without aborting remaining candidates."""
    import concurrent.futures

    lsp = importlib.import_module(f"{pf_pkg}.lean_lsp")
    sess = _make_mock_session(lsp)
    synced: list[str] = []

    def fake_send(payload):
        if payload["method"] == "textDocument/didOpen":
            synced.append(payload["params"]["textDocument"]["text"])
        elif payload["method"] == "textDocument/didChange":
            synced.append(payload["params"]["contentChanges"][0]["text"])

    def fake_request(method, params, timeout=30.0):
        if method == "textDocument/waitForDiagnostics":
            uri = params["uri"]
            txt = sess._docs[uri].text
            if "slow_tactic" in txt:
                raise concurrent.futures.TimeoutError()
            sess._docs[uri].diagnostics = []
            return {"result": None}
        if method == "$/lean/plainGoal":
            return {"result": {"goals": [], "rendered": "goals accomplished"}}
        return {"result": None}

    sess._send = fake_send
    sess._request = fake_request

    base = "theorem t : True := by\n  sorry"
    res = sess.try_attempts("src/Main.lean", 2, 2, ["  slow_tactic", "  trivial"], text=base)

    assert res["attempt_count"] == 2
    assert res["best_index"] == 1
    assert res["results"][0]["ok"] is False
    assert res["results"][0]["timed_out"] is True
    assert "timed out" in res["results"][0]["error"].lower()
    assert res["results"][1]["ok"] is True
    assert res["results"][1]["timed_out"] is False
    assert synced[-1] == base


def test_extract_code_action_edits_filters_by_uri_and_deduplicates(pf_pkg):
    """_extract_code_action_edits keeps only target_uri edits and deduplicates across documentChanges/changes."""
    lsp = importlib.import_module(f"{pf_pkg}.lean_lsp")
    target = "file:///tmp/ws/src/Main.lean"
    other = "file:///tmp/ws/src/Other.lean"
    shared_edit = {
        "range": {"start": {"line": 0, "character": 2}, "end": {"line": 0, "character": 8}},
        "newText": "exact h",
    }
    foreign_edit = {
        "range": {"start": {"line": 0, "character": 0}, "end": {"line": 0, "character": 3}},
        "newText": "WRONG_FILE",
    }
    workspace_edit = {
        "documentChanges": [
            {"textDocument": {"uri": target, "version": 1}, "edits": [shared_edit]},
            {"textDocument": {"uri": other, "version": 1}, "edits": [foreign_edit]},
        ],
        "changes": {
            target: [shared_edit],
            other: [foreign_edit],
        },
    }

    edits = lsp._extract_code_action_edits(workspace_edit, "  exact?", target_uri=target)
    assert len(edits) == 1
    assert edits[0]["new_text"] == "exact h"
    assert edits[0]["start_line"] == 1
    assert edits[0]["start_col"] == 3


def test_ensure_document_resyncs_on_incomplete_or_closed_doc(pf_pkg):
    """_ensure_document_text_locked re-syncs when completed_version != version or doc.is_open is False."""
    lsp = importlib.import_module(f"{pf_pkg}.lean_lsp")
    sess = _make_mock_session(lsp)
    uri = sess._uri_for("src/Main.lean")
    disk_code = "theorem t : True := by\n  trivial"
    sess.runner = types.SimpleNamespace(read_text=lambda path: disk_code)

    sync_calls: list[str] = []
    sess._send = lambda payload: sync_calls.append(payload["method"])
    sess._request = lambda method, params, timeout=30.0: {"result": {"goals": [], "rendered": ""}}

    # 1. Incomplete prior sync (version=1, completed_version=0) must re-sync from disk.
    doc = sess._get_or_create_doc(uri)
    doc.version = 1
    doc.completed_version = 0
    doc.text = "stale"
    with doc.sync_lock:
        _, text, _ = sess._ensure_document_text_locked(uri, doc, "src/Main.lean")
    assert text == disk_code
    assert len(sync_calls) == 1
    assert doc.completed_version == doc.version

    # 2. Closed document (is_open=False, monotonic version > 0) must also re-sync from disk.
    doc.is_open = False
    doc.text = ""
    with doc.sync_lock:
        _, text2, _ = sess._ensure_document_text_locked(uri, doc, "src/Main.lean")
    assert text2 == disk_code
    assert len(sync_calls) == 2


def test_try_attempts_respects_batch_deadline_and_flags_restore_failure(monkeypatch, pf_pkg):
    """try_attempts stops once the batch deadline expires and flags restore_failed when restore raises."""
    import concurrent.futures

    lsp = importlib.import_module(f"{pf_pkg}.lean_lsp")
    sess = _make_mock_session(lsp)

    clock = [100.0]
    monkeypatch.setattr(lsp.time, "monotonic", lambda: clock[0])

    sess._send = lambda payload: None
    calls = {"wait": 0}

    def fake_request(method, params, timeout=30.0):
        if method == "textDocument/waitForDiagnostics":
            calls["wait"] += 1
            if calls["wait"] == 2:
                # First candidate exhausts the batch budget.
                clock[0] += 10.0
                return {"result": None}
            if calls["wait"] == 3:
                # Restore fails with timeout.
                raise concurrent.futures.TimeoutError()
            return {"result": None}
        return {"result": {"goals": [], "rendered": ""}}

    sess._request = fake_request
    base = "theorem t : True := by\n  sorry"
    res = sess.try_attempts(
        "src/Main.lean", 2, 2, ["  trivial", "  exact True.intro"], text=base, timeout=5.0
    )
    assert res["attempt_count"] == 1
    assert res["budget_exhausted"] is True
    assert res["restore_failed"] is True
    uri = sess._uri_for("src/Main.lean")
    assert sess._docs[uri].completed_version == 0


def test_sync_rollback_on_didchange_send_failure_and_crlf_handling(monkeypatch, pf_pkg):
    """_sync_document_locked rolls back doc.text on didChange send failure, and CRLF lines stay consistent."""
    lsp = importlib.import_module(f"{pf_pkg}.lean_lsp")
    # CRLF preservation in _replace_lines and EOL column computation.
    crlf_doc = "theorem t : True := by\r\n  sorry\r\n"
    replaced = lsp._replace_lines(crlf_doc, 2, 2, "  trivial")
    assert "\r\n" in replaced
    assert replaced == "theorem t : True := by\r\n  trivial\r\n"

    sess = _make_mock_session(lsp)
    uri = sess._uri_for("src/Main.lean")
    doc = sess._get_or_create_doc(uri)
    doc.is_open = True
    doc.version = 1
    doc.completed_version = 1
    doc.text = "original"

    def boom(payload):
        raise BrokenPipeError("broken")

    sess._send = boom
    try:
        sess.sync_document("src/Main.lean", "mutated")
        assert False, "expected BrokenPipeError"
    except BrokenPipeError:
        pass
    assert doc.text == "original"
    assert doc.is_open is True
    assert doc.version == 2  # strictly monotonic even after failed didChange
    assert doc.completed_version == 0

    # Failed didOpen on a brand-new doc must mark is_open=False without resetting version to 0.
    uri_new = sess._uri_for("src/New.lean")
    try:
        sess.sync_document("src/New.lean", "def x := 1")
        assert False, "expected BrokenPipeError"
    except BrokenPipeError:
        pass
    new_doc = sess._docs[uri_new]
    assert new_doc.is_open is False
    assert new_doc.version == 1
    assert new_doc.completed_version == 0

    # Code actions with explicit "edit": None still trigger codeAction/resolve, and non-string attempts are rejected.
    resolved_called = []
    sess._request = lambda method, params, timeout=30.0: (
        {"result": [{"title": "Try this", "edit": None, "data": {"id": 1}}]}
        if method == "textDocument/codeAction"
        else (resolved_called.append(method) or {"result": {"title": "Try this", "edit": {}}})
    )
    actions = sess._query_code_actions(uri, "  exact?", [], {"line": 0, "character": 2})
    assert resolved_called == ["codeAction/resolve"]
    assert len(actions) == 1

    pf_tools = importlib.import_module(f"{pf_pkg}.pf_tools")
    monkeypatch.setattr(pf_tools, "_resolve_workspace_and_path", lambda args, **kw: ("/tmp/ws", "src/Main.lean", True))
    raw_resp = json.loads(
        pf_tools._handle_lean_attempts({"code": "theorem t : True := by\n  sorry", "start_line": 2, "end_line": 2, "attempts": [None]})
    )
    assert "error" in raw_resp
    assert "candidate Lean replacement strings" in raw_resp["error"]


def test_try_attempts_fair_share_prevents_slow_candidate_starvation(monkeypatch, pf_pkg):
    """A slow first attempt must not consume the entire batch budget and starve later attempts."""
    import concurrent.futures

    lsp = importlib.import_module(f"{pf_pkg}.lean_lsp")
    sess = _make_mock_session(lsp)
    clock = [100.0]
    monkeypatch.setattr(lsp.time, "monotonic", lambda: clock[0])

    seen_timeouts: list[float] = []
    texts: dict[int, str] = {}

    def fake_send(payload):
        if payload["method"] == "textDocument/didOpen":
            td = payload["params"]["textDocument"]
            texts[td["version"]] = td["text"]
        elif payload["method"] == "textDocument/didChange":
            td = payload["params"]["textDocument"]
            texts[td["version"]] = payload["params"]["contentChanges"][0]["text"]

    def fake_request(method, params, timeout=30.0):
        if method == "textDocument/waitForDiagnostics":
            ver = params["version"]
            txt = texts.get(ver, "")
            if "sleep5" in txt:
                seen_timeouts.append(timeout)
                # Simulate the slow candidate running until its per-attempt cap expires.
                clock[0] += timeout
                raise concurrent.futures.TimeoutError()
            if "trivial" in txt:
                seen_timeouts.append(timeout)
                clock[0] += 0.1
                return {"result": None}
            return {"result": None}
        return {"result": {"goals": [], "rendered": "goals accomplished"}}

    sess._send = fake_send
    sess._request = fake_request
    base = "theorem t : True := by\n  sorry"
    res = sess.try_attempts("src/Main.lean", 2, 2, ["  sleep5", "  trivial"], text=base, timeout=2.5)

    assert len(seen_timeouts) == 2
    assert seen_timeouts[0] == 1.25  # half of 2.5s budget, NOT full 2.5s
    assert res["attempt_count"] == 2
    assert res["results"][0]["timed_out"] is True
    assert res["results"][1]["ok"] is True
    assert res["best_index"] == 1
    assert "budget_exhausted" not in res

    # Explicit per_attempt_timeout overrides the default fair-share slice and negative timeouts clamp to 1.0s.
    seen_timeouts.clear()
    clock[0] = 200.0
    res_explicit = sess.try_attempts(
        "src/Main.lean", 2, 2, ["  sleep5", "  trivial"], text=base, timeout=20.0, per_attempt_timeout=3.0
    )
    assert seen_timeouts[0] == 3.0
    assert res_explicit["best_index"] == 1

    seen_timeouts.clear()
    clock[0] = 300.0
    res_neg = sess.try_attempts("src/Main.lean", 2, 2, ["  trivial"], text=base, timeout=-5.0)
    assert seen_timeouts[0] >= 1.0
    assert res_neg["best_index"] == 0


def test_try_attempts_bounds_diagnostics_and_deduplicates_rendered(pf_pkg):
    """try_attempts truncates diagnostic messages to 600 chars and omits rendered when it duplicates goals."""
    lsp = importlib.import_module(f"{pf_pkg}.lean_lsp")
    sess = _make_mock_session(lsp)
    uri = sess._uri_for("src/Main.lean")
    long_msg = "type mismatch: " + ("x" * 1000)

    def fake_send(payload):
        if payload["method"] in ("textDocument/didOpen", "textDocument/didChange"):
            ver = payload["params"]["textDocument"]["version"]
            txt = (
                payload["params"]["textDocument"]["text"]
                if payload["method"] == "textDocument/didOpen"
                else payload["params"]["contentChanges"][0]["text"]
            )
            if "bad" in txt:
                sess._handle_message(
                    {
                        "method": "textDocument/publishDiagnostics",
                        "params": {
                            "uri": uri,
                            "version": ver,
                            "diagnostics": [
                                {
                                    "severity": 1,
                                    "range": {"start": {"line": 1, "character": 0}, "end": {"line": 1, "character": 5}},
                                    "message": long_msg,
                                }
                            ],
                        },
                    }
                )

    def fake_request(method, params, timeout=30.0):
        if method == "$/lean/plainGoal":
            cur = sess._docs[uri].text
            if "bad" in cur:
                return {"result": {"goals": ["⊢ True"], "rendered": "```lean\n⊢ True\n```"}}
            return {"result": {"goals": [], "rendered": "goals accomplished"}}
        return {"result": None}

    sess._send = fake_send
    sess._request = fake_request
    res = sess.try_attempts(
        "src/Main.lean", 2, 2, ["  bad", "  trivial"], text="theorem t : True := by\n  sorry"
    )
    cand0 = res["results"][0]
    assert len(cand0["diagnostics"]) == 1
    assert len(cand0["diagnostics"][0]["message"]) == 601
    assert cand0["diagnostics"][0]["message"].endswith("…")
    assert cand0["goals"] == ["⊢ True"]
    assert "rendered" not in cand0  # fenced duplicate of goals is omitted

    # Multi-goal fenced rendered text duplicating goals is also omitted.
    assert lsp._dedup_rendered_goal(["⊢ A", "⊢ B"], "```lean\n⊢ A\n```\n\n```lean\n⊢ B\n```") == ""

    cand1 = res["results"][1]
    assert cand1["goals"] == []
    assert cand1["rendered"] == "goals accomplished"


def test_get_goal_range_catches_mid_loop_timeout_and_clamps_negative_timeout(pf_pkg):
    """Multi-line get_goal catches per-line TimeoutError and returns partial steps with truncated=True."""
    import concurrent.futures

    lsp = importlib.import_module(f"{pf_pkg}.lean_lsp")
    sess = _make_mock_session(lsp)
    sess._send = lambda payload: None
    seen_goal_timeouts: list[float] = []

    def fake_request(method, params, timeout=30.0):
        if method == "$/lean/plainGoal":
            seen_goal_timeouts.append(timeout)
            if params["position"]["line"] == 2:
                raise concurrent.futures.TimeoutError()
            return {"result": {"goals": [f"g@{params['position']['line'] + 1}"], "rendered": ""}}
        return {"result": None}

    sess._request = fake_request
    src = "theorem t : True := by\n  have h := trivial\n  exact h\n"
    res = sess.get_goal("src/Main.lean", 1, 1, end_line=3, text=src, timeout=-2.0)
    assert res["truncated"] is True
    assert [st["line"] for st in res["steps"]] == [1, 2]
    assert all(t > 0 for t in seen_goal_timeouts)


def test_ensure_document_touches_lru_and_evicts_over_limit(pf_pkg):
    """_ensure_document_text_locked refreshes LRU order and evicts excess idle docs on cache hit."""
    lsp = importlib.import_module(f"{pf_pkg}.lean_lsp")
    sess = _make_mock_session(lsp)
    sess._max_open_docs = 1
    closed: list[str] = []
    sess._send = lambda payload: closed.append(payload["params"]["textDocument"]["uri"]) if payload["method"] == "textDocument/didClose" else None
    sess._request = lambda method, params, timeout=30.0: {"result": None}

    uri_a = sess._uri_for("src/A.lean")
    uri_b = sess._uri_for("src/B.lean")
    doc_a = sess._get_or_create_doc(uri_a)
    doc_b = sess._get_or_create_doc(uri_b)
    doc_a.is_open, doc_a.version, doc_a.completed_version, doc_a.text = True, 1, 1, "def a := 1"
    doc_b.is_open, doc_b.version, doc_b.completed_version, doc_b.text = True, 1, 1, "def b := 1"
    sess._open_order = [uri_a, uri_b]

    with doc_a.sync_lock:
        _, text, _ = sess._ensure_document_text_locked(uri_a, doc_a, "src/A.lean")
    assert text == "def a := 1"
    assert closed == [uri_b]
    assert sess.open_documents() == [uri_a]
