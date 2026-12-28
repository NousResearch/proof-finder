"""Unit tests for goal-directed lemma search (lean_suggest): the ``Try this:`` parser and the
``LeanLspSession.suggest_tactics`` harvesting loop, both without a Lean toolchain."""

from __future__ import annotations

import importlib
import threading
import types


def _lsp(pf_pkg):
    return importlib.import_module(f"{pf_pkg}.lean_lsp")


# ─── pure parser ───

def test_parse_single_try_this(pf_pkg):
    lsp = _lsp(pf_pkg)
    assert lsp._parse_try_this_suggestions("Try this: exact Nat.add_comm a b") == ["exact Nat.add_comm a b"]


def test_parse_try_these_list(pf_pkg):
    lsp = _lsp(pf_pkg)
    msg = "Try these:\n• exact Nat.add_comm a b\n• exact add_comm a b"
    assert lsp._parse_try_this_suggestions(msg) == ["exact Nat.add_comm a b", "exact add_comm a b"]


def test_parse_strips_mathlib_kind_tag_and_indent(pf_pkg):
    """Real Mathlib (4.35) emits ``Try this:\\n  [apply] exact ...``; the suggestion returned must be the
    clean, directly-usable tactic with the ``[apply]`` kind tag and indentation stripped off."""
    lsp = _lsp(pf_pkg)
    msg = "Try this:\n  [apply] exact Nat.add_comm a b"
    assert lsp._parse_try_this_suggestions(msg) == ["exact Nat.add_comm a b"]


def test_parse_ignores_non_suggestion_messages(pf_pkg):
    lsp = _lsp(pf_pkg)
    assert lsp._parse_try_this_suggestions("unsolved goals\n⊢ a + b = b + a") == []
    assert lsp._parse_try_this_suggestions("") == []


# ─── engine: suggest_tactics reuses try_attempts and harvests suggestions ───

def _mock_session(pf_pkg):
    lsp = _lsp(pf_pkg)
    sess = object.__new__(lsp.LeanLspSession)
    sess.workspace_path = "/tmp/ws"
    sess.last_used = 0.0
    sess._state_lock = threading.Lock()
    sess._write_lock = threading.Lock()
    sess._docs = {}
    sess._closed = False
    sess._proc = types.SimpleNamespace(poll=lambda: None)
    return sess


def test_suggest_tactics_harvests_exact_and_preserves_indentation(pf_pkg):
    """suggest_tactics injects each search tactic at the goal line (keeping its indentation) and returns
    the parsed ``Try this:`` lemma suggestions, not raw diagnostics."""
    sess = _mock_session(pf_pkg)
    source = "import Mathlib\ntheorem t (a b : Nat) : a + b = b + a := by\n  sorry\n"

    seen_attempts: list[list[str]] = []

    def fake_try_attempts(rel_path, start_line, end_line, attempts, *, text=None, timeout=90.0, **kw):
        seen_attempts.append(list(attempts))
        results = []
        for i, att in enumerate(attempts):
            diags = []
            if att.strip() == "exact?":
                # Real Mathlib 4.35 wire format: header, newline, indent, [kind] tag, then the tactic.
                diags = [{"severity": 3, "message": "Try this:\n  [apply] exact Nat.add_comm a b"}]
            results.append({"index": i, "preview": att.strip(), "diagnostics": diags,
                            "error_count": 0, "timed_out": False})
        return {"results": results, "elapsed_ms": 5}

    sess.try_attempts = fake_try_attempts  # type: ignore[assignment]

    out = sess.suggest_tactics("src/Main.lean", 3, tactics=["exact?", "apply?"], text=source)

    # Injected tactics keep the two-space indentation of the `sorry` line so the `by` block stays valid.
    assert seen_attempts == [["  exact?", "  apply?"]]
    by_tactic = {r["tactic"]: r["suggestions"] for r in out["results"]}
    assert by_tactic["exact?"] == ["exact Nat.add_comm a b"]
    assert by_tactic["apply?"] == []


def test_lean_suggest_tool_registered_and_validates_inputs(pf_pkg, monkeypatch):
    import json

    tools = importlib.import_module(f"{pf_pkg}.pf_tools")
    assert "lean_suggest" in [name for name, _, _ in tools.TOOL_SPECS]

    monkeypatch.setattr(
        tools,
        "_resolve_workspace_and_path",
        lambda args, runner, allow_scratch=True, kwargs=None: ("/tmp/ws", "src/Scratch.lean", True),
    )
    missing_code = json.loads(tools._handle_lean_suggest({"line": 3}))
    assert "error" in missing_code  # scratch mode requires `code`

    bad_tactics = json.loads(tools._handle_lean_suggest({"line": 3, "code": "def x := 1", "tactics": "exact?"}))
    assert "error" in bad_tactics  # tactics must be a list
