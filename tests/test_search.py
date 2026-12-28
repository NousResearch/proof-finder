"""Unit tests for lean_search declaration matching (``search.py``).

A fake runner stands in for the ripgrep/grep bridge: it applies the regex the tool builds against a
small in-memory Mathlib corpus, exactly as ``rg -i`` would, so these tests exercise the real matching
contract (which terms match, in which order) without a Lean toolchain.
"""

from __future__ import annotations

import importlib
import re


# (relative path under the search root, 1-based line number, declaration source line)
_CORPUS = [
    ("Mathlib/Algebra/Group/Basic.lean", 120, "theorem add_comm (a b : α) : a + b = b + a := by ..."),
    ("Mathlib/Algebra/Group/Basic.lean", 131, "theorem add_zero (a : α) : a + 0 = a := by ..."),
    ("Mathlib/Algebra/Group/Basic.lean", 142, "theorem zero_add (a : α) : 0 + a = a := by ..."),
    ("Mathlib/Data/Nat/Basic.lean", 44, "theorem mul_comm (a b : ℕ) : a * b = b * a := by ..."),
    ("Mathlib/Order/Basic.lean", 12, "lemma le_of_lt (h : a < b) : a ≤ b := by ..."),
]

_MATHLIB_ROOT_SUFFIX = "/.lake/packages/mathlib/Mathlib"


class _CorpusRunner:
    """Emulates the ``rg -n -i`` branch of search.py's bash bridge over ``_CORPUS``."""

    def __init__(self, corpus=_CORPUS):
        self.corpus = corpus
        self.calls: list[dict] = []

    def run_bash(self, script, *, args=None, cwd=None, stdin_text=None, timeout=120):
        root, pattern, cap = args
        self.calls.append({"root": root, "pattern": pattern, "cap": int(cap)})
        if not root.endswith(_MATHLIB_ROOT_SUFFIX):
            return 0, "", ""  # project ``src`` tree is empty in these tests
        prefix = root.rstrip("/") + "/"
        try:
            rx = re.compile(pattern, re.IGNORECASE)
        except re.error:
            return 2, "", "bad pattern"
        lines = []
        for rel, lno, text in self.corpus:
            if rx.search(text):
                lines.append(f"{prefix}{rel}:{lno}:{text}")
            if len(lines) >= int(cap):
                break
        return (0 if lines else 1), "\n".join(lines), ""


def _search(pf_pkg, query, **kw):
    search = importlib.import_module(f"{pf_pkg}.search")
    kw.setdefault("scope", "mathlib")
    kw.setdefault("runner", _CorpusRunner())
    return search.search_declarations("/ws", query, **kw)


def _names(result):
    return {m["declaration"].split("(")[0].split()[-1] for m in result["matches"]}


def test_multi_term_query_is_order_independent(pf_pkg):
    """``lean_search('comm add')`` must find ``add_comm`` even though the terms are reversed; the agent
    rarely knows Mathlib's exact token order, so order must not change recall."""
    assert "add_comm" in _names(_search(pf_pkg, "comm add"))
    assert "add_comm" in _names(_search(pf_pkg, "add comm"))


def test_all_query_terms_must_be_present(pf_pkg):
    """Every whitespace-separated term is required (AND), so ``add comm`` excludes ``add_zero``."""
    names = _names(_search(pf_pkg, "add comm"))
    assert "add_comm" in names
    assert "add_zero" not in names
    assert "mul_comm" not in names  # has 'comm' but not 'add'


def test_single_term_still_matches(pf_pkg):
    names = _names(_search(pf_pkg, "comm"))
    assert {"add_comm", "mul_comm"} <= names
    assert "add_zero" not in names


def test_name_matches_rank_above_signature_only_matches(pf_pkg):
    """A term in the declared name is a stronger hit than the same term buried in the signature, so
    ``add_comm`` must rank above a lemma that only mentions ``comm`` via ``Commute`` in its type -- even
    when the signature-only match is discovered first."""
    corpus = [
        ("Mathlib/X.lean", 1, "theorem foo_bar (h : Commute a b) : a * b = b * a := by ..."),
        ("Mathlib/Algebra/Group/Basic.lean", 120, "theorem add_comm (a b : α) : a + b = b + a := by ..."),
    ]
    result = _search(pf_pkg, "comm", runner=_CorpusRunner(corpus))
    ranked = [m["declaration"].split("(")[0].split()[-1] for m in result["matches"]]
    assert ranked.index("add_comm") < ranked.index("foo_bar")


def test_blank_query_is_rejected(pf_pkg):
    import pytest

    search = importlib.import_module(f"{pf_pkg}.search")
    with pytest.raises(ValueError):
        search.search_declarations("/ws", "   ", scope="mathlib", runner=_CorpusRunner())
