"""Fast declaration search over Mathlib and local project Lean files."""

from __future__ import annotations

import re
from typing import Any, Optional

from .runner import LeanRunner, load_runner_config

_DECL_PREFIX = r"^(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable|unsafe|partial)\s+)*(?:theorem|lemma|def|abbrev|structure|class|inductive|instance)\s+"


def _path_to_module(rel_path: str) -> str:
    clean = rel_path.replace("\\", "/").lstrip("./")
    if clean.endswith(".lean"):
        clean = clean[:-5]
    return clean.replace("/", ".")


# The declared identifier right after the declaration keyword (tolerating leading indentation and a
# leading ``@[...]`` attribute), e.g. ``add_comm`` in ``theorem add_comm (a b : α) : ...``.
_DECL_NAME_RE = re.compile(r"\s*" + _DECL_PREFIX.lstrip("^") + r"([^\s(){}:\[\]]+)")


def _declaration_identifier(text: str) -> str:
    m = _DECL_NAME_RE.match(text)
    return m.group(1) if m else ""


def _rank_key(declaration: str, tokens_lower: list[str], order: int) -> tuple:
    """Rank a kept declaration: terms in the declared *name* beat terms only in the signature, more
    name hits beat fewer, shorter declarations beat longer, then stable by discovery order."""
    name_lower = _declaration_identifier(declaration).lower()
    in_name = sum(1 for t in tokens_lower if t in name_lower)
    all_in_name = in_name == len(tokens_lower)
    return (0 if all_in_name else 1, -in_name, len(declaration), order)


def search_declarations(
    workspace_path: str,
    query: str,
    *,
    scope: str = "all",  # "all" | "mathlib" | "project"
    limit: int = 25,
    runner: Optional[LeanRunner] = None,
) -> dict[str, Any]:
    """Search Lean declaration lines in Mathlib and/or ``src/`` using ripgrep."""
    q = (query or "").strip()
    if not q:
        raise ValueError("Search query must be non-empty.")
    max_results = max(1, min(int(limit), 100))
    r = runner or LeanRunner(load_runner_config())
    ws = workspace_path.rstrip("/")

    # Order-independent AND search: ripgrep casts a wide net for declaration lines carrying ANY query
    # term (so term order never changes recall), then the full set of terms is required and ranked in
    # Python. Terms are regex-escaped for the ``rg`` prefilter and matched as plain substrings for the
    # AND gate, so a reversed query (``comm add``) still finds ``add_comm``.
    tokens = [tok for tok in q.split() if tok]
    tokens_lower = [tok.lower() for tok in tokens]
    alternation = "|".join(re.escape(tok) for tok in tokens)
    pattern = _DECL_PREFIX + ".*(" + alternation + ")"
    # Pull a generous candidate pool per tree: the AND gate discards non-matches, so fetch well beyond
    # ``max_results`` or a common first term would starve rarer co-occurring ones before ranking.
    pool_cap = min(500, max(max_results * 8, 50))

    targets: list[tuple[str, str]] = []
    if scope in ("all", "project"):
        targets.append(("project", f"{ws}/src"))
    if scope in ("all", "mathlib"):
        targets.append(("mathlib", f"{ws}/.lake/packages/mathlib/Mathlib"))

    candidates: list[dict[str, Any]] = []
    seen: set[tuple[str, int, str]] = set()
    for label, root in targets:
        script = r"""
root="$1"
pat="$2"
cap="$3"
[ -d "$root" ] || exit 0
if command -v rg >/dev/null 2>&1; then
  rg -n -i --no-heading --color never -g '*.lean' -m 5 -e "$pat" "$root" 2>/dev/null | head -n "$cap"
else
  grep -rn -i -E --include='*.lean' "$pat" "$root" 2>/dev/null | head -n "$cap"
fi
"""
        rc, out, _ = r.run_bash(script, args=[root, pattern, str(pool_cap)], timeout=30)
        if rc not in (0, 1):
            continue
        prefix = root.rstrip("/") + "/"
        for line in out.splitlines():
            parts = line.split(":", 2)
            if len(parts) != 3:
                continue
            fpath, lno_s, text = parts
            try:
                lno = int(lno_s)
            except ValueError:
                continue
            declaration = text.strip()[:260]
            # AND gate: every query term must appear somewhere in the declaration (case-insensitive).
            decl_lower = declaration.lower()
            if not all(tok in decl_lower for tok in tokens_lower):
                continue
            rel = fpath[len(prefix) :] if fpath.startswith(prefix) else fpath
            dedup = (rel, lno, declaration)
            if dedup in seen:
                continue
            seen.add(dedup)
            module = (
                f"Mathlib.{_path_to_module(rel)}" if label == "mathlib" else _path_to_module(rel)
            )
            candidates.append(
                {
                    "scope": label,
                    "module": module,
                    "import_line": f"import {module}",
                    "file": rel,
                    "line": lno,
                    "declaration": declaration,
                }
            )

    ordered = sorted(
        enumerate(candidates), key=lambda pair: _rank_key(pair[1]["declaration"], tokens_lower, pair[0])
    )
    hits = [c for _, c in ordered][:max_results]
    return {
        "query": q,
        "scope": scope,
        "count": len(hits),
        "matches": hits,
    }
