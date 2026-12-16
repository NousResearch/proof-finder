"""Fast declaration search over Mathlib and local project Lean files."""

from __future__ import annotations

import re
from typing import Any, Optional

from .runner import LeanRunner, load_runner_config

_DECL_PREFIX = r"^(@\[[^]]*\][[:space:]]*)?((private|protected|noncomputable|unsafe|partial)[[:space:]]+)*(theorem|lemma|def|abbrev|structure|class|inductive|instance)[[:space:]]+"


def _path_to_module(rel_path: str) -> str:
    clean = rel_path.replace("\\", "/").lstrip("./")
    if clean.endswith(".lean"):
        clean = clean[:-5]
    return clean.replace("/", ".")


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

    # Build a safe pattern: match declaration lines containing the user's query (regex-escaped unless regex-like)
    # If the user passes space-separated terms, match all of them in order on the declaration line.
    tokens = [re.escape(tok) for tok in q.split() if tok]
    pattern = _DECL_PREFIX + ".*" + ".*".join(tokens)

    targets: list[tuple[str, str]] = []
    if scope in ("all", "project"):
        targets.append(("project", f"{ws}/src"))
    if scope in ("all", "mathlib"):
        targets.append(("mathlib", f"{ws}/.lake/packages/mathlib/Mathlib"))

    hits: list[dict[str, Any]] = []
    for label, root in targets:
        if len(hits) >= max_results:
            break
        remaining = max_results - len(hits)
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
        rc, out, _ = r.run_bash(script, args=[root, pattern, str(remaining)], timeout=30)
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
            rel = fpath[len(prefix) :] if fpath.startswith(prefix) else fpath
            module = (
                f"Mathlib.{_path_to_module(rel)}" if label == "mathlib" else _path_to_module(rel)
            )
            hits.append(
                {
                    "scope": label,
                    "module": module,
                    "import_line": f"import {module}",
                    "file": rel,
                    "line": lno,
                    "declaration": text.strip()[:260],
                }
            )
    return {
        "query": q,
        "scope": scope,
        "count": len(hits),
        "matches": hits,
    }
