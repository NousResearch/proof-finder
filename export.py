"""Mathlib export: turn a kernel-verified proof into a contribution bundle.

Mathlib requires authors to disclose AI assistance, and reviewers reject proofs that do not look
hand-written. This module closes that gap from the artifacts the verification gate actually
checked: the Lean source files on disk in the project workspace.

* ``<Name>.lean`` — copyright header, module docstring, imports, docstring, and the verified
  workspace modules the target imports (dependencies first), rewritten as one standalone file.
* ``<Name>.provenance.json`` — machine-readable record of every exported declaration, module hash
  and attempt.
* ``PR_DESCRIPTION.md`` — the pull-request body, including the AI-disclosure block.

The workspace files are read from disk and bound to the accepted ``lake comparator`` receipt: the
target's ``src/Main.lean`` hash must equal ``verifications.solution_sha256`` and, when the receipt
records a ``solution_files`` manifest, every included module must still hash to its verified value.
Root declarations (listed in ``project["theorem_names"]``) claim the comparator verdict; a non-root
sublemma is marked ``not checked by comparator`` because the comparator only asserts the listed
theorems. Nothing is written until the rendered Lean text is elaborated with ``lake env lean`` (the
emitted file itself, plus ``#print axioms`` and a type check against each recorded statement), so a
bundle that would not compile in a Mathlib checkout never reaches disk. A ``disproof`` receipt never
counts as proof verification, and ``allow_unverified`` downgrades verification problems to warnings
while labelling the preview DRAFT.
"""

from __future__ import annotations

import hashlib
import json
import re
import time
from pathlib import Path
from typing import Any, Optional

from . import store
from .lean_project import parse_print_axioms
from .runner import LeanRunner, load_runner_config

EXPORT_SCHEMA_VERSION = 3
TOOL_NAME = "Hermes proof-finder"
AI_DISCLOSURE_LABEL = "LLM-generated"
PROOF_VERIFICATION_MODES = ("plain", "paranoid")
_PROOFED_STATUSES = ("proved", "verified")
_ATTEMPTS_LIMIT = 1_000_000

_QNAME_PATTERN = r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*"
_NAME_RE = re.compile(r"^[a-z][A-Za-z0-9_']*$")
_NAMESPACE_PART_RE = re.compile(r"^[A-Z][A-Za-z0-9']*$")
_MODULE_RE = re.compile(r"^[A-Z][A-Za-z0-9_']*(\.[A-Z][A-Za-z0-9_']*)*$")
_NAMESPACE_RE = _MODULE_RE
_SRC_REL_RE = re.compile(r"^src/(?:[A-Za-z0-9_']+/)*[A-Za-z0-9_']+\.lean$")
_COMMENT_DELIM_RE = re.compile(r"/-|-/")
_DISCOURAGED_NAME_PARTS = ("aux", "tmp", "temp", "test", "demo", "scratch", "sandbox", "foo", "bar", "baz")
_SORRY_OR_ADMIT_RE = re.compile(r"(?<![A-Za-z0-9_'])(sorry|admit)(?![A-Za-z0-9_'])")
_AXIOM_DECL_RE = re.compile(
    r"(?m)^\s*(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable|unsafe)\s+)*axiom\s+"
)
_DECL_LINE_RE = re.compile(
    rf"^\s*(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable|nonrec|partial|unsafe)\s+)*"
    rf"(?:theorem|lemma)\s+({_QNAME_PATTERN})(?:\s*\.\{{[^}}]*\}})?(?![A-Za-z0-9_'])"
)
_NAMESPACE_OPEN_RE = re.compile(rf"^\s*namespace\s+({_QNAME_PATTERN})\s*$")
_SECTION_OPEN_RE = re.compile(r"^\s*(?:noncomputable\s+)?section(?:\s+([A-Za-z_][A-Za-z0-9_'.]*))?\s*$")
_SCOPE_END_RE = re.compile(rf"^\s*end(?:\s+({_QNAME_PATTERN}))?\s*$")
_STATEMENT_HEAD_RE = re.compile(
    rf"^[ \t]*(?:@\[[^\]]*\][ \t]*)*(?:(?:private|protected|noncomputable|nonrec|partial|unsafe)[ \t]+)*"
    rf"(?:theorem|lemma)[ \t]+({_QNAME_PATTERN})(?:[ \t]*\.\{{[^}}]*\}})?(?![A-Za-z0-9_'])"
)
_IMPORT_RE = re.compile(r"^\s*import\s+(.+?)\s*$")


class ExportError(ValueError):
    """Raised when a stored proof cannot be rendered as a Lean declaration."""


def _sha256(text: str) -> str:
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def _final_component(name: str) -> str:
    return str(name).removeprefix("_root_.").rsplit(".", 1)[-1]


def _bundle_file_stem(name: str) -> str:
    """File stem for a declaration; primes are legal in Lean names but not in portable file names."""
    return _final_component(name).replace("'", "")


def _normalize_src_rel(raw: Any) -> Optional[str]:
    rel = str(raw or "").strip().replace("\\", "/").lstrip("/")
    if not _SRC_REL_RE.match(rel):
        return None
    return rel


def _rel_path_to_module(rel_path: str) -> str:
    without_src = rel_path[len("src/") :]
    return without_src[: -len(".lean")].replace("/", ".")


def _workspace_rel_path_for_module(module: str) -> Optional[str]:
    """Map a Lean import to its workspace file, or ``None`` for an external module."""
    if module == "Main":
        return "src/Main.lean"
    if module == "Statements":
        return "src/Statements.lean"
    if module == "Challenge":
        return "Challenge.lean"
    if module == "Lemmas":
        return "src/Lemmas.lean"
    if module.startswith("Lemmas."):
        tail = module[len("Lemmas.") :]
        parts = tail.split(".")
        if all(re.fullmatch(r"[A-Za-z0-9_']+", part) for part in parts):
            return "src/Lemmas/" + "/".join(parts) + ".lean"
    return None


def _normalize_imports(imports: Any) -> Optional[list[str]]:
    if imports is None:
        return None
    if isinstance(imports, str):
        items: list[Any] = [imports]
    elif isinstance(imports, (list, tuple)):
        items = list(imports)
    else:
        raise ValueError("`imports` must be a list of module names or a single module name.")
    normalized: list[str] = []
    for item in items:
        if not isinstance(item, str):
            raise ValueError(f"Invalid import entry {item!r}; expected a module name string.")
        module = item.strip()
        if not module:
            continue
        if not _MODULE_RE.match(module):
            raise ValueError(f"Invalid import module name: {module!r}")
        if module not in normalized:
            normalized.append(module)
    return normalized or None


def _blank_lean_comments(code: str, *, blank_strings: bool = False) -> str:
    """Replace Lean comments (and optionally string literals) with spaces, preserving length/newlines."""
    out: list[str] = []
    i = 0
    n = len(code)
    while i < n:
        ch = code[i]
        if code.startswith("--", i):
            while i < n and code[i] != "\n":
                out.append(" ")
                i += 1
            continue
        if code.startswith("/-", i):
            depth = 1
            out.append("  ")
            i += 2
            while i < n and depth > 0:
                if code.startswith("/-", i):
                    depth += 1
                    out.append("  ")
                    i += 2
                elif code.startswith("-/", i):
                    depth -= 1
                    out.append("  ")
                    i += 2
                else:
                    out.append("\n" if code[i] == "\n" else " ")
                    i += 1
            continue
        if ch == '"':
            out.append(" " if blank_strings else ch)
            i += 1
            while i < n:
                c = code[i]
                if c == "\\" and i + 1 < n:
                    out.append(" ")
                    out.append("\n" if code[i + 1] == "\n" else " ")
                    i += 2
                    continue
                if c == '"':
                    if blank_strings:
                        out.append(" ")
                    else:
                        out.append(c)
                    i += 1
                    break
                out.append(("\n" if c == "\n" else " ") if blank_strings else c)
                i += 1
            continue
        out.append(ch)
        i += 1
    return "".join(out)


def _top_level_index(text: str, needle: str) -> int:
    clean = _blank_lean_comments(text, blank_strings=True)
    depth = 0
    i = 0
    while i < len(clean):
        ch = clean[i]
        if ch in "([{":
            depth += 1
        elif ch in ")]}":
            depth = max(0, depth - 1)
        elif depth == 0 and clean.startswith(needle, i):
            return i
        i += 1
    return -1


def _module_imports(source: str) -> list[str]:
    clean = _blank_lean_comments(source, blank_strings=True)
    modules: list[str] = []
    for line in clean.splitlines():
        match = _IMPORT_RE.match(line)
        if not match:
            continue
        for token in match.group(1).split():
            module = token.strip()
            if module and module not in modules:
                modules.append(module)
    return modules


def _strip_import_lines(source: str) -> str:
    kept = [line for line in source.splitlines() if not _IMPORT_RE.match(line)]
    return "\n".join(kept).strip("\n")


def _scan_theorem_declarations(source: str) -> dict[str, int]:
    """Return ``{fully_qualified_name: line_number}`` for theorem/lemma declarations in a module."""
    clean = _blank_lean_comments(source, blank_strings=True)
    stack: list[tuple[str, str]] = []
    found: dict[str, int] = {}
    for line_no, line in enumerate(clean.splitlines(), 1):
        match = _NAMESPACE_OPEN_RE.match(line)
        if match:
            stack.append(("ns", match.group(1)))
            continue
        match = _SECTION_OPEN_RE.match(line)
        if match:
            stack.append(("sec", match.group(1) or ""))
            continue
        match = _SCOPE_END_RE.match(line)
        if match:
            name = match.group(1) or ""
            if not stack:
                continue
            if not name:
                stack.pop()
                continue
            for idx in range(len(stack) - 1, -1, -1):
                kind, frame_name = stack[idx]
                if frame_name and (frame_name == name or frame_name.endswith("." + name)):
                    del stack[idx:]
                    break
                if kind == "sec":
                    del stack[idx:]
                    break
            else:
                stack.pop()
            continue
        match = _DECL_LINE_RE.match(line)
        if match:
            raw = match.group(1).removeprefix("_root_.")
            prefix = ".".join(frame for kind, frame in stack if kind == "ns" and frame)
            fq = f"{prefix}.{raw}" if prefix else raw
            found.setdefault(fq, line_no)
    return found


def _audit_module_tokens(rel_path: str, source: str) -> list[str]:
    """Hard-gate a workspace module's code tokens (comments and strings excluded)."""
    cleaned = _blank_lean_comments(source, blank_strings=True)
    blockers: list[str] = []
    for line_no, line in enumerate(cleaned.splitlines(), 1):
        for match in _SORRY_OR_ADMIT_RE.finditer(line):
            blockers.append(
                f"Workspace module `{rel_path}` line {line_no} uses `{match.group(1)}`; "
                "Mathlib does not accept unfinished proofs."
            )
    if _AXIOM_DECL_RE.search(cleaned):
        blockers.append(
            f"Workspace module `{rel_path}` declares its own `axiom`; Mathlib rejects smuggled assumptions."
        )
    return blockers


def _latest_verification(project_id: str, db_path: Optional[Path] = None) -> Optional[dict[str, Any]]:
    with store.connect(db_path) as conn:
        row = conn.execute(
            "SELECT * FROM verifications WHERE project_id = ? ORDER BY id DESC LIMIT 1",
            (project_id,),
        ).fetchone()
    return store._row_to_verification(row) if row else None


def _attempt_summary(attempts: list[dict[str, Any]]) -> dict[str, Any]:
    by_model: dict[str, dict[str, int]] = {}
    outcomes: dict[str, int] = {}
    for attempt in attempts:
        model = str(attempt.get("model") or "unattributed")
        bucket = by_model.setdefault(model, {"total": 0, "proved": 0})
        bucket["total"] += 1
        if attempt.get("outcome") in ("proved", "success", "accepted"):
            bucket["proved"] += 1
        outcome = str(attempt.get("outcome") or "unknown")
        outcomes[outcome] = outcomes.get(outcome, 0) + 1
    stamps = [float(a["created_at"]) for a in attempts if a.get("created_at")]
    return {
        "total": len(attempts),
        "by_model": by_model,
        "outcomes": outcomes,
        "first_at": min(stamps) if stamps else None,
        "last_at": max(stamps) if stamps else None,
    }


def _merge_attempt_summaries(summaries: list[dict[str, Any]]) -> dict[str, Any]:
    by_model: dict[str, dict[str, int]] = {}
    outcomes: dict[str, int] = {}
    firsts: list[float] = []
    lasts: list[float] = []
    total = 0
    for summary in summaries:
        total += int(summary.get("total") or 0)
        for model, stats in (summary.get("by_model") or {}).items():
            bucket = by_model.setdefault(model, {"total": 0, "proved": 0})
            bucket["total"] += int(stats.get("total") or 0)
            bucket["proved"] += int(stats.get("proved") or 0)
        for outcome, count in (summary.get("outcomes") or {}).items():
            outcomes[outcome] = outcomes.get(outcome, 0) + int(count)
        if summary.get("first_at"):
            firsts.append(float(summary["first_at"]))
        if summary.get("last_at"):
            lasts.append(float(summary["last_at"]))
    return {
        "total": total,
        "by_model": by_model,
        "outcomes": outcomes,
        "first_at": min(firsts) if firsts else None,
        "last_at": max(lasts) if lasts else None,
    }


def check_mathlib_name(name: str) -> list[str]:
    """Return the naming-convention violations a Mathlib reviewer would raise.

    Namespaced declarations are judged namespace-by-namespace and by their final component.
    Mathlib allows lowerCamelCase definition names inside snake_case theorem names
    (``isUnit_iff_ne_zero``) and primed names (``dvd_add'``).
    """
    problems: list[str] = []
    raw = str(name or "").strip().removeprefix("_root_.")
    if not raw:
        return ["Lemma has no declaration name."]
    parts = raw.split(".")
    final = parts[-1]
    for part in parts[:-1]:
        if not _NAMESPACE_PART_RE.match(part):
            problems.append(f"Namespace component `{part}` in `{name}` is not UpperCamelCase.")
    if not _NAME_RE.match(final):
        if final and final[0].isupper():
            problems.append(
                f"`{final}` is not snake_case; theorem names of propositions must be lower-case "
                "snake_case (upper case is reserved for types and structures)."
            )
        else:
            problems.append(
                f"`{final}` is not a valid Lean snake_case theorem name "
                "(letters, digits, `_` and `'`; must start with a lowercase letter)."
            )
    core = final.replace("_", "").replace("'", "")
    if len(core) < 3:
        problems.append(f"`{final}` is too short to describe the statement; use a descriptive name.")
    if final.endswith("_"):
        problems.append(f"`{final}` ends with an underscore; drop the trailing separator.")
    if "__" in final:
        problems.append(f"`{final}` contains a double underscore.")
    tokens = final.split("_")
    for part in _DISCOURAGED_NAME_PARTS:
        if part in tokens or final.startswith(f"{part}_") or final.endswith(f"_{part}"):
            problems.append(
                f"`{final}` reads like an internal artefact (`{part}`); name it after the mathematics."
            )
            break
    return problems


def _statement_signature(statement: str, name: str) -> tuple[Optional[str], Optional[str]]:
    """Parse ``theorem <name> <binders> : <type>`` and return the binders/type part after the name."""
    text = str(statement or "").strip()
    target = str(name or "").strip().removeprefix("_root_.")
    if not text:
        return None, "the recorded statement is empty"
    text = re.sub(r"^(?:@\[[^\]]*\]\s*)+", "", text)
    text = re.sub(r"^(?:(?:private|protected|noncomputable|nonrec|partial|unsafe)\s+)+", "", text)
    match = _STATEMENT_HEAD_RE.match(text)
    if not match:
        return None, "the recorded statement does not begin with `theorem`/`lemma <name>`"
    declared = match.group(1).removeprefix("_root_.")
    if declared not in (target, _final_component(target)):
        return None, f"the recorded statement names `{declared}` but the exported lemma is `{target}`"
    rest = text[match.end() :].strip()
    assign = _top_level_index(rest, ":=")
    if assign != -1:
        tail = rest[assign + 2 :].strip()
        if tail.startswith("by") or tail in ("sorry", "admit") or tail.startswith("sorry"):
            rest = rest[:assign].rstrip()
        else:
            return None, "the recorded statement carries a non-stub proof term; cannot use it as a type check"
    if not rest:
        return None, "the recorded statement has no type"
    return rest, None


def _statement_example(statement: str, name: str) -> tuple[Optional[str], Optional[str]]:
    """Build the Lean ``example`` that checks the emitted constant against its recorded statement."""
    target = str(name or "").strip().removeprefix("_root_.")
    rest, problem = _statement_signature(statement, target)
    if problem or rest is None:
        return None, problem or "invalid statement"
    if rest.startswith(":"):
        type_text = rest[1:].strip()
        if not type_text:
            return None, "the recorded statement has no type"
        return f"example : {type_text} := {target}", None
    colon = _top_level_index(rest, ":")
    if colon == -1:
        return None, "the recorded statement has binders but no result type"
    binders = rest[:colon].strip()
    type_text = rest[colon + 1 :].strip()
    if not binders:
        return None, "the recorded statement has no binders or type"
    if binders[0] not in "({[":
        return None, "the recorded statement does not have valid binder syntax"
    if not type_text:
        return None, "the recorded statement has no result type"
    return f"example : ∀ {binders}, {type_text} := {target}", None


def _statement_summary(statement: str, name: str) -> str:
    rest, problem = _statement_signature(statement, name)
    if problem or rest is None:
        return str(statement or "").strip()
    rest = rest.strip()
    return rest[1:].strip() if rest.startswith(":") else rest


def _collect_workspace_modules(
    runner: LeanRunner, ws: str, target_rel: str
) -> tuple[list[dict[str, Any]], list[str]]:
    """Read the target module and its workspace-local imports from disk, dependencies first."""
    blockers: list[str] = []
    modules: list[dict[str, Any]] = []
    visited: set[str] = set()
    visiting: set[str] = set()

    def visit(rel: str) -> None:
        if rel in visited:
            return
        if rel in visiting:
            blockers.append(f"Workspace module import cycle involving `{rel}`.")
            return
        visiting.add(rel)
        path = f"{ws}/{rel}"
        try:
            exists = runner.path_exists(path)
        except Exception:
            exists = False
        if not exists:
            blockers.append(f"Verified workspace module `{rel}` is missing on disk ({path}).")
            visiting.discard(rel)
            visited.add(rel)
            return
        try:
            source = runner.read_text(path)
        except Exception as exc:
            blockers.append(f"Could not read workspace module `{rel}`: {exc}")
            visiting.discard(rel)
            visited.add(rel)
            return
        for module in _module_imports(source):
            local_rel = _workspace_rel_path_for_module(module)
            if local_rel is None:
                if not _MODULE_RE.match(module):
                    blockers.append(
                        f"Workspace module `{rel}` imports unsupported module name `{module}`."
                    )
                continue
            if local_rel == "Challenge.lean":
                blockers.append(
                    f"Workspace module `{rel}` imports `Challenge`; the challenge statement file "
                    "is not part of a Mathlib contribution bundle."
                )
                continue
            if _normalize_src_rel(local_rel) is None:
                blockers.append(f"Workspace module `{rel}` imports unsupported local module `{module}`.")
                continue
            visit(local_rel)
        visiting.discard(rel)
        visited.add(rel)
        modules.append({"rel_path": rel, "module": _rel_path_to_module(rel), "source": source})

    visit(target_rel)
    return modules, blockers


def _assess_verification(
    verification: Optional[dict[str, Any]],
    project: dict[str, Any],
    *,
    is_root_target: bool,
    module_hashes: dict[str, str],
    main_sha: Optional[str],
) -> dict[str, Any]:
    """Decide whether an accepted comparator receipt covers the target's verified files."""
    if not is_root_target:
        return {
            "checked": False,
            "status": "not checked by comparator (non-root lemma)",
            "verification_current": False,
            "issue": None,
        }
    if not verification:
        return {
            "checked": True,
            "status": "not verified for this challenge",
            "verification_current": False,
            "issue": "No `proof_verify` run recorded; the comparator has not checked the statement.",
        }
    mode = str(verification.get("mode") or "")
    if mode not in PROOF_VERIFICATION_MODES:
        return {
            "checked": True,
            "status": "not verified for this challenge",
            "verification_current": False,
            "issue": (
                f"The latest receipt is a `{mode or 'unknown'}` run, not a proof verification "
                f"({'/'.join(PROOF_VERIFICATION_MODES)}); export needs a proof-verification run."
            ),
        }
    if verification.get("status") != "accepted":
        return {
            "checked": True,
            "status": "not verified for this challenge",
            "verification_current": False,
            "issue": f"Latest verification is `{verification.get('status')}`, not `accepted`.",
        }
    if verification.get("challenge_sha256") != project.get("challenge_sha256"):
        return {
            "checked": True,
            "status": "not verified for this challenge",
            "verification_current": False,
            "issue": "Latest accepted verification is for a different challenge hash; re-run `proof_verify`.",
        }
    solution_sha = str(verification.get("solution_sha256") or "")
    if not solution_sha:
        return {
            "checked": True,
            "status": "not verified for this challenge",
            "verification_current": False,
            "issue": "Accepted verification receipt does not record a `src/Main.lean` hash; re-run `proof_verify`.",
        }
    if not main_sha or main_sha != solution_sha:
        return {
            "checked": True,
            "status": "not verified for this challenge",
            "verification_current": False,
            "issue": (
                "`src/Main.lean` on disk changed after the accepted comparator run "
                "(solution hash mismatch); re-run `proof_verify` on the retained workspace."
            ),
        }
    manifest = verification.get("solution_files") or {}
    if isinstance(manifest, dict) and manifest:
        changed = sorted(
            rel for rel, digest in module_hashes.items() if manifest.get(rel) != digest
        )
        if changed:
            shown = ", ".join(f"`{rel}`" for rel in changed)
            return {
                "checked": True,
                "status": "not verified for this challenge",
                "verification_current": False,
                "issue": (
                    f"{shown} changed after the accepted comparator run (solution manifest mismatch); "
                    "re-run `proof_verify` on the retained workspace."
                ),
            }
        if "src/Main.lean" in manifest and manifest["src/Main.lean"] != solution_sha:
            return {
                "checked": True,
                "status": "not verified for this challenge",
                "verification_current": False,
                "issue": "Verification receipt solution manifest disagrees with `solution_sha256`; "
                "re-run `proof_verify`.",
            }
    return {
        "checked": True,
        "status": "accepted",
        "verification_current": True,
        "issue": None,
    }


def _collect_provenance(
    project_id: str,
    lemma_ref: str,
    *,
    runner: LeanRunner,
    db_path: Optional[Path] = None,
) -> tuple[dict[str, Any], list[dict[str, Any]], list[str]]:
    project = store.get_project(project_id, db_path=db_path)
    if not project:
        raise KeyError(f"Project {project_id!r} not found.")
    lemma = store.resolve_lemma(project_id, lemma_ref, db_path=db_path)
    blockers: list[str] = []
    modules: list[dict[str, Any]] = []
    ws = str(project.get("workspace_path") or "").rstrip("/")
    target_rel = _normalize_src_rel(lemma.get("module_path") or "")

    if not ws:
        blockers.append("Project workspace_path is empty; cannot read verified workspace files.")
    elif target_rel is None:
        blockers.append(
            f"Lemma `{lemma['name']}` has an unsafe or non-src module_path: "
            f"{lemma.get('module_path')!r}."
        )
    else:
        modules, import_blockers = _collect_workspace_modules(runner, ws, target_rel)
        blockers.extend(import_blockers)

    module_hashes: dict[str, str] = {}
    for module in modules:
        try:
            digest = runner.file_sha256(f"{ws}/{module['rel_path']}")
        except Exception as exc:
            digest = ""
            blockers.append(f"Could not hash workspace module `{module['rel_path']}`: {exc}")
        module["sha256"] = digest
        module_hashes[module["rel_path"]] = digest

    module_order = {module["rel_path"]: index for index, module in enumerate(modules)}
    module_sources = {module["rel_path"]: module["source"] for module in modules}
    declarations_by_module = {
        module["rel_path"]: _scan_theorem_declarations(module["source"]) for module in modules
    }
    target_name = str(lemma["name"]).removeprefix("_root_.")
    if target_rel and modules and target_name not in declarations_by_module.get(target_rel, {}):
        blockers.append(
            f"Target declaration `{target_name}` was not found in workspace module `{target_rel}`; "
            "the on-disk source does not match the ledger entry."
        )

    detail = store.get_project_detail(project_id, attempts_limit=0, db_path=db_path)
    included: list[tuple[dict[str, Any], str]] = []
    for item in detail.get("lemmas") or []:
        name = str(item["name"]).removeprefix("_root_.")
        for rel_path, decl_map in declarations_by_module.items():
            if name in decl_map:
                included.append((item, rel_path))
                break
    included.sort(key=lambda pair: module_order.get(pair[1], 10**6))

    declarations: list[dict[str, Any]] = []
    for item, rel_path in included:
        item_detail = store.get_lemma_detail(item["id"], attempts_limit=_ATTEMPTS_LIMIT, db_path=db_path)
        summary = _attempt_summary(item_detail.get("attempts") or [])
        declarations.append(
            {
                "role": "target" if item["id"] == lemma["id"] else "dependency",
                "id": item["id"],
                "name": item["name"],
                "module_path": rel_path,
                "module_sha256": module_hashes.get(rel_path, ""),
                "status": item["status"],
                "statement": item["statement"],
                "axioms": list(item.get("axioms") or []),
                "attempts_count": int(item.get("attempts_count") or 0),
                "updated_at": float(item.get("updated_at") or 0),
                "attempts": summary,
            }
        )

    target_entries = [item for item in declarations if item["role"] == "target"]
    dependency_entries = [item for item in declarations if item["role"] == "dependency"]
    if not target_entries and not blockers:
        blockers.append(
            f"Target declaration `{target_name}` is not present in the included workspace modules."
        )

    verification = _latest_verification(project_id, db_path=db_path)
    is_root_target = target_name in [
        str(name).removeprefix("_root_.") for name in (project.get("theorem_names") or [])
    ]
    main_sha: Optional[str] = None
    if ws:
        try:
            main_path = f"{ws}/src/Main.lean"
            if runner.path_exists(main_path):
                main_sha = runner.file_sha256(main_path)
        except Exception:
            main_sha = None
    assessment = _assess_verification(
        verification,
        project,
        is_root_target=is_root_target,
        module_hashes=module_hashes,
        main_sha=main_sha,
    )

    target_source = module_sources.get(target_rel or "", "")
    provenance: dict[str, Any] = {
        "schema": EXPORT_SCHEMA_VERSION,
        "tool": TOOL_NAME,
        "generated_at": time.time(),
        "project": {
            "id": project["id"],
            "title": project["title"],
            "challenge_sha256": project["challenge_sha256"],
            "status": project["status"],
            "workspace_path": project["workspace_path"],
        },
        "lemma": {
            "id": lemma["id"],
            "name": lemma["name"],
            "module_path": target_rel or lemma.get("module_path", ""),
            "status": lemma["status"],
            "statement": lemma["statement"],
            "module_sha256": module_hashes.get(target_rel or "", ""),
            "axioms": list(lemma.get("axioms") or []),
            "attempts_count": int(lemma.get("attempts_count") or 0),
            "updated_at": float(lemma.get("updated_at") or 0),
        },
        "proof": target_source,
        "modules": [
            {"module": module["module"], "path": module["rel_path"], "sha256": module["sha256"]}
            for module in modules
        ],
        "declarations": declarations,
        "dependencies": dependency_entries,
        "attempts": _merge_attempt_summaries(
            [item["attempts"] for item in [*dependency_entries, *target_entries]]
        ),
        "verification": verification,
        "verification_current": assessment["verification_current"],
        "verification_issue": assessment["issue"],
        "comparator": {
            "checked": assessment["checked"],
            "status": assessment["status"],
            "reason": assessment["issue"],
        },
    }
    return provenance, modules, blockers


def collect_provenance(
    project_id: str,
    lemma_ref: str,
    *,
    runner: Optional[LeanRunner] = None,
    db_path: Optional[Path] = None,
) -> dict[str, Any]:
    """Assemble everything a reviewer may ask about one proved lemma from its verified workspace files."""
    r = runner or LeanRunner(load_runner_config())
    provenance, _modules, _blockers = _collect_provenance(
        project_id, lemma_ref, runner=r, db_path=db_path
    )
    return provenance


def _audit_declaration(declaration: dict[str, Any]) -> list[str]:
    blockers: list[str] = []
    name = str(declaration.get("name") or "").strip().removeprefix("_root_.")
    label = "" if declaration.get("role") == "target" else f"Dependency `{name}`: "
    if not name:
        return ["Declaration has no name."]
    if declaration.get("status") not in _PROOFED_STATUSES:
        blockers.append(
            f"{label}status is `{declaration.get('status')}`; only a proved lemma can be exported."
        )
    if not str(declaration.get("statement") or "").strip():
        blockers.append(f"{label}statement is empty.")
    bad_axioms = [a for a in declaration.get("axioms") or [] if a not in store.STANDARD_AXIOMS]
    if bad_axioms:
        blockers.append(f"{label}proof depends on non-standard axioms: {bad_axioms}.")
    for problem in check_mathlib_name(name):
        blockers.append(f"{label}{problem}" if label else problem)
    return blockers


def audit_provenance(
    provenance: dict[str, Any], *, docstring: str, author: str, allow_unverified: bool = False
) -> dict[str, list[str]]:
    """Split the mergeability checks into hard blockers and warnings."""
    blockers: list[str] = []
    warnings: list[str] = []
    if not str(author or "").strip():
        blockers.append("`author` is required for the copyright header.")
    if not str(docstring or "").strip():
        blockers.append("A docstring is required: describe the statement, not the proof.")
    elif not str(docstring).strip().endswith((".", "?", ":")):
        warnings.append("Docstring does not end like a sentence; Mathlib style expects one.")
    for declaration in provenance.get("declarations") or []:
        blockers.extend(_audit_declaration(declaration))
    issue = provenance.get("verification_issue")
    if issue:
        (warnings if allow_unverified else blockers).append(issue)
    warnings.append(
        "Machine verification is not human understanding: confirm the statement says what you mean "
        "before opening a pull request."
    )
    return {"blockers": blockers, "warnings": warnings}


def _insert_docstring_before_declaration(body: str, target_name: str, docstring: str) -> str:
    declarations = _scan_theorem_declarations(body)
    line_no = declarations.get(target_name)
    if not line_no:
        return body
    lines = body.splitlines()
    index = line_no - 1
    stripped = lines[index].lstrip()
    if stripped.startswith("@[") or stripped.startswith(("private ", "protected ")):
        return body
    prev = index - 1
    while prev >= 0 and not lines[prev].strip():
        prev -= 1
    if prev >= 0:
        prev_stripped = lines[prev].lstrip()
        if prev_stripped.startswith(("@[", "/--", "/-")):
            return body
    indent = lines[index][: len(lines[index]) - len(stripped)]
    doc_lines = docstring.strip().splitlines() or [""]
    comment = [f"{indent}/-- {doc_lines[0]}"]
    comment.extend(f"{indent}{line}" for line in doc_lines[1:])
    comment[-1] += " -/"
    return "\n".join([*lines[:index], *comment, *lines[index:]])


def _render_bundle(
    provenance: dict[str, Any],
    modules: list[dict[str, Any]],
    *,
    docstring: str,
    author: str,
    imports: Optional[list[str]] = None,
) -> tuple[str, list[str]]:
    """Render the contribution file: header, module docstring, imports, inlined verified modules."""
    project = provenance["project"]
    lemma = provenance["lemma"]
    target_rel = _normalize_src_rel(lemma.get("module_path") or "")
    target_name = str(lemma["name"]).removeprefix("_root_.")

    external: list[str] = []
    for module in imports or ["Mathlib"]:
        if _workspace_rel_path_for_module(module) is None and module not in external:
            external.append(module)
    for module in modules:
        for imported in _module_imports(module["source"]):
            if _workspace_rel_path_for_module(imported) is not None:
                continue
            if imported not in external:
                external.append(imported)
    if not external:
        external = ["Mathlib"]

    chunks: list[str] = []
    for module in modules:
        body = _strip_import_lines(module["source"])
        if module["rel_path"] == target_rel:
            body = _insert_docstring_before_declaration(body, target_name, docstring)
        chunks.append(
            f"-- From {module['rel_path']} ({module['module']})\nsection\n{body.strip()}\nend"
        )
    body_text = "\n\n".join(chunks)

    stamp = time.gmtime().tm_year
    import_lines = "\n".join(f"import {module}" for module in external)
    text = (
        f"/-\nCopyright (c) {stamp} {author.strip()}. All rights reserved.\n"
        "Released under Apache 2.0 license as described in the file LICENSE.\n"
        f"Authors: {author.strip()}\n-/\n"
        f"{import_lines}\n\n"
        "/-!\n"
        f"# {project['title'].strip()}\n\n"
        f"{docstring.strip()}\n\n"
        f"Exported by {TOOL_NAME} from project `{project['id']}`; provenance is recorded in "
        f"`{_bundle_file_stem(target_name)}.provenance.json`.\n"
        "-/\n\n"
        f"{body_text.strip()}\n"
    )
    return text, external


def _lean_audit_bundle(
    runner: LeanRunner,
    ws: str,
    lean_text: str,
    provenance: dict[str, Any],
) -> dict[str, Any]:
    """Elaborate the emitted Lean text, check declaration types, and audit axioms."""
    blockers: list[str] = []
    appendix: list[str] = []
    declarations = provenance.get("declarations") or []
    for declaration in declarations:
        name = str(declaration["name"]).removeprefix("_root_.")
        appendix.append(f"#print axioms {name}")
        example, problem = _statement_example(str(declaration.get("statement") or ""), name)
        if problem or not example:
            blockers.append(
                f"Declaration `{declaration['name']}`: cannot type-check the emitted constant "
                f"against its recorded statement: {problem or 'invalid statement'}."
            )
        else:
            appendix.append(example)
    if blockers:
        return {"elaborated": False, "blockers": blockers, "axioms": {}, "output": ""}

    audit_src = lean_text.rstrip() + "\n\n" + "\n".join(appendix) + "\n"
    script = 'export PATH="$(lean --print-prefix 2>/dev/null)/bin:$PATH"\nlake env lean --stdin'
    base_timeout = int(getattr(getattr(runner, "config", None), "default_timeout_seconds", 90) or 90)
    timeout = max(base_timeout, 420)
    rc, out, err = runner.run_bash(script, cwd=ws, stdin_text=audit_src, timeout=timeout)
    combined = ((out or "") + "\n" + (err or "")).strip()
    if rc != 0:
        blockers.append(
            f"Emitted bundle failed `lake env lean` elaboration/type check (exit {rc}):\n"
            f"{combined[-3000:]}"
        )
        return {
            "elaborated": False,
            "blockers": blockers,
            "axioms": {},
            "output": combined[-6000:],
        }
    axioms_report: dict[str, list[str]] = {}
    for declaration in declarations:
        name = str(declaration["name"]).removeprefix("_root_.")
        recognized, axioms = parse_print_axioms(combined, decl_name=name)
        if not recognized:
            blockers.append(
                f"`#print axioms` produced no report line for `{name}`; "
                "the emitted declaration was not audited."
            )
            continue
        bad = [a for a in axioms if a not in store.STANDARD_AXIOMS]
        if bad:
            blockers.append(
                f"`{name}` depends on non-standard axioms in the emitted bundle: {bad}."
            )
        axioms_report[name] = axioms
    return {
        "elaborated": True,
        "blockers": blockers,
        "axioms": axioms_report,
        "output": combined[-6000:],
    }


def render_disclosure(provenance: dict[str, Any]) -> str:
    """The AI-disclosure block Mathlib's contribution rules ask for."""
    attempts = provenance["attempts"]
    by_model = attempts["by_model"]
    named = sorted(model for model in by_model if model != "unattributed")
    models = ", ".join(f"`{model}`" for model in named) if named else "unattributed"
    unattributed = int((by_model.get("unattributed") or {}).get("total") or 0)
    if named and unattributed:
        models += f" (plus {unattributed} unattributed attempt(s))"
    comparator = provenance.get("comparator") or {}
    comparator_status = str(comparator.get("status") or "not verified for this challenge")
    lines = [
        f"### AI disclosure (`{AI_DISCLOSURE_LABEL}`)",
        "",
        f"- **Tool:** {TOOL_NAME} (agentic Lean 4 proof search over a Mathlib workspace).",
        f"- **Models used:** {models}.",
        f"- **How AI was used:** candidate proofs were generated by the listed models, compiled, "
        f"and recorded in a ledger over {attempts['total']} attempt(s) across "
        f"{len(provenance.get('declarations') or [])} exported declaration(s); the retained proofs "
        "are the candidates the kernel accepted.",
        "- **Kernel verification:** `lake env lean` elaboration, `#print axioms` audit and "
        f"statement type-check of the emitted file; comparator verdict: {comparator_status}.",
        "- **Human review:** REQUIRED BEFORE SUBMITTING — the submitter must read the proof and "
        "understand every step, and must be able to defend the formalisation without the tool.",
    ]
    dependencies = provenance.get("dependencies") or []
    if dependencies:
        rows = "\n".join(
            f"| `{item['name']}` | `{item['module_sha256'][:12]}` | {item['attempts']['total']} | "
            f"{', '.join(sorted(item['attempts']['by_model'])) or '—'} |"
            for item in dependencies
        )
        lines.extend(
            [
                "",
                "Dependency proofs included in this bundle carry their own provenance:",
                "",
                "| Declaration | Module SHA-256 | Attempts | Models |",
                "| --- | --- | --- | --- |",
                rows,
            ]
        )
    return "\n".join(lines)


def build_lean_module(
    provenance: dict[str, Any],
    *,
    docstring: str,
    author: str,
    imports: Optional[list[str]] = None,
    modules: Optional[list[dict[str, Any]]] = None,
) -> str:
    """Render the contribution file; ``modules`` carries the verified workspace sources."""
    if modules is None:
        raise ValueError("build_lean_module needs the verified workspace modules.")
    text, _imports = _render_bundle(
        provenance,
        modules,
        docstring=docstring,
        author=author,
        imports=_normalize_imports(imports),
    )
    return text


def render_pr_description(
    provenance: dict[str, Any],
    *,
    blockers: list[str],
    warnings: list[str],
    file_name: str,
    lean_text: str,
) -> str:
    lemma = provenance["lemma"]
    attempts = provenance["attempts"]
    dependencies = provenance.get("dependencies") or []
    comparator = provenance.get("comparator") or {}
    comparator_status = str(
        comparator.get("status")
        or ("accepted" if provenance.get("verification_current") else "not verified for this challenge")
    )
    rows = (
        "\n".join(
            f"| `{model}` | {stats['total']} | {stats['proved']} |"
            for model, stats in sorted(attempts["by_model"].items())
        )
        or "| — | 0 | 0 |"
    )
    if blockers:
        status_line = "DRAFT — resolve the blockers below before opening a pull request."
    elif provenance.get("verification_current"):
        status_line = "Ready to open as a pull request."
    else:
        status_line = (
            "DRAFT — comparator did not verify this declaration; review the comparator row and "
            "warnings before opening a pull request."
        )
    proof_display = lean_text.rstrip()
    dependency_section = ""
    if dependencies:
        listed = "\n".join(
            "| `{}` | `{}` | {} |".format(
                item["name"],
                item["module_sha256"][:12],
                ", ".join(item["axioms"]) or "none",
            )
            for item in dependencies
        )
        dependency_section = (
            "\n## Included dependencies\n\n"
            "| Declaration | Module SHA-256 | Axioms |\n"
            "| --- | --- | --- |\n"
            f"{listed}\n"
        )
    module_rows = "\n".join(
        "| `{}` | `{}` | `{}` |".format(item["module"], item["path"], item["sha256"])
        for item in provenance.get("modules") or []
    )
    axioms_cell = ", ".join("`{}`".format(a) for a in lemma.get("axioms") or []) or "none"
    blockers_md = "\n".join(f"- {item}" for item in blockers) if blockers else "- none"
    warnings_md = "\n".join(f"- {item}" for item in warnings) if warnings else "- none"
    summary_statement = _statement_summary(str(lemma["statement"]), lemma["name"])
    disclosure = render_disclosure(provenance)
    return f"""## Summary

`{lemma['name']}`: {summary_statement}

Project `{provenance['project']['id']}` — {status_line}

## Proof

```lean
{proof_display}
```
{dependency_section}
## Verification

| Check | Result |
| --- | --- |
| Export-time `lake env lean` elaboration | passed |
| Statement type check (`example ... := <name>`) | passed |
| Axioms (audited by `#print axioms` on the emitted file) | {axioms_cell} |
| Comparator | {comparator_status} |
| Challenge SHA-256 | `{provenance['project']['challenge_sha256']}` |
| Target module SHA-256 | `{lemma.get('module_sha256', '')}` |

### Verified workspace modules

| Module | Path | SHA-256 |
| --- | --- | --- |
{module_rows}

{disclosure}

## Provenance

Attempts by model across every exported declaration (from the proof-finder ledger):

| Model | Attempts | Succeeded |
| --- | --- | --- |
{rows}

Full machine-readable record: `{file_name}`.

## Blockers

{blockers_md}

## Warnings

{warnings_md}
"""


def _bundle_path(base: str, leaf: str) -> str:
    """Join bundle paths with POSIX separators so WSL paths survive a Windows host."""
    return f"{base.rstrip('/')}/{leaf}"


def _write(runner: LeanRunner, path: str, text: str) -> str:
    """Write through the runner so WSL gets the file inside the distro and line endings stay LF."""
    runner.write_text(path, text)
    return path


def export_bundle(
    project_id: str,
    lemma_ref: str,
    out_dir: str | Path,
    *,
    docstring: str,
    author: str,
    namespace: str = "",
    imports: Any = None,
    include_dependencies: bool = True,
    allow_unverified: bool = False,
    overwrite: bool = False,
    runner: Optional[LeanRunner] = None,
    db_path: Optional[Path] = None,
) -> dict[str, Any]:
    """Write the Lean file, provenance JSON and PR body; never writes when a blocker remains."""
    if namespace and not _NAMESPACE_RE.match(namespace):
        raise ValueError(f"Invalid Lean namespace: {namespace!r}")
    imports_list = _normalize_imports(imports)
    r = runner or LeanRunner(load_runner_config())
    provenance, modules, blockers = _collect_provenance(
        project_id, lemma_ref, runner=r, db_path=db_path
    )
    warnings: list[str] = []
    project = provenance["project"]
    lemma = provenance["lemma"]
    target_name = str(lemma["name"]).removeprefix("_root_.")

    if namespace and not target_name.startswith(namespace + "."):
        raise ValueError(
            f"namespace {namespace!r} does not prefix the verified declaration name {target_name!r}; "
            "workspace exports keep the declared constant name unchanged."
        )

    stem = _bundle_file_stem(target_name)
    lean_name = f"{stem}.lean"
    provenance_name = f"{stem}.provenance.json"
    bundle_dir_text = _bundle_path(str(out_dir), target_name)
    if not overwrite and any(
        r.path_exists(_bundle_path(bundle_dir_text, name))
        for name in (lean_name, provenance_name, "PR_DESCRIPTION.md")
    ):
        raise ValueError(
            f"Bundle directory {bundle_dir_text} already exists; pass overwrite=True to replace it."
        )

    for label, value in (
        ("author", author),
        ("docstring", docstring),
        ("project title", project["title"]),
    ):
        if _COMMENT_DELIM_RE.search(str(value or "")):
            blockers.append(f"`{label}` must not contain Lean comment delimiters (`/-` or `-/`).")

    module_rels = {module["rel_path"] for module in modules}
    for module in imports_list or []:
        local_rel = _workspace_rel_path_for_module(module)
        if local_rel is not None and local_rel not in module_rels:
            blockers.append(
                f"`imports` names workspace-local module `{module}`, which is not imported by the "
                "verified target and therefore not bundled."
            )

    report = audit_provenance(
        provenance, docstring=docstring, author=author, allow_unverified=allow_unverified
    )
    blockers.extend(report["blockers"])
    warnings.extend(report["warnings"])

    if not include_dependencies:
        omitted_deps = provenance.get("dependencies") or []
        omitted_modules = [
            module["module"]
            for module in provenance.get("modules") or []
            if module["path"] != lemma.get("module_path")
        ]
        if omitted_deps or omitted_modules:
            names = ", ".join(f"`{item['name']}`" for item in omitted_deps) or ", ".join(
                f"`{item}`" for item in omitted_modules
            )
            blockers.append(
                f"`include_dependencies=False` would omit required local dependencies: {names}. "
                "Set include_dependencies=True to bundle the imported workspace modules."
            )

    token_blockers: list[str] = []
    for module in modules:
        token_blockers.extend(_audit_module_tokens(module["rel_path"], module["source"]))
    blockers.extend(token_blockers)

    if (provenance.get("comparator") or {}).get("status") == "not checked by comparator (non-root lemma)":
        warnings.append(
            "Comparator only checks the project's root theorems; this bundle is a non-root sublemma "
            "and is verified by the export-time Lean audit instead."
        )

    verification = provenance.get("verification") or {}
    manifest = verification.get("solution_files")
    if (
        provenance.get("verification_current")
        and not (isinstance(manifest, dict) and manifest)
        and any(module["path"] != "src/Main.lean" for module in provenance.get("modules") or [])
    ):
        warnings.append(
            "The accepted verification receipt has no per-file solution manifest; only "
            "`src/Main.lean` is hash-bound. Re-run `proof_verify` to bind dependency modules; "
            "the export-time Lean audit still re-checks the emitted bundle."
        )

    attempts = provenance["attempts"]
    unattributed = int((attempts["by_model"].get("unattributed") or {}).get("total") or 0)
    if unattributed:
        warnings.append(
            f"{unattributed} attempt(s) have no recorded model; pass `model` to `submit_lemma` / "
            "`proof_submit_lemma` so the AI disclosure is complete."
        )
    elif attempts["total"] == 0:
        warnings.append("No attempt history recorded; the AI disclosure lists no contributing model.")

    lean_text = ""
    external_imports: list[str] = []
    if modules:
        lean_text, external_imports = _render_bundle(
            provenance,
            modules,
            docstring=docstring,
            author=author,
            imports=imports_list,
        )

    audit: Optional[dict[str, Any]] = None
    if not blockers and lean_text:
        audit = _lean_audit_bundle(r, str(project["workspace_path"]).rstrip("/"), lean_text, provenance)
        blockers.extend(audit["blockers"])

    result: dict[str, Any] = {
        "project_id": project["id"],
        "lemma": lemma["name"],
        "blockers": blockers,
        "warnings": warnings,
        "files": {},
        "written": False,
        "dependencies": [item["name"] for item in provenance.get("dependencies") or []],
        "verification_current": bool(provenance.get("verification_current")),
        "comparator": provenance.get("comparator"),
        "modules": [item["module"] for item in provenance.get("modules") or []],
        "audit": ({"elaborated": audit["elaborated"], "axioms": audit["axioms"]} if audit else None),
    }
    if blockers:
        return result

    stem = _bundle_file_stem(target_name)
    lean_name = f"{stem}.lean"
    provenance_name = f"{stem}.provenance.json"
    provenance["export"] = {
        "schema": EXPORT_SCHEMA_VERSION,
        "file": lean_name,
        "lean_sha256": _sha256(lean_text),
        "namespace": namespace,
        "imports": external_imports or ["Mathlib"],
        "dependencies": [item["name"] for item in provenance.get("dependencies") or []],
        "modules": [item["path"] for item in provenance.get("modules") or []],
        "docstring": docstring,
        "author": author,
        "allow_unverified": allow_unverified,
        "verification_issue": provenance.get("verification_issue"),
        "blockers": blockers,
        "warnings": warnings,
        "lean_audit": {
            "elaborated": bool(audit and audit.get("elaborated")),
            "axioms": audit.get("axioms") if audit else {},
        },
    }
    files = {
        "lean": _write(r, _bundle_path(bundle_dir_text, lean_name), lean_text),
        "provenance": _write(
            r,
            _bundle_path(bundle_dir_text, provenance_name),
            json.dumps(provenance, indent=2, ensure_ascii=False) + "\n",
        ),
        "pr_description": _write(
            r,
            _bundle_path(bundle_dir_text, "PR_DESCRIPTION.md"),
            render_pr_description(
                provenance,
                blockers=blockers,
                warnings=warnings,
                file_name=provenance_name,
                lean_text=lean_text,
            ),
        ),
    }
    result["files"] = files
    result["bundle_dir"] = bundle_dir_text
    result["written"] = True
    return result
