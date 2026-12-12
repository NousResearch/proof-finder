"""Mathlib export: turn a kernel-verified proof into a contribution bundle.

Mathlib requires authors to disclose AI assistance, and reviewers reject proofs that do not look
hand-written. This module closes that gap: it collects the durable provenance that the ledger
already holds (who proved what, with which model, which attempts failed, which kernel accepted the
result), states the checks that a mergeable contribution must pass, and writes a bundle:

* ``<Name>.lean`` — copyright header, module docstring, imports, docstring, and the declaration
  together with every lemma its proof depends on (dependencies first).
* ``<Name>.provenance.json`` — machine-readable record of every exported declaration.
* ``PR_DESCRIPTION.md`` — the pull-request body, including the AI-disclosure block.

A bundle is only written when the hard gates pass, and the gates are per declaration: a dependency
with an empty proof or a `sorry` blocks the export exactly like the target. Verification is bound to
the code that was retained — an accepted comparator receipt is rejected when the proof or any
dependency changed after that run started, and a `disproof` receipt never counts as proof
verification. ``allow_unverified`` downgrades verification problems to warnings for local previews,
and never silently: the report says so and the PR description marks the proof as unverified.
"""

from __future__ import annotations

import hashlib
import json
import re
import textwrap
import time
from pathlib import Path
from typing import Any, Optional

from . import store

EXPORT_SCHEMA_VERSION = 2
TOOL_NAME = "Hermes proof-finder"
AI_DISCLOSURE_LABEL = "LLM-generated"
PROOF_VERIFICATION_MODES = ("plain", "paranoid")
_PROOFED_STATUSES = ("proved", "verified")

_NAME_RE = re.compile(r"^[a-z][a-z0-9_]*$")
_MODULE_RE = re.compile(r"^[A-Z][A-Za-z0-9_]*(\.[A-Z][A-Za-z0-9_]*)*$")
_NAMESPACE_RE = re.compile(r"^[A-Z][A-Za-z0-9_]*(\.[A-Z][A-Za-z0-9_]*)*$")
_SORRY_RE = re.compile(r"\b(sorry|admit)\b")
_AXIOM_DECL_RE = re.compile(r"^\s*axiom\s+\S+", re.MULTILINE)
_WORD_RE = re.compile(r"[A-Za-z_][A-Za-z0-9_']*")
_FILENAME_RE = re.compile(r"^[A-Za-z0-9_]+$")
_BY_KEYWORD_RE = re.compile(r"^by\b")
_IMPORT_LINE_RE = re.compile(r"^import\s+(\S+)\s*$", re.MULTILINE)
_MODULE_MARKER_RE = re.compile(r"^(?:import|prelude|namespace|section)\b", re.MULTILINE)
_DECL_START_RE = re.compile(
    r"^(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+|nonrec\s+|noncomputable\s+)*"
    r"(?:theorem|lemma)\s+([A-Za-z_][A-Za-z0-9_.']*)"
)
_PRAGMA_RE = re.compile(r"^(?:open|set_option|variable|universe|attribute)\b")

# Names that make a reviewer ask "what is this?", or that mark the proof as an internal artefact.
_DISCOURAGED_NAME_PARTS = ("aux", "tmp", "temp", "test", "demo", "scratch", "sandbox", "foo", "bar", "baz")
_MAX_REVIEWABLE_PROOF_LINES = 100
_ATTEMPTS_LIMIT = 1_000_000


class ExportError(ValueError):
    """Raised when a stored proof cannot be rendered as a Lean declaration."""


def _sha256(text: str) -> str:
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def _final_component(name: str) -> str:
    return name.rsplit(".", 1)[-1]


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


def _looks_like_module(code: str) -> bool:
    """A stored submission may be the whole module, not just a tactic block."""
    return bool(_MODULE_MARKER_RE.search(code))


def _extract_module_parts(code: str, name: str) -> dict[str, Any]:
    """Split a stored module into imports, pragmas and the declaration for ``name``.

    ``submit_lemma`` stores the full module source it compiled, so a recorded proof can start with
    `import Mathlib` and contain several declarations. Emitting that verbatim after `:= by` produces
    a file that cannot elaborate, so the target declaration is lifted out and its imports are kept.
    """
    lines = code.splitlines()
    imports: list[str] = []
    pragmas: list[str] = []
    start: Optional[int] = None
    target = _final_component(name)
    for index, line in enumerate(lines):
        stripped = line.strip()
        if not stripped:
            continue
        if stripped.startswith("import "):
            imports.append(stripped.split(None, 1)[1].strip())
            continue
        match = _DECL_START_RE.match(stripped)
        if match and _final_component(match.group(1)) == target:
            start = index
            break
        if _PRAGMA_RE.match(stripped):
            pragmas.append(stripped)
    if start is None:
        raise ExportError(
            f"Stored submission is a full module but no declaration for `{name}` was found in it."
        )
    decl_lines = [lines[start]]
    for line in lines[start + 1 :]:
        if line.strip() and not line[:1].isspace():
            break
        decl_lines.append(line)
    return {"imports": imports, "pragmas": pragmas, "declaration": "\n".join(decl_lines).rstrip()}


def _declared_name(declaration: str) -> str:
    first = next((line for line in declaration.splitlines() if line.strip()), "")
    match = _DECL_START_RE.match(first.strip())
    return match.group(1) if match else ""


def _requalify(declaration: str, declared: str, name: str) -> str:
    """Rename a lifted declaration to the ledger's fully qualified name."""
    if not declared or declared == name:
        return declaration
    head, sep, tail = declaration.partition(declared)
    return f"{head}{name}{tail}" if sep else declaration


def _indent_block(code: str, width: int = 2) -> str:
    """Dedent a recorded tactic block, then indent it uniformly.

    Stored proofs carry whatever indentation the prover used. Re-indenting without dedenting first
    produces a shallower first line and a deeper continuation, which Lean reads as a new block and
    rejects ("Tactic `introN` failed" even though the tactic is fine).
    """
    body = textwrap.dedent(code).strip("\n")
    pad = " " * width
    return "\n".join(f"{pad}{line}" if line.strip() else line for line in body.splitlines())


def _statement_type(statement: str, name: str) -> str:
    """Strip a leading `theorem <name>` from a recorded statement, leaving the type."""
    text = statement.strip()
    for keyword in ("theorem", "lemma"):
        for candidate in (name, _final_component(name)):
            prefix = f"{keyword} {candidate}"
            if text.startswith(prefix):
                rest = text[len(prefix) :].strip()
                return rest[1:].strip() if rest.startswith(":") else rest
    return text


def _declaration_text(proof: str, lemma: dict[str, Any]) -> str:
    """Normalise "statement + proof" into one Lean declaration."""
    statement = str(lemma.get("statement") or "").strip()
    name = str(lemma["name"])
    code = str(proof or "").strip("\n")
    stripped = code.lstrip()

    if _looks_like_module(code):
        parts = _extract_module_parts(code, name)
        return _requalify(parts["declaration"], _declared_name(parts["declaration"]), name)
    if stripped.startswith(("theorem ", "lemma ")):
        return stripped

    head = statement
    if not head.startswith(("theorem ", "lemma ")):
        head = (
            f"theorem {name} {head}"
            if head.startswith(("(", "{", "["))
            else f"theorem {name} : {head}"
        )
    if stripped.startswith(":="):
        return f"{head} {stripped}"
    if _BY_KEYWORD_RE.match(stripped):
        return f"{head} := {stripped}"
    return f"{head} := by\n{_indent_block(code)}"


def _module_imports(proof: str) -> list[str]:
    """Imports declared by a full-module submission, if any."""
    return [match.group(1) for match in _IMPORT_LINE_RE.finditer(proof)]


def _module_pragmas(proof: str, name: str) -> list[str]:
    if not _looks_like_module(proof):
        return []
    try:
        return list(_extract_module_parts(proof, name)["pragmas"])
    except ExportError:
        return []


def _declaration_provenance(role: str, detail: dict[str, Any]) -> dict[str, Any]:
    code = str(detail.get("code") or "")
    return {
        "role": role,
        "id": detail["id"],
        "name": detail["name"],
        "status": detail["status"],
        "statement": detail["statement"],
        "proof_sha256": _sha256(code) if code else "",
        "axioms": list(detail.get("axioms") or []),
        "attempts_count": int(detail.get("attempts_count") or 0),
        "updated_at": float(detail.get("updated_at") or 0),
        "attempts": _attempt_summary(list(detail.get("attempts") or [])),
        "proof": code,
    }


def _declaration_closure(
    project_id: str, target: dict[str, Any], db_path: Optional[Path] = None
) -> list[dict[str, Any]]:
    """Target plus every project lemma its proof mentions, dependencies first."""
    with store.connect(db_path) as conn:
        rows = conn.execute("SELECT * FROM lemmas WHERE project_id = ?", (project_id,)).fetchall()
    by_name = {row["name"]: store._row_to_lemma(row) for row in rows}
    ordered: list[dict[str, Any]] = []
    seen: set[str] = set()

    def visit(lemma: dict[str, Any]) -> None:
        if lemma["name"] in seen:
            return
        seen.add(lemma["name"])
        text = f"{lemma.get('statement') or ''}\n{lemma.get('code') or ''}"
        mentioned = set(_WORD_RE.findall(text))
        for name, other in by_name.items():
            if other["name"] == lemma["name"]:
                continue
            if name in mentioned or _final_component(name) in mentioned:
                visit(other)
        ordered.append(
            store.get_lemma_detail(lemma["id"], attempts_limit=_ATTEMPTS_LIMIT, db_path=db_path)
        )

    visit(target)
    return ordered


def collect_provenance(
    project_id: str, lemma_ref: str, *, db_path: Optional[Path] = None
) -> dict[str, Any]:
    """Assemble everything a reviewer may ask about one proved lemma and its dependencies."""
    project = store.get_project(project_id, db_path=db_path)
    if not project:
        raise KeyError(f"Project {project_id!r} not found.")
    lemma = store.resolve_lemma(project_id, lemma_ref, db_path=db_path)
    closure = _declaration_closure(project_id, lemma, db_path=db_path)
    target = closure[-1]
    ordered = [item for item in closure if item["name"] != target["name"]] + [target]
    dependencies = [_declaration_provenance("dependency", item) for item in ordered[:-1]]
    target_info = _declaration_provenance("target", target)
    verification = _latest_verification(project_id, db_path=db_path)
    current, issue = _verification_state(verification, project, [target_info, *dependencies])
    return {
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
            "id": target_info["id"],
            "name": target_info["name"],
            "module_path": target.get("module_path", ""),
            "status": target_info["status"],
            "statement": target_info["statement"],
            "proof_sha256": target_info["proof_sha256"],
            "axioms": target_info["axioms"],
            "attempts_count": target_info["attempts_count"],
            "updated_at": target_info["updated_at"],
        },
        "proof": target_info["proof"],
        "declarations": [*dependencies, target_info],
        "dependencies": dependencies,
        "attempts": _merge_attempt_summaries(
            [item["attempts"] for item in [*dependencies, target_info]]
        ),
        "verification": verification,
        "verification_current": current,
        "verification_issue": issue,
    }


def _verification_state(
    verification: Optional[dict[str, Any]],
    project: dict[str, Any],
    declarations: list[dict[str, Any]],
) -> tuple[bool, Optional[str]]:
    """Decide whether the stored receipt covers the code being exported."""
    if not verification:
        return False, "No `proof_verify` run recorded; the comparator has not checked the statement."
    mode = str(verification.get("mode") or "")
    if mode not in PROOF_VERIFICATION_MODES:
        return False, (
            f"The latest receipt is a `{mode or 'unknown'}` run, not a proof verification "
            f"({'/'.join(PROOF_VERIFICATION_MODES)}); export needs a proof-verification run."
        )
    if verification.get("status") != "accepted":
        return False, f"Latest verification is `{verification.get('status')}`, not `accepted`."
    if verification.get("challenge_sha256") != project["challenge_sha256"]:
        return False, (
            "Latest accepted verification is for a different challenge hash; re-run `proof_verify`."
        )
    # An accepted run rewrites the root lemma (`status='verified'`, `updated_at=finished_at`), so the
    # receipt covers every proof whose code was last touched at or before the run finished. Any later
    # write — a failed resubmission overwrites the retained proof via `record_attempt` — invalidates it.
    cutoff = float(verification.get("finished_at") or verification.get("started_at") or 0)
    changed = [d["name"] for d in declarations if float(d.get("updated_at") or 0) > cutoff]
    if changed:
        shown = ", ".join(f"`{name}`" for name in changed)
        return False, (
            f"{shown} changed after the verified comparator run finished, so the receipt covers older "
            "code. Re-run `proof_verify` on the retained proof."
        )
    return True, None


def check_mathlib_name(name: str) -> list[str]:
    """Return the naming-convention violations a Mathlib reviewer would raise.

    Namespaced declarations (`Nat.dvd_add_closure`) are judged by their final component; the
    namespace is rendered separately when the file is written.
    """
    problems: list[str] = []
    if not name:
        return ["Lemma has no declaration name."]
    final = _final_component(name)
    namespace = name[: -len(final) - 1] if "." in name else ""
    for part in namespace.split(".") if namespace else []:
        if not _NAMESPACE_RE.match(part):
            problems.append(f"Namespace component `{part}` in `{name}` is not UpperCamelCase.")
    if not _NAME_RE.match(final):
        problems.append(
            f"`{final}` is not snake_case; theorem names of propositions must be lower-case "
            "snake_case (upper case is reserved for types and structures)."
        )
    if len(final.replace("_", "")) < 3:
        problems.append(f"`{final}` is too short to describe the statement; use a descriptive name.")
    if final.endswith("_"):
        problems.append(f"`{final}` ends with an underscore; drop the trailing separator.")
    if "__" in final:
        problems.append(f"`{final}` contains a double underscore.")
    for part in _DISCOURAGED_NAME_PARTS:
        if part in final.split("_") or final.startswith(f"{part}_") or final.endswith(f"_{part}"):
            problems.append(
                f"`{final}` reads like an internal artefact (`{part}`); name it after the mathematics."
            )
            break
    return problems


def _audit_declaration(
    declaration: dict[str, Any], *, docstring: Optional[str] = None
) -> tuple[list[str], list[str]]:
    """Run the hard gates for one exported declaration (target or dependency)."""
    blockers: list[str] = []
    warnings: list[str] = []
    name = str(declaration["name"])
    label = "" if declaration["role"] == "target" else f"Dependency `{name}`: "
    code = str(declaration.get("proof") or "")

    if declaration["status"] not in _PROOFED_STATUSES:
        blockers.append(
            f"{label}status is `{declaration['status']}`; only a proved lemma can be exported."
        )
    if not code.strip():
        blockers.append(f"{label}no proof code is recorded.")
    for match in _SORRY_RE.finditer(code):
        blockers.append(
            f"{label}proof contains `{match.group(0)}`; Mathlib does not accept unfinished proofs."
        )
    if _AXIOM_DECL_RE.search(code):
        blockers.append(f"{label}proof declares its own `axiom`; Mathlib rejects smuggled assumptions.")
    bad_axioms = [a for a in declaration.get("axioms") or [] if a not in store.STANDARD_AXIOMS]
    if bad_axioms:
        blockers.append(f"{label}proof depends on non-standard axioms: {bad_axioms}.")
    if not _FILENAME_RE.match(_final_component(name)):
        blockers.append(f"{label}name `{name}` cannot be used as a file name.")
    for problem in check_mathlib_name(name):
        blockers.append(f"{label}{problem}" if label else problem)
    if code.strip():
        try:
            _declaration_text(code, declaration)
        except ExportError as exc:
            blockers.append(f"{label}{exc}")
    if docstring is not None:
        if not str(docstring).strip():
            blockers.append("A docstring is required: describe the statement, not the proof.")
        elif not str(docstring).strip().endswith((".", "?", ":")):
            warnings.append("Docstring does not end like a sentence; Mathlib style expects one.")
    if "native_decide" in code:
        warnings.append(
            f"{label}`native_decide` is present; reviewers ask for a kernel-only alternative unless "
            "the computation is genuinely large."
        )
    if "set_option maxHeartbeats" in code:
        warnings.append(
            f"{label}`set_option maxHeartbeats` is present; prefer a proof that fits the default budget."
        )
    proof_lines = len([line for line in code.splitlines() if line.strip()])
    if proof_lines > _MAX_REVIEWABLE_PROOF_LINES:
        warnings.append(
            f"{label}proof is {proof_lines} lines; golf it before submitting "
            "(`pf golf` is not implemented yet)."
        )
    return blockers, warnings


def audit_provenance(
    provenance: dict[str, Any], *, docstring: str, author: str, allow_unverified: bool = False
) -> dict[str, list[str]]:
    """Split the mergeability checks into hard blockers and warnings."""
    blockers: list[str] = []
    warnings: list[str] = []
    if not str(author or "").strip():
        blockers.append("`author` is required for the copyright header.")
    for declaration in provenance.get("declarations") or []:
        if declaration["role"] == "target":
            found, notes = _audit_declaration(declaration, docstring=docstring)
        else:
            found, notes = _audit_declaration(declaration)
        blockers.extend(found)
        warnings.extend(notes)
    issue = provenance.get("verification_issue")
    if issue:
        (warnings if allow_unverified else blockers).append(issue)
    warnings.append(
        "Machine verification is not human understanding: confirm the statement says what you mean "
        "before opening a pull request."
    )
    return {"blockers": blockers, "warnings": warnings}


def render_disclosure(provenance: dict[str, Any]) -> str:
    """The AI-disclosure block Mathlib's contribution rules ask for."""
    attempts = provenance["attempts"]
    models = sorted(attempts["by_model"]) or ["unspecified"]
    verified = "yes" if provenance["verification_current"] else "no — unverified export"
    dependencies = provenance.get("dependencies") or []
    lines = [
        f"### AI disclosure (`{AI_DISCLOSURE_LABEL}`)",
        "",
        f"- **Tool:** {TOOL_NAME} (agentic Lean 4 proof search over a Mathlib workspace).",
        f"- **Models used:** {', '.join(f'`{model}`' for model in models)}.",
        f"- **How AI was used:** candidate proofs were generated by the listed models, compiled, "
        f"and recorded in a ledger over {attempts['total']} attempt(s) across "
        f"{len(provenance.get('declarations') or [])} exported declaration(s); the retained proofs "
        "are the candidates the kernel accepted.",
        f"- **Kernel verification:** `lake build` + `#print axioms` recorded for every exported "
        f"declaration; comparator verdict: {verified}.",
        "- **Human review:** REQUIRED BEFORE SUBMITTING — the submitter must read the proof and "
        "understand every step, and must be able to defend the formalisation without the tool.",
    ]
    if dependencies:
        rows = "\n".join(
            f"| `{item['name']}` | `{item['proof_sha256'][:12]}` | {item['attempts']['total']} | "
            f"{', '.join(sorted(item['attempts']['by_model'])) or '—'} |"
            for item in dependencies
        )
        lines.extend(
            [
                "",
                "Dependency proofs included in this bundle carry their own provenance:",
                "",
                "| Declaration | Proof SHA-256 | Attempts | Models |",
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
    namespace: str = "",
    imports: Optional[list[str]] = None,
    year: Optional[int] = None,
) -> str:
    """Render the contribution file: header, module docstring, imports, declarations."""
    lemma = provenance["lemma"]
    project = provenance["project"]
    stamp = year or time.gmtime().tm_year
    declarations = provenance.get("declarations") or []
    target = next(item for item in declarations if item["role"] == "target")
    dependencies = [item for item in declarations if item["role"] != "target"]

    modules: list[str] = []
    for module in list(imports or ["Mathlib"]) + [
        module
        for item in [*dependencies, target]
        for module in _module_imports(item.get("proof") or "")
    ]:
        if module and module not in modules:
            modules.append(module)
    import_lines = "\n".join(f"import {module}" for module in modules)

    pragmas: list[str] = []
    for item in [*dependencies, target]:
        for pragma in _module_pragmas(item.get("proof") or "", item["name"]):
            if pragma not in pragmas:
                pragmas.append(pragma)

    rendered: list[tuple[dict[str, Any], str]] = [
        (item, _declaration_text(item.get("proof") or "", item))
        for item in [*dependencies, target]
    ]

    bodies: list[str] = []
    for item, text in rendered[:-1]:
        statement = str(item.get("statement") or "").strip()
        type_text = _statement_type(statement, item["name"]) or item["name"]
        bodies.append(f"/-- `{_final_component(item['name'])}` states `{type_text}`. -/")
        bodies.append(text)
        bodies.append("")
    bodies.append(f"/-- {docstring.strip()} -/")
    bodies.append(rendered[-1][1])
    body_text = "\n".join(bodies)

    already_qualified = all(
        _declared_name(text).startswith(f"{namespace}.") for _, text in rendered
    )
    if namespace and not already_qualified:
        body_text = f"namespace {namespace}\n\n{body_text}\n\nend {namespace}"
    if pragmas:
        body_text = "\n".join(pragmas) + "\n\n" + body_text

    return (
        f"/-\nCopyright (c) {stamp} {author.strip()}. All rights reserved.\n"
        "Released under Apache 2.0 license as described in the file LICENSE.\n"
        f"Authors: {author.strip()}\n-/\n"
        f"{import_lines}\n\n"
        "/-!\n"
        f"# {project['title']}\n\n"
        f"{docstring.strip()}\n\n"
        f"Exported by {TOOL_NAME} from project `{project['id']}`; provenance is recorded in "
        f"`{_final_component(lemma['name'])}.provenance.json`.\n"
        "-/\n\n"
        f"{body_text}\n"
    )


def render_pr_description(
    provenance: dict[str, Any], *, blockers: list[str], warnings: list[str], file_name: str
) -> str:
    lemma = provenance["lemma"]
    attempts = provenance["attempts"]
    dependencies = provenance.get("dependencies") or []
    rows = "\n".join(
        f"| `{model}` | {stats['total']} | {stats['proved']} |"
        for model, stats in sorted(attempts["by_model"].items())
    ) or "| — | 0 | 0 |"
    accepted = "accepted" if provenance["verification_current"] else "not verified for this challenge"
    proof_display = textwrap.dedent(str(provenance.get("proof") or "")).strip("\n")
    status_line = (
        "Ready to open as a pull request."
        if not blockers
        else "DRAFT — resolve the blockers below before opening a pull request."
    )
    dependency_section = ""
    if dependencies:
        listed = "\n".join(
            f"| `{item['name']}` | `{item['proof_sha256'][:12]}` | {', '.join(item['axioms']) or 'none'} |"
            for item in dependencies
        )
        dependency_section = f"""
## Included dependencies

| Declaration | Proof SHA-256 | Axioms |
| --- | --- | --- |
{listed}
"""
    return f"""## Summary

`{lemma['name']}`: {_statement_type(str(lemma['statement']), lemma['name'])}

Project `{provenance['project']['id']}` — {status_line}

## Proof

```lean
{proof_display}
```
{dependency_section}
## Verification

| Check | Result |
| --- | --- |
| Kernel build | `lake build` accepted |
| Axioms (recorded by `#print axioms`) | {', '.join(f'`{a}`' for a in lemma.get('axioms') or []) or 'none'} |
| Comparator | {accepted} |
| Challenge SHA-256 | `{provenance['project']['challenge_sha256']}` |
| Proof SHA-256 | `{lemma['proof_sha256']}` |

{render_disclosure(provenance)}

## Provenance

Attempts by model across every exported declaration (from the proof-finder ledger):

| Model | Attempts | Succeeded |
| --- | --- | --- |
{rows}

Full machine-readable record: `{file_name}`.

## Blockers

{chr(10).join(f'- {item}' for item in blockers) if blockers else '- none'}

## Warnings

{chr(10).join(f'- {item}' for item in warnings) if warnings else '- none'}
"""


def _write(path: Path, text: str) -> str:
    path.write_text(text, encoding="utf-8")
    return str(path)


def export_bundle(
    project_id: str,
    lemma_ref: str,
    out_dir: str | Path,
    *,
    docstring: str,
    author: str,
    namespace: str = "",
    imports: Optional[list[str]] = None,
    include_dependencies: bool = True,
    allow_unverified: bool = False,
    db_path: Optional[Path] = None,
) -> dict[str, Any]:
    """Write the Lean file, provenance JSON and PR body; never writes when a blocker remains."""
    if namespace and not _NAMESPACE_RE.match(namespace):
        raise ValueError(f"Invalid Lean namespace: {namespace!r}")
    for module in imports or []:
        if not _MODULE_RE.match(module):
            raise ValueError(f"Invalid import module name: {module!r}")

    provenance = collect_provenance(project_id, lemma_ref, db_path=db_path)
    if not include_dependencies:
        provenance["dependencies"] = []
        provenance["declarations"] = [
            item for item in provenance["declarations"] if item["role"] == "target"
        ]
        provenance["attempts"] = _merge_attempt_summaries(
            [item["attempts"] for item in provenance["declarations"]]
        )
    report = audit_provenance(
        provenance, docstring=docstring, author=author, allow_unverified=allow_unverified
    )
    result: dict[str, Any] = {
        "project_id": project_id,
        "lemma": provenance["lemma"]["name"],
        "blockers": report["blockers"],
        "warnings": report["warnings"],
        "files": {},
        "written": False,
    }
    if report["blockers"]:
        return result

    lean_text = build_lean_module(
        provenance,
        docstring=docstring,
        author=author,
        namespace=namespace,
        imports=imports,
    )
    base = _final_component(provenance["lemma"]["name"])
    provenance["export"] = {
        "schema": EXPORT_SCHEMA_VERSION,
        "file": f"{base}.lean",
        "lean_sha256": _sha256(lean_text),
        "namespace": namespace,
        "imports": imports or ["Mathlib"],
        "dependencies": [item["name"] for item in provenance.get("dependencies") or []],
        "docstring": docstring,
        "author": author,
        "allow_unverified": allow_unverified,
        "verification_issue": provenance.get("verification_issue"),
        "blockers": report["blockers"],
        "warnings": report["warnings"],
    }
    target = Path(out_dir)
    target.mkdir(parents=True, exist_ok=True)
    files = {
        "lean": _write(target / f"{base}.lean", lean_text),
        "provenance": _write(
            target / f"{base}.provenance.json",
            json.dumps(provenance, indent=2, ensure_ascii=False) + "\n",
        ),
        "pr_description": _write(
            target / "PR_DESCRIPTION.md",
            render_pr_description(
                provenance,
                blockers=report["blockers"],
                warnings=report["warnings"],
                file_name=f"{base}.provenance.json",
            ),
        ),
    }
    result["files"] = files
    result["written"] = True
    result["dependencies"] = provenance["export"]["dependencies"]
    result["verification_current"] = provenance["verification_current"]
    return result
