"""Mathlib export: turn a kernel-verified proof into a contribution bundle.

Mathlib requires authors to disclose AI assistance, and reviewers reject proofs that do not look
hand-written. This module closes that gap: it collects the durable provenance that the ledger
already holds (who proved what, with which model, which attempts failed, which kernel accepted the
result), states the checks that a mergeable contribution must pass, and writes a bundle:

* ``<Name>.lean`` — copyright header, module docstring, imports, optional namespace, docstring, the
  declaration, and any sibling lemmas it depends on.
* ``<Name>.provenance.json`` — machine-readable record of the above (no prompts, no secrets).
* ``PR_DESCRIPTION.md`` — the pull-request body, including the AI-disclosure block.

The bundle is only produced when the hard gates pass. ``allow_unverified`` downgrades the missing
``proof_verify`` gate to a warning for local previews, and never silently: the returned report says
so and the PR description marks the proof as unverified.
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

EXPORT_SCHEMA_VERSION = 1
TOOL_NAME = "Hermes proof-finder"
AI_DISCLOSURE_LABEL = "LLM-generated"

_NAME_RE = re.compile(r"^[a-z][a-z0-9_]*$")
_MODULE_RE = re.compile(r"^[A-Z][A-Za-z0-9_]*(\.[A-Z][A-Za-z0-9_]*)*$")
_NAMESPACE_RE = re.compile(r"^[A-Z][A-Za-z0-9_]*(\.[A-Z][A-Za-z0-9_]*)*$")
_SORRY_RE = re.compile(r"\b(sorry|admit)\b")
_AXIOM_DECL_RE = re.compile(r"^\s*axiom\s+\S+", re.MULTILINE)
_WORD_RE = re.compile(r"[A-Za-z_][A-Za-z0-9_']*")

# Names that make a reviewer ask "what is this?", or that mark the proof as an internal artefact.
_DISCOURAGED_NAME_PARTS = ("aux", "tmp", "temp", "test", "demo", "scratch", "sandbox", "foo", "bar", "baz")
_MAX_REVIEWABLE_PROOF_LINES = 100


def _sha256(text: str) -> str:
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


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


def collect_provenance(
    project_id: str, lemma_ref: str, *, db_path: Optional[Path] = None
) -> dict[str, Any]:
    """Assemble everything a reviewer may ask about one proved lemma."""
    project = store.get_project(project_id, db_path=db_path)
    if not project:
        raise KeyError(f"Project {project_id!r} not found.")
    lemma = store.resolve_lemma(project_id, lemma_ref, db_path=db_path)
    detail = store.get_lemma_detail(lemma["id"], db_path=db_path)
    verification = _latest_verification(project_id, db_path=db_path)
    code = str(detail.get("code") or "")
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
            "id": detail["id"],
            "name": detail["name"],
            "module_path": detail["module_path"],
            "status": detail["status"],
            "statement": detail["statement"],
            "proof_sha256": _sha256(code) if code else "",
            "axioms": list(detail.get("axioms") or []),
            "attempts_count": int(detail.get("attempts_count") or 0),
        },
        "proof": code,
        "attempts": _attempt_summary(list(detail.get("attempts") or [])),
        "verification": verification,
        "verification_current": bool(
            verification
            and verification.get("status") == "accepted"
            and verification.get("challenge_sha256") == project["challenge_sha256"]
        ),
    }


def _statement_type(statement: str, name: str) -> str:
    """Strip a leading `theorem <name>` from a recorded statement, leaving the type."""
    text = statement.strip()
    for keyword in ("theorem", "lemma"):
        prefix = f"{keyword} {name}"
        if text.startswith(prefix):
            rest = text[len(prefix) :].strip()
            return rest[1:].strip() if rest.startswith(":") else rest
    return text


def check_mathlib_name(name: str) -> list[str]:
    """Return the naming-convention violations a Mathlib reviewer would raise."""
    problems: list[str] = []
    if not name:
        return ["Lemma has no declaration name."]
    if not _NAME_RE.match(name):
        problems.append(
            f"`{name}` is not snake_case; theorem names of propositions must be lower-case "
            "snake_case (upper case is reserved for types and structures)."
        )
    if len(name.replace("_", "")) < 3:
        problems.append(f"`{name}` is too short to describe the statement; use a descriptive name.")
    if name.endswith("_"):
        problems.append(f"`{name}` ends with an underscore; drop the trailing separator.")
    if "__" in name:
        problems.append(f"`{name}` contains a double underscore.")
    for part in _DISCOURAGED_NAME_PARTS:
        if part in name.split("_") or name.startswith(f"{part}_") or name.endswith(f"_{part}"):
            problems.append(
                f"`{name}` reads like an internal artefact (`{part}`); name it after the mathematics."
            )
            break
    return problems


def _indent_block(code: str, width: int = 2) -> str:
    """Dedent a recorded tactic block, then indent it uniformly.

    Stored proofs carry whatever indentation the prover used. Re-indenting without dedenting first
    produces a shallower first line and a deeper continuation, which Lean reads as a new block and
    rejects ("Tactic `introN` failed" even though the tactic is fine).
    """
    body = textwrap.dedent(code).strip("\n")
    pad = " " * width
    return "\n".join(f"{pad}{line}" if line.strip() else line for line in body.splitlines())


def _declaration_text(provenance: dict[str, Any], lemma: dict[str, Any]) -> str:
    """Normalise "statement + proof" into one Lean declaration."""
    statement = str(lemma.get("statement") or "").strip()
    # Keep leading whitespace: it is the baseline the recorded proof is indented against.
    code = str(provenance.get("proof") or "").strip("\n")
    stripped = code.lstrip()
    if stripped.startswith(("theorem ", "lemma ")):
        return stripped
    head = statement
    if not head.startswith(("theorem ", "lemma ")):
        head = f"theorem {lemma['name']} {head}" if head.startswith(("(", "{", "[")) else f"theorem {lemma['name']} : {head}"
    if stripped.startswith(":="):
        return f"{head} {stripped}"
    if stripped.startswith("by"):
        return f"{head} := {stripped}"
    return f"{head} := by\n{_indent_block(code)}"


def _sibling_lemmas(project_id: str, target: dict[str, Any], db_path: Optional[Path] = None) -> list[dict[str, Any]]:
    """Collect project lemmas the target's proof mentions, dependencies first."""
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
        for token in _WORD_RE.findall(text):
            other = by_name.get(token)
            if other and other["name"] != lemma["name"]:
                visit(other)
        ordered.append(lemma)

    visit(target)
    return [item for item in ordered if item["name"] != target["name"]]


def audit_provenance(
    provenance: dict[str, Any], *, docstring: str, author: str, allow_unverified: bool = False
) -> dict[str, list[str]]:
    """Split the mergeability checks into hard blockers and warnings."""
    blockers: list[str] = []
    warnings: list[str] = []
    lemma = provenance["lemma"]
    project = provenance["project"]
    code = str(provenance.get("proof") or "")

    if lemma["status"] not in ("proved", "verified"):
        blockers.append(
            f"Lemma status is `{lemma['status']}`; only a proved lemma can be exported."
        )
    if not code.strip():
        blockers.append("Lemma has no recorded proof code.")
    for match in _SORRY_RE.finditer(code):
        blockers.append(f"Proof contains `{match.group(0)}`; Mathlib does not accept unfinished proofs.")
    if _AXIOM_DECL_RE.search(code):
        blockers.append("Proof declares its own `axiom`; Mathlib rejects smuggled assumptions.")
    bad_axioms = [a for a in lemma.get("axioms") or [] if a not in store.STANDARD_AXIOMS]
    if bad_axioms:
        blockers.append(f"Proof depends on non-standard axioms: {bad_axioms}.")
    blockers.extend(check_mathlib_name(str(lemma["name"])))

    if not str(docstring or "").strip():
        blockers.append("A docstring is required: describe the statement, not the proof.")
    elif not str(docstring).strip().endswith((".", "?", ":")):
        warnings.append("Docstring does not end like a sentence; Mathlib style expects one.")

    if not str(author or "").strip():
        blockers.append("`author` is required for the copyright header.")

    verification = provenance.get("verification")
    if not verification:
        message = "No `proof_verify` run recorded; the comparator has not checked the statement."
        (warnings if allow_unverified else blockers).append(message)
    elif verification.get("status") != "accepted":
        message = f"Latest verification is `{verification.get('status')}`, not `accepted`."
        (warnings if allow_unverified else blockers).append(message)
    elif verification.get("challenge_sha256") != project["challenge_sha256"]:
        message = (
            "Latest accepted verification is for a different challenge hash; re-run `proof_verify`."
        )
        (warnings if allow_unverified else blockers).append(message)

    if "native_decide" in code:
        warnings.append(
            "`native_decide` is present; reviewers ask for a kernel-only alternative unless the "
            "computation is genuinely large."
        )
    if "set_option maxHeartbeats" in code:
        warnings.append("`set_option maxHeartbeats` is present; prefer a proof that fits the default budget.")
    proof_lines = len([line for line in code.splitlines() if line.strip()])
    if proof_lines > _MAX_REVIEWABLE_PROOF_LINES:
        warnings.append(
            f"Proof is {proof_lines} lines; golf it before submitting (`pf golf` is not implemented yet)."
        )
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
    return "\n".join(
        [
            f"### AI disclosure (`{AI_DISCLOSURE_LABEL}`)",
            "",
            f"- **Tool:** {TOOL_NAME} (agentic Lean 4 proof search over a Mathlib workspace).",
            f"- **Models used:** {', '.join(f'`{model}`' for model in models)}.",
            f"- **How AI was used:** candidate proofs were generated by the listed models, compiled, "
            f"and recorded in a ledger over {attempts['total']} attempt(s); the retained proof is the "
            "first candidate the kernel accepted.",
            f"- **Kernel verification:** `lake build` + `#print axioms` recorded; comparator verdict: {verified}.",
            "- **Human review:** REQUIRED BEFORE SUBMITTING — the submitter must read the proof and "
            "understand every step, and must be able to defend the formalisation without the tool.",
        ]
    )


def build_lean_module(
    provenance: dict[str, Any],
    *,
    docstring: str,
    author: str,
    namespace: str = "",
    imports: Optional[list[str]] = None,
    siblings: Optional[list[dict[str, Any]]] = None,
    year: Optional[int] = None,
) -> str:
    """Render the contribution file: header, module docstring, imports, declarations."""
    lemma = provenance["lemma"]
    project = provenance["project"]
    stamp = year or time.gmtime().tm_year
    import_lines = "\n".join(f"import {module}" for module in (imports or ["Mathlib"]))
    body: list[str] = []
    for sibling in siblings or []:
        body.append(f"/-- {str(sibling.get('statement') or sibling['name']).strip()} -/")
        body.append(_declaration_text({**provenance, "proof": sibling.get("code") or ""}, sibling))
        body.append("")
    body.append(f"/-- {docstring.strip()} -/")
    body.append(_declaration_text(provenance, lemma))
    body_text = "\n".join(body)
    if namespace:
        body_text = f"namespace {namespace}\n\n{body_text}\n\nend {namespace}"
    return (
        f"/-\nCopyright (c) {stamp} {author.strip()}. All rights reserved.\n"
        "Released under Apache 2.0 license as described in the file LICENSE.\n"
        f"Authors: {author.strip()}\n-/\n"
        f"{import_lines}\n\n"
        "/-!\n"
        f"# {project['title']}\n\n"
        f"{docstring.strip()}\n\n"
        f"Exported by {TOOL_NAME} from project `{project['id']}`; provenance is recorded in "
        f"`{lemma['name']}.provenance.json`.\n"
        "-/\n\n"
        f"{body_text}\n"
    )


def render_pr_description(
    provenance: dict[str, Any], *, blockers: list[str], warnings: list[str], file_name: str
) -> str:
    lemma = provenance["lemma"]
    attempts = provenance["attempts"]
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
    return f"""## Summary

`{lemma['name']}`: {_statement_type(str(lemma['statement']), lemma['name'])}

Project `{provenance['project']['id']}` — {status_line}

## Proof

```lean
{proof_display}
```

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

Attempts by model (from the proof-finder ledger):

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

    siblings = (
        _sibling_lemmas(project_id, store.resolve_lemma(project_id, lemma_ref, db_path=db_path), db_path=db_path)
        if include_dependencies
        else []
    )
    lean_text = build_lean_module(
        provenance,
        docstring=docstring,
        author=author,
        namespace=namespace,
        imports=imports,
        siblings=siblings,
    )
    provenance["export"] = {
        "schema": EXPORT_SCHEMA_VERSION,
        "file": f"{provenance['lemma']['name']}.lean",
        "lean_sha256": _sha256(lean_text),
        "namespace": namespace,
        "imports": imports or ["Mathlib"],
        "dependencies": [item["name"] for item in siblings],
        "docstring": docstring,
        "author": author,
        "allow_unverified": allow_unverified,
        "blockers": report["blockers"],
        "warnings": report["warnings"],
    }
    target = Path(out_dir)
    target.mkdir(parents=True, exist_ok=True)
    base = provenance["lemma"]["name"]
    files = {
        "lean": _write(target / f"{base}.lean", lean_text),
        "provenance": _write(
            target / f"{base}.provenance.json", json.dumps(provenance, indent=2, ensure_ascii=False) + "\n"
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
