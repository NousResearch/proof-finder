"""Hermes proof-finder plugin entry point."""

from __future__ import annotations

import importlib
import sys
import types
from pathlib import Path
from typing import Any

_PKG = __package__ or "hermes_proof_finder_pkg"


def _mod(name: str):
    if _PKG not in sys.modules:
        pkg = types.ModuleType(_PKG)
        pkg.__path__ = [str(Path(__file__).resolve().parent)]
        pkg.__package__ = _PKG
        sys.modules[_PKG] = pkg
    return importlib.import_module(f"{_PKG}.{name}")


def _slash_proofs(args: str = "", **kwargs: Any) -> str:
    store = _mod("store")
    arg = (args or "").strip()
    if arg:
        try:
            detail = store.get_project_detail(arg, attempts_limit=10)
        except KeyError:
            return f"No proof project named '{arg}'."
        c = detail["lemma_counts"]
        v = detail.get("latest_verification")
        v_custom = ", custom comparator (unsandboxed)" if v and v.get("custom_comparator") else ""
        v_line = f"{v['status']} ({v['mode']}{v_custom}, kernels={', '.join(v['kernels']) or 'none'})" if v else "not run"
        lines = [
            f"{detail['title']} ({detail['id']}) — {detail['status']}",
            f"Lemmas: {c['closed']}/{c['total']} closed ({c['open']} open, {c['working']} working, {c['disproved']} disproved)",
            f"Comparator: {v_line}",
        ]
        for lemma in detail["lemmas"][:12]:
            ax = ", ".join(lemma["axioms"]) if lemma["axioms"] else "-"
            lines.append(f"  - [{lemma['status']}] {lemma['name']} (attempts={lemma['attempts_count']}, axioms={ax})")
        return "\n".join(lines)

    projects = store.list_projects()
    if not projects:
        return "No proof projects yet. Create one with proof_create_project or in the Desktop Proofs page (/proofs)."
    lines = ["Proof Finder projects:"]
    for p in projects:
        c = p["lemma_counts"]
        v = p.get("latest_verification")
        v_str = (f"{v['status']} (custom)" if v.get("custom_comparator") else v["status"]) if v else "unverified"
        lines.append(f"  - {p['id']}: {p['title']} [{p['status']}] {c['closed']}/{c['total']} lemmas · comparator={v_str}")
    return "\n".join(lines)


def register(ctx: Any) -> None:
    """Register Lean proof tools, the /proofs command, and the bundled proof-worker skill."""
    pf_tools = _mod("pf_tools")
    for tool_name, schema, handler in pf_tools.TOOL_SPECS:
        ctx.register_tool(
            name=tool_name,
            toolset="proof_finder",
            schema=schema,
            handler=handler,
        )

    if hasattr(ctx, "register_command"):
        ctx.register_command("proofs", _slash_proofs, description="Show active Lean proof-finder projects and lemma status")

    if hasattr(ctx, "register_hook"):
        def _on_kanban_done(**kwargs: Any) -> None:
            _mod("campaigns").on_kanban_task_finished(**kwargs)
            _mod("paper_pipeline").on_kanban_task_finished(**kwargs)

        def _on_pre_tool_call(**kwargs: Any) -> Any:
            return _mod("campaigns").check_blind_tool_gate(**kwargs)

        def _on_post_tool_call(**kwargs: Any) -> None:
            _mod("campaigns").record_post_tool_call(**kwargs)

        ctx.register_hook("kanban_task_completed", _on_kanban_done)
        ctx.register_hook("kanban_task_blocked", _on_kanban_done)
        ctx.register_hook("pre_tool_call", _on_pre_tool_call)
        ctx.register_hook("post_tool_call", _on_post_tool_call)

    skills_dir = Path(__file__).parent / "skills"
    if hasattr(ctx, "register_skill") and skills_dir.is_dir():
        for child in sorted(skills_dir.iterdir()):
            skill_md = child / "SKILL.md"
            if child.is_dir() and skill_md.is_file():
                ctx.register_skill(child.name, skill_md)
