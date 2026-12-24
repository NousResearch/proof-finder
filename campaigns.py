"""Autonomous Kanban-backed multi-round proof discovery campaigns.

Each round runs as a fresh Hermes Kanban worker task on the dedicated ``proof-finder`` board,
seeded strictly from the durable SQLite ledger (locked Challenge.lean, proved lemmas, open leaves,
failed-approach lessons, prior round summaries, and any user steering hints).

Advancing to Round k+1 is triggered both by the ``kanban_task_completed`` / ``kanban_task_blocked``
lifecycle hooks (so campaigns continue unattended overnight even when Desktop is closed) AND
idempotently by ``reconcile_campaign()`` when the UI polls — keyed on Kanban's native
``idempotency_key`` so duplicate rounds can never be minted.
"""

from __future__ import annotations

import hashlib
import json
import logging
import os
import re
import sqlite3
import threading
from pathlib import Path
from typing import Any, Optional

from .events import emit_event
from . import lean_project
from . import store

logger = logging.getLogger(__name__)

KANBAN_BOARD = "proof-finder"
_RECONCILE_LOCK = threading.RLock()


def _kanban_modules():
    from hermes_cli import kanban_db, kanban_db_boards, kanban_db_connect, kanban_db_dispatch

    return kanban_db, kanban_db_boards, kanban_db_connect, kanban_db_dispatch


def _active_profile_name() -> str:
    prof = (os.environ.get("HERMES_PROFILE") or "").strip()
    if prof:
        return prof
    try:
        from hermes_cli.profiles import get_active_profile

        return str(get_active_profile() or "default").strip() or "default"
    except Exception:
        return "default"


def ensure_kanban_board(board: str = KANBAN_BOARD) -> dict[str, Any]:
    """Create the dedicated Proof Finder Kanban board idempotently."""
    _, kanban_db_boards, _, _ = _kanban_modules()
    return kanban_db_boards.create_board(
        board,
        name="Proof Finder",
        description="Autonomous Lean 4 proof discovery campaigns",
        icon="beaker",
    )


def _nudge_dispatcher_async(board: str = KANBAN_BOARD) -> None:
    """Nudge Kanban's single-writer dispatcher on a daemon thread so Round k spawns immediately."""

    def _run() -> None:
        try:
            _, _, kanban_db_connect, kanban_db_dispatch = _kanban_modules()
            conn = kanban_db_connect.connect(board=board)
            try:
                kanban_db_dispatch.dispatch_once(conn, max_spawn=10, board=board)
            finally:
                conn.close()
        except Exception as exc:
            logger.debug("proof-finder kanban dispatch nudge skipped: %s", exc)

    threading.Thread(target=_run, name="proof-finder-kanban-nudge", daemon=True).start()


PORTFOLIO_AUDIT_INTERVAL = 12


def compute_frontier_signature(project: dict[str, Any], *, phase: str = "direct") -> str:
    """Canonical fingerprint of the active frontier.

    - In ``research`` phase (Phase A): hashes root-level manuscript milestone states (id, status,
      version, whether a referee report exists) while ignoring repeated ``drafting`` version churn,
      ``superseded`` retirements, and peripheral symbiotic Lean helper lemma counts. Moving a
      manuscript to ``under_review`` / ``needs_revision`` / ``approved`` / ``refuted`` or receiving
      a referee report advances this fingerprint, whereas proving peripheral side lemmas while zero
      manuscripts ever leave ``drafting`` does NOT reset the Phase A plateau guard.
    - In ``formalize`` / ``direct`` phase (Phase B): hashes the true open Lean leaf targets and their
      statements — adding flat side lemmas under an untouched leaf leaves this identical.
    """
    if (phase or "").strip().lower() == "research":
        manuscripts = project.get("manuscripts") or []
        has_draft = 1 if any(m.get("status") == "drafting" for m in manuscripts) else 0
        # Track substantive root-level milestones (under_review / needs_revision / refuted / approved
        # / referee reports) rather than counting endless 'drafting' churn or peripheral side lemmas,
        # so plateau_rounds reliably triggers if a campaign never produces a reviewable root proof.
        ms_parts = sorted(
            f"m{m['id']}:{m.get('status', '')}:v{m.get('version', 1)}"
            f":ref={1 if (m.get('referee_report') or '').strip() else 0}"
            for m in manuscripts
            if m.get("status") not in ("drafting", "superseded") or (m.get("referee_report") or "").strip()
        )
        raw = f"research|draft={has_draft}|" + "|".join(ms_parts)
        return hashlib.sha256(raw.encode("utf-8")).hexdigest()[:16]

    lemmas = project.get("lemmas") or []
    open_items = [lem for lem in lemmas if lem.get("status") not in ("proved", "verified", "disproved")]
    if not open_items:
        return "closed"
    open_ids = {lem["id"] for lem in open_items}
    deps = project.get("deps") or []
    has_open_child = {d.get("parent") for d in deps if d.get("child") in open_ids}
    true_leaves = [lem for lem in open_items if lem["id"] not in has_open_child]
    target_set = true_leaves or open_items
    parts = sorted(
        f"{lem['id']}:{hashlib.sha256(str(lem.get('statement') or '').encode('utf-8')).hexdigest()[:12]}"
        for lem in target_set
    )
    return hashlib.sha256("|".join(parts).encode("utf-8")).hexdigest()[:16]


def compute_frontier_stall_streak(rounds: list[dict[str, Any]]) -> int:
    """Count consecutive trailing finished rounds where the open frontier did not close or narrow."""
    done = [r for r in (rounds or []) if r.get("status") in ("completed", "blocked")]
    streak = 0
    next_fb = ""
    for r in reversed(done):
        fb = (r.get("frontier_before") or "").strip()
        fa = (r.get("frontier_after") or "").strip()
        if next_fb and fa and fa != next_fb:
            break
        if fb and fa:
            stalled = fb == fa
        else:
            # Backward-compatible fallback for legacy rounds created before frontier tracking.
            stalled = (int(r.get("lemmas_closed_after") or 0) - int(r.get("lemmas_closed_before") or 0)) <= 0
        if stalled:
            streak += 1
            if fb:
                next_fb = fb
        else:
            break
    return streak


def _select_research_role(project: dict[str, Any], campaign: dict[str, Any], round_num: int) -> str:
    """Choose the Phase A round role: ``referee``, ``portfolio_audit``, ``challenger``, or ``research``.

    - Any manuscript in ``under_review`` immediately triggers an independent ``referee`` round
      (when a cross-model ``referee_model`` is configured).
    - Every ``PORTFOLIO_AUDIT_INTERVAL`` rounds (Round 12, 24, ...) when no manuscript has ever
      reached review (``under_review`` / ``needs_revision`` / ``approved`` / referee report),
      trigger a mandatory ``portfolio_audit`` round (using the secondary model when configured) to
      prune stalled drafts down to ≤ 2 or propose a scoped harvest child ``Challenge.lean``.
    - Otherwise, when ``referee_model`` is configured, alternate 1-to-1 from Round 2 onward
      between the primary model (``research``) and the second model family (``challenger``).
    """
    if (campaign.get("phase") or "direct").strip().lower() != "research":
        return "research"
    manuscripts = project.get("manuscripts") or []
    has_ref_model = bool((campaign.get("referee_model") or "").strip())
    if has_ref_model and any(m.get("status") == "under_review" for m in manuscripts):
        return "referee"
    has_reviewed_root = any(
        m.get("status") in ("under_review", "needs_revision", "approved") or (m.get("referee_report") or "").strip()
        for m in manuscripts
    )
    if (
        PORTFOLIO_AUDIT_INTERVAL > 0
        and round_num >= PORTFOLIO_AUDIT_INTERVAL
        and round_num % PORTFOLIO_AUDIT_INTERVAL == 0
        and not has_reviewed_root
    ):
        return "portfolio_audit"
    if not has_ref_model:
        return "research"
    if round_num < 2:
        return "research"
    rounds = campaign.get("rounds") or []
    board = campaign.get("board") or KANBAN_BOARD
    if rounds:
        last_tid = str(rounds[-1].get("kanban_task_id") or "")
        live = _inspect_kanban_task(last_tid, board=board) if last_tid else None
        last_title = str((live or {}).get("title") or "")
        if last_title.startswith(("[Referee]", "[Challenger]", "[Portfolio Audit]")):
            return "research"
        return "challenger"
    return "challenger" if (round_num % 2 == 0) else "research"


def _should_dispatch_cross_model_referee(project: dict[str, Any], campaign: dict[str, Any]) -> bool:
    """Backward-compatible helper: True when Phase A has unreviewed manuscript(s) and a referee model."""
    return _select_research_role(project, campaign, round_num=2) == "referee"


def _falsification_track_lines(project: dict[str, Any], campaign: dict[str, Any]) -> list[str]:
    """Build the Structure-Guided Counterexample & Disproof Track instructions for Phase A rounds."""
    if not campaign.get("falsification_track", True):
        return []
    workers = int(campaign.get("workers_per_round") or 1)
    if workers < 2:
        return []
    target_thm = (project.get("theorem_names") or ["main_theorem"])[0]
    return [
        "",
        "## Structure-Guided Counterexample & Disproof Track (1 Dedicated Worker Slot)",
        f"- **Reserve 1 of your {workers} parallel `delegate_task` workers specifically as `[Counterexample Hunter]`** targeting the **negation** of `{target_thm}`.",
        "- **Structure-guided, NEVER blind brute force:** Read the tightest structural restrictions proved so far by the proof track (exact spectral/algebraic equations, local-group/automorphism constraints, forced subgraphs, rank/eigenvalue bounds) and run targeted search inside *that narrowed haystack* via `math_python` (`z3`, `numpy`, `sympy`, SAT/CP/algebraic ansätze).",
        "- **Feedback loop:** If search fails or hits UNSAT inside a restricted ansatz, log the exact UNSAT core / obstruction threshold via `proof_record_attempt(outcome='partial', ...)` so the proof track can turn that barrier into a general theorem.",
        "- **Verified Disproof Path (`proof_submit_disproof`):** If you discover a genuine counterexample to the root theorem, verify EVERY defining equation independently in exact arithmetic first, then formalize `src/Lemmas/Disproof.lean` (importing `Challenge` for definitions and proving `¬ <root_statement>` with zero `sorry`/`native_decide`) and call `proof_submit_disproof(project_id=..., code=..., disproof_theorem=..., witness_summary=...)`. A kernel-verified disproof immediately wins and closes the campaign as `disproved`!",
    ]


def _build_research_challenger_prompt(project: dict[str, Any], campaign: dict[str, Any], round_num: int) -> str:
    """Build an independent Cross-Model Research Challenger prompt (second model family breaks tunnel vision)."""
    manuscripts = project.get("manuscripts") or []
    hints = campaign.get("user_hints") or []
    rounds = campaign.get("rounds") or []
    primary_model = campaign.get("model_override") or "the primary researcher"

    lines = [
        f"# Phase A: Cross-Model Research Challenger — Round {round_num} of {campaign['max_rounds']}",
        f"Project: `{project['id']}` — **{project['title']}**",
        f"Challenge theorems: `{', '.join(project.get('theorem_names') or [])}`",
        "",
        "## Your Role: Independent Cross-Model Challenger & Co-Architect",
        f"You are a **distinct model family** brought in with fresh eyes because `{primary_model}` has not yet closed the proof.",
        "Do **NOT** just make tiny incremental tweaks to a stuck draft! Your highest-value move is to:",
        "- **Challenge hidden assumptions** in the existing drafts (what if a completely different mathematical framework, finite construction, or elementary reduction works where the current lens got stuck?).",
        "- **Check Mathlib reality early** using `lean_search` (1–2 quick queries) so any new proof architecture you propose is actually formalizable in Lean 4 without building 100 files of missing textbook machinery.",
        "- **Test bold new hypotheses computationally** with `math_python` (`sympy`, `numpy`, `mpmath`, `z3`).",
        "- **Deliver either** (a) a genuinely distinct, complete proof candidate via `proof_write_manuscript(status='under_review', ...)` (if airtight from hypotheses to Q.E.D.), (b) a new `drafting` manuscript with a concrete breakthrough on the open bridge, OR (c) a surgical critique of the stuck draft recorded via `proof_record_attempt(outcome='strategy_refuted'|'partial', ...)`.",
        "",
        "## Hard Rules",
        "1. **Load ONLY skill `proof-finder:proof-worker`**.",
        (
            "2. Use ONLY `proof_*`, `lean_*`, and `math_python` tools (NEVER `terminal` or `execute_code`)."
            if campaign.get("blind")
            else "2. Use ONLY `proof_*`, `lean_*`, `math_python`, and literature tools (`web_search`, `web_extract`) — NEVER `terminal` or `execute_code`."
        ),
        "3. When logging a killed strategy or partial insight via `proof_record_attempt`, use `outcome='strategy_refuted'` or `'partial'` — NEVER use `'disproved'` on the root challenge theorem unless you literally disproved the theorem statement itself.",
        "4. **Living Manuscripts (Hard Cap: 2 Active Drafts):** At most **2** manuscripts may stay in `status='drafting'` simultaneously. When extending, hardening, or auditing an existing architecture, **revise that existing manuscript** via `proof_write_manuscript(manuscript_id=...)`. To open a genuinely new drafting architecture when 2 drafts already exist, explicitly retire the weaker draft via `supersede_manuscript_id=<old_id>` (or mark it `status='superseded'`) so workers never dilute across 4–10 stalled drafts.",
        "5. **Symbiotic Lean option:** Do NOT waste turns tactic-grinding speculative helpers for an unproved bridge, BUT if a foundation section (e.g., preliminary conjuncts or exact problem reduction) is already 100% settled, you MAY dedicate 1 parallel worker to verify/formalize those clean foundations in Lean via `proof_compile_blueprint` / `proof_submit_lemma` while your other workers hunt the open bridge!",
        "6. **Strict Subagent Budget, 1-Wave Cap, & Direct Persistence (CRITICAL):** Call `delegate_task` **AT MOST ONCE per round** (one parallel wave of up to "
        f"`{campaign['workers_per_round']}` researchers exploring genuinely orthogonal lenses — NEVER launch a 2nd wave!). Avoid raw LaTeX braces like `{{D_K}}` or `{{T_2}}` inside `delegate_task` goals (Hermes rejects `{{identifier}}` as an unexpanded template placeholder; write `D_K` / `T_2` instead). Instruct EVERY child to: (a) cap exploration at **≤ 8 `math_python` / tool calls (~10 min)** and stop decisively once its hypothesis is verified or killed, and (b) **persist its own findings directly via `proof_record_attempt` (or `proof_submit_lemma`) BEFORE returning** so zero work is ever lost to timeouts. As soon as your single wave returns, synthesize immediately into `proof_write_manuscript` and call `kanban_complete`.",
    ]
    if campaign.get("blind"):
        lines.append(
            "7. **BLIND MODE (ENFORCED):** Web search, URL fetching, and browser/network access are hard-blocked. Reason strictly from `Challenge.lean`, local Mathlib, and `math_python`."
        )
    else:
        lines.append(
            "7. **OPEN LITERATURE MODE (`Blind: Off`):** Actively scout recent arXiv preprints, published breakthroughs, and related constructions via `web_search` / `web_extract` for fresh techniques — treat external papers as raw inspiration, verify every quantitative claim independently in `math_python`, and never tunnel-vision on a single paper."
        )

    lines.extend(_falsification_track_lines(project, campaign))

    lines.append("")
    lines.append("## What the Primary Researcher Has Tried So Far")
    active_ms = [m for m in manuscripts if m.get("status") != "superseded"]
    if not active_ms:
        lines.append("- No active manuscripts saved yet.")
    else:
        for m in active_ms[:8]:
            lines.append(
                f"- **MS #{m['id']}** [{m['status']}, v{m.get('version', 1)}] **{m['title']}** (lens: `{m.get('architecture') or '-'}`)"
            )
            if m.get("critical_bridge"):
                lines.append(f"  - Open/contested bridge: {m['critical_bridge'][:260]}")

    if rounds:
        lines.append("")
        lines.append("## Recent Round Summaries")
        for r in rounds[-4:]:
            if r.get("summary"):
                lines.append(f"- Round {r['round_num']} ({r['status']}): {r['summary'][:240]}")

    if not campaign.get("blind") and (project.get("description") or "").strip():
        lines.append("")
        lines.append("## Project Notes (Provided by User)")
        lines.append((project.get("description") or "").strip()[:4000])

    if hints:
        lines.append("")
        lines.append("## User Steering Hints (PRIORITIZE THESE)")
        for h in hints[-5:]:
            lines.append(f"- {h.get('text', '')}")

    lines.extend(
        [
            "",
            "## Plan for This Round",
            f"1. Read `Challenge.lean` via `proof_status(project_id='{project['id']}', file='Challenge.lean')` and skim the strongest existing manuscript via `proof_status(project_id='{project['id']}', manuscript_id=<id>)`.",
            "2. Run 1–2 `lean_search` probes to see what Mathlib already gives us cheaply for this problem.",
            f"3. Launch up to {campaign['workers_per_round']} parallel `delegate_task` workers attacking the problem from **genuinely orthogonal angles** (and/or proving settled foundations in Lean), testing every claim immediately in `math_python`.",
            "4. Save your strongest new architecture or breakthrough via `proof_write_manuscript` (`status='under_review'` ONLY if complete from hypotheses to Q.E.D.; otherwise `status='drafting'`) and log every dead-end via `proof_record_attempt(outcome='strategy_refuted', ...)`.",
        ]
    )
    return "\n".join(lines)


def _build_research_referee_prompt(project: dict[str, Any], campaign: dict[str, Any], round_num: int) -> str:
    """Build an independent, zero-bias Adversarial Referee prompt for Phase A manuscripts."""
    manuscripts = project.get("manuscripts") or []
    pending = [m for m in manuscripts if m.get("status") == "under_review"]
    lines = [
        f"# Phase A Adversarial Referee — Round {round_num} of {campaign['max_rounds']}",
        f"Project: `{project['id']}` — **{project['title']}**",
        f"Challenge theorems: `{', '.join(project.get('theorem_names') or [])}`",
        "",
        "## Your Role: Independent Adversarial Mathematical Referee",
        "You did NOT write these proof manuscripts and you have ZERO sunk-cost bias.",
        "Your ONLY job is to **relentlessly try to break** every pending proof manuscript before a single line of Lean is formalized.",
        "",
        "## Hard Rules",
        "1. **Load ONLY skill `proof-finder:proof-worker`**.",
        (
            "2. Use ONLY `proof_*`, `lean_*`, and `math_python` tools (NEVER `terminal` or `execute_code`)."
            if campaign.get("blind")
            else "2. Use ONLY `proof_*`, `lean_*`, `math_python`, and literature tools (`web_search`, `web_extract`) — NEVER `terminal` or `execute_code`."
        ),
        "3. **NEVER approve a manuscript with a hand-waved step, unchecked quantitative constant, missing edge case, or unverified existence claim.**",
        "4. Use `math_python` (`sympy`, `numpy`, `mpmath`, `z3`) to construct small-case, relaxed-object, or numerical counterexamples to every critical bridge claim!",
        "5. For EVERY manuscript listed below, record a thorough verdict via `proof_review_manuscript(project_id=..., manuscript_id=..., verdict='approved'|'needs_revision'|'refuted', referee_report=..., referee_model=...)`.",
        "   - Use `refuted` when the core architecture/bridge has an explicit counterexample or fatal obstruction.",
        "   - Use `needs_revision` when the architecture is plausible but has specific concrete gaps/bugs the author must fix.",
        "   - Use `approved` ONLY when the ENTIRE proof from Challenge.lean hypotheses to Q.E.D. is mathematically airtight, every constant is verified, and every lemma is ready to compile into Lean 4. (Approving automatically advances the campaign into Phase B bulk Lean formalization!)",
    ]
    if campaign.get("blind"):
        lines.append(
            "6. **BLIND MODE (ENFORCED):** Web search, URL fetching, and browser/network access are hard-blocked. Audit strictly from `Challenge.lean`, local Mathlib, and `math_python`."
        )
    else:
        lines.append(
            "6. **OPEN LITERATURE MODE (`Blind: Off`):** You may cross-check cited theorems or known obstructions via `web_search` / `web_extract`, but every step in the manuscript itself must still be self-contained and formally provable from `Challenge.lean` + Mathlib."
        )
    lines.extend(["", "## Manuscripts Awaiting Your Adversarial Review"])
    for m in pending:
        lines.append(
            f"- **Manuscript #{m['id']}** (v{m.get('version', 1)}, lens: `{m.get('architecture') or 'unspecified'}`): **{m['title']}**"
        )
        if m.get("critical_bridge"):
            lines.append(f"  - Critical bridge to attack first: {m['critical_bridge'][:350]}")
    lines.extend(
        [
            "",
            "## Plan",
            f"1. Read `Challenge.lean` via `proof_status(project_id='{project['id']}', file='Challenge.lean')` so you verify the exact formal statement and edge cases.",
            f"2. Read each pending manuscript in full via `proof_status(project_id='{project['id']}', manuscript_id=<id>)`.",
            "3. Attack every critical bridge and quantitative claim using `math_python` (spawn parallel `delegate_task` sub-referees if reviewing multiple manuscripts).",
            "4. Submit a rigorous, line-by-line `proof_review_manuscript` verdict for each pending manuscript and finish with a crisp summary.",
        ]
    )
    return "\n".join(lines)


def _build_research_generator_prompt(project: dict[str, Any], campaign: dict[str, Any], round_num: int) -> str:
    """Build a Phase A Research Generator prompt (informal discovery + math_python before Lean)."""
    manuscripts = project.get("manuscripts") or []
    hints = campaign.get("user_hints") or []
    rounds = campaign.get("rounds") or []
    has_cross_ref = bool((campaign.get("referee_model") or "").strip())

    lines = [
        f"# Phase A: Mathematical Research & Proof Discovery — Round {round_num} of {campaign['max_rounds']}",
        f"Project: `{project['id']}` — **{project['title']}**",
        f"Challenge theorems: `{', '.join(project.get('theorem_names') or [])}`",
        "",
        "## Phase A Objective (DO NOT rush into Lean yet!)",
        "Your mission in Phase A is to discover a **complete, gap-free, human-readable mathematical proof manuscript** (with explicit definitions, quantitative constants, and lemma breakdown) that survives an independent Adversarial Referee BEFORE formalizing anything in Lean 4.",
        "",
        "## Hard Rules",
        "1. **Load ONLY skill `proof-finder:proof-worker`**.",
        (
            "2. Use ONLY `proof_*`, `lean_*`, and `math_python` tools (NEVER `terminal` or `execute_code`)."
            if campaign.get("blind")
            else "2. Use ONLY `proof_*`, `lean_*`, `math_python`, and literature tools (`web_search`, `web_extract`) — NEVER `terminal` or `execute_code`."
        ),
        "3. **Mathlib Feasibility Probe (Symbiotic Research ↔ Lean):** Before locking a manuscript's Lean blueprint around heavy machinery (e.g., cohomology rings, manifold topology, specialized spectral theorems), run 1–2 quick `lean_search` queries (and optional statement-only `lean_check` probes) to see what Mathlib actually provides cheaply — prefer architectures that align with Mathlib!",
        "4. **Symbiotic Lean Foundations (No Speculative Grinding):** Do NOT waste Phase A tactic-grinding speculative Lean helpers for an UNPROVED bridge. However, once preliminary conjuncts or an exact problem reduction are 100% settled, you MAY dedicate 1 parallel worker to formalize those clean settled foundations in Lean (`proof_compile_blueprint` / `proof_submit_lemma`) while your other workers hunt the open bridge!",
        "5. **Explore multiple genuinely distinct proof architectures in parallel (Strict 1-Wave Cap & Direct Persistence):** Call `delegate_task` **AT MOST ONCE per round** (one parallel wave of up to "
        f"`{campaign['workers_per_round']}` researchers exploring orthogonal mathematical lenses or fixing specific Referee/Lean gaps — NEVER launch a 2nd wave!). Avoid raw LaTeX braces like `{{D_K}}` or `{{T_2}}` inside `delegate_task` goals (Hermes rejects `{{identifier}}` as an unexpanded template placeholder; write `D_K` / `T_2` instead). Instruct EVERY child to cap exploration at **≤ 8 `math_python` / tool calls (~10 min)** and **record its own verified result or killed lens directly via `proof_record_attempt` (or `proof_submit_lemma`) BEFORE returning**. As soon as your wave returns, synthesize cleanly into `proof_write_manuscript` and call `kanban_complete`.",
        "6. **Stress-test every critical bridge with `math_python` BEFORE submitting:** if a bridge fails on small/relaxed cases, kill it immediately and record the obstruction via `proof_record_attempt(outcome='strategy_refuted', ...)` (NEVER pass `outcome='disproved'` on a root challenge theorem just because a sub-strategy failed!).",
        "7. **Living Manuscripts (Hard Cap: 2 Active Drafts) & Submission Gate:** At most **2** manuscripts may remain in `status='drafting'` simultaneously. When extending, fixing, or hardening an existing proof architecture, **update that existing manuscript** via `proof_write_manuscript(manuscript_id=...)`. To open a genuinely new drafting architecture when 2 drafts already exist, pass `supersede_manuscript_id=<old_id>` to retire the weaker draft atomically. Every manuscript submitted as `status='under_review'` MUST be **complete from Challenge.lean hypotheses to Q.E.D.**, explicitly name its **critical_bridge**, and include a Mathlib-grounded **Lean Blueprint Outline** (list of modules/lemmas to formalize in Phase B).",
    ]
    if has_cross_ref:
        lines.append(
            f"8. **Cross-Model Challenger & Referee Enabled (`{campaign['referee_model']}`):** Leave any complete candidate in `status='under_review'` for immediate independent adversarial audit by `{campaign['referee_model']}` — and if your manuscript stays in `drafting`, the next round automatically brings in `{campaign['referee_model']}` as an independent Cross-Model Challenger to inject fresh perspectives!"
        )
    else:
        lines.append(
            "8. **Fresh Internal Referee:** Before finishing this round, if you have a complete `under_review` manuscript, spawn a **fresh, zero-context Adversarial Referee subagent** via `delegate_task` (giving it ONLY `Challenge.lean` and the manuscript id) to try to break it with `math_python` and call `proof_review_manuscript`. Approving a manuscript automatically transitions the campaign into Phase B (bulk Lean formalization)!"
        )
    if campaign.get("blind"):
        lines.append(
            "9. **BLIND MODE (ENFORCED):** Web search, URL fetching, and browser/network access are hard-blocked. Reason strictly from `Challenge.lean`, local Mathlib, and `math_python`."
        )
    else:
        lines.append(
            "9. **OPEN LITERATURE MODE (`Blind: Off`):** Actively scout recent arXiv preprints, published SOTA results, and related constructions via `web_search` / `web_extract` to avoid reinventing known dead ends and draw inspiration from the latest breakthroughs — verify every claim independently with `math_python`, and keep exploring genuinely distinct architectures rather than tunneling on any single source."
        )

    lines.extend(_falsification_track_lines(project, campaign))

    lines.append("")
    lines.append("## Existing Research Manuscripts")
    active_ms = [m for m in manuscripts if m.get("status") != "superseded"]
    if not active_ms:
        lines.append("- None yet. Explore the problem computationally with `math_python` and produce 1–2 focused candidate architectures!")
    else:
        for m in active_ms[:10]:
            rep = (m.get("referee_report") or "").replace("\n", " ")[:260]
            lines.append(
                f"- **#{m['id']}** [{m['status']}, v{m.get('version', 1)}] **{m['title']}** (lens: `{m.get('architecture') or '-'}`)"
            )
            if m.get("critical_bridge"):
                lines.append(f"  - Bridge: {m['critical_bridge'][:220]}")
            if rep:
                lines.append(f"  - Referee ({m.get('referee_model') or 'referee'}): {rep}")

    if rounds:
        lines.append("")
        lines.append("## Prior Round Summaries")
        for r in rounds[-4:]:
            if r.get("summary"):
                lines.append(f"- Round {r['round_num']} ({r['status']}): {r['summary'][:240]}")

    if not campaign.get("blind") and (project.get("description") or "").strip():
        lines.append("")
        lines.append("## Project Notes (Provided by User)")
        lines.append((project.get("description") or "").strip()[:4000])

    if hints:
        lines.append("")
        lines.append("## User Steering Hints (PRIORITIZE THESE)")
        for h in hints[-5:]:
            lines.append(f"- {h.get('text', '')}")

    lines.extend(
        [
            "",
            "## Plan for This Round",
            f"1. Read `Challenge.lean` via `proof_status(project_id='{project['id']}', file='Challenge.lean')` and any `needs_revision` manuscript via `proof_status(project_id='{project['id']}', manuscript_id=<id>)`.",
            "2. Run fast computational/structural probes with `math_python` to understand the object, test extreme cases, and search for constructions or obstructions.",
            f"3. Dispatch up to {campaign['workers_per_round']} parallel `delegate_task` researchers on distinct mathematical architectures (or targeted gap-repairs).",
            "4. Save every complete, falsification-tested proof candidate via `proof_write_manuscript(project_id=..., status='under_review', ...)` (and record refuted dead-ends via `proof_record_attempt`).",
            "5. If no cross-model referee is configured, run a fresh Adversarial Referee subagent to call `proof_review_manuscript` on every `under_review` manuscript.",
        ]
    )
    return "\n".join(lines)


def _build_portfolio_audit_prompt(project: dict[str, Any], campaign: dict[str, Any], round_num: int) -> str:
    """Build a strategic Phase A Portfolio Audit & Harvest/Pivot Gate prompt (Round 12, 24, ...)."""
    manuscripts = [m for m in (project.get("manuscripts") or []) if m.get("status") != "superseded"]
    rounds = campaign.get("rounds") or []
    hints = campaign.get("user_hints") or []
    proved_n = int((project.get("lemma_counts") or {}).get("closed") or 0)

    lines = [
        f"# Phase A Strategic Portfolio Audit & Pivot Gate — Round {round_num} of {campaign['max_rounds']}",
        f"Project: `{project['id']}` — **{project['title']}**",
        f"Challenge theorems: `{', '.join(project.get('theorem_names') or [])}`",
        "",
        "## Why This Gate Fired",
        f"This campaign has completed **{round_num - 1} rounds** in Phase A with **{proved_n} proved Lean helper lemmas**, "
        "yet **ZERO manuscripts have reached `under_review`** for the root theorem.",
        "Your job is **NOT** to make another incremental tweak to a stalled branch. You are an independent strategic referee "
        "performing a hard portfolio triage with zero sunk-cost bias.",
        "",
        "## Hard Rules",
        "1. **Load ONLY skill `proof-finder:proof-worker`**.",
        (
            "2. Use ONLY `proof_*`, `lean_*`, and `math_python` tools (NEVER `terminal` or `execute_code`)."
            if campaign.get("blind")
            else "2. Use ONLY `proof_*`, `lean_*`, `math_python`, and literature tools (`web_search`, `web_extract`) — NEVER `terminal` or `execute_code`."
        ),
        "3. **Audit every active `drafting` manuscript's `critical_bridge`** honestly: distinguish genuine structural narrowing from local slice-chasing or known field-wide walls.",
        "4. **Take ONE decisive portfolio action before calling `kanban_complete`:**",
        "   - **Option A — Prune & Focus (if a realistic root bridge exists):** Mark dead, redundant, or local-cul-de-sac drafts `status='superseded'` via `proof_write_manuscript(manuscript_id=..., status='superseded', ...)` until **at most 2** (ideally **1**) active draft remains, and record a sharp kill-list + single-bridge attack plan via `proof_record_attempt(outcome='partial', ...)`.",
        "   - **Option B — Pivot & Harvest (if the unrestricted root theorem hit a structural wall, but strong partial theorems are proved):** Identify the sharpest **publishable, self-contained intermediate theorem** already established (or nearly closed) by the manuscripts and proved Lean lemmas, type-check a crisp standalone `Challenge.lean` via `lean_check` (omitting `project_id`), and call **`proof_propose_challenge`** so the user gets an interactive card to launch a scoped child campaign (while pruning dead drafts on the parent).",
        "   - **Option C — Submit Root Candidate / Disproof:** If an active manuscript is actually complete end-to-end, promote it to `status='under_review'` (or submit a verified counterexample via `proof_submit_disproof`).",
    ]
    if campaign.get("blind"):
        lines.append(
            "5. **BLIND MODE (ENFORCED):** Web search, URL fetching, and browser/network access are hard-blocked."
        )
    else:
        lines.append(
            "5. **OPEN LITERATURE MODE (`Blind: Off`):** Cross-check whether any candidate intermediate theorem is genuinely novel against published bounds via `web_search` / `web_extract` before calling `proof_propose_challenge`."
        )

    lines.extend(["", "## Active Research Manuscripts Under Audit"])
    if not manuscripts:
        lines.append("- No active manuscripts yet.")
    else:
        for m in manuscripts[:10]:
            lines.append(
                f"- **MS #{m['id']}** [{m['status']}, v{m.get('version', 1)}] **{m['title']}** (lens: `{m.get('architecture') or '-'}`)"
            )
            if m.get("critical_bridge"):
                lines.append(f"  - Critical bridge: {m['critical_bridge'][:320]}")

    if rounds:
        lines.append("")
        lines.append("## Recent Round Trajectory")
        for r in rounds[-6:]:
            if r.get("summary"):
                lines.append(f"- Round {r['round_num']} ({r['status']}): {r['summary'][:240]}")

    if hints:
        lines.append("")
        lines.append("## User Steering Hints (PRIORITIZE THESE)")
        for h in hints[-5:]:
            lines.append(f"- {h.get('text', '')}")

    lines.extend(
        [
            "",
            "## Plan for This Audit Round",
            f"1. Read `Challenge.lean` via `proof_status(project_id='{project['id']}', file='Challenge.lean')` and inspect the active manuscripts via `proof_status(project_id='{project['id']}', manuscript_id=<id>)`.",
            "2. Stress-test whether the surviving critical bridges are actually closing the gap to the root theorem (use `math_python` where needed).",
            "3. Execute Option A (prune dead drafts to ≤ 2 + focused attack plan), Option B (prune + `lean_check` + `proof_propose_challenge` scoped harvest target), or Option C (`under_review` / `proof_submit_disproof`).",
            "4. Close with a blunt 5-line strategic verdict in `kanban_complete` naming which branches were killed, what remains viable, and whether a scoped harvest challenge was proposed.",
        ]
    )
    return "\n".join(lines)


def build_round_prompt(project: dict[str, Any], campaign: dict[str, Any], round_num: int) -> str:
    """Build a fresh, zero-context-rot round prompt from the durable SQLite ledger."""
    phase = (campaign.get("phase") or "direct").strip().lower()
    if phase == "research":
        role = _select_research_role(project, campaign, round_num)
        if role == "referee":
            return _build_research_referee_prompt(project, campaign, round_num)
        if role == "portfolio_audit":
            return _build_portfolio_audit_prompt(project, campaign, round_num)
        if role == "challenger":
            return _build_research_challenger_prompt(project, campaign, round_num)
        return _build_research_generator_prompt(project, campaign, round_num)

    lemmas = project.get("lemmas") or []
    manuscripts = project.get("manuscripts") or []
    approved_ms = next((m for m in manuscripts if m.get("status") == "approved"), None)
    proved = [lemma for lemma in lemmas if lemma["status"] in ("proved", "verified")]
    open_leaves = [lemma for lemma in lemmas if lemma["status"] not in ("proved", "verified", "disproved")]
    attempts = (project.get("attempts") or [])[:15]
    rounds = campaign.get("rounds") or []
    hints = campaign.get("user_hints") or []

    deps_list = project.get("deps") or []
    open_ids = {lem["id"] for lem in open_leaves}
    has_open_child = {d["parent"] for d in deps_list if d.get("child") in open_ids}
    true_leaves = [lem for lem in open_leaves if lem["id"] not in has_open_child]
    stall_streak = compute_frontier_stall_streak(rounds)
    max_leaf_attempts = max((int(lem.get("attempts_count") or 0) for lem in true_leaves), default=0)
    blueprint_mode = stall_streak >= 2 or max_leaf_attempts >= 12

    lines = [
        f"# Autonomous Proof Discovery — Round {round_num} of {campaign['max_rounds']}",
        f"Project: `{project['id']}` — {project['title']}",
        f"Locked Challenge.lean SHA-256: `{project['challenge_sha256'][:16]}`",
        f"Parallel worker budget this round: {campaign['workers_per_round']} `delegate_task` workers.",
        "",
        "## Hard Rules (MUST FOLLOW)",
        "1. Load ONLY skill `proof-finder:proof-worker` (do NOT load other Lean or Windows/WSL skills).",
        "2. Use ONLY `proof_*`, `lean_*`, and `math_python` tools for all Lean 4, Mathlib, and numerical/symbolic work. NEVER invoke `execute_code` or `terminal` for Lean, Lake, WSL, or Python (`execute_code` and `python -c` are blocked in unattended rounds — use `math_python` instead, which runs sandboxed with `sympy`, `numpy`, `mpmath`, and `z3`), and NEVER edit `Challenge.lean`.",
        "3. **NO DEFEATISM:** NEVER refuse to attack an open conjecture or log a leaf as `stalled` without running real proof attempts and divergent worker strategies. Even if a theorem is open in prior literature, the user locked this target specifically to search for a proof or counterexample.",
        "4. **NO FINITE-RANGE PEELING ON INFINITE DOMAINS:** Never split an infinite universal target `∀ x ≥ B, P x` into a finite checkable window `B ≤ x < B'` plus a shifted infinite residual `∀ x ≥ B', P x` (or write single-instance lookup/case-split tables) UNLESS a proved general theorem has already bounded the entire problem to a concrete finite threshold `M₀`. Every new decomposition must either eliminate an **infinite family** or build reusable **general structural machinery**.",
        "5. **KEEP HELPERS FLAT & PROGRESS REAL:** Attach proved helper lemmas directly under the active target rather than chaining deep `residual_1 → residual_2 → residual_3` wrapper spines. Measure progress by genuine structural reduction, new invariants/obstructions, or ruling out a strategy family — NOT by padding lemma counts with finite tables.",
        "6. **DIVERSIFY MATHEMATICAL LENSES:** When one family of invariants leaves surviving cases in an open leaf, dispatch parallel `delegate_task` workers pursuing genuinely distinct mathematical frameworks (e.g. algebraic, analytic/spectral, combinatorial/extremal, or counterexample search via `math_python`). Inline each child's exact target signature, module path, and the 3-line tool contract (`proof_*`/`lean_*`/`math_python` only, no `terminal`/`execute_code`) so subagents start proving on turn 1.",
        "7. Every worker must verify via `lean_check` and promote clean lemmas via `proof_submit_lemma` (`lake build` + `#print axioms`). Record every dead end with concrete mathematical/Lean obstructions via `proof_record_attempt` so Round "
        + str(round_num + 1)
        + " builds on what you learned.",
        "8. If all lemmas close (including `src/Main.lean`), IMMEDIATELY call `proof_verify(project_id=..., mode='plain', wait_seconds=40)` and poll until `accepted`.",
    ]
    if campaign.get("blind"):
        lines.append(
            "9. **BLIND MODE:** Do NOT search the web, fetch URLs, or read any external proof repositories. Reason strictly from `Challenge.lean` and local Mathlib."
        )

    if phase == "formalize" and approved_ms:
        needs_scaffold = len(lemmas) <= 2
        lines.extend(
            [
                "",
                f"## PHASE B: BULK LEAN FORMALIZATION FROM APPROVED MANUSCRIPT #{approved_ms['id']} — \"{approved_ms['title']}\"",
                f"An independent Adversarial Referee approved Manuscript #{approved_ms['id']} (v{approved_ms.get('version', 1)}). "
                f"Read it in full via `proof_status(project_id='{project['id']}', manuscript_id={approved_ms['id']})`.",
            ]
        )
        if needs_scaffold:
            lines.extend(
                [
                    "**FIRST ACTION — Top-Down Bulk Blueprint Compilation:**",
                    "- Translate the entire approved proof architecture into a clean multi-layer Lean 4 module tree (10–100+ modules if needed, from foundational definitions/leaves up to `src/Main.lean`) and compile ALL stub `.olean` interfaces upfront in ONE call using **`proof_compile_blueprint(project_id=..., modules=[...], main_code=...)`**!",
                    "- Once `proof_compile_blueprint` succeeds, **EVERY layer compiles against its children's signatures immediately** — immediately unleash up to "
                    f"`{campaign['workers_per_round']}` parallel `delegate_task` workers proving independent modules across ALL layers simultaneously!",
                ]
            )
        else:
            lines.extend(
                [
                    "- The blueprint DAG is live. Dispatch up to "
                    f"`{campaign['workers_per_round']}` parallel `delegate_task` workers on **distinct open modules across ALL layers simultaneously** (intermediate modules can be proved in parallel against their children's compiled `.olean` stub signatures!).",
                    "- `proof_submit_lemma` uses a cross-process workspace lock on `lake build`, so parallel workers can submit safely without colliding. If you discover an informal gap during formalization, either repair the sub-lemma or log the obstruction via `proof_record_attempt`.",
                ]
            )

    if blueprint_mode and phase != "formalize":
        lines.extend(
            [
                "",
                "## BLUEPRINT-FIRST / FALSIFICATION-FIRST MODE (ACTIVE — FRONTIER STALLED)",
                f"The active open leaf target(s) have resisted direct closure (frontier stall streak: {stall_streak}, max leaf attempts: {max_leaf_attempts}).",
                "**DO NOT spend this round proving speculative auxiliary side lemmas that leave the open leaf unchanged.** Side lemmas alone do NOT reset the frontier plateau guard.",
                "Follow this stricter research protocol instead:",
                "1. **Demand an end-to-end blueprint first:** Assign parallel `delegate_task` workers to propose genuinely distinct *complete* proof architectures (a concrete logical chain from the open leaf's hypotheses to `False` / the conclusion), explicitly naming the single hardest **critical bridge claim**.",
                "2. **Falsify the critical bridge BEFORE formalizing anything:** Before writing a single Lean helper file, test your critical bridge claim adversarially with `math_python` (`sympy`, `numpy`, `mpmath`, `z3`) — try to build a small-case, relaxed-object, or synthetic counterexample that satisfies every hypothesis your blueprint actually uses. If the bridge claim fails on a relaxed model, **kill that architecture immediately**, record the exact obstruction in `proof_record_attempt`, and pivot.",
                "3. **Formalize ONLY surviving breakthroughs:** Call `proof_decompose` / `proof_submit_lemma` ONLY when a blueprint survives adversarial falsification AND either closes the open leaf outright or strictly narrows its hypotheses by eliminating a genuinely new infinite family.",
                "4. **Clean falsification counts as real research:** A round that decisively tests and falsifies 3–4 candidate global architectures (logging clear structural obstructions via `proof_record_attempt`) is strictly more valuable than proving 10 disconnected side lemmas.",
            ]
        )

    lines.append("")
    lines.append("## Current Ledger Snapshot")
    counts = project.get("lemma_counts") or {}
    lines.append(
        f"- Progress: {counts.get('closed', 0)}/{counts.get('total', 0)} lemmas closed "
        f"(project status: `{project.get('status', 'open')}`)."
    )
    if proved:
        recent_proved = sorted(proved, key=lambda x: x.get("updated_at") or 0, reverse=True)[:12]
        lines.append(
            f"- Proved library ({len(proved)} total importable from `src/Lemmas/`; showing 12 most recent — use `proof_status` or `lean_search` for older modules):"
        )
        for lemma in recent_proved:
            lines.append(f"  - `{lemma['name']}` ({lemma['module_path']}): {lemma['statement'][:140]}")
    if open_leaves:
        # Show leaf targets first (open nodes with no open children), then assembly parents concisely.
        deps_list = project.get("deps") or []
        open_ids = {lem["id"] for lem in open_leaves}
        has_open_child = {d["parent"] for d in deps_list if d.get("child") in open_ids}
        true_leaves = [lem for lem in open_leaves if lem["id"] not in has_open_child]
        parents_waiting = [lem for lem in open_leaves if lem["id"] in has_open_child]
        if true_leaves:
            lines.append(f"- Active open leaf targets ({len(true_leaves)}):")
            for lemma in true_leaves:
                tag = " [ROOT]" if lemma.get("is_root") else ""
                lines.append(f"  - `{lemma['name']}`{tag} ({lemma['module_path']}, {lemma['attempts_count']} attempts): {lemma['statement'][:220]}")
        if parents_waiting:
            names = ", ".join(f"`{lem['name']}`" for lem in parents_waiting[:12])
            extra = f" (+{len(parents_waiting) - 12} more)" if len(parents_waiting) > 12 else ""
            lines.append(f"- Assembly parents waiting on leaves ({len(parents_waiting)}): {names}{extra}")

    if attempts:
        lines.append("")
        lines.append("## Prior Recorded Attempts & Dead Ends (DO NOT REPEAT)")
        for a in attempts[:10]:
            lesson = (a.get("lesson") or "").replace("\n", " ")[:220]
            lines.append(f"- [{a['outcome']}] {a['strategy']}: {lesson}")

    if rounds:
        lines.append("")
        lines.append("## Prior Round Summaries")
        for r in rounds[-5:]:
            if r.get("summary"):
                lines.append(f"- Round {r['round_num']} ({r['status']}): {r['summary'][:260]}")

    if not campaign.get("blind") and (project.get("description") or "").strip():
        lines.append("")
        lines.append("## Project Notes (Provided by User)")
        lines.append((project.get("description") or "").strip()[:4000])

    if hints:
        lines.append("")
        lines.append("## User Steering Hints (PRIORITIZE THESE)")
        for h in hints[-5:]:
            lines.append(f"- {h.get('text', '')}")

    lines.extend(
        [
            "",
            "## Your Plan for This Round",
            f"1. Call `proof_status(project_id='{project['id']}')` to inspect the DAG, and `proof_status(project_id='{project['id']}', lemma='<name>')` for the full Lean source of any open leaf you need.",
            "2. Design a concrete, general mathematical attack for this round (use `math_python` for fast sandboxed numerical/symbolic/SMT experiments if helpful — never `execute_code` or `terminal` python).",
            f"3. Dispatch up to {campaign['workers_per_round']} parallel `delegate_task` workers on distinct leaves OR distinct mathematical strategies on the hardest open leaf. Inline each child's exact target signature, module path, and the tool rule (`proof_*`/`lean_*`/`math_python` only) so workers skip boilerplate and start proving on turn 1.",
            "4. Promote any proved lemmas with `proof_submit_lemma`, log concrete lessons from failed branches with `proof_record_attempt`, and if `src/Main.lean` closes, run `proof_verify`.",
            "5. End with a tight 5-bullet round summary (what structural progress was made, what obstructions were found, and the top 2 concrete angles for the next round).",
        ]
    )
    return "\n".join(lines)


def dispatch_round(
    campaign_id: int,
    round_num: int,
    *,
    db_path: Optional[Path] = None,
    nudge: bool = True,
) -> dict[str, Any]:
    """Create and dispatch the Kanban task for ``round_num`` (idempotent per campaign/round)."""
    camp = store.get_campaign(campaign_id, db_path=db_path)
    if not camp:
        raise KeyError(f"Campaign {campaign_id} not found.")
    full_camp = store.get_latest_campaign(camp["project_id"], db_path=db_path) or camp
    project = store.get_project_detail(camp["project_id"], attempts_limit=20, db_path=db_path)

    board = camp["board"] or KANBAN_BOARD
    ensure_kanban_board(board)
    kanban_db, _, kanban_db_connect, _ = _kanban_modules()

    prompt = build_round_prompt(project, full_camp, round_num)
    idem_key = f"pf:{project['id']}:c{campaign_id}:r{round_num}"
    phase = (full_camp.get("phase") or "direct").strip().lower()
    role = _select_research_role(project, full_camp, round_num) if phase == "research" else phase
    use_secondary_model = (
        phase == "research"
        and role in ("referee", "challenger", "portfolio_audit")
        and bool(camp.get("referee_model"))
    )
    if role == "referee":
        title = f"[Referee] {project['title']} — Round {round_num}/{camp['max_rounds']}"
    elif role == "portfolio_audit":
        title = f"[Portfolio Audit] {project['title']} — Round {round_num}/{camp['max_rounds']}"
    elif role == "challenger":
        title = f"[Challenger] {project['title']} — Round {round_num}/{camp['max_rounds']}"
    elif phase == "research":
        title = f"[Research] {project['title']} — Round {round_num}/{camp['max_rounds']}"
    elif phase == "formalize":
        title = f"[Formalize] {project['title']} — Round {round_num}/{camp['max_rounds']}"
    else:
        title = f"[Proof] {project['title']} — Round {round_num}/{camp['max_rounds']}"

    kwargs: dict[str, Any] = {
        "title": title,
        "body": prompt,
        "assignee": camp["assignee"] or _active_profile_name(),
        "created_by": "proof-finder",
        "board": board,
        "skills": ["proof-finder:proof-worker"],
        "idempotency_key": idem_key,
        "max_runtime_seconds": 5400,
        "max_retries": 1,
    }
    if use_secondary_model:
        kwargs["model_override"] = camp["referee_model"]
        if camp.get("referee_provider"):
            kwargs["provider_override"] = camp["referee_provider"]
        if camp.get("referee_effort"):
            kwargs["reasoning_effort"] = camp["referee_effort"]
    else:
        if camp.get("model_override"):
            kwargs["model_override"] = camp["model_override"]
            if camp.get("provider_override"):
                kwargs["provider_override"] = camp["provider_override"]
        if camp.get("reasoning_effort"):
            kwargs["reasoning_effort"] = camp["reasoning_effort"]

    conn = kanban_db_connect.connect(board=board)
    try:
        task_id = kanban_db.create_task(conn, **kwargs)
    finally:
        conn.close()

    closed_now = int((project.get("lemma_counts") or {}).get("closed") or 0)
    frontier_now = compute_frontier_signature(project, phase=phase)
    rnd = store.record_campaign_round(
        campaign_id=campaign_id,
        project_id=project["id"],
        round_num=round_num,
        kanban_task_id=task_id,
        lemmas_closed_before=closed_now,
        frontier_before=frontier_now,
        status="queued",
        db_path=db_path,
    )
    emit_event("campaign.round_started", {"project_id": project["id"], "campaign_id": campaign_id, "round_num": round_num, "task_id": task_id})
    if nudge:
        _nudge_dispatcher_async(board)
    return rnd


def _inspect_kanban_task(task_id: str, board: str = KANBAN_BOARD) -> dict[str, Any]:
    if not task_id:
        return {"exists": False}
    try:
        kanban_db, _, kanban_db_connect, _ = _kanban_modules()
        conn = kanban_db_connect.connect(board=board)
        try:
            task = kanban_db.get_task(conn, task_id)
            if not task:
                return {"exists": False, "task_id": task_id}
            runs = kanban_db.list_runs(conn, task_id)
            latest_run = runs[-1] if runs else None
            return {
                "exists": True,
                "task_id": task.id,
                "title": getattr(task, "title", "") or "",
                "status": task.status,
                "assignee": task.assignee,
                "result": task.result or "",
                "model_override": task.model_override or "",
                "provider_override": task.provider_override or "",
                "reasoning_effort": task.reasoning_effort or "",
                "run_id": latest_run.id if latest_run else None,
                "run_status": latest_run.status if latest_run else "",
                "worker_pid": latest_run.worker_pid if latest_run else None,
                "started_at": latest_run.started_at if latest_run else None,
                "ended_at": latest_run.ended_at if latest_run else None,
                "last_heartbeat_at": latest_run.last_heartbeat_at if latest_run else None,
                "summary": (latest_run.summary or "") if latest_run else "",
                "error": (latest_run.error or "") if latest_run else "",
            }
        finally:
            conn.close()
    except Exception as exc:
        return {"exists": False, "task_id": task_id, "error": str(exc)}


_SESSION_RE = re.compile(r"(?m)^Session:\s*(\S+)\s*$")
_TASK_SESSION_CACHE: dict[str, str] = {}


def _read_worker_log_head(task_id: str, *, max_bytes: int = 8192, board: str = KANBAN_BOARD) -> str:
    if not task_id:
        return ""
    try:
        kanban_db, _, _, _ = _kanban_modules()
    except Exception:
        return ""
    limit = max(1, int(max_bytes))
    path_fn = getattr(kanban_db, "worker_log_path", None)
    if callable(path_fn):
        try:
            log_path = path_fn(task_id, board=board)
            if log_path is not None:
                p = Path(log_path)
                if p.is_file():
                    with p.open("rb") as f:
                        return f.read(limit).decode("utf-8-sig", errors="replace")
        except Exception:
            pass
    try:
        return kanban_db.read_worker_log(task_id, tail_bytes=None, board=board) or ""
    except TypeError:
        try:
            return kanban_db.read_worker_log(task_id, tail_bytes=limit, board=board) or ""
        except Exception:
            return ""
    except Exception:
        return ""


def _resolve_task_session_id(task_id: str, board: str = KANBAN_BOARD) -> str:
    if not task_id:
        return ""
    cached = _TASK_SESSION_CACHE.get(task_id)
    if cached:
        return cached
    log_head = _read_worker_log_head(task_id, max_bytes=8192, board=board)
    sid = _parse_session_id_from_log(log_head)
    if not sid:
        try:
            kanban_db, _, _, _ = _kanban_modules()
            log_tail = kanban_db.read_worker_log(task_id, tail_bytes=4096, board=board) or ""
        except Exception:
            log_tail = ""
        sid = _parse_session_id_from_log(log_tail)
    if sid:
        _TASK_SESSION_CACHE[task_id] = sid
    return sid


def compute_campaign_usage(
    camp: dict[str, Any],
    *,
    state_db_path: Optional[Path] = None,
) -> dict[str, Any]:
    """Sum real cost and token usage across every orchestrator + subagent session in a campaign."""
    empty = {
        "total_cost_usd": 0.0,
        "input_tokens": 0,
        "output_tokens": 0,
        "total_tokens": 0,
        "session_count": 0,
        "by_round": {},
    }
    rounds = camp.get("rounds") or []
    if not rounds:
        return empty
    board = camp.get("board") or KANBAN_BOARD
    sid_to_round: dict[str, int] = {}
    for r in rounds:
        tid = str(r.get("kanban_task_id") or "")
        sid = _resolve_task_session_id(tid, board=board)
        if sid:
            sid_to_round[sid] = int(r["round_num"])
    if not sid_to_round:
        return empty
    sdb = state_db_path or _state_db_path()
    if not sdb or not sdb.exists():
        return empty

    try:
        con = sqlite3.connect(f"file:{sdb.as_posix()}?mode=ro", uri=True, timeout=1.5)
        con.row_factory = sqlite3.Row
    except Exception:
        return empty

    try:
        sids = list(sid_to_round.keys())
        ph = ",".join("?" for _ in sids)
        rows = con.execute(
            f"SELECT id, parent_session_id, input_tokens, output_tokens, cache_read_tokens, "
            f"estimated_cost_usd, actual_cost_usd FROM sessions "
            f"WHERE id IN ({ph}) OR parent_session_id IN ({ph})",
            sids + sids,
        ).fetchall()

        total_cost = 0.0
        total_in = 0
        total_out = 0
        by_round: dict[str, dict[str, Any]] = {}
        seen: set[str] = set()
        for sr in rows:
            if sr["id"] in seen:
                continue
            seen.add(sr["id"])
            cost = sr["actual_cost_usd"] if sr["actual_cost_usd"] is not None else (sr["estimated_cost_usd"] or 0.0)
            in_tok = int(sr["input_tokens"] or 0) + int(sr["cache_read_tokens"] or 0)
            out_tok = int(sr["output_tokens"] or 0)
            total_cost += float(cost)
            total_in += in_tok
            total_out += out_tok
            rnum = sid_to_round.get(sr["id"]) or sid_to_round.get(sr["parent_session_id"] or "")
            if rnum is not None:
                rk = str(rnum)
                slot = by_round.setdefault(rk, {"cost_usd": 0.0, "tokens": 0, "sessions": 0})
                slot["cost_usd"] = round(slot["cost_usd"] + float(cost), 4)
                slot["tokens"] += in_tok + out_tok
                slot["sessions"] += 1

        return {
            "total_cost_usd": round(total_cost, 4),
            "input_tokens": total_in,
            "output_tokens": total_out,
            "total_tokens": total_in + total_out,
            "session_count": len(seen),
            "by_round": by_round,
        }
    except Exception as exc:
        logger.debug("compute_campaign_usage failed: %s", exc)
        return empty
    finally:
        con.close()


def _check_auto_pause_guards(
    camp: dict[str, Any],
    usage: dict[str, Any],
) -> Optional[str]:
    """Return a human-readable pause reason if spend cap or frontier plateau tripped."""
    max_cost = float(camp.get("max_cost_usd") or 0.0)
    total_cost = float(usage.get("total_cost_usd") or 0.0)
    if max_cost > 0.0 and total_cost >= max_cost:
        return f"Auto-paused: spend ${total_cost:.2f} reached the ${max_cost:.2f} budget cap."

    plateau_n = int(camp.get("plateau_rounds") if camp.get("plateau_rounds") is not None else 2)
    if plateau_n > 0:
        streak = compute_frontier_stall_streak(camp.get("rounds") or [])
        if streak >= plateau_n:
            plural = "round" if plateau_n == 1 else "consecutive rounds"
            return (
                f"Auto-paused: frontier unchanged for {plateau_n} {plural} "
                "(open leaf targets did not close or narrow — side lemmas alone do not reset plateau)."
            )
    return None


COMPARATOR_MAX_ERROR_RETRIES = 2


def comparator_retry_stop_reason(project: dict[str, Any]) -> Optional[str]:
    """Return a pause reason when re-running ``lake comparator`` on the same solution cannot help.

    ``reconcile_campaign`` auto-starts the comparator whenever every lemma is closed and no run is
    in flight. Without this check, a finished ``rejected`` run is immediately restarted on the
    unchanged solution on the next reconcile (every UI poll / Kanban hook), forever, and each run
    can take hours. Only verifications started after the most recent lemma change count, so
    proving or re-submitting any lemma re-arms the automatic comparator.
    """
    lemmas = project.get("lemmas") or []
    last_change = max((float(lem.get("updated_at") or 0.0) for lem in lemmas), default=0.0)
    current = [
        v
        for v in (project.get("verifications") or [])
        if float(v.get("started_at") or 0.0) >= last_change and v.get("status") != "running"
    ]
    rejected = [v for v in current if v.get("status") == "rejected"]
    if rejected:
        vid = max(int(v.get("id") or 0) for v in rejected)
        return (
            f"Auto-paused: lake comparator rejected the current solution (verification #{vid}). "
            "Re-verifying the unchanged solution cannot pass; fix the reported problem, re-submit the "
            "affected lemma, then continue the campaign."
        )
    errors = [v for v in current if v.get("status") == "error"]
    if len(errors) >= COMPARATOR_MAX_ERROR_RETRIES:
        return (
            f"Auto-paused: lake comparator errored {len(errors)} times on the current solution "
            "(timeout or crash). Check the comparator log, then run proof_verify manually."
        )
    return None


def _state_db_path() -> Optional[Path]:
    """Locate the active Hermes profile's state.db (read-only telemetry source)."""
    env_home = (os.environ.get("HERMES_HOME") or "").strip()
    if env_home:
        p = Path(env_home) / "state.db"
        if p.exists():
            return p
    env_db = (os.environ.get("PROOF_FINDER_DB_PATH") or "").strip()
    if env_db:
        candidate = Path(env_db).parent.parent.parent / "state.db"
        if candidate.exists():
            return candidate
    try:
        from hermes_cli.config import get_hermes_home

        p = Path(get_hermes_home()) / "state.db"
        if p.exists():
            return p
    except Exception:
        pass
    return None


def _parse_session_id_from_log(log_text: str) -> str:
    if not log_text:
        return ""
    m = _SESSION_RE.search(log_text)
    return m.group(1).strip() if m else ""


def _parse_json_safe(raw: Any) -> Any:
    if not raw or not isinstance(raw, str):
        return None
    try:
        return json.loads(raw)
    except Exception:
        return None


def _short_file(rel_path: str) -> str:
    if not rel_path:
        return ""
    p = rel_path.replace("\\", "/")
    return p.rsplit("/", 1)[-1]


def _summarize_tool_result(tool_name: str, raw_content: str) -> Optional[dict[str, Any]]:
    """Turn a raw tool output JSON into a crisp, human-readable activity item."""
    name = (tool_name or "").strip()
    data = _parse_json_safe(raw_content)

    if name == "proof_submit_lemma" and isinstance(data, dict):
        lem = data.get("lemma") or {}
        lname = str(lem.get("name") or data.get("lemma_name") or "lemma")
        if data.get("accepted"):
            return {
                "kind": "proved",
                "target": lname,
                "summary": f"Proved {lname}",
                "detail": "lake build + #print axioms passed (0 sorry)",
                "tone": "good",
                "proved_lemma": lname,
            }
        err = str(data.get("error") or data.get("stage") or "rejected")[:140]
        return {
            "kind": "submit_rejected",
            "target": lname,
            "summary": f"Submission rejected for {lname}",
            "detail": err,
            "tone": "bad",
        }

    if name == "proof_decompose" and isinstance(data, dict):
        subs = data.get("sublemmas") or []
        names = [str(s.get("name") or "") for s in subs if isinstance(s, dict) and s.get("name")]
        if data.get("decomposed"):
            preview = ", ".join(names[:4]) + ("…" if len(names) > 4 else "")
            return {
                "kind": "decomposed",
                "target": names[0] if names else "",
                "summary": f"Decomposed into {len(names)} sublemmas",
                "detail": preview,
                "tone": "warn",
            }
        return {
            "kind": "decompose_error",
            "target": "",
            "summary": "Decomposition rejected",
            "detail": str(data.get("error") or "")[:140],
            "tone": "bad",
        }

    if name == "lean_check" and isinstance(data, dict):
        rel = str(data.get("rel_path") or "")
        fname = _short_file(rel) or "Lean file"
        errs = int(data.get("error_count") or 0)
        sorries = int(data.get("sorry_count") or 0)
        if data.get("ok"):
            return {
                "kind": "lean_check",
                "target": rel,
                "summary": f"Lean check clean: {fname}",
                "detail": "0 errors, 0 sorry",
                "tone": "good",
            }
        if errs == 0 and sorries > 0:
            return {
                "kind": "lean_check",
                "target": rel,
                "summary": f"Compiling {fname} ({sorries} sorry left)",
                "detail": "Type-checks cleanly with remaining proof holes",
                "tone": "warn",
            }
        diags = data.get("diagnostics") or []
        first_err = ""
        for d in diags:
            if isinstance(d, dict) and int(d.get("severity") or 0) == 1:
                first_err = str(d.get("message") or "").splitlines()[0][:130]
                break
        return {
            "kind": "lean_check",
            "target": rel,
            "summary": f"Lean check: {fname} ({errs} {'error' if errs == 1 else 'errors'})",
            "detail": first_err,
            "tone": "bad",
        }

    if name == "lean_search" and isinstance(data, dict):
        q = str(data.get("query") or "")
        hits = data.get("results") or []
        return {
            "kind": "search",
            "target": "",
            "summary": f"Searched Mathlib: {q[:60]}" if q else "Searched Mathlib",
            "detail": f"{len(hits)} matches",
            "tone": "info",
        }

    if name == "math_python" and isinstance(data, dict):
        ok = bool(data.get("ok"))
        timed_out = bool(data.get("timed_out"))
        ms = int(data.get("elapsed_ms") or 0)
        first_line = str(data.get("stdout") or data.get("stderr") or "").strip().splitlines()
        preview = first_line[0][:120] if first_line else ""
        if ok:
            summary, tone = f"Python math experiment ({ms}ms)", "info"
        elif timed_out:
            secs = max(1, round(ms / 1000))
            summary, tone = f"Python experiment timed out ({secs}s)", "warn"
        else:
            summary, tone = "Python math experiment error", "bad"
        return {
            "kind": "python",
            "target": "",
            "summary": summary,
            "detail": preview,
            "tone": tone,
        }

    if name == "lean_goal" and isinstance(data, dict):
        rel = str(data.get("rel_path") or "")
        return {
            "kind": "lean_goal",
            "target": rel,
            "summary": f"Inspected tactic goal in {_short_file(rel) or 'Lean'}",
            "detail": "",
            "tone": "info",
        }

    if name == "proof_record_attempt" and isinstance(data, dict):
        att = data.get("attempt") or {}
        lid = str(att.get("lemma_id") or "")
        lname = lid.split(":", 1)[-1] if ":" in lid else lid
        outcome = str(att.get("outcome") or "note")
        strat = str(att.get("strategy") or "")[:110]
        return {
            "kind": "attempt",
            "target": lname,
            "summary": f"Logged {outcome} note on {lname or 'lemma'}",
            "detail": strat,
            "tone": "good" if outcome == "proved" else "warn",
        }

    if name == "proof_write_manuscript" and isinstance(data, dict):
        ms = data.get("manuscript") or {}
        title = str(ms.get("title") or "manuscript")[:70]
        ver = int(ms.get("version") or 1)
        st = str(ms.get("status") or "under_review")
        return {
            "kind": "manuscript",
            "target": "",
            "summary": f"Saved manuscript v{ver}: {title}",
            "detail": f"status={st}",
            "tone": "info",
        }

    if name == "proof_review_manuscript" and isinstance(data, dict):
        ms = data.get("manuscript") or {}
        mid = ms.get("id")
        verdict = str(ms.get("status") or "reviewed")
        return {
            "kind": "referee",
            "target": "",
            "summary": f"Referee verdict on manuscript #{mid}: {verdict}",
            "detail": str(ms.get("referee_report") or "")[:110],
            "tone": "good" if verdict == "approved" else "warn",
        }

    if name == "proof_compile_blueprint" and isinstance(data, dict):
        ok = bool(data.get("compiled"))
        nmod = int(data.get("modules_registered") or len(data.get("built_modules") or []))
        return {
            "kind": "decomposed",
            "target": "",
            "summary": f"Compiled {nmod}-module Lean blueprint" if ok else "Blueprint skeleton build failed",
            "detail": f"{data.get('edges_added', 0)} edges" if ok else str(data.get("error") or "")[:110],
            "tone": "good" if ok else "bad",
        }

    if name == "proof_verify" and isinstance(data, dict):
        v = data.get("verification") or {}
        st = str(v.get("status") or data.get("status") or "running")
        return {
            "kind": "verify",
            "target": "",
            "summary": f"Comparator verification: {st}",
            "detail": str(v.get("mode") or ""),
            "tone": "good" if st == "passed" else ("bad" if st in ("failed", "error") else "warn"),
        }

    if name == "delegate_task":
        return {
            "kind": "delegate",
            "target": "",
            "summary": "Dispatched parallel subagent workers",
            "detail": "",
            "tone": "info",
        }

    if name == "proof_status":
        return {
            "kind": "status",
            "target": "",
            "summary": "Read proof DAG and ledger state",
            "detail": "",
            "tone": "info",
        }

    if name == "kanban_complete":
        return {
            "kind": "round",
            "target": "",
            "summary": "Completed round",
            "detail": "",
            "tone": "good",
        }

    if name == "kanban_block":
        return {
            "kind": "round",
            "target": "",
            "summary": "Marked round blocked",
            "detail": "",
            "tone": "warn",
        }

    if name in ("tool_describe", "skill_view", "kanban_show", "kanban_comment", "kanban_update"):
        return None  # hide internal plumbing chatter

    if name == "execute_code" and isinstance(data, dict) and data.get("status") == "error":
        return None  # hide sandbox guard noise

    if name:
        return {
            "kind": "tool",
            "target": "",
            "summary": f"Tool: {name}",
            "detail": "",
            "tone": "info",
        }
    return None


def _summarize_pending_tool_calls(raw_tool_calls: Any) -> Optional[dict[str, Any]]:
    """Inspect an assistant's latest in-flight tool_calls JSON to show what a worker is doing right now."""
    calls = _parse_json_safe(raw_tool_calls) if isinstance(raw_tool_calls, str) else raw_tool_calls
    if not isinstance(calls, list) or not calls:
        return None
    last = calls[-1] if isinstance(calls[-1], dict) else {}
    fn = last.get("function") if isinstance(last.get("function"), dict) else last
    name = str(fn.get("name") or "").strip()
    args = _parse_json_safe(fn.get("arguments")) if isinstance(fn.get("arguments"), str) else fn.get("arguments")
    args = args if isinstance(args, dict) else {}
    if name == "lean_check":
        rel = str(args.get("rel_path") or "")
        return {"action": f"Checking {_short_file(rel) or 'Lean code'} in LSP…", "target": rel}
    if name == "proof_submit_lemma":
        lem = str(args.get("lemma") or "")
        return {"action": f"Running lake build & axiom gate on {lem or 'lemma'}…", "target": lem}
    if name == "proof_decompose":
        par = str(args.get("parent_lemma") or "")
        return {"action": f"Decomposing {par or 'lemma'} into sublemmas…", "target": par}
    if name == "delegate_task":
        tasks = args.get("tasks") or []
        n = len(tasks) if isinstance(tasks, list) else 1
        return {"action": f"Running {n} parallel proof workers…", "target": ""}
    if name == "lean_search":
        q = str(args.get("query") or "")
        return {"action": f"Searching Mathlib for '{q[:50]}'…", "target": ""}
    if name == "math_python":
        return {"action": "Running sandboxed Python math experiment…", "target": ""}
    if name == "proof_write_manuscript":
        return {"action": f"Drafting proof manuscript: {str(args.get('title') or '')[:50]}…", "target": ""}
    if name == "proof_review_manuscript":
        return {"action": f"Refereeing manuscript #{args.get('manuscript_id', '')}…", "target": ""}
    if name == "proof_compile_blueprint":
        mods = args.get("modules") or []
        return {"action": f"Compiling {len(mods) if isinstance(mods, list) else 0}-module Lean blueprint…", "target": ""}
    if name == "proof_verify":
        return {"action": "Running lake comparator verification…", "target": ""}
    if name:
        return {"action": f"Running {name}…", "target": ""}
    return None


def read_live_activity(
    project_id: str,
    *,
    session_id: str = "",
    log_text: str = "",
    round_finished: bool = False,
    max_events: int = 40,
    db_path: Optional[Path] = None,
    state_db_path: Optional[Path] = None,
) -> dict[str, Any]:
    """Read live orchestrator + parallel subagent activity from Hermes state.db (read-only)."""
    sid = session_id.strip() or _parse_session_id_from_log(log_text)
    empty = {
        "session_id": sid,
        "orchestrator": None,
        "workers": [],
        "active_workers": 0,
        "total_workers": 0,
        "active_targets": [],
        "last_activity_at": None,
        "current_summary": "",
        "events": [],
    }
    if not sid:
        return empty
    sdb = state_db_path or _state_db_path()
    if not sdb or not sdb.exists():
        return empty

    try:
        con = sqlite3.connect(f"file:{sdb.as_posix()}?mode=ro", uri=True, timeout=1.5)
        con.row_factory = sqlite3.Row
    except Exception:
        return empty

    try:
        orch = con.execute(
            "SELECT id, model, message_count, tool_call_count, started_at, ended_at, last_activity_at "
            "FROM sessions WHERE id = ?",
            (sid,),
        ).fetchone()
        if not orch:
            return empty

        children = con.execute(
            "SELECT id, title, model, message_count, tool_call_count, started_at, ended_at, last_activity_at "
            "FROM sessions WHERE parent_session_id = ? ORDER BY started_at ASC",
            (sid,),
        ).fetchall()

        sessions_meta: list[tuple[str, str, sqlite3.Row]] = [("Orchestrator", "orchestrator", orch)]
        for idx, ch in enumerate(children, start=1):
            sessions_meta.append((f"Worker {idx}", "worker", ch))

        all_ids = [row["id"] for _, _, row in sessions_meta]
        placeholders = ",".join("?" for _ in all_ids)
        msgs = con.execute(
            f"SELECT id, session_id, role, tool_name, tool_calls, content, timestamp "
            f"FROM messages WHERE session_id IN ({placeholders}) ORDER BY id ASC",
            all_ids,
        ).fetchall()

        msgs_by_sid: dict[str, list[sqlite3.Row]] = {s: [] for s in all_ids}
        for m in msgs:
            msgs_by_sid.setdefault(m["session_id"], []).append(m)

        workers_out: list[dict[str, Any]] = []
        events: list[dict[str, Any]] = []
        active_targets: list[str] = []
        latest_ts: Optional[float] = None

        log_exited = "[kanban-worker-exit]" in (log_text or "")
        for label, role_kind, srow in sessions_meta:
            s_id = srow["id"]
            s_msgs = msgs_by_sid.get(s_id, [])
            called_kanban_terminal = any(
                m["role"] == "tool" and (m["tool_name"] or "") in ("kanban_complete", "kanban_block")
                for m in s_msgs
            )
            # Kanban CLI -q orchestrators exit rc=0 without setting ended_at in state.db;
            # treat the round/orchestrator as done once the round finished, log exited, or kanban_complete ran.
            is_running = (
                srow["ended_at"] is None
                and not round_finished
                and not (role_kind == "orchestrator" and (log_exited or called_kanban_terminal))
            )
            target = ""
            latest_action = "Starting up…" if is_running else "Finished"
            latest_tone = "warn" if is_running else "good"
            proved_lemmas: list[str] = []
            last_msg_ts: Optional[float] = srow["last_activity_at"] or srow["started_at"]

            for m in s_msgs:
                ts = m["timestamp"]
                if isinstance(ts, (int, float)):
                    if last_msg_ts is None or ts > last_msg_ts:
                        last_msg_ts = float(ts)
                m_role = m["role"]
                if m_role == "assistant" and m["tool_calls"]:
                    pending = _summarize_pending_tool_calls(m["tool_calls"])
                    if pending:
                        latest_action = pending["action"]
                        if pending["target"]:
                            target = pending["target"]
                elif m_role == "tool":
                    ev = _summarize_tool_result(m["tool_name"] or "", m["content"] or "")
                    if ev:
                        if ev.get("target"):
                            target = ev["target"]
                        if ev.get("proved_lemma") and ev["proved_lemma"] not in proved_lemmas:
                            proved_lemmas.append(ev["proved_lemma"])
                        latest_action = ev["summary"]
                        if ev.get("detail"):
                            latest_action = f"{ev['summary']} ({ev['detail'][:60]})"
                        latest_tone = ev["tone"]
                        events.append(
                            {
                                "ts": float(ts) if isinstance(ts, (int, float)) else 0.0,
                                "actor": label,
                                "role": role_kind,
                                "session_id": s_id,
                                "kind": ev["kind"],
                                "target": ev.get("target") or "",
                                "summary": ev["summary"],
                                "detail": ev.get("detail") or "",
                                "tone": ev["tone"],
                            }
                        )

            if is_running and s_msgs and s_msgs[-1]["role"] == "tool":
                # Tool just finished and the model is reasoning on the result.
                latest_action = f"Thinking after: {latest_action}"

            if not is_running and proved_lemmas:
                latest_action = f"Proved {', '.join(proved_lemmas)}"
                latest_tone = "good"

            if last_msg_ts is not None and (latest_ts is None or last_msg_ts > latest_ts):
                latest_ts = last_msg_ts

            if is_running and target:
                clean_t = _short_file(target)
                if clean_t and clean_t not in active_targets:
                    active_targets.append(clean_t)
                if target not in active_targets:
                    active_targets.append(target)

            workers_out.append(
                {
                    "session_id": s_id,
                    "label": label,
                    "role": role_kind,
                    "status": "running" if is_running else "done",
                    "model": srow["model"] or "",
                    "target": _short_file(target) if "/" in target else target,
                    "target_raw": target,
                    "latest_action": latest_action,
                    "tone": latest_tone if not is_running else ("good" if proved_lemmas else latest_tone),
                    "tool_calls": int(srow["tool_call_count"] or 0),
                    "message_count": int(srow["message_count"] or 0),
                    "started_at": srow["started_at"],
                    "ended_at": srow["ended_at"],
                    "last_activity_at": last_msg_ts,
                    "proved_lemmas": proved_lemmas,
                }
            )

        events.sort(key=lambda e: e["ts"], reverse=True)
        events = events[:max_events]

        sub_workers = [w for w in workers_out if w["role"] == "worker"]
        active_sub = [w for w in sub_workers if w["status"] == "running"]
        orch_entry = workers_out[0] if workers_out else None

        # Build a concise human-readable headline for the top mission banner.
        parts: list[str] = []
        if active_sub:
            parts.append(f"{len(active_sub)}/{len(sub_workers)} parallel workers active")
            for w in active_sub[:2]:
                tgt = f" ({w['target']})" if w["target"] else ""
                parts.append(f"{w['label']}{tgt}: {w['latest_action'][:70]}")
        elif orch_entry and orch_entry["status"] == "running":
            parts.append(f"Orchestrator: {orch_entry['latest_action'][:90]}")
        elif events:
            parts.append(f"Latest: {events[0]['actor']} — {events[0]['summary']}")

        return {
            "session_id": sid,
            "orchestrator": orch_entry,
            "workers": workers_out,
            "active_workers": len(active_sub),
            "total_workers": len(sub_workers),
            "active_targets": active_targets,
            "last_activity_at": latest_ts,
            "current_summary": " · ".join(parts),
            "events": events,
        }
    except Exception as exc:
        logger.debug("read_live_activity failed for %s: %s", project_id, exc)
        return empty
    finally:
        con.close()


def read_live_campaign_log(
    project_id: str,
    *,
    tail_bytes: int = 16384,
    db_path: Optional[Path] = None,
    state_db_path: Optional[Path] = None,
) -> dict[str, Any]:
    """Return live Kanban worker stdout/stderr log tail + structured per-worker activity telemetry."""
    camp = store.get_latest_campaign(project_id, db_path=db_path)
    if not camp or not camp.get("rounds"):
        return {"has_campaign": False, "task_id": "", "content": "", "live": None, "activity": None}
    latest = camp["rounds"][-1]
    task_id = latest.get("kanban_task_id") or ""
    board = camp.get("board") or KANBAN_BOARD
    live = _inspect_kanban_task(task_id, board=board)
    content = ""
    try:
        kanban_db, _, _, _ = _kanban_modules()
        content = kanban_db.read_worker_log(task_id, tail_bytes=tail_bytes, board=board) or ""
    except Exception:
        content = ""
    session_id = _resolve_task_session_id(task_id, board=board) if task_id else ""
    round_is_finished = (
        camp.get("status") != "running"
        or latest.get("status") not in ("queued", "running")
    )
    activity = read_live_activity(
        project_id,
        session_id=session_id,
        log_text=content,
        round_finished=round_is_finished,
        db_path=db_path,
        state_db_path=state_db_path,
    )
    return {
        "has_campaign": True,
        "campaign_id": camp["id"],
        "campaign_status": camp["status"],
        "round_num": latest["round_num"],
        "max_rounds": camp["max_rounds"],
        "task_id": task_id,
        "board": board,
        "live": live,
        "content": content,
        "activity": activity,
    }


def reconcile_campaign(
    project_id: str,
    *,
    auto_advance: bool = True,
    db_path: Optional[Path] = None,
    state_db_path: Optional[Path] = None,
) -> Optional[dict[str, Any]]:
    """Sync live Kanban status into SQLite and idempotently advance to Round k+1 when ready."""
    with _RECONCILE_LOCK:
        camp = store.get_latest_campaign(project_id, db_path=db_path)
        if not camp:
            return None
        try:
            lean_project.reconcile_running_verification(project_id, db_path=db_path)
        except Exception:
            pass
        proj = store.get_project_detail(project_id, attempts_limit=5, db_path=db_path)
        board = camp.get("board") or KANBAN_BOARD
        rounds = camp.get("rounds") or []
        latest = rounds[-1] if rounds else None
        live = _inspect_kanban_task(latest["kanban_task_id"], board=board) if latest else None

        # 1. Sync latest round state from Kanban.
        if latest and live and live.get("exists"):
            k_status = str(live.get("status") or "")
            mapped = latest["status"]
            finished = False
            if k_status in ("ready", "todo", "triage"):
                mapped = "queued"
            elif k_status == "running":
                mapped = "running"
            elif k_status in ("done", "completed"):
                mapped = "completed"
                finished = True
            elif k_status in ("blocked", "failed", "cancelled", "archived"):
                mapped = "blocked"
                finished = True

            summary = str(live.get("summary") or live.get("result") or live.get("error") or latest.get("summary") or "").strip()
            closed_after = int((proj.get("lemma_counts") or {}).get("closed") or 0)
            frontier_after = compute_frontier_signature(proj, phase=camp.get("phase") or "direct")
            if (
                mapped != latest["status"]
                or (summary and summary != latest.get("summary"))
                or closed_after != latest.get("lemmas_closed_after")
                or frontier_after != (latest.get("frontier_after") or "")
            ):
                store.update_campaign_round(
                    latest["id"],
                    status=mapped,
                    summary=summary[:1200],
                    lemmas_closed_after=closed_after,
                    frontier_after=frontier_after,
                    finished=finished and latest.get("finished_at") is None,
                    db_path=db_path,
                )
                latest["status"] = mapped
                latest["summary"] = summary[:1200]
                latest["lemmas_closed_after"] = closed_after
                latest["frontier_after"] = frontier_after

        # 2. Check terminal project outcomes or auto-advance running campaign.
        if camp["status"] == "running":
            if proj["status"] == "verified":
                store.update_campaign(camp["id"], status="verified", finished=True, db_path=db_path)
                emit_event("campaign.finished", {"project_id": project_id, "campaign_id": camp["id"], "status": "verified"})
            elif proj["status"] == "disproved":
                store.update_campaign(camp["id"], status="disproved", finished=True, db_path=db_path)
                emit_event("campaign.finished", {"project_id": project_id, "campaign_id": camp["id"], "status": "disproved"})
            else:
                counts = proj.get("lemma_counts") or {}
                all_closed = counts.get("total", 0) > 0 and counts.get("closed", 0) == counts.get("total", 0)
                if all_closed:
                    running_v = store.get_running_verification(project_id, db_path=db_path)
                    if not running_v:
                        stop_reason = comparator_retry_stop_reason(proj)
                        if stop_reason:
                            store.update_campaign(camp["id"], status="paused", last_error=stop_reason, db_path=db_path)
                            emit_event(
                                "campaign.paused",
                                {"project_id": project_id, "campaign_id": camp["id"], "reason": stop_reason},
                            )
                        else:
                            try:
                                lean_project.start_comparator(project_id=project_id, mode="plain", wait_seconds=0, db_path=db_path)
                            except Exception as exc:
                                logger.warning("Auto-comparator start failed for %s: %s", project_id, exc)
                elif auto_advance and latest and latest["status"] in ("completed", "blocked"):
                    if camp["current_round"] >= camp["max_rounds"]:
                        store.update_campaign(camp["id"], status="exhausted", finished=True, db_path=db_path)
                        emit_event("campaign.finished", {"project_id": project_id, "campaign_id": camp["id"], "status": "exhausted"})
                    else:
                        usage_now = compute_campaign_usage(camp, state_db_path=state_db_path)
                        pause_reason = _check_auto_pause_guards(camp, usage_now)
                        # Symbiotic bidirectional escalation: if Phase B (formalize) hits a frontier
                        # plateau (NOT spend cap) while an approved manuscript exists, bounce the exact
                        # Lean obstruction back to Phase A (research) while preserving all proved modules!
                        if (
                            pause_reason
                            and "frontier unchanged" in pause_reason
                            and (camp.get("phase") or "").strip().lower() == "formalize"
                        ):
                            approved_ms = next(
                                (m for m in (proj.get("manuscripts") or []) if m.get("status") == "approved"),
                                None,
                            )
                            if approved_ms:
                                open_l = [
                                    lem
                                    for lem in (proj.get("lemmas") or [])
                                    if lem.get("status") not in ("proved", "verified", "disproved")
                                ]
                                leaf_lines = [
                                    f"- `{lem['name']}` ({lem['module_path']}, {lem.get('attempts_count', 0)} tries): "
                                    f"{(lem.get('last_error') or lem.get('statement') or '')[:180]}"
                                    for lem in open_l[:8]
                                ]
                                report = (
                                    "Automated Lean Formalization Escalation: Phase B stalled with an unchanged "
                                    "Lean frontier. All already-proved Lean modules remain preserved in the workspace; "
                                    "repair the mathematical bridge or reformulate these stalled targets around Mathlib:\n"
                                    + ("\n".join(leaf_lines) or "- (no open leaf detail)")
                                )
                                store.review_manuscript(
                                    project_id=project_id,
                                    manuscript_id=approved_ms["id"],
                                    verdict="needs_revision",
                                    referee_report=report,
                                    referee_model="lean-compiler",
                                    db_path=db_path,
                                )
                                store.update_campaign(camp["id"], phase="research", last_error="", db_path=db_path)
                                emit_event(
                                    "manuscript.reviewed",
                                    {
                                        "project_id": project_id,
                                        "manuscript_id": approved_ms["id"],
                                        "status": "needs_revision",
                                        "escalated_from_lean": True,
                                    },
                                )
                                pause_reason = None

                        if pause_reason:
                            store.update_campaign(camp["id"], status="paused", last_error=pause_reason, db_path=db_path)
                            emit_event(
                                "campaign.paused",
                                {"project_id": project_id, "campaign_id": camp["id"], "reason": pause_reason},
                            )
                        else:
                            try:
                                dispatch_round(camp["id"], camp["current_round"] + 1, db_path=db_path, nudge=True)
                            except Exception as exc:
                                store.update_campaign(camp["id"], status="error", last_error=str(exc), finished=True, db_path=db_path)

        refreshed = store.get_latest_campaign(project_id, db_path=db_path)
        if refreshed:
            r_list = refreshed.get("rounds") or []
            latest_tid = r_list[-1]["kanban_task_id"] if r_list else ""
            refreshed["live"] = _inspect_kanban_task(latest_tid, board=board) if latest_tid else None
            log_head = ""
            if latest_tid:
                try:
                    kanban_db, _, _, _ = _kanban_modules()
                    log_head = kanban_db.read_worker_log(latest_tid, tail_bytes=2048, board=board) or ""
                except Exception:
                    log_head = ""
            session_id = _resolve_task_session_id(latest_tid, board=board) if latest_tid else ""
            round_is_finished = (
                refreshed.get("status") != "running"
                or bool(r_list and r_list[-1].get("status") not in ("queued", "running"))
            )
            refreshed["activity"] = read_live_activity(
                project_id,
                session_id=session_id,
                log_text=log_head,
                round_finished=round_is_finished,
                max_events=25,
                db_path=db_path,
                state_db_path=state_db_path,
            )
            refreshed["usage"] = compute_campaign_usage(refreshed, state_db_path=state_db_path)
            refreshed["frontier_stall_streak"] = compute_frontier_stall_streak(r_list)
        return refreshed


def start_campaign(
    project_id: str,
    *,
    max_rounds: int = 5,
    workers_per_round: int = 3,
    max_cost_usd: float = 0.0,
    plateau_rounds: int = 2,
    model_override: str = "",
    provider_override: str = "",
    reasoning_effort: str = "",
    phase: str = "direct",
    referee_model: str = "",
    referee_provider: str = "",
    referee_effort: str = "",
    blind: bool = False,
    falsification_track: bool = True,
    hint: str = "",
    db_path: Optional[Path] = None,
) -> dict[str, Any]:
    """Start a fresh multi-round autonomous Kanban campaign for ``project_id``."""
    with _RECONCILE_LOCK:
        pause_campaign(project_id, db_path=db_path, quiet=True)
        camp = store.create_campaign(
            project_id=project_id,
            board=KANBAN_BOARD,
            assignee=_active_profile_name(),
            model_override=model_override,
            provider_override=provider_override,
            reasoning_effort=reasoning_effort,
            phase=phase,
            referee_model=referee_model,
            referee_provider=referee_provider,
            referee_effort=referee_effort,
            blind=blind,
            falsification_track=falsification_track,
            max_rounds=max_rounds,
            workers_per_round=workers_per_round,
            max_cost_usd=max_cost_usd,
            plateau_rounds=plateau_rounds,
            initial_hint=hint,
            db_path=db_path,
        )
        try:
            dispatch_round(camp["id"], 1, db_path=db_path, nudge=True)
        except Exception as exc:
            store.update_campaign(camp["id"], status="error", last_error=str(exc), finished=True, db_path=db_path)
            raise
        emit_event("campaign.started", {"project_id": project_id, "campaign_id": camp["id"]})
        return reconcile_campaign(project_id, auto_advance=False, db_path=db_path) or camp


def pause_campaign(project_id: str, *, db_path: Optional[Path] = None, quiet: bool = False) -> Optional[dict[str, Any]]:
    """Pause the project's active campaign and terminate/archive any in-flight Kanban round task."""
    with _RECONCILE_LOCK:
        camp = store.get_latest_campaign(project_id, db_path=db_path)
        if not camp:
            return None
        board = camp.get("board") or KANBAN_BOARD
        rounds = camp.get("rounds") or []
        if camp["status"] == "running":
            store.update_campaign(camp["id"], status="paused", db_path=db_path)
        for r in rounds:
            if r["status"] in ("queued", "running") and r.get("kanban_task_id"):
                try:
                    kanban_db, _, kanban_db_connect, _ = _kanban_modules()
                    conn = kanban_db_connect.connect(board=board)
                    try:
                        kanban_db.reclaim_task(conn, r["kanban_task_id"], reason="Paused from Proof Finder")
                        kanban_db.archive_task(conn, r["kanban_task_id"])
                    finally:
                        conn.close()
                except Exception as exc:
                    logger.debug("pause_campaign cleanup for %s: %s", r["kanban_task_id"], exc)
                store.update_campaign_round(r["id"], status="cancelled", finished=True, db_path=db_path)
        if not quiet:
            emit_event("campaign.paused", {"project_id": project_id, "campaign_id": camp["id"]})
        return store.get_latest_campaign(project_id, db_path=db_path)


def continue_campaign(
    project_id: str,
    *,
    add_rounds: int = 3,
    workers_per_round: Optional[int] = None,
    max_cost_usd: Optional[float] = None,
    plateau_rounds: Optional[int] = None,
    phase: Optional[str] = None,
    referee_model: Optional[str] = None,
    referee_provider: Optional[str] = None,
    referee_effort: Optional[str] = None,
    hint: str = "",
    model_override: Optional[str] = None,
    provider_override: Optional[str] = None,
    reasoning_effort: Optional[str] = None,
    db_path: Optional[Path] = None,
) -> dict[str, Any]:
    """Resume a paused/exhausted campaign (or start one if none exists) and dispatch the next round."""
    with _RECONCILE_LOCK:
        camp = store.get_latest_campaign(project_id, db_path=db_path)
        if not camp:
            return start_campaign(
                project_id,
                max_rounds=max(1, add_rounds),
                workers_per_round=workers_per_round or 3,
                max_cost_usd=max_cost_usd or 0.0,
                plateau_rounds=plateau_rounds if plateau_rounds is not None else 2,
                phase=phase or "direct",
                referee_model=referee_model or "",
                referee_provider=referee_provider or "",
                referee_effort=referee_effort or "",
                model_override=model_override or "",
                provider_override=provider_override or "",
                reasoning_effort=reasoning_effort or "",
                hint=hint,
                db_path=db_path,
            )
        proj = store.get_project(project_id, db_path=db_path)
        if camp["status"] in ("verified", "disproved") or (
            proj and proj.get("status") in ("verified", "disproved")
        ):
            return reconcile_campaign(project_id, auto_advance=False, db_path=db_path) or camp
        if camp["status"] == "running":
            if hint.strip():
                add_campaign_hint(project_id, hint, db_path=db_path)
            return reconcile_campaign(project_id, auto_advance=True, db_path=db_path) or camp

        prev_status = camp["status"]
        prev_max_rounds = camp["max_rounds"]
        prev_finished = camp.get("finished_at") is not None
        next_round = camp["current_round"] + 1
        next_max = max(camp["max_rounds"], next_round + max(0, int(add_rounds) - 1))
        store.update_campaign(
            camp["id"],
            status="running",
            max_rounds=next_max,
            workers_per_round=workers_per_round,
            max_cost_usd=max_cost_usd,
            plateau_rounds=plateau_rounds,
            phase=phase,
            referee_model=referee_model,
            referee_provider=referee_provider,
            referee_effort=referee_effort,
            model_override=model_override,
            provider_override=provider_override,
            reasoning_effort=reasoning_effort,
            add_hint=hint,
            last_error="",
            db_path=db_path,
        )
        try:
            dispatch_round(camp["id"], next_round, db_path=db_path, nudge=True)
        except Exception as exc:
            store.update_campaign(
                camp["id"],
                status=prev_status,
                max_rounds=prev_max_rounds,
                last_error=f"Failed to dispatch round {next_round}: {exc}",
                finished=prev_finished,
                db_path=db_path,
            )
            raise
        emit_event("campaign.started", {"project_id": project_id, "campaign_id": camp["id"]})
        return reconcile_campaign(project_id, auto_advance=False, db_path=db_path) or camp


def add_campaign_hint(project_id: str, hint: str, *, db_path: Optional[Path] = None) -> dict[str, Any]:
    """Record a user steering hint for the campaign and post it onto any active Kanban task."""
    clean = (hint or "").strip()
    if not clean:
        raise ValueError("Hint must be non-empty.")
    camp = store.get_latest_campaign(project_id, db_path=db_path)
    if not camp:
        raise KeyError(f"No campaign exists yet for project {project_id!r}.")
    store.update_campaign(camp["id"], add_hint=clean, db_path=db_path)
    rounds = camp.get("rounds") or []
    if rounds and rounds[-1]["status"] in ("queued", "running") and rounds[-1].get("kanban_task_id"):
        try:
            kanban_db, _, kanban_db_connect, _ = _kanban_modules()
            conn = kanban_db_connect.connect(board=camp.get("board") or KANBAN_BOARD)
            try:
                kanban_db.add_comment(conn, rounds[-1]["kanban_task_id"], author="user", body=f"[Proof Finder hint] {clean}")
            finally:
                conn.close()
        except Exception as exc:
            logger.debug("Could not mirror hint to kanban comment: %s", exc)
    emit_event("campaign.hint_added", {"project_id": project_id, "campaign_id": camp["id"]})
    return store.get_latest_campaign(project_id, db_path=db_path) or camp


def remove_campaign_hint(
    project_id: str,
    index: Optional[int] = None,
    *,
    clear_all: bool = False,
    db_path: Optional[Path] = None,
) -> dict[str, Any]:
    """Remove a single user steering hint by index, or clear all hints on the latest campaign."""
    camp = store.get_latest_campaign(project_id, db_path=db_path)
    if not camp:
        raise KeyError(f"No campaign exists yet for project {project_id!r}.")
    if clear_all or index is None:
        store.update_campaign(camp["id"], clear_hints=True, db_path=db_path)
    else:
        store.update_campaign(camp["id"], remove_hint_index=int(index), db_path=db_path)
    emit_event("campaign.hint_removed", {"project_id": project_id, "campaign_id": camp["id"]})
    return store.get_latest_campaign(project_id, db_path=db_path) or camp


def update_campaign_config(
    project_id: str,
    *,
    workers_per_round: Optional[int] = None,
    max_rounds: Optional[int] = None,
    max_cost_usd: Optional[float] = None,
    plateau_rounds: Optional[int] = None,
    blind: Optional[bool] = None,
    falsification_track: Optional[bool] = None,
    phase: Optional[str] = None,
    model_override: Optional[str] = None,
    provider_override: Optional[str] = None,
    reasoning_effort: Optional[str] = None,
    referee_model: Optional[str] = None,
    referee_provider: Optional[str] = None,
    referee_effort: Optional[str] = None,
    db_path: Optional[Path] = None,
) -> dict[str, Any]:
    """Update parallelism, round budget, spend cap, plateau guard, blind mode, disproof track, phase, and models live."""
    camp = store.get_latest_campaign(project_id, db_path=db_path)
    if not camp:
        raise KeyError(f"No campaign exists yet for project {project_id!r}.")
    next_max = max_rounds
    if next_max is not None:
        next_max = max(int(camp["current_round"]), min(int(next_max), 200))
    next_workers = max(1, min(int(workers_per_round), 10)) if workers_per_round is not None else None
    updated = store.update_campaign(
        camp["id"],
        workers_per_round=next_workers,
        max_rounds=next_max,
        max_cost_usd=max_cost_usd,
        plateau_rounds=plateau_rounds,
        blind=blind,
        falsification_track=falsification_track,
        phase=phase,
        model_override=model_override,
        provider_override=provider_override,
        reasoning_effort=reasoning_effort,
        referee_model=referee_model,
        referee_provider=referee_provider,
        referee_effort=referee_effort,
        db_path=db_path,
    )
    rounds = camp.get("rounds") or []
    if rounds and rounds[-1]["status"] in ("queued", "running") and rounds[-1].get("kanban_task_id"):
        try:
            kanban_db, _, kanban_db_connect, _ = _kanban_modules()
            conn = kanban_db_connect.connect(board=camp.get("board") or KANBAN_BOARD)
            try:
                kanban_db.add_comment(
                    conn,
                    rounds[-1]["kanban_task_id"],
                    author="user",
                    body=(
                        f"[Proof Finder config] Parallelism updated: workers_per_round={updated['workers_per_round']}, "
                        f"max_rounds={updated['max_rounds']}. Use up to {updated['workers_per_round']} parallel subagents in your next wave."
                    ),
                )
            finally:
                conn.close()
        except Exception as exc:
            logger.debug("Could not mirror config update to kanban comment: %s", exc)
    emit_event("campaign.updated", {"project_id": project_id, "campaign_id": camp["id"]})
    return reconcile_campaign(project_id, auto_advance=False, db_path=db_path) or updated


def spawn_extra_worker(
    project_id: str,
    *,
    target_lemma: str = "",
    strategy: str = "",
    db_path: Optional[Path] = None,
) -> dict[str, Any]:
    """Immediately spawn an extra independent parallel Kanban leaf-worker on board ``proof-finder``."""
    project = store.get_project_detail(project_id, attempts_limit=15, db_path=db_path)
    camp = store.get_latest_campaign(project_id, db_path=db_path)
    board = (camp.get("board") if camp else None) or KANBAN_BOARD
    ensure_kanban_board(board)

    lemmas = project.get("lemmas") or []
    chosen = None
    if target_lemma.strip():
        for lem in lemmas:
            if lem["name"] == target_lemma.strip() or lem["id"] == target_lemma.strip():
                chosen = lem
                break
    if chosen is None:
        # Pick the deepest open/working non-root leaf first.
        candidates = [lem for lem in lemmas if lem["status"] not in ("proved", "verified", "disproved") and not lem.get("is_root")]
        if not candidates:
            candidates = [lem for lem in lemmas if lem["status"] not in ("proved", "verified", "disproved")]
        chosen = candidates[-1] if candidates else None
    if chosen is None:
        raise ValueError("All lemmas in this project are already closed.")

    hints = (camp.get("user_hints") if camp else None) or []
    prompt_lines = [
        f"# Parallel Proof Worker — {chosen['name']}",
        "",
        f"Project: `{project['id']}` — **{project['title']}**",
        f"Target lemma: `{chosen['name']}` (`{chosen['module_path']}`)",
        "",
        "## Rules",
        "- Load ONLY skill `proof-finder:proof-worker`.",
        "- Use ONLY `proof_*` and `lean_*` tools for all Lean 4 / Mathlib work (never `terminal`, never `execute_code`).",
        "- Start by calling `proof_status` to inspect the latest proved lemmas and dead ends so you do NOT duplicate already-proved work or repeat failed approaches.",
        "- Attack this leaf with a **fresh, divergent mathematical strategy** (check `lean_search` for Mathlib tools, test ideas via `lean_check` on a unique scratch file like `src/ScratchExtra.lean` to avoid colliding with other workers, decompose further with `proof_decompose` if helpful, and promote via `proof_submit_lemma` once `error_count == 0` and `sorry_count == 0`).",
        "- Always record what worked or failed via `proof_record_attempt` so sibling workers learn from your run.",
    ]
    if camp and camp.get("blind"):
        prompt_lines.append(
            "- **BLIND MODE (ENFORCED):** Web search, URL fetching, and browser/network access are hard-blocked. Reason strictly from `Challenge.lean`, local Mathlib, proved project lemmas, and `math_python`."
        )
    if strategy.strip():
        prompt_lines.extend(["", "## User strategy / focus", strategy.strip()])
    if hints:
        prompt_lines.extend(["", "## Campaign steering notes"])
        for h in hints[-5:]:
            prompt_lines.append(f"- {h.get('text', '')}")

    kanban_db, _, kanban_db_connect, _ = _kanban_modules()
    kwargs: dict[str, Any] = {
        "title": f"[Worker] {chosen['name']} ({project['id']})",
        "body": "\n".join(prompt_lines),
        "assignee": (camp.get("assignee") if camp else None) or _active_profile_name(),
        "created_by": "proof-finder",
        "board": board,
        "skills": ["proof-finder:proof-worker"],
        "max_runtime_seconds": 1800,
    }
    if camp and camp.get("model_override"):
        kwargs["model_override"] = camp["model_override"]
        if camp.get("provider_override"):
            kwargs["provider_override"] = camp["provider_override"]
    if camp and camp.get("reasoning_effort"):
        kwargs["reasoning_effort"] = camp["reasoning_effort"]

    conn = kanban_db_connect.connect(board=board)
    try:
        task_id = kanban_db.create_task(conn, **kwargs)
    finally:
        conn.close()

    _nudge_dispatcher_async(board=board)
    emit_event("campaign.worker_spawned", {"project_id": project_id, "task_id": task_id, "lemma": chosen["name"]})
    return {"task_id": task_id, "lemma": chosen["name"], "board": board}


_BLIND_NETWORK_RE = re.compile(
    r"(?:https?://|\b(?:curl|wget|invoke-webrequest|invoke-restmethod|iwr|irm|web_search|web_extract|urllib|requests|httpx|http\.client|arxiv\.org|github\.com)\b)",
    re.IGNORECASE,
)
_EXTRA_WORKER_TITLE_RE = re.compile(r"^\[Worker\]\s+.+\(([a-z0-9][a-z0-9_-]{0,63})\)\s*$")


def _is_blind_campaign_task(kanban_task_id: str, db_path: Optional[Path] = None) -> bool:
    """Return True iff *kanban_task_id* belongs to a proof-finder campaign with blind=True."""
    tid = (kanban_task_id or "").strip()
    if not tid:
        return False
    try:
        found = store.find_campaign_by_kanban_task(tid, db_path=db_path)
        if found:
            camp, _ = found
            return bool(camp.get("blind"))
    except Exception:
        return False
    # Also handle extra parallel workers spawned via spawn_extra_worker() on the proof-finder board.
    try:
        kanban_db, _, kanban_db_connect, _ = _kanban_modules()
        conn = kanban_db_connect.connect(board=KANBAN_BOARD)
        try:
            task = kanban_db.get_task(conn, tid)
        finally:
            conn.close()
        if task:
            title = str(getattr(task, "title", "") or "")
            m = _EXTRA_WORKER_TITLE_RE.match(title)
            if m:
                camp = store.get_latest_campaign(m.group(1), db_path=db_path)
                if camp:
                    return bool(camp.get("blind"))
    except Exception:
        pass
    return False


_PHASE_A_WAVE_LOCK = threading.Lock()
_PHASE_A_DELEGATE_WAVES: dict[str, int] = {}


def check_blind_tool_gate(
    tool_name: str = "",
    args: Optional[dict[str, Any]] = None,
    *,
    kanban_task_id: Optional[str] = None,
    db_path: Optional[Path] = None,
    **kwargs: Any,
) -> Optional[dict[str, str]]:
    """``pre_tool_call`` hook enforcing campaign safety & budget gates.

    1. **Blind mode gate:** hard-blocks web/browser/network tools when ``blind=True``.
    2. **Phase A 1-wave ``delegate_task`` cap:** blocks a 2nd ``delegate_task(action='spawn')``
       wave inside the same Phase A cross-model round so orchestrators synthesize immediately
       instead of timing out at 60 minutes.

    Never affects interactive user sessions (no ``HERMES_KANBAN_TASK``) or Phase B formalization.
    """
    tname = (tool_name or "").strip().lower()
    if not tname:
        return None

    active_task = (
        kanban_task_id
        if kanban_task_id is not None
        else (os.environ.get("HERMES_KANBAN_TASK") or "")
    ).strip()
    if not active_task:
        return None

    # Gate 1: Phase A 1-wave delegate_task cap (read-only check; post_tool_call increments ONLY
    # after a successful spawn so template-validation errors never burn Wave 1).
    if tname == "delegate_task":
        action = str((args or {}).get("action") or "spawn").strip().lower()
        if action in ("", "spawn"):
            try:
                found = store.find_campaign_by_kanban_task(active_task, db_path=db_path)
            except Exception:
                found = None
            if found:
                camp, _ = found
                if (camp.get("phase") or "").strip().lower() == "research":
                    max_waves = 1 if (camp.get("referee_model") or "").strip() else 2
                    with _PHASE_A_WAVE_LOCK:
                        used = _PHASE_A_DELEGATE_WAVES.get(active_task, 0)
                    if used >= max_waves:
                        return {
                            "action": "block",
                            "message": (
                                f"BLOCKED (Proof Finder Phase A {max_waves}-wave cap): You already launched your "
                                "parallel `delegate_task` wave for this round. Do NOT spawn another wave — "
                                "synthesize your workers' persisted findings immediately via "
                                "`proof_write_manuscript` (or `proof_review_manuscript`) and call "
                                "`kanban_complete` now."
                            ),
                        }
        return None

    # Gate 2: Blind mode network/web hard block.
    is_web_tool = tname in ("web_search", "web_extract") or tname.startswith(("web_", "browser_"))
    is_net_shell = False
    if not is_web_tool and tname in ("terminal", "execute_code") and isinstance(args, dict):
        blob = str(args.get("command") or args.get("code") or "")
        if blob and _BLIND_NETWORK_RE.search(blob):
            is_net_shell = True
    if not is_web_tool and not is_net_shell:
        return None

    if not _is_blind_campaign_task(active_task, db_path=db_path):
        return None

    return {
        "action": "block",
        "message": (
            f"BLOCKED (Proof Finder blind mode): `{tool_name}` is disabled while blind mode is enabled on this "
            "campaign. Reason strictly from `Challenge.lean`, local Mathlib (`lean_search`), proved project "
            "lemmas (`proof_status`), and sandboxed `math_python`."
        ),
    }


def record_post_tool_call(
    tool_name: str = "",
    args: Optional[dict[str, Any]] = None,
    result: Any = None,
    *,
    status: Optional[str] = None,
    kanban_task_id: Optional[str] = None,
    db_path: Optional[Path] = None,
    **kwargs: Any,
) -> None:
    """``post_tool_call`` hook: count a Phase A ``delegate_task`` wave ONLY when it succeeded."""
    if (tool_name or "").strip().lower() != "delegate_task":
        return
    action = str((args or {}).get("action") or "spawn").strip().lower()
    if action not in ("", "spawn"):
        return
    if status is not None and str(status).strip().lower() != "ok":
        return
    # Never burn Wave 1 if delegate_task rejected the call (e.g. unexpanded '{T_2}' placeholder).
    if isinstance(result, dict):
        if result.get("error"):
            return
    elif isinstance(result, str):
        raw = result.strip()
        if raw.startswith("{"):
            try:
                parsed = json.loads(raw)
                if isinstance(parsed, dict) and parsed.get("error"):
                    return
            except Exception:
                pass
        if "BLOCKED (Proof Finder Phase A" in raw:
            return
    active_task = (
        kanban_task_id
        if kanban_task_id is not None
        else (os.environ.get("HERMES_KANBAN_TASK") or "")
    ).strip()
    if not active_task:
        return
    try:
        found = store.find_campaign_by_kanban_task(active_task, db_path=db_path)
    except Exception:
        found = None
    if not found:
        return
    camp, _ = found
    if (camp.get("phase") or "").strip().lower() != "research":
        return
    with _PHASE_A_WAVE_LOCK:
        _PHASE_A_DELEGATE_WAVES[active_task] = _PHASE_A_DELEGATE_WAVES.get(active_task, 0) + 1


def on_kanban_task_finished(*, task_id: str = "", board: str = "", **kwargs: Any) -> None:
    """Lifecycle hook for ``kanban_task_completed`` and ``kanban_task_blocked``."""
    if board and board != KANBAN_BOARD:
        return
    try:
        found = store.find_campaign_by_kanban_task(task_id)
        if not found:
            return
        camp, _ = found
        reconcile_campaign(camp["project_id"], auto_advance=True)
    except Exception as exc:
        logger.warning("proof-finder kanban completion hook error for %s: %s", task_id, exc)
