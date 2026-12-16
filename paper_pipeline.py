"""Phase C adversarial paper-building pipeline for verified Proof Finder projects.

Orchestrates a bounded cross-model loop on top of the existing Kanban board:
  1. Author Draft (Primary model) -> writes human-interpretable LaTeX ``paper.tex`` +
     ``README.md``, compiles ``paper.pdf`` via tectonic, renders page PNGs.
  2. Adversarial Paper Referee (Cross-model) -> audits ``paper.tex`` and rendered PNGs
     directly against ``Challenge.lean``, ``src/``, and live literature using a 6-point
     rigor checklist; writes ``REFEREE_REPORT.md`` and ``referee_verdict.json``.
  3. Author Revision (up to ``max_revisions`` passes) -> resolves every blocking issue,
     recompiles ``paper.pdf``, re-renders pages, and returns to Referee until ``approved``.

Supports ``start_with_referee=True`` to jump straight into an adversarial cross-model audit
of an existing ``<workspace>/paper/paper.tex`` draft.
"""

from __future__ import annotations

import base64
import json
import logging
import os
import re
import threading
import time
from pathlib import Path
from typing import Any, Optional

from . import campaigns, store
from .events import emit_event
from .runner import LeanRunner, load_runner_config

logger = logging.getLogger(__name__)

_ACTIVE_PAPER_STATUSES = frozenset({"authoring", "refereeing", "revising"})
_PAPER_RECONCILE_LOCK = threading.RLock()


def _load_paper_settings() -> dict[str, str]:
    """Read optional Phase C paper settings from Hermes plugin config or environment."""
    settings: dict[str, Any] = {}
    try:
        from hermes_cli.config import load_config

        cfg = load_config() or {}
        entries = (cfg.get("plugins") or {}).get("entries") or {}
        pf = entries.get("proof-finder") or {}
        if isinstance(pf, dict) and isinstance(pf.get("settings"), dict):
            settings = pf["settings"]
    except Exception:
        pass

    author_name = str(
        os.environ.get("PROOF_FINDER_PAPER_AUTHOR")
        or settings.get("paper_author_name")
        or "Hermes Agent"
    ).strip() or "Hermes Agent"
    author_affiliation = str(
        os.environ.get("PROOF_FINDER_PAPER_AFFILIATION")
        if os.environ.get("PROOF_FINDER_PAPER_AFFILIATION") is not None
        else settings.get("paper_author_affiliation") or ""
    ).strip()
    referee_model = str(
        os.environ.get("PROOF_FINDER_PAPER_REFEREE_MODEL")
        or settings.get("paper_referee_model")
        or ""
    ).strip()
    referee_provider = str(
        os.environ.get("PROOF_FINDER_PAPER_REFEREE_PROVIDER")
        or settings.get("paper_referee_provider")
        or ""
    ).strip()
    return {
        "paper_author_name": author_name,
        "paper_author_affiliation": author_affiliation,
        "paper_referee_model": referee_model,
        "paper_referee_provider": referee_provider,
    }


def _build_latex_preamble(author_name: str, author_affiliation: str = "") -> str:
    """Build a clean amsart LaTeX preamble using the configured author and optional affiliation."""
    affil_line = (
        f"  {{\\centering\\normalfont\\normalsize\\textit{{{author_affiliation}}}\\par}}%\n"
        if author_affiliation
        else ""
    )
    return (
        "\\documentclass[11pt,reqno]{amsart}\n"
        "\\usepackage[margin=0.95in,top=0.85in,bottom=0.95in]{geometry}\n"
        "\\usepackage{amsmath,amssymb,amsthm,mathtools}\n"
        "\\usepackage{microtype}\n"
        "\\emergencystretch=1.8em\n"
        "\\raggedbottom\n"
        "\\usepackage{graphicx,float,booktabs,array,enumitem,tikz,xcolor}\n"
        "\\usetikzlibrary{arrows.meta,positioning,fit,backgrounds}\n"
        "\\usepackage[hidelinks]{hyperref}\n"
        "\\definecolor{accent}{RGB}{32,74,135}\n"
        "\\definecolor{softbg}{RGB}{246,248,252}\n"
        "\\definecolor{softborder}{RGB}{185,198,220}\n"
        f"\\author{{{author_name}}}\n"
        "\\date{}\n"
        "\\makeatletter\n"
        "\\let\\orig@setauthors\\@setauthors\n"
        "\\def\\@setauthors{%\n"
        "  \\orig@setauthors\n"
        "  \\par\\vspace{5pt}%\n"
        f"{affil_line}"
        "  \\vspace{3pt}%\n"
        "  {\\centering\\normalfont\\footnotesize <Date>\\par}%\n"
        "}\n"
        "\\makeatother"
    )


def _format_pdf_author(author_name: str, author_affiliation: str = "") -> str:
    return f"{author_name} ({author_affiliation})" if author_affiliation else author_name


def _default_effort_for(model: str) -> str:
    """Default Gemini models to ``high`` to prevent long revision timeouts; other explicit models to ``xhigh``."""
    m = (model or "").strip().lower()
    if not m:
        return ""
    return "high" if "gemini" in m else "xhigh"


def _resolve_cross_models(
    project_id: str,
    *,
    author_model: str = "",
    author_provider: str = "",
    author_effort: str = "",
    referee_model: str = "",
    referee_provider: str = "",
    referee_effort: str = "",
    db_path: Optional[Path] = None,
) -> dict[str, str]:
    """Resolve Author & Referee models from explicit args, campaign config, or plugin settings.

    Leaves model/provider empty when unconfigured so Kanban inherits the active Hermes profile default.
    """
    camp = store.get_latest_campaign(project_id, db_path=db_path) or {}
    cfg = _load_paper_settings()

    a_mod = (author_model or camp.get("model_override") or "").strip()
    a_prov = (author_provider or camp.get("provider_override") or "").strip()
    a_eff = (author_effort or camp.get("reasoning_effort") or "").strip() or _default_effort_for(a_mod)

    r_mod = (referee_model or camp.get("referee_model") or cfg["paper_referee_model"] or "").strip()
    r_prov = (referee_provider or camp.get("referee_provider") or cfg["paper_referee_provider"] or "").strip()

    if not r_mod:
        r_mod = a_mod
        r_prov = r_prov or a_prov
    elif not r_prov and r_mod == a_mod:
        r_prov = a_prov

    r_eff = (referee_effort or camp.get("referee_effort") or "").strip() or _default_effort_for(r_mod)

    return {
        "author_model": a_mod,
        "author_provider": a_prov,
        "author_effort": a_eff,
        "referee_model": r_mod,
        "referee_provider": r_prov,
        "referee_effort": r_eff,
    }


def _collect_project_brief(
    project_id: str,
    runner: LeanRunner,
    *,
    companion_project_ids: Optional[list[str]] = None,
    db_path: Optional[Path] = None,
) -> dict[str, Any]:
    detail = store.get_project_detail(project_id, attempts_limit=10, db_path=db_path)
    ws = detail["workspace_path"].rstrip("/")
    paper_dir = f"{ws}/paper"
    camp = store.get_latest_campaign(project_id, db_path=db_path)
    verifs = detail.get("verifications") or []
    accepted = [v for v in verifs if v.get("status") == "accepted"]
    best_v = next((v for v in accepted if v.get("mode") == "paranoid"), accepted[0] if accepted else (verifs[0] if verifs else None))
    manuscripts = detail.get("manuscripts") or []
    approved_ms = next((m for m in manuscripts if m.get("status") == "approved"), manuscripts[0] if manuscripts else None)

    challenge_code = ""
    main_code = ""
    try:
        if runner.path_exists(f"{ws}/Challenge.lean"):
            challenge_code = runner.read_text(f"{ws}/Challenge.lean")
    except Exception:
        pass
    try:
        if runner.path_exists(f"{ws}/src/Main.lean"):
            main_code = runner.read_text(f"{ws}/src/Main.lean")
    except Exception:
        pass

    companions: list[dict[str, Any]] = []
    seen: set[str] = {project_id}
    for raw_cid in companion_project_ids or []:
        cid = str(raw_cid or "").strip()
        if not cid or cid in seen:
            continue
        seen.add(cid)
        c_detail = store.get_project_detail(cid, attempts_limit=0, db_path=db_path)
        c_ws = c_detail["workspace_path"].rstrip("/")
        c_verifs = c_detail.get("verifications") or []
        c_accepted = [v for v in c_verifs if v.get("status") == "accepted"]
        c_best_v = next(
            (v for v in c_accepted if v.get("mode") == "paranoid"),
            c_accepted[0] if c_accepted else (c_verifs[0] if c_verifs else None),
        )
        c_challenge = ""
        try:
            if runner.path_exists(f"{c_ws}/Challenge.lean"):
                c_challenge = runner.read_text(f"{c_ws}/Challenge.lean")
        except Exception:
            pass
        companions.append(
            {
                "project_id": cid,
                "title": c_detail.get("title") or cid,
                "workspace": c_ws,
                "status": c_detail.get("status") or "",
                "challenge_sha256": c_detail.get("challenge_sha256") or "",
                "theorem_names": c_detail.get("theorem_names") or [],
                "verification": c_best_v,
                "challenge_code": c_challenge,
            }
        )

    return {
        "project": detail,
        "workspace": ws,
        "paper_dir": paper_dir,
        "campaign": camp,
        "verification": best_v,
        "manuscript": approved_ms,
        "challenge_code": challenge_code,
        "main_code": main_code,
        "companions": companions,
    }


def _format_companion_workspaces_section(companions: list[dict[str, Any]], *, for_referee: bool = False) -> list[str]:
    if not companions:
        return []
    lines = [
        "",
        "## Companion Verified Workspaces (Multi-Workspace Paper)",
        (
            "This paper spans multiple verified Lean 4 workspaces. Audit EVERY companion workspace's "
            "`Challenge.lean`, verification receipt, and stated theorems against `paper.tex`:"
            if for_referee
            else "This paper spans multiple verified Lean 4 workspaces. Include accurate theorem statements, "
            "verification boundaries, and SHA-256 receipts for EVERY workspace below:"
        ),
    ]
    for comp in companions:
        v = comp.get("verification") or {}
        v_str = (
            f"mode=`{v.get('mode', '')}`, status=`{v.get('status', '')}`, kernels=`{v.get('kernels', [])}`"
            if v
            else "no recorded verification"
        )
        lines.extend(
            [
                f"### `{comp['project_id']}` — {comp['title']}",
                f"- Workspace: `{comp['workspace']}` (status: `{comp['status']}`)",
                f"- Challenge SHA-256: `{comp['challenge_sha256']}`",
                f"- Target theorems: `{comp['theorem_names']}`",
                f"- Verification: {v_str}",
            ]
        )
        code = (comp.get("challenge_code") or "").strip()
        if code:
            lines.extend(["```lean", code[:3000], "```"])
    return lines


def _wsl_hint_block(ws: str, paper_dir: str, runner: LeanRunner) -> str:
    if runner.mode == "wsl":
        distro = (runner.config.wsl_distro or "").strip()
        distro_flag = f"-d {distro} " if distro else ""
        distro_label = f" ({distro})" if distro else ""
        return (
            f"The Lean workspace lives inside WSL{distro_label} at `{ws}` (paper dir `{paper_dir}`).\n"
            f"Run shell commands inside WSL via:\n"
            f"`MSYS_NO_PATHCONV=1 wsl.exe {distro_flag}--exec bash -lc '...'`\n"
            "Compile LaTeX with `tectonic paper.tex` (fallback `\"$HOME/.local/bin/tectonic\"` or `pdflatex`), "
            "check metadata with `pdfinfo paper.pdf`, and render page PNGs with:\n"
            f"`mkdir -p {paper_dir}/pages && rm -f {paper_dir}/pages/*.png && pdftoppm -png -r 140 {paper_dir}/paper.pdf {paper_dir}/pages/page`.\n"
            "For `vision_analyze` on Windows, copy the rendered PNGs into a folder under `$TMPDIR` (converted with `wslpath`) "
            "and inspect key pages directly."
        )
    return (
        f"The Lean workspace lives at `{ws}` (paper dir `{paper_dir}`).\n"
        "Compile LaTeX with `tectonic paper.tex` (fallback `pdflatex`), inspect metadata with `pdfinfo paper.pdf`, "
        f"and render page PNGs with `mkdir -p {paper_dir}/pages && pdftoppm -png -r 140 {paper_dir}/paper.pdf {paper_dir}/pages/page`."
    )


def _build_author_prompt(
    brief: dict[str, Any],
    *,
    is_revision: bool,
    revision_round: int,
    notes: str = "",
    referee_report: str = "",
    runner: LeanRunner,
) -> str:
    proj = brief["project"]
    ws = brief["workspace"]
    paper_dir = brief["paper_dir"]
    verif = brief.get("verification") or {}
    ms = brief.get("manuscript") or {}
    paper_cfg = _load_paper_settings()
    author_name = paper_cfg["paper_author_name"]
    author_affiliation = paper_cfg["paper_author_affiliation"]
    pdf_author = _format_pdf_author(author_name, author_affiliation)
    author_instruction = (
        f"- Author line & PDF metadata MUST be **`{author_name}`**, affiliation ***{author_affiliation}***."
        if author_affiliation
        else f"- Author line & PDF metadata MUST be **`{author_name}`**."
    )

    mode_hdr = (
        f"# Phase C Paper Revision (Pass {revision_round}) — {proj['title']}"
        if is_revision
        else f"# Phase C Paper Authoring — {proj['title']}"
    )
    lines = [
        mode_hdr,
        "",
        f"Project ID: `{proj['id']}`",
        f"Paper directory: `{paper_dir}`",
        "",
        "## Goal",
        "Write (or revise) a **publication-grade, human-mathematician-interpretable LaTeX paper** "
        f"(`{paper_dir}/paper.tex` + compiled `{paper_dir}/paper.pdf`) and a GitHub-safe `{paper_dir}/README.md` "
        "ready for public release.",
        author_instruction,
        "- Focus on **conceptual interpretability for working mathematicians** — NOT translating Lean tactics into English.",
        "- Include full readable proofs of every load-bearing theorem, a crisp TikZ architecture diagram, clear tables, and exact verification provenance (hashes, kernels, axioms, Lean file/line counts).",
        "",
        "## Environment & Compilation",
        _wsl_hint_block(ws, paper_dir, runner),
        "",
        "## Standard LaTeX Preamble",
        "```latex",
        _build_latex_preamble(author_name, author_affiliation),
        "```",
        "",
        "## Strict Accuracy & Anti-Overclaim Standards",
        "1. **Literal fidelity to `Challenge.lean`:** Every claim attributed to the Lean proof in the Abstract and Theorem 1.1 MUST literally match `Challenge.lean`. Do NOT silently strengthen definitions (e.g., claiming full derivation algebra when Lean defines inner derivations) or claim an internal helper lemma is a top-level conjunct of `Challenge.lean`.",
        "2. **Explicit Lean vs. outside-Lean boundary:** Any supplementary table, multiplicity split, or companion calculation not proved inside `Challenge.lean` MUST be clearly labeled as outside the formal theorem.",
        "3. **Preempt specialist referee objections up front in §1:** Explicitly state scope limits (flat vs. curved space, zero topological index, generic vs. non-generic constructions, conditional hypotheses such as GRH, and whether the problem is a pre-existing open conjecture or a self-posed structural calculation).",
        "4. **Concise Abstract & Engaging Page 1 (Zero Compromises on Rigor):** Keep the Abstract tight (**100–150 words, <= 10 lines**, never >175 words) — state the gap, exact main theorem/result, verification bar, and headline scope limit in 3–4 crisp sentences; move secondary sub-lemmas, full literature delta tables, and lengthy caveats into Section 1 where they belong. Anchor a clean, high-impact **Page-1 Hero Visual** (`\\begin{figure}[H]` directly beneath the Abstract) when warranted — lead with ONE breathing, data- or math-driven figure (e.g., an exact spectrum, bound-comparison curve, geometric locus, or real empirical data/imagery); only split into multi-panel `(a)/(b)` layouts when every panel carries distinct quantitative or visual evidence, and **never** pad Page 1 with generic box-and-arrow 'proof pipeline / Lean steps' diagrams or decorative filler (if no quantitative/geometric visual fits naturally, use a compact Page-1 Main Result statement instead). Keep the exact same mathematical and verification rigor throughout.",
        "5. **Standard Mathematical Publishing Aesthetics:** Write like a journal paper (e.g., *Annals*, *JCTA*, *Combinatorica*, *IEEE TIT*), NOT an AI benchmark report:\n"
        "   - **Abstract hygiene:** Never put raw `arXiv:` IDs, DOIs, URLs, `\\cite{...}` keys, `Theorem~\\ref{...}` cross-references, source-paper conjecture/section numbers (e.g., `(arXiv:2610.xxxx, Conjecture 6.21)` or `(§6)`), CLI flags (`lake comparator --paranoid`, `plain mode`), module/line counts, or internal pipeline jargon (`frozen target theorem`, `frozen challenge`) in the Abstract. Name the authors and mathematical problem in plain prose; put exact citations (`\\cite[Conjecture~6.21]{...}`) in Section 1 and the bibliography, and put CLI/comparator/SHA-256 details in the Verification section.\n"
        "   - **Title & running head (`amsart` uppercasing trap):** `amsart` applies `\\MakeUppercase` to `\\title`, which silently turns lowercase math variables (`$k$`, `$n$`, `$q-1$`, `$\\mathfrak{h}_3^0$`) into uppercase (`$K$`, `$Q-1$`, `$\\mathfrak{H}_3^0$`). Always protect lowercase math symbols inside `\\title` (and running head) with `\\lowercase{...}` inside `\\texorpdfstring{...}{...}` (e.g., `\\texorpdfstring{$\\lowercase{q}-1$}{q-1}`), and verify the rendered Page-1 title visually.\n"
        "   - **No internal workflow leakage in main text or captions:** Keep prose headings natural (`Introduction`, `Preliminaries`, `Main Results`, `Formal Verification`) rather than meta-labels (`Scope limits and specialist remarks`, `The Five Pillars in Plain Terms`, `Frozen Comparator Target`). Never mention internal campaign rounds, wall-clock run hours, Proof Finder DB record IDs (`record #11`), `frozen labeling of Challenge.lean`, or script filenames (`make_hero.py`) in main theorems, section titles, or figure captions (keep provenance brief and factual in a single short remark at the end of the Verification section if appropriate).\n"
        "   - **Clean bibliography & typography:** Never write raw `arXiv:` strings inside running body prose when a `\\cite{...}` key exists; use `--` for number ranges and joint author names (`Reed--Solomon`, `Woo--Neumaier`), `---` for em-dashes, and `\\eqref` for equations.",
        f"6. **Zero TeX warnings & visual verification:** Fix all wide overfull/underfull `\\hbox` warnings (wrap `\\begin{{thebibliography}}` in `{{\\raggedright ...}}`), verify `pdfinfo` (`Author: {pdf_author}`), render PNGs with `pdftoppm`, and visually inspect key pages (especially Page 1, diagrams, and tables) via `vision_analyze`.",
        "7. **GitHub-safe `README.md`:** Avoid `\\operatorname{...}` (use `\\mathrm{...}`), avoid `\\,` inside GitHub inline math, and never put `$...$` inside Markdown link labels.",
        "",
        "## Verification Certificate",
        f"- Challenge SHA-256: `{verif.get('challenge_sha256') or proj.get('challenge_sha256', '')}`",
        f"- Solution SHA-256: `{verif.get('solution_sha256', '')}`",
        f"- Latest accepted verification: mode=`{verif.get('mode', '')}`, status=`{verif.get('status', '')}`, kernels=`{verif.get('kernels', [])}`",
    ]
    if ms:
        lines.extend([
            "",
            f"## Approved Research Manuscript (`MS #{ms.get('id')} v{ms.get('version')}` — {ms.get('title', '')})",
            (ms.get("body_markdown") or "")[:6000],
        ])
    if brief.get("challenge_code"):
        lines.extend([
            "",
            "## Frozen `Challenge.lean`",
            "```lean",
            brief["challenge_code"][:8000],
            "```",
        ])
    if brief.get("main_code"):
        lines.extend([
            "",
            "## Verified `src/Main.lean`",
            "```lean",
            brief["main_code"][:4000],
            "```",
        ])
    lines.extend(_format_companion_workspaces_section(brief.get("companions") or [], for_referee=False))
    if notes.strip():
        lines.extend(["", "## User Notes / Scope Guidance", notes.strip()])
    if is_revision and referee_report.strip():
        lines.extend([
            "",
            "## Incremental Revision Discipline (CRITICAL — DO NOT TIME OUT)",
            "- Do NOT spend 40+ minutes reading every Lean file before writing your first edit.",
            "- Work through blocking issues in small batches of 2–3: verify only the specific lines needed, patch `paper.tex` / `README.md` (and any broken unused Lean module if flagged), and run `tectonic paper.tex` after each batch so progress is persisted and clean on disk at every checkpoint.",
            "- Finish with a full `tectonic` check (zero wide overfull/underfull hboxes), `pdfinfo`, visual inspection of modified pages via `vision_analyze`, and a concise summary in `REVISION_NOTES.md`.",
            "",
            "## Adversarial Referee Report (YOU MUST RESOLVE EVERY BLOCKING ISSUE)",
            referee_report[:12000],
            "",
            f"Edit `{paper_dir}/paper.tex` and `{paper_dir}/README.md` to fix EVERY blocking issue above, "
            "recompile `paper.pdf` with zero wide overfull warnings, visually check the modified rendered pages, "
            f"and summarize every change made in `{paper_dir}/REVISION_NOTES.md`.",
        ])
    return "\n".join(lines)


def _build_referee_prompt(
    brief: dict[str, Any],
    *,
    revision_round: int,
    notes: str = "",
    runner: LeanRunner,
) -> str:
    proj = brief["project"]
    ws = brief["workspace"]
    paper_dir = brief["paper_dir"]
    verif = brief.get("verification") or {}
    paper_cfg = _load_paper_settings()
    pdf_author = _format_pdf_author(paper_cfg["paper_author_name"], paper_cfg["paper_author_affiliation"])

    lines = [
        f"# Phase C Adversarial Paper Referee (Audit #{revision_round + 1}) — {proj['title']}",
        "",
        f"Project ID: `{proj['id']}`",
        f"Paper directory: `{paper_dir}` (`paper.tex`, `paper.pdf`, optional `README.md`)",
        "",
        "## Your Role: Ruthless, Independent Mathematical & Formal-Verification Referee",
        "You are auditing a draft math paper before public release. "
        "Do NOT validate or flatter the draft. Actively hunt for overclaims, paper-vs-Lean mismatches, "
        "gaps in human-readable proofs, missing domain caveats, bad citations, and typesetting defects.",
        "",
        "## Environment",
        _wsl_hint_block(ws, paper_dir, runner),
        "",
        "## Mandatory 6-Point Adversarial Audit Checklist",
        f"Read `{paper_dir}/paper.tex`, `{ws}/Challenge.lean`, `{ws}/src/Main.lean`, and key `{ws}/src/Lemmas/*.lean` modules directly:",
        "1. **Statement fidelity vs. `Challenge.lean`:** Check EVERY claim in the Abstract and Theorem 1.1 line-by-line against `Challenge.lean`. Flag any silent strengthening (e.g., claiming full derivation algebra when Lean defines inner derivations, or citing internal helper lemmas as top-level conjuncts of `main_theorem`).",
        "2. **Lean-vs.-outside-Lean boundary:** Inspect the actual Lean proof modules (not just `Main.lean`!) to verify whether every table, multiplicity refinement, or companion computation in the paper was actually proved in Lean — any result proved outside Lean MUST be explicitly labeled as such.",
        "3. **Domain specialist objections:** Put on the hat of a skeptical top specialist in this field. Does §1 transparently state all load-bearing caveats up front (e.g., flat-space symbol vs. curved manifold, zero topological index, generic vs. non-generic algebraic completion, conditional assumptions like GRH, self-posed calculation vs. pre-existing open conjecture)?",
        "4. **Mathematical completeness & accuracy:** Check every proof step, sign, constant, and algebraic identity for human-mathematician completeness (run quick Python checks if any constant or equation looks subtle; flag any hand-waved step).",
        "5. **Citation & novelty hygiene:** Verify citations are real and accurate, and check that novelty claims do not overstate against prior literature — for any 'almost-all' or average-case asymptotic theorem, explicitly test whether Markov/timeout truncation of earlier expected-time bounds already implies the headline asymptotic.",
        f"6. **Build, Typesetting, Publishing Aesthetics, Page-1 Visuals, PDF & README gate:** Check that default `lake build` (not only `lake build Main`) succeeds on the shipped Lean tree so broken unused modules are caught; verify `README.md` reproduction commands use `lake comparator --paranoid` with no positional filename argument and have no GitHub math-rendering traps (`\\operatorname`, `\\,`, `$...$` inside hyphenated words or link labels); verify standard mathematical publishing aesthetics — flag raw `arXiv:` IDs, DOIs, `\\cite`/`\\ref` keys, source conjecture/section numbers (`Conjecture 6.21`, `§6`), CLI flags (`lake comparator --paranoid`), or internal pipeline jargon (`frozen target`, `record #11`, campaign round counts, script filenames) inside the Abstract, titles, theorem headers, or figure captions, and visually verify that `amsart`'s `\\MakeUppercase` has not corrupted lowercase math variables (`$k$`, `$q$`, `$\\mathfrak{{h}}`) in the rendered Page-1 title; verify Page 1 has a concise abstract (~100–150 words; flag >175-word wall-of-text abstracts) and an uncluttered, high-impact Page-1 visual when warranted (flag AI-sloppy box-and-arrow 'proof step' diagrams, forced `(a)/(b)` filler panels, or decorative clipart) with zero loss of rigor; re-run `tectonic paper.tex` and `pdfinfo paper.pdf` (zero wide overfull/underfull hboxes, `Author: {pdf_author}`, no leaked personal paths or unintended names); render page PNGs (`pdftoppm`) and inspect key pages (especially Page 1) with `vision_analyze`.",
    ]
    if revision_round >= 1:
        lines.extend([
            "",
            f"## Convergence Scope (Audit #{revision_round + 1} — Post-Revision Verification)",
            "This is a follow-up audit after an author revision pass (read `REVISION_NOTES.md` and `history/` if present). "
            "Focus on: (a) verifying every blocking issue from the prior audit was genuinely resolved, and "
            "(b) checking newly edited sections for newly introduced errors. "
            "Do NOT block release on new stylistic preferences, optional exposition improvements, or tangential open problems — "
            "only raise a blocking issue on pass #2+ if you find a genuine mathematical falsehood, a Lean-vs.-paper statement mismatch, "
            "a broken build/reproduction command, missing attribution of a directly applicable theorem, or a clear PDF/layout defect.",
        ])
    lines.extend([
        "",
        "## Verification Facts (Ground Truth)",
        f"- Challenge SHA-256: `{verif.get('challenge_sha256') or proj.get('challenge_sha256', '')}`",
        f"- Solution SHA-256: `{verif.get('solution_sha256', '')}`",
        f"- Accepted verification: mode=`{verif.get('mode', '')}`, status=`{verif.get('status', '')}`, kernels=`{verif.get('kernels', [])}`",
    ])
    lines.extend(_format_companion_workspaces_section(brief.get("companions") or [], for_referee=True))
    lines.extend([
        "",
        "## Required Output Files (MUST WRITE BOTH)",
        f"1. `{paper_dir}/REFEREE_REPORT.md` — structured report with sections: **What holds up**, **Blocking issues (must fix)**, **Minor polish**, and **Verdict (`APPROVED` or `REVISE`)**.",
        f"2. `{paper_dir}/referee_verdict.json` — valid JSON object with exact keys:",
        "```json",
        '{',
        '  "verdict": "approved" | "revise",',
        '  "blocking_issues": ["concise blocking issue 1", "..."],',
        '  "minor_notes": ["optional non-blocking polish note"],',
        '  "summary": "1-3 sentence executive verdict"',
        '}',
        "```",
        "Use `\"verdict\": \"approved\"` ONLY when `blocking_issues` is empty (`[]`) and you have zero reservations releasing this paper publicly.",
    ])
    if notes.strip():
        lines.extend(["", "## Additional Audit Focus from User", notes.strip()])
    return "\n".join(lines)


def _archive_referee_artifacts(runner: LeanRunner, paper_dir: str, tag: str) -> None:
    """Preserve prior REFEREE_REPORT.md / referee_verdict.json under history/ and clear stale verdict."""
    try:
        runner.run_bash(
            'mkdir -p "$1/history/$2" && '
            'for f in REFEREE_REPORT.md referee_verdict.json REVISION_NOTES.md; do '
            '  [ -f "$1/$f" ] && cp "$1/$f" "$1/history/$2/$f"; '
            'done; '
            'rm -f "$1/referee_verdict.json"',
            args=[paper_dir, tag],
            timeout=15,
        )
    except Exception as exc:
        logger.debug("Could not archive prior paper artifacts in %s: %s", paper_dir, exc)


def _dispatch_paper_task(
    run: dict[str, Any],
    *,
    title: str,
    body: str,
    model: str,
    provider: str,
    effort: str,
    idempotency_key: Optional[str] = None,
) -> str:
    kanban_db, _, kanban_db_connect, _ = campaigns._kanban_modules()
    board = run.get("board") or campaigns.KANBAN_BOARD
    kwargs: dict[str, Any] = {
        "title": title,
        "body": body,
        "assignee": run.get("assignee") or campaigns._active_profile_name(),
        "created_by": "proof-finder",
        "board": board,
        "max_runtime_seconds": 5400,
        "max_retries": 1,
    }
    if idempotency_key:
        kwargs["idempotency_key"] = idempotency_key
    if model:
        kwargs["model_override"] = model
        if provider:
            kwargs["provider_override"] = provider
    if effort:
        kwargs["reasoning_effort"] = effort

    conn = kanban_db_connect.connect(board=board)
    try:
        task_id = kanban_db.create_task(conn, **kwargs)
    finally:
        conn.close()
    campaigns._nudge_dispatcher_async(board=board)
    return task_id


def _extract_markdown_verdict(txt: str) -> str:
    """Extract an explicit APPROVED/REVISE verdict from REFEREE_REPORT.md, failing safe to 'revise'."""
    lines = txt.splitlines()
    verdicts: list[str] = []
    for idx, raw_line in enumerate(lines):
        line = raw_line.strip()
        if not line:
            continue
        low = line.lower()
        has_revise = bool(re.search(r"\brevise\b", low))

        # Single-line explicit verdict directly following a line-start Verdict label
        # (e.g. 'Verdict: APPROVED' or '**Verdict:** REVISE'), rejecting negated prose
        # such as 'Verdict: NOT APPROVED' and template lines mentioning both options.
        m = re.match(r"^[#>\s*_`-]*(?:final\s+)?verdict[\s*_`:=\u2013\u2014-]*(approved|revise)\b", low)
        if m and not (m.group(1) == "approved" and has_revise):
            verdicts.append(m.group(1))
            continue

        # Section heading form (e.g. '## Verdict (`APPROVED` or `REVISE`)' or '## 4. Verdict')
        # followed by an explicit verdict line (e.g. '**REVISE**').
        if re.match(r"^(?:#+\s*)?(?:\d+\.\s*)?(?:[*_`]*)(?:final\s+)?verdict\b", low):
            checked = 0
            for nxt in lines[idx + 1 :]:
                cand = nxt.strip()
                if not cand:
                    continue
                checked += 1
                cand_low = cand.lower()
                cand_rev = bool(re.search(r"\brevise\b", cand_low))
                m_next = re.match(r"^(?:[-*]\s*)?(?:[*_`]*)(approved|revise)\b", cand_low)
                if m_next and not (m_next.group(1) == "approved" and cand_rev):
                    verdicts.append(m_next.group(1))
                    break
                if checked >= 3 or cand.startswith("#"):
                    break

    return verdicts[-1] if verdicts else "revise"


def _parse_verdict_file(runner: LeanRunner, paper_dir: str) -> dict[str, Any]:
    vpath = f"{paper_dir}/referee_verdict.json"
    if runner.path_exists(vpath):
        raw = runner.read_text(vpath).strip()
        try:
            data = json.loads(raw)
            if isinstance(data, dict):
                v = str(data.get("verdict") or "").strip().lower()
                if v in ("approved", "approve"):
                    v = "approved"
                elif v in ("revise", "needs_revision", "reject", "rejected"):
                    v = "revise"
                return {
                    "verdict": v or "revise",
                    "blocking_issues": list(data.get("blocking_issues") or []),
                    "minor_notes": list(data.get("minor_notes") or []),
                    "summary": str(data.get("summary") or "").strip(),
                }
        except Exception:
            pass
    # Fallback: parse REFEREE_REPORT.md if referee omitted JSON
    rpath = f"{paper_dir}/REFEREE_REPORT.md"
    if runner.path_exists(rpath):
        txt = runner.read_text(rpath)
        v = _extract_markdown_verdict(txt)
        return {
            "verdict": v,
            "blocking_issues": [] if v == "approved" else ["See REFEREE_REPORT.md for blocking issues."],
            "minor_notes": [],
            "summary": txt[:400].strip(),
        }
    return {
        "verdict": "revise",
        "blocking_issues": ["Referee exited without writing referee_verdict.json or REFEREE_REPORT.md."],
        "minor_notes": [],
        "summary": "Missing referee verdict file.",
    }


def start_paper_run(
    project_id: str,
    *,
    start_with_referee: bool = False,
    max_revisions: int = 2,
    author_model: str = "",
    author_provider: str = "",
    author_effort: str = "",
    referee_model: str = "",
    referee_provider: str = "",
    referee_effort: str = "",
    notes: str = "",
    companion_project_ids: Optional[list[str]] = None,
    runner: Optional[LeanRunner] = None,
    db_path: Optional[Path] = None,
) -> dict[str, Any]:
    """Start (or audit an existing draft in) Phase C adversarial paper building."""
    existing = store.get_latest_paper_run(project_id, db_path=db_path)
    if existing and existing.get("status") in _ACTIVE_PAPER_STATUSES:
        return existing

    r = runner or LeanRunner(load_runner_config())
    brief = _collect_project_brief(
        project_id,
        r,
        companion_project_ids=companion_project_ids,
        db_path=db_path,
    )
    resolved_companions = [c["project_id"] for c in (brief.get("companions") or [])]
    paper_dir = brief["paper_dir"]

    models = _resolve_cross_models(
        project_id,
        author_model=author_model,
        author_provider=author_provider,
        author_effort=author_effort,
        referee_model=referee_model,
        referee_provider=referee_provider,
        referee_effort=referee_effort,
        db_path=db_path,
    )

    # Ensure <workspace>/paper exists inside runner
    try:
        r.run_bash('mkdir -p "$1"', args=[paper_dir], timeout=15)
    except Exception:
        pass

    has_existing_tex = False
    try:
        has_existing_tex = r.path_exists(f"{paper_dir}/paper.tex")
    except Exception:
        has_existing_tex = False

    if start_with_referee and not has_existing_tex:
        raise ValueError(f"start_with_referee=True requires an existing {paper_dir}/paper.tex.")

    initial_status = "refereeing" if start_with_referee else "authoring"
    camp = brief.get("campaign") or {}
    board = camp.get("board") or campaigns.KANBAN_BOARD
    assignee = camp.get("assignee") or campaigns._active_profile_name()

    run = store.create_paper_run(
        project_id=project_id,
        status=initial_status,
        max_revisions=max_revisions,
        author_model=models["author_model"],
        author_provider=models["author_provider"],
        author_effort=models["author_effort"],
        referee_model=models["referee_model"],
        referee_provider=models["referee_provider"],
        referee_effort=models["referee_effort"],
        board=board,
        assignee=assignee,
        paper_dir=paper_dir,
        notes=notes,
        companion_project_ids=resolved_companions,
        db_path=db_path,
    )

    if start_with_referee:
        _archive_referee_artifacts(r, paper_dir, f"pre_run_{run['id']}")
        prompt = _build_referee_prompt(brief, revision_round=0, notes=notes, runner=r)
        tid = _dispatch_paper_task(
            run,
            title=f"[Paper Referee #1] {brief['project']['title']}",
            body=prompt,
            model=models["referee_model"],
            provider=models["referee_provider"],
            effort=models["referee_effort"],
        )
    else:
        prompt = _build_author_prompt(brief, is_revision=False, revision_round=0, notes=notes, runner=r)
        tid = _dispatch_paper_task(
            run,
            title=f"[Paper Author] {brief['project']['title']}",
            body=prompt,
            model=models["author_model"],
            provider=models["author_provider"],
            effort=models["author_effort"],
        )

    updated = store.update_paper_run(run["id"], kanban_task_id=tid, db_path=db_path)
    emit_event("paper.started", {"project_id": project_id, "paper_run_id": run["id"], "status": initial_status})
    return updated


def pause_paper_run(project_id: str, *, db_path: Optional[Path] = None) -> dict[str, Any]:
    run = store.get_latest_paper_run(project_id, db_path=db_path)
    if not run:
        raise KeyError(f"No paper run exists for project {project_id!r}.")
    tid = (run.get("kanban_task_id") or "").strip()
    if tid and run.get("status") in _ACTIVE_PAPER_STATUSES:
        try:
            kanban_db, _, kanban_db_connect, _ = campaigns._kanban_modules()
            conn = kanban_db_connect.connect(board=run.get("board") or campaigns.KANBAN_BOARD)
            try:
                kanban_db.archive_task(conn, tid)
            finally:
                conn.close()
        except Exception as exc:
            logger.debug("Could not archive paper kanban task %s: %s", tid, exc)
    updated = store.update_paper_run(run["id"], status="paused", last_error="Paused by user.", db_path=db_path)
    emit_event("paper.paused", {"project_id": project_id, "paper_run_id": run["id"]})
    return updated


def continue_paper_run(
    project_id: str,
    *,
    extra_revisions: int = 1,
    notes: str = "",
    runner: Optional[LeanRunner] = None,
    db_path: Optional[Path] = None,
) -> dict[str, Any]:
    """Continue a ``needs_review`` run with extra revision budget, or retry a paused/errored step."""
    run = store.get_latest_paper_run(project_id, db_path=db_path)
    if not run:
        raise KeyError(f"No paper run exists for project {project_id!r}.")
    status = run.get("status") or ""
    if status in _ACTIVE_PAPER_STATUSES:
        return run

    r = runner or LeanRunner(load_runner_config())
    brief = _collect_project_brief(
        project_id,
        r,
        companion_project_ids=run.get("companion_project_ids") or None,
        db_path=db_path,
    )
    paper_dir = run.get("paper_dir") or brief["paper_dir"]
    merged_notes = notes.strip() or (run.get("notes") or "")

    if status == "needs_review":
        cur_max = 2 if run.get("max_revisions") is None else int(run["max_revisions"])
        new_max = cur_max + max(1, int(extra_revisions))
        next_round = int(run.get("revision_round") or 0) + 1
        ref_report = ""
        try:
            if r.path_exists(f"{paper_dir}/REFEREE_REPORT.md"):
                ref_report = r.read_text(f"{paper_dir}/REFEREE_REPORT.md")
        except Exception:
            ref_report = ""
        prompt = _build_author_prompt(
            brief,
            is_revision=True,
            revision_round=next_round,
            notes=merged_notes,
            referee_report=ref_report,
            runner=r,
        )
        tid = _dispatch_paper_task(
            run,
            title=f"[Paper Revise #{next_round}] {brief['project']['title']}",
            body=prompt,
            model=run.get("author_model") or "",
            provider=run.get("author_provider") or "",
            effort=run.get("author_effort") or _default_effort_for(run.get("author_model") or ""),
        )
        updated = store.update_paper_run(
            run["id"],
            status="revising",
            revision_round=next_round,
            max_revisions=new_max,
            notes=merged_notes,
            kanban_task_id=tid,
            last_error="",
            db_path=db_path,
        )
        emit_event("paper.revision_started", {"project_id": project_id, "paper_run_id": run["id"], "round": next_round})
        return updated

    # Retry from error / paused: infer which stage failed using revision_round + existing artifacts.
    has_tex = r.path_exists(f"{paper_dir}/paper.tex")
    has_report = r.path_exists(f"{paper_dir}/REFEREE_REPORT.md")
    rev_round = int(run.get("revision_round") or 0)
    if has_tex and has_report and rev_round >= 1:
        ref_report = r.read_text(f"{paper_dir}/REFEREE_REPORT.md")
        prompt = _build_author_prompt(
            brief,
            is_revision=True,
            revision_round=rev_round,
            notes=merged_notes,
            referee_report=ref_report,
            runner=r,
        )
        tid = _dispatch_paper_task(
            run,
            title=f"[Paper Revise #{rev_round}] {brief['project']['title']}",
            body=prompt,
            model=run.get("author_model") or "",
            provider=run.get("author_provider") or "",
            effort=run.get("author_effort") or _default_effort_for(run.get("author_model") or ""),
        )
        next_status = "revising"
    elif has_tex and (run.get("verdict") != "revise" or not has_report):
        _archive_referee_artifacts(r, paper_dir, f"retry_r{rev_round}")
        prompt = _build_referee_prompt(brief, revision_round=rev_round, notes=merged_notes, runner=r)
        tid = _dispatch_paper_task(
            run,
            title=f"[Paper Referee #{rev_round + 1}] {brief['project']['title']}",
            body=prompt,
            model=run.get("referee_model") or "",
            provider=run.get("referee_provider") or "",
            effort=run.get("referee_effort") or _default_effort_for(run.get("referee_model") or ""),
        )
        next_status = "refereeing"
    else:
        prompt = _build_author_prompt(brief, is_revision=False, revision_round=0, notes=merged_notes, runner=r)
        tid = _dispatch_paper_task(
            run,
            title=f"[Paper Author] {brief['project']['title']}",
            body=prompt,
            model=run.get("author_model") or "",
            provider=run.get("author_provider") or "",
            effort=run.get("author_effort") or _default_effort_for(run.get("author_model") or ""),
        )
        next_status = "authoring"

    updated = store.update_paper_run(
        run["id"],
        status=next_status,
        notes=merged_notes,
        kanban_task_id=tid,
        verdict="" if next_status == "refereeing" else None,
        last_error="",
        db_path=db_path,
    )
    emit_event("paper.started", {"project_id": project_id, "paper_run_id": run["id"], "status": next_status})
    return updated


def on_kanban_task_finished(*, task_id: str = "", board: str = "", **kwargs: Any) -> None:
    """Lifecycle hook for ``kanban_task_completed`` and ``kanban_task_blocked``."""
    if board and board != campaigns.KANBAN_BOARD:
        return
    try:
        run = store.find_paper_run_by_kanban_task(task_id)
        if not run:
            return
        reconcile_paper_run(run["project_id"], auto_advance=True)
    except Exception as exc:
        logger.warning("proof-finder paper kanban hook error for %s: %s", task_id, exc)


def reconcile_paper_run(
    project_id: str,
    *,
    auto_advance: bool = True,
    runner: Optional[LeanRunner] = None,
    db_path: Optional[Path] = None,
) -> Optional[dict[str, Any]]:
    """Sync active Phase C Kanban task state and advance Author -> Referee -> Revise -> Approved."""
    with _PAPER_RECONCILE_LOCK:
        return _reconcile_paper_run_locked(project_id, auto_advance=auto_advance, runner=runner, db_path=db_path)


def _reconcile_paper_run_locked(
    project_id: str,
    *,
    auto_advance: bool = True,
    runner: Optional[LeanRunner] = None,
    db_path: Optional[Path] = None,
) -> Optional[dict[str, Any]]:
    run = store.get_latest_paper_run(project_id, db_path=db_path)
    if not run:
        return None
    status = run.get("status") or ""
    if status not in _ACTIVE_PAPER_STATUSES:
        return run

    tid = (run.get("kanban_task_id") or "").strip()
    if not tid:
        return run

    kanban_db, _, kanban_db_connect, _ = campaigns._kanban_modules()
    board = run.get("board") or campaigns.KANBAN_BOARD
    conn = kanban_db_connect.connect(board=board)
    try:
        task = kanban_db.get_task(conn, tid)
        runs_list = (
            kanban_db.list_runs(conn, tid)
            if task and hasattr(kanban_db, "list_runs")
            else (task.get("runs") if isinstance(task, dict) else getattr(task, "runs", None))
        ) or []
    finally:
        conn.close()

    if not task:
        return store.update_paper_run(run["id"], status="error", last_error=f"Kanban task {tid} missing.", db_path=db_path)

    def _field(obj: Any, key: str, default: Any = "") -> Any:
        if isinstance(obj, dict):
            val = obj.get(key, default)
        else:
            val = getattr(obj, key, default)
        return default if val is None else val

    t_status = str(_field(task, "status", "")).lower()
    if t_status in ("todo", "backlog", "in_progress", "claimed", "queued", "running"):
        return run

    last_run = runs_list[-1] if runs_list else {}
    task_summary = str(_field(last_run, "summary", "")).strip()
    task_err = str(_field(last_run, "error", "")).strip()

    if t_status in ("blocked", "failed", "error"):
        return store.update_paper_run(
            run["id"],
            status="error",
            summary=task_summary,
            last_error=task_err or f"Paper task {tid} ended with status {t_status}.",
            db_path=db_path,
        )
    if t_status in ("cancelled", "archived"):
        return store.update_paper_run(run["id"], status="paused", last_error="Task archived.", db_path=db_path)

    if t_status != "done" or not auto_advance:
        return run

    r = runner or LeanRunner(load_runner_config())
    brief = _collect_project_brief(
        project_id,
        r,
        companion_project_ids=run.get("companion_project_ids") or None,
        db_path=db_path,
    )
    paper_dir = run.get("paper_dir") or brief["paper_dir"]

    if status in ("authoring", "revising"):
        if not r.path_exists(f"{paper_dir}/paper.tex"):
            return store.update_paper_run(
                run["id"],
                status="error",
                summary=task_summary,
                last_error=f"Author finished without writing {paper_dir}/paper.tex.",
                db_path=db_path,
            )
        rev_round = int(run.get("revision_round") or 0)
        _archive_referee_artifacts(r, paper_dir, f"before_audit_{rev_round + 1}")
        prompt = _build_referee_prompt(
            brief,
            revision_round=rev_round,
            notes=run.get("notes") or "",
            runner=r,
        )
        next_tid = _dispatch_paper_task(
            run,
            title=f"[Paper Referee #{rev_round + 1}] {brief['project']['title']}",
            body=prompt,
            model=run.get("referee_model") or "",
            provider=run.get("referee_provider") or "",
            effort=run.get("referee_effort") or "",
            idempotency_key=f"pf-paper:{run['id']}:referee:r{rev_round}:from:{tid}",
        )
        updated = store.update_paper_run(
            run["id"],
            status="refereeing",
            kanban_task_id=next_tid,
            verdict="",
            summary=task_summary,
            last_error="",
            db_path=db_path,
        )
        emit_event("paper.referee_started", {"project_id": project_id, "paper_run_id": run["id"]})
        return updated

    if status == "refereeing":
        parsed = _parse_verdict_file(r, paper_dir)
        verdict = parsed["verdict"]
        v_summary = parsed["summary"] or task_summary
        if verdict == "approved":
            updated = store.update_paper_run(
                run["id"],
                status="approved",
                verdict="approved",
                summary=v_summary,
                last_error="",
                finished=True,
                db_path=db_path,
            )
            emit_event("paper.approved", {"project_id": project_id, "paper_run_id": run["id"]})
            return updated

        rev_round = int(run.get("revision_round") or 0)
        max_rev = 2 if run.get("max_revisions") is None else int(run["max_revisions"])
        if rev_round >= max_rev:
            updated = store.update_paper_run(
                run["id"],
                status="needs_review",
                verdict="revise",
                summary=v_summary,
                last_error=f"Reached max_revisions={max_rev} with remaining referee items.",
                finished=True,
                db_path=db_path,
            )
            emit_event("paper.needs_review", {"project_id": project_id, "paper_run_id": run["id"]})
            return updated

        ref_report = ""
        try:
            if r.path_exists(f"{paper_dir}/REFEREE_REPORT.md"):
                ref_report = r.read_text(f"{paper_dir}/REFEREE_REPORT.md")
        except Exception:
            ref_report = ""
        if not ref_report and parsed["blocking_issues"]:
            ref_report = "\n".join(f"- {b}" for b in parsed["blocking_issues"])

        next_round = rev_round + 1
        prompt = _build_author_prompt(
            brief,
            is_revision=True,
            revision_round=next_round,
            notes=run.get("notes") or "",
            referee_report=ref_report,
            runner=r,
        )
        next_tid = _dispatch_paper_task(
            run,
            title=f"[Paper Revise #{next_round}] {brief['project']['title']}",
            body=prompt,
            model=run.get("author_model") or "",
            provider=run.get("author_provider") or "",
            effort=run.get("author_effort") or "",
            idempotency_key=f"pf-paper:{run['id']}:revise:r{next_round}:from:{tid}",
        )
        updated = store.update_paper_run(
            run["id"],
            status="revising",
            revision_round=next_round,
            verdict="revise",
            kanban_task_id=next_tid,
            summary=v_summary,
            last_error="",
            db_path=db_path,
        )
        emit_event("paper.revision_started", {"project_id": project_id, "paper_run_id": run["id"], "round": next_round})
        return updated

    return run


def read_paper_artifacts(
    project_id: str,
    *,
    runner: Optional[LeanRunner] = None,
    db_path: Optional[Path] = None,
) -> dict[str, Any]:
    """Return current paper files (LaTeX, referee report, verdict JSON, README, PDF metadata)."""
    proj = store.get_project(project_id, db_path=db_path)
    if not proj:
        raise KeyError(f"Project {project_id!r} not found.")
    r = runner or LeanRunner(load_runner_config())
    ws = proj["workspace_path"].rstrip("/")
    paper_dir = f"{ws}/paper"
    run = store.get_latest_paper_run(project_id, db_path=db_path)

    def _safe_read(fname: str) -> str:
        p = f"{paper_dir}/{fname}"
        try:
            return r.read_text(p) if r.path_exists(p) else ""
        except Exception:
            return ""

    tex = _safe_read("paper.tex")
    report = _safe_read("REFEREE_REPORT.md")
    readme = _safe_read("README.md")
    rev_notes = _safe_read("REVISION_NOTES.md")
    verdict_raw = _safe_read("referee_verdict.json")
    verdict_obj: Optional[dict[str, Any]] = None
    if verdict_raw.strip():
        try:
            verdict_obj = json.loads(verdict_raw)
        except Exception:
            verdict_obj = None

    pdf_exists = False
    pdf_bytes_len = 0
    try:
        if r.path_exists(f"{paper_dir}/paper.pdf"):
            pdf_exists = True
            rc, out, _ = r.run_bash('stat -c %s "$1" 2>/dev/null || wc -c < "$1"', args=[f"{paper_dir}/paper.pdf"], timeout=10)
            if rc == 0 and out.strip().isdigit():
                pdf_bytes_len = int(out.strip())
    except Exception:
        pass

    return {
        "project_id": project_id,
        "paper_dir": paper_dir,
        "paper_run": run,
        "has_tex": bool(tex),
        "has_pdf": pdf_exists,
        "pdf_bytes": pdf_bytes_len,
        "paper_tex": tex,
        "referee_report": report,
        "referee_verdict": verdict_obj,
        "revision_notes": rev_notes,
        "readme": readme,
        "updated_at": time.time(),
    }


MAX_INLINE_PAPER_PDF_BYTES = 32 * 1024 * 1024


class PaperPdfTooLargeError(ValueError):
    """Raised when a compiled paper PDF exceeds the inline JSON/base64 size cap."""


def read_paper_pdf_bytes(
    project_id: str,
    *,
    runner: Optional[LeanRunner] = None,
    db_path: Optional[Path] = None,
    max_bytes: Optional[int] = None,
) -> bytes:
    """Read compiled ``<workspace>/paper/paper.pdf`` bytes cleanly across local or WSL runner."""
    proj = store.get_project(project_id, db_path=db_path)
    if not proj:
        raise KeyError(f"Project {project_id!r} not found.")
    r = runner or LeanRunner(load_runner_config())
    pdf_path = f"{proj['workspace_path'].rstrip('/')}/paper/paper.pdf"
    if not r.path_exists(pdf_path):
        raise FileNotFoundError(f"Compiled PDF not found at {pdf_path}.")
    if max_bytes is not None:
        rc_sz, out_sz, _ = r.run_bash('wc -c < "$1"', args=[pdf_path], timeout=10)
        if rc_sz == 0 and (out_sz or "").strip().isdigit():
            size = int(out_sz.strip())
            if size > max_bytes:
                raise PaperPdfTooLargeError(
                    f"Compiled PDF is too large for inline display ({size:,} bytes > {max_bytes:,} byte limit)."
                )
    rc, out, err = r.run_bash('base64 -w 0 "$1" 2>/dev/null || base64 "$1"', args=[pdf_path], timeout=30)
    if rc != 0:
        raise RuntimeError(f"Failed reading PDF: {err}")
    pdf_bytes = base64.b64decode("".join(out.split()))
    if max_bytes is not None and len(pdf_bytes) > max_bytes:
        raise PaperPdfTooLargeError(
            f"Compiled PDF is too large for inline display ({len(pdf_bytes):,} bytes > {max_bytes:,} byte limit)."
        )
    return pdf_bytes
