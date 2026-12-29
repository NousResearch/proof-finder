"""Agent tool schemas and handlers for the proof-finder plugin."""

from __future__ import annotations

import json
import logging
import os
import re
import threading
from typing import Any

from .events import emit_event
from .falsify import FalsifyConfig, falsify_code, falsify_project_modules, format_audit_summary
from .lean_lsp import get_lsp_pool
from .lean_project import (
    _validate_src_rel_path,
    check_challenge_integrity,
    compile_blueprint,
    init_project,
    parse_theorems_from_challenge,
    prepare_decomposition_stubs,
    start_comparator,
    submit_disproof,
    submit_lemma,
)
from .runner import LeanRunner, load_runner_config
from .search import search_declarations
from . import store

logger = logging.getLogger(__name__)


def _ok(data: dict[str, Any]) -> str:
    return json.dumps(data, ensure_ascii=False)


def _err(message: str, **extra: Any) -> str:
    payload = {"error": message}
    payload.update(extra)
    return json.dumps(payload, ensure_ascii=False)


_SAFE_SCRATCH_ID_RE = re.compile(r"[^A-Za-z0-9_]+")


def _default_scratch_rel_path(args: dict[str, Any], kwargs: dict[str, Any] | None = None) -> str:
    """Return an isolated per-worker scratch path under src/ so concurrent LSP callers never clobber each other."""
    kw = kwargs or {}
    raw_id = (
        str(args.get("worker_id") or "").strip()
        or str(kw.get("session_id") or "").strip()
        or str(os.environ.get("HERMES_KANBAN_TASK") or "").strip()
        or f"p{os.getpid()}_t{threading.get_ident()}"
    )
    sanitized = _SAFE_SCRATCH_ID_RE.sub("_", raw_id).strip("_")[:32]
    if not sanitized:
        sanitized = f"p{os.getpid()}_t{threading.get_ident()}"
    return f"src/Scratch_{sanitized}.lean"


def _handle_propose_challenge(args: dict[str, Any], **kwargs: Any) -> str:
    try:
        slug = store.validate_slug(str(args["slug"]))
        title = str(args.get("title") or slug).strip()
        challenge_code = str(args["challenge_code"])
        plain_english = str(args.get("plain_english") or "").strip()
        checks_summary = str(args.get("checks_summary") or "").strip()
        description = str(args.get("description") or "").strip()
        blind = bool(args.get("blind", False))
        theorem_names_arg = args.get("theorem_names")

        parsed = parse_theorems_from_challenge(challenge_code, theorem_names_arg)
        resolved_names = [item["name"] for item in parsed]

        compiles = False
        sorry_count = 0
        sanity_audit: dict[str, Any] | None = None
        if not args.get("skip_check", False):
            runner = LeanRunner(load_runner_config())
            template = runner.detect_mathlib_template()
            if not template:
                return _err("Mathlib base workspace is not initialized yet. Open Proofs -> Setup Mathlib.")
            sess = get_lsp_pool().get(template, runner=runner)
            scratch_path = _default_scratch_rel_path(args, kwargs)
            chk = sess.check_code(scratch_path, challenge_code, timeout=float(runner.config.default_timeout_seconds))
            if not chk["compiles"]:
                return _ok(
                    {
                        "proposed": False,
                        "error": "Proposed Challenge.lean has Lean compiler errors; fix them before proposing to the user.",
                        "check": chk,
                    }
                )
            compiles = True
            sorry_count = int(chk.get("sorry_count") or 0)
            if not args.get("skip_falsify", False):
                try:
                    sanity_audit = falsify_code(
                        sess,
                        challenge_code,
                        theorem_names=resolved_names,
                        config=FalsifyConfig.from_args(args),
                        timeout=float(runner.config.default_timeout_seconds),
                    )
                except Exception as exc:
                    logger.warning("Phase 0 lean_falsify audit skipped due to probe error: %s", exc)
                    sanity_audit = {"error": str(exc)}
                if (
                    sanity_audit
                    and sanity_audit.get("blocking_findings")
                    and not args.get("allow_falsify_warnings", False)
                ):
                    return _ok(
                        {
                            "proposed": False,
                            "error": (
                                f"Proposed Challenge.lean failed automated sanity audit ({sanity_audit['summary']}). "
                                "Fix the statement or pass allow_falsify_warnings=true if intentionally proposing a disproof target."
                            ),
                            "sanity_audit": sanity_audit,
                        }
                    )
                if sanity_audit and sanity_audit.get("summary"):
                    auto_line = format_audit_summary(sanity_audit)
                    checks_summary = f"{checks_summary}\n{auto_line}".strip() if checks_summary else auto_line
        else:
            compiles = True
            sorry_count = challenge_code.count("sorry")

        draft = store.create_challenge_draft(
            slug=slug,
            title=title,
            challenge_code=challenge_code,
            theorem_names=resolved_names,
            plain_english=plain_english,
            checks_summary=checks_summary,
            description=description,
            blind=blind,
            compiles=compiles,
            sorry_count=sorry_count,
        )
        emit_event("draft.proposed", {"draft_id": draft["id"], "slug": draft["slug"]})
        directive = f'::proof-draft{{id="{draft["id"]}"}}'
        payload: dict[str, Any] = {
            "proposed": True,
            "draft": draft,
            "directive": directive,
            "next_step": (
                f"Include `{directive}` on its own paragraph in your reply so the user gets an interactive "
                "card to review, optionally edit, lock Challenge.lean, and launch proving with one click."
            ),
        }
        if sanity_audit is not None:
            payload["sanity_audit"] = sanity_audit
        return _ok(payload)
    except Exception as exc:
        return _err(str(exc))


def _handle_create_project(args: dict[str, Any], **kwargs: Any) -> str:
    try:
        detail = init_project(
            project_id=str(args["project_id"]),
            title=str(args.get("title") or args["project_id"]),
            description=str(args.get("description") or ""),
            challenge_code=str(args["challenge_code"]),
            theorem_names=args.get("theorem_names"),
            initial_solution=args.get("initial_solution"),
            verify_challenge=bool(args.get("verify_challenge", True)),
        )
        return _ok({"created": True, "project": detail})
    except Exception as exc:
        return _err(str(exc))


def _resolve_workspace_and_path(
    args: dict[str, Any],
    *,
    runner: LeanRunner,
    allow_scratch: bool = True,
    kwargs: dict[str, Any] | None = None,
) -> tuple[str, str, bool]:
    """Return ``(workspace_path, rel_path, is_scratch)``.

    When ``project_id`` is omitted and ``allow_scratch`` is True, targets an isolated per-worker
    scratch file under the standalone Mathlib base workspace so concurrent callers never contend.
    """
    pid = str(args.get("project_id") or "").strip()
    if pid:
        proj = store.get_project(pid)
        if not proj:
            raise KeyError(f"Project {pid!r} not found.")
        rel_path = _validate_src_rel_path(str(args.get("rel_path") or "src/Main.lean"))
        return proj["workspace_path"].rstrip("/"), rel_path, False

    if not allow_scratch:
        raise ValueError("project_id is required.")
    template = runner.detect_mathlib_template()
    if not template:
        raise RuntimeError(
            "Mathlib base workspace is not initialized yet. Open Proofs -> Setup Mathlib (or configure mathlib_template_dir)."
        )
    explicit_rel = str(args.get("rel_path") or "").strip()
    if not explicit_rel or explicit_rel == "src/Scratch.lean":
        explicit_rel = _default_scratch_rel_path(args, kwargs)
    rel_path = _validate_src_rel_path(explicit_rel)
    return template.rstrip("/"), rel_path, True


def _validate_readable_rel_path(rel_path: str) -> str:
    p = (rel_path or "").strip().replace("\\", "/")
    if not p or p.startswith("/") or ".." in p.split("/"):
        raise ValueError(f"Invalid relative workspace path: {rel_path!r}")
    if p in ("Challenge.lean", "lakefile.lean", "lakefile.toml", "lean-toolchain"):
        return p
    if p.startswith("src/") and p.endswith(".lean"):
        return p
    raise ValueError(
        f"Path {rel_path!r} is not readable via proof_status; allowed paths are Challenge.lean, lakefile.lean, lean-toolchain, or src/*.lean."
    )


def _handle_status(args: dict[str, Any], **kwargs: Any) -> str:
    try:
        pid = (args.get("project_id") or "").strip()
        if not pid:
            runner = LeanRunner(load_runner_config())
            env = runner.probe_environment(include_paths=False) if args.get("include_environment") else None
            # Expose project slugs (not host paths) for active warm LSP sessions.
            projects = store.list_projects()
            ws_to_pid = {p["workspace_path"].rstrip("/"): p["id"] for p in projects}
            active_lsp = [ws_to_pid.get(w.rstrip("/"), "scratch-base") for w in get_lsp_pool().active_workspaces()]
            return _ok(
                {
                    "projects": projects,
                    "active_lsp_sessions": active_lsp,
                    **({"environment": env} if env is not None else {}),
                }
            )
        file_ref = (args.get("file") or "").strip()
        if file_ref:
            proj = store.get_project(store.validate_slug(pid))
            if not proj:
                return _err(f"Project {pid!r} not found.")
            rel = _validate_readable_rel_path(file_ref)
            runner = LeanRunner(load_runner_config())
            raw_text = runner.read_text(f"{proj['workspace_path'].rstrip('/')}/{rel}")
            if raw_text is None:
                return _err(f"File {rel!r} not found in project {pid!r}.")
            lines = raw_text.splitlines()
            offset = max(1, int(args.get("offset") or 1))
            limit = max(1, min(600, int(args.get("limit") or 300)))
            sliced = lines[offset - 1 : offset - 1 + limit]
            numbered = "\n".join(f"{offset + i}|{line}" for i, line in enumerate(sliced))
            if len(numbered) > 32_000:
                numbered = numbered[:32_000] + "\n...[truncated; pass a smaller limit or higher offset]"
            return _ok(
                {
                    "project_id": proj["id"],
                    "file": rel,
                    "offset": offset,
                    "returned_lines": len(sliced),
                    "total_lines": len(lines),
                    "content": numbered,
                }
            )
        ms_ref = args.get("manuscript_id")
        if ms_ref is not None:
            ms = store.get_manuscript(int(ms_ref))
            if not ms or ms["project_id"] != store.validate_slug(pid):
                return _err(f"Manuscript {ms_ref} not found in project {pid!r}.")
            return _ok({"project_id": ms["project_id"], "manuscript": ms})

        attempts_limit = int(args.get("attempts_limit") or 20)
        detail = store.get_project_detail(pid, attempts_limit=attempts_limit)
        detail["challenge_integrity"] = check_challenge_integrity(detail)
        lemma_ref = (args.get("lemma") or "").strip()
        if lemma_ref:
            lem = store.resolve_lemma(pid, lemma_ref)
            if not lem:
                return _err(f"Lemma {lemma_ref!r} not found in project {pid!r}.")
            full_lem = store.get_lemma_detail(lem["id"], attempts_limit=attempts_limit)
            return _ok({"project_id": pid, "lemma": full_lem})

        include_code = bool(args.get("include_code", False))
        all_lemmas = bool(args.get("all_lemmas", False))
        lemmas_list = detail.get("lemmas") or []

        if not include_code:
            for lem in lemmas_list:
                code_txt = lem.pop("code", "") or ""
                lem["code_lines"] = len(code_txt.splitlines()) if code_txt else 0
            detail["code_omitted"] = True

        # Keep large DAGs comfortably under ~25 KB even at 500 lemmas so proof_status
        # never spills into <persisted-output> files.
        if not include_code and not all_lemmas and len(lemmas_list) > 30:
            open_items = [lem for lem in lemmas_list if lem.get("status") not in ("proved", "verified")]
            open_ids = {lem["id"] for lem in open_items}
            all_deps = detail.get("deps") or []
            has_open_child = {d.get("parent") for d in all_deps if d.get("child") in open_ids}
            for lem in open_items:
                lem["is_open_leaf"] = lem["id"] not in has_open_child
                if not lem["is_open_leaf"]:
                    stmt = str(lem.get("statement") or "")
                    if len(stmt) > 220:
                        lem["statement"] = stmt[:220] + "…"
                if isinstance(lem.get("last_error"), str) and len(lem["last_error"]) > 300:
                    lem["last_error"] = lem["last_error"][:300] + "…"

            proved_items = sorted(
                [lem for lem in lemmas_list if lem.get("status") in ("proved", "verified")],
                key=lambda x: x.get("updated_at") or 0,
                reverse=True,
            )
            recent_proved = proved_items[:12]
            older_proved = proved_items[12:]
            for lem in recent_proved:
                stmt = str(lem.get("statement") or "")
                if len(stmt) > 200:
                    lem["statement"] = stmt[:200] + "…"
            visible_lemmas = open_items + recent_proved
            visible_ids = {lem["id"] for lem in visible_lemmas}
            detail["lemmas"] = visible_lemmas
            detail["deps"] = [d for d in all_deps if d.get("parent") in visible_ids and d.get("child") in visible_ids]
            detail["total_deps_count"] = len(all_deps)
            detail["proved_index"] = [lem["name"] for lem in older_proved]
            detail["compact_mode"] = True
            detail["hint"] = (
                f"Compact mode: showing all {len(open_items)} open + {len(recent_proved)} most recent proved lemmas; "
                f"{len(older_proved)} older proved names are in proved_index. "
                "Call proof_status(project_id=..., lemma='<name>') for one lemma's full source, "
                "lean_search(...) to search declarations, or all_lemmas=true for the full list."
            )
        elif not include_code:
            detail["hint"] = "Lemma code omitted to keep status compact; call proof_status(project_id=..., lemma='<name>') for one lemma's source."

        # Always cap attempts in overview mode (even when all_lemmas=true or include_code=true)
        # so long 30+ round campaigns never dump 150+ full ledger entries (~100 KB) into context.
        all_attempts = detail.get("attempts") or []
        detail["total_attempts_count"] = len(all_attempts)
        compact_attempts = []
        for att in all_attempts[:12]:
            att_copy = dict(att)
            if isinstance(att_copy.get("strategy"), str) and len(att_copy["strategy"]) > 220:
                att_copy["strategy"] = att_copy["strategy"][:220] + "…"
            if isinstance(att_copy.get("lesson"), str) and len(att_copy["lesson"]) > 550:
                att_copy["lesson"] = att_copy["lesson"][:550] + "…"
            if isinstance(att_copy.get("code"), str) and len(att_copy["code"]) > 200:
                att_copy["code"] = att_copy["code"][:200] + "…"
            if isinstance(att_copy.get("diagnostics"), list) and len(att_copy["diagnostics"]) > 3:
                att_copy["diagnostics"] = att_copy["diagnostics"][:3]
            compact_attempts.append(att_copy)
        detail["attempts"] = compact_attempts

        # Always summarize manuscripts in overview mode (even when all_lemmas=true or include_code=true);
        # fetch any single full manuscript via proof_status(project_id=..., manuscript_id=<id>).
        all_manuscripts = detail.get("manuscripts") or []
        detail["total_manuscripts_count"] = len(all_manuscripts)
        ms_compact = []
        for ms in all_manuscripts[:12]:
            ms_compact.append(
                {
                    "id": ms["id"],
                    "title": ms["title"],
                    "architecture": ms["architecture"],
                    "status": ms["status"],
                    "version": ms["version"],
                    "critical_bridge": (ms.get("critical_bridge") or "")[:300],
                    "body_chars": len(ms.get("body_markdown") or ""),
                    "referee_model": ms.get("referee_model") or "",
                    "referee_summary": (ms.get("referee_report") or "")[:350],
                    "updated_at": ms["updated_at"],
                }
            )
        detail["manuscripts"] = ms_compact

        return _ok({"project": detail})
    except Exception as exc:
        return _err(str(exc))


_STALE_IMPORT_RE = re.compile(
    r"unknown module prefix|object file .* does not exist|no such file or directory",
    re.IGNORECASE,
)


def _has_stale_import_diag(result: dict[str, Any]) -> bool:
    for d in result.get("diagnostics") or []:
        if int(d.get("severity") or 1) == 1 and _STALE_IMPORT_RE.search(str(d.get("message") or "")):
            return True
    return False


def _handle_lean_check(args: dict[str, Any], **kwargs: Any) -> str:
    try:
        runner = LeanRunner(load_runner_config())
        ws, rel_path, is_scratch = _resolve_workspace_and_path(args, runner=runner, allow_scratch=True, kwargs=kwargs)
        code = args.get("code")
        if code is None:
            if is_scratch:
                return _err("`code` is required when calling lean_check without project_id (scratch mode).")
            code = runner.read_text(f"{ws}/{rel_path}")
        elif args.get("save", False):
            if is_scratch:
                return _err("save=true is not allowed in scratch mode (omit save or pass a project_id).")
            runner.write_text(f"{ws}/{rel_path}", str(code).rstrip() + "\n")

        timeout = float(args.get("timeout_seconds") or runner.config.default_timeout_seconds)
        close_after = bool(args.get("close", False))
        pool = get_lsp_pool()
        was_warm = ws in pool.active_workspaces()
        sess = pool.get(ws, runner=runner)
        result = sess.check_code(rel_path, str(code), timeout=timeout, close=close_after)
        # Self-heal Lean's cached failed `lake setup-file` import header by retrying once on a fresh LSP.
        if was_warm and not result.get("compiles") and _has_stale_import_diag(result):
            pool.reset_workspace(ws)
            sess = pool.get(ws, runner=runner)
            result = sess.check_code(rel_path, str(code), timeout=timeout, close=close_after)
        result["scratch"] = is_scratch
        diags = result.get("diagnostics") or []
        total_diags = len(diags)
        if total_diags > 25:
            result["diagnostics"] = diags[:25]
            result["diagnostics_truncated"] = True
        else:
            result["diagnostics_truncated"] = False
        result["total_diagnostics"] = total_diags
        for d in result["diagnostics"]:
            if isinstance(d, dict) and isinstance(d.get("message"), str) and len(d["message"]) > 600:
                d["message"] = d["message"][:600] + "…"
        return _ok(result)
    except Exception as exc:
        return _err(str(exc))


def _handle_math_python(args: dict[str, Any], **kwargs: Any) -> str:
    try:
        code = str(args.get("code") or "")
        if not code.strip():
            return _err("`code` must be non-empty Python source.")
        timeout = float(args.get("timeout_seconds") or 30.0)
        runner = LeanRunner(load_runner_config())
        res = runner.run_math_python(code, timeout=timeout)
        return _ok(res)
    except Exception as exc:
        return _err(str(exc))


def _handle_lean_goal(args: dict[str, Any], **kwargs: Any) -> str:
    try:
        runner = LeanRunner(load_runner_config())
        ws, rel_path, is_scratch = _resolve_workspace_and_path(args, runner=runner, allow_scratch=True, kwargs=kwargs)
        line = int(args["line"])
        col = int(args.get("col", 1))
        end_line = int(args["end_line"]) if args.get("end_line") is not None else None
        code = args.get("code")
        if is_scratch and code is None:
            return _err("`code` is required when calling lean_goal without project_id (scratch mode).")
        sess = get_lsp_pool().get(ws, runner=runner)
        result = sess.get_goal(
            rel_path,
            line,
            col,
            end_line=end_line,
            text=str(code) if code is not None else None,
            include_hover=bool(args.get("include_hover", False)),
            include_code_actions=bool(args.get("include_code_actions", False)),
            timeout=float(args.get("timeout_seconds") or 30),
        )
        result["scratch"] = is_scratch
        return _ok(result)
    except Exception as exc:
        return _err(str(exc))


def _handle_lean_attempts(args: dict[str, Any], **kwargs: Any) -> str:
    try:
        runner = LeanRunner(load_runner_config())
        ws, rel_path, is_scratch = _resolve_workspace_and_path(args, runner=runner, allow_scratch=True, kwargs=kwargs)
        code = args.get("code")
        if is_scratch and code is None:
            return _err("`code` is required when calling lean_attempts without project_id (scratch mode).")
        attempts = args.get("attempts")
        if not isinstance(attempts, list) or not attempts or not all(isinstance(a, str) for a in attempts):
            return _err("`attempts` must be a non-empty list of candidate Lean replacement strings.")
        timeout = float(args.get("timeout_seconds") or runner.config.default_timeout_seconds)
        raw_per_attempt = args.get("per_attempt_timeout_seconds")
        per_attempt_timeout = float(raw_per_attempt) if raw_per_attempt is not None else None
        sess = get_lsp_pool().get(ws, runner=runner)
        result = sess.try_attempts(
            rel_path,
            int(args["start_line"]),
            int(args["end_line"]),
            attempts,
            text=str(code) if code is not None else None,
            goal_line=int(args["goal_line"]) if args.get("goal_line") is not None else None,
            goal_col=int(args["goal_col"]) if args.get("goal_col") is not None else None,
            timeout=timeout,
            per_attempt_timeout=per_attempt_timeout,
        )
        for cand in result.get("results") or []:
            if not isinstance(cand, dict):
                continue
            for d in cand.get("diagnostics") or []:
                if isinstance(d, dict) and isinstance(d.get("message"), str) and len(d["message"]) > 600:
                    d["message"] = d["message"][:600] + "…"
        result["scratch"] = is_scratch
        return _ok(result)
    except Exception as exc:
        return _err(str(exc))


def _handle_lean_falsify(args: dict[str, Any], **kwargs: Any) -> str:
    try:
        runner = LeanRunner(load_runner_config())
        pid = str(args.get("project_id") or "").strip()
        code = args.get("code")
        if pid:
            proj = store.get_project(pid)
            if not proj:
                return _err(f"Project {pid!r} not found.")
            ws = proj["workspace_path"].rstrip("/")
            raw_rel = str(args.get("rel_path") or "src/Main.lean").strip()
            rel_path = _validate_readable_rel_path(raw_rel)
            if rel_path != "Challenge.lean" and not (rel_path.startswith("src/") and rel_path.endswith(".lean")):
                return _err(f"lean_falsify only audits Challenge.lean or src/*.lean files (got {rel_path!r}).")
            if code is None:
                code = runner.read_text(f"{ws}/{rel_path}")
            is_scratch = False
        else:
            if code is None:
                return _err("`code` is required when calling lean_falsify without project_id (scratch mode).")
            template = runner.detect_mathlib_template()
            if not template:
                return _err(
                    "Mathlib base workspace is not initialized yet. Open Proofs -> Setup Mathlib "
                    "(or configure mathlib_template_dir)."
                )
            ws = template.rstrip("/")
            rel_path = "src/Scratch.lean"
            is_scratch = True

        timeout = float(args.get("timeout_seconds") or runner.config.default_timeout_seconds)
        cfg = FalsifyConfig.from_args(args)
        raw_names = args.get("theorem_names")
        if raw_names is not None and (
            not isinstance(raw_names, list) or not all(isinstance(n, str) for n in raw_names)
        ):
            return _err("`theorem_names` must be a list of Lean declaration names.")

        sess = get_lsp_pool().get(ws, runner=runner)
        result = falsify_code(
            sess,
            str(code),
            theorem_names=raw_names,
            config=cfg,
            timeout=timeout,
        )
        result["rel_path"] = rel_path
        result["scratch"] = is_scratch
        return _ok(result)
    except Exception as exc:
        return _err(str(exc))


def _handle_lean_search(args: dict[str, Any], **kwargs: Any) -> str:
    try:
        runner = LeanRunner(load_runner_config())
        pid = str(args.get("project_id") or "").strip()
        if pid:
            proj = store.get_project(pid)
            if not proj:
                return _err(f"Project {pid!r} not found.")
            ws = proj["workspace_path"]
            scope = str(args.get("scope") or "all")
        else:
            template = runner.detect_mathlib_template()
            if not template:
                return _err("Mathlib base workspace is not initialized yet. Open Proofs -> Setup Mathlib.")
            ws = template
            scope = "mathlib"
        res = search_declarations(
            ws,
            str(args["query"]),
            scope=scope,
            limit=int(args.get("limit") or 25),
            runner=runner,
        )
        res["scratch"] = not bool(pid)
        return _ok(res)
    except Exception as exc:
        return _err(str(exc))


def _handle_record_attempt(args: dict[str, Any], **kwargs: Any) -> str:
    try:
        attempt = store.record_attempt(
            project_id=str(args["project_id"]).strip(),
            lemma_ref=str(args["lemma"]).strip(),
            strategy=str(args["strategy"]),
            outcome=str(args["outcome"]).strip().lower(),
            lesson=str(args.get("lesson") or ""),
            worker_id=str(args.get("worker_id") or kwargs.get("task_id") or ""),
            model=str(args.get("model") or ""),
            sorry_count=int(args.get("sorry_count") or 0),
            error_count=int(args.get("error_count") or 0),
            diagnostics=args.get("diagnostics") if isinstance(args.get("diagnostics"), list) else [],
            duration_ms=int(args.get("duration_ms") or 0),
            code=args.get("code"),
        )
        emit_event("attempt.recorded", {"project_id": attempt["project_id"], "lemma_id": attempt["lemma_id"]})
        return _ok({"recorded": True, "attempt": attempt})
    except Exception as exc:
        return _err(str(exc))


def _handle_decompose(args: dict[str, Any], **kwargs: Any) -> str:
    try:
        pid = str(args["project_id"]).strip()
        parent_ref = str(args["parent_lemma"]).strip()
        sublemmas = args.get("sublemmas")
        if not isinstance(sublemmas, list) or not sublemmas:
            return _err("sublemmas must be a non-empty list of {name, statement, module_path?}.")

        proj = store.get_project(pid)
        if not proj:
            return _err(f"Project {pid!r} not found.")
        parent = store.resolve_lemma(pid, parent_ref)
        rel_path = _validate_src_rel_path(parent["module_path"])

        runner = LeanRunner(load_runner_config())
        sub_copies = [dict(s) for s in sublemmas]
        stubs_info = None
        if args.get("create_stubs", True):
            stubs_info = prepare_decomposition_stubs(proj, sub_copies, runner=runner)
            if not stubs_info["build_ok"]:
                return _err(
                    "Created sublemma stubs failed `lake build`; check sublemma statements and types.",
                    stubs=stubs_info,
                )

        parent_code = args.get("parent_code")
        check_result = None
        if parent_code is not None and args.get("check_skeleton", True):
            pool = get_lsp_pool()
            sess = pool.get(proj["workspace_path"], runner=runner)
            check_result = sess.check_code(rel_path, str(parent_code), timeout=runner.config.default_timeout_seconds)
            if not check_result["compiles"] and _has_stale_import_diag(check_result):
                pool.reset_workspace(proj["workspace_path"])
                sess = pool.get(proj["workspace_path"], runner=runner)
                check_result = sess.check_code(rel_path, str(parent_code), timeout=runner.config.default_timeout_seconds)
            if not check_result["compiles"]:
                return _err(
                    "Parent reduction skeleton does not compile in Lean; fix syntax/type errors before decomposing.",
                    check=check_result,
                    stubs=stubs_info,
                )
            runner.write_text(f"{proj['workspace_path'].rstrip('/')}/{rel_path}", str(parent_code).rstrip() + "\n")

        created = store.add_decomposition(
            project_id=pid,
            parent_lemma_ref=parent_ref,
            sublemmas=sub_copies,
            parent_code=str(parent_code) if parent_code is not None else None,
        )
        stub_audit = None
        if args.get("audit_stubs", False):
            stub_paths = [str(s.get("module_path") or "") for s in sub_copies if s.get("module_path")]
            if stub_paths:
                try:
                    stub_audit = falsify_project_modules(
                        proj,
                        stub_paths,
                        runner=runner,
                        config=FalsifyConfig.from_args(args),
                    )
                except Exception as exc:
                    logger.warning("Decomposition stub audit failed: %s", exc)
                    stub_audit = {"error": str(exc)}
        emit_event("dag.updated", {"project_id": pid})
        payload: dict[str, Any] = {
            "decomposed": True,
            "sublemmas": created,
            "stubs": stubs_info,
            "skeleton_check": check_result,
        }
        if stub_audit is not None:
            payload["stub_audit"] = stub_audit
        return _ok(payload)
    except Exception as exc:
        return _err(str(exc))


def _handle_submit_lemma(args: dict[str, Any], **kwargs: Any) -> str:
    try:
        res = submit_lemma(
            project_id=str(args["project_id"]).strip(),
            lemma_ref=str(args["lemma"]).strip(),
            code=str(args["code"]),
            module_path=args.get("module_path"),
            worker_id=str(args.get("worker_id") or kwargs.get("task_id") or ""),
        )
        return _ok(res)
    except Exception as exc:
        return _err(str(exc))


def _handle_write_manuscript(args: dict[str, Any], **kwargs: Any) -> str:
    try:
        pid = store.validate_slug(str(args["project_id"]))
        ms = store.create_or_update_manuscript(
            project_id=pid,
            manuscript_id=int(args["manuscript_id"]) if args.get("manuscript_id") is not None else None,
            supersede_manuscript_id=(
                int(args["supersede_manuscript_id"]) if args.get("supersede_manuscript_id") is not None else None
            ),
            title=str(args["title"]),
            architecture=str(args.get("architecture") or ""),
            critical_bridge=str(args.get("critical_bridge") or ""),
            body_markdown=str(args["body_markdown"]),
            status=str(args.get("status") or "under_review"),
            author_model=str(args.get("author_model") or ""),
        )
        emit_event(
            "manuscript.updated",
            {"project_id": pid, "manuscript_id": ms["id"], "status": ms["status"], "version": ms["version"]},
        )
        return _ok({"saved": True, "manuscript": ms})
    except Exception as exc:
        return _err(str(exc))


def _handle_review_manuscript(args: dict[str, Any], **kwargs: Any) -> str:
    try:
        pid = store.validate_slug(str(args["project_id"]))
        ms = store.review_manuscript(
            project_id=pid,
            manuscript_id=int(args["manuscript_id"]),
            verdict=str(args["verdict"]),
            referee_report=str(args["referee_report"]),
            referee_model=str(args.get("referee_model") or ""),
        )
        emit_event(
            "manuscript.reviewed",
            {"project_id": pid, "manuscript_id": ms["id"], "verdict": ms["status"]},
        )
        if ms["status"] == "approved":
            emit_event("campaign.updated", {"project_id": pid, "phase": "formalize"})
        return _ok({"reviewed": True, "manuscript": ms, "advanced_to_formalize": ms["status"] == "approved"})
    except Exception as exc:
        return _err(str(exc))


def _handle_compile_blueprint(args: dict[str, Any], **kwargs: Any) -> str:
    try:
        pid = store.validate_slug(str(args["project_id"]))
        modules = args.get("modules")
        if not isinstance(modules, list) or not modules:
            return _err("modules must be a non-empty list of blueprint module descriptors.")
        res = compile_blueprint(
            project_id=pid,
            modules=modules,
            main_code=str(args["main_code"]) if args.get("main_code") is not None else None,
        )
        if res.get("compiled") and args.get("audit_stubs", False):
            proj = store.get_project(pid)
            stub_paths = [p for p in (res.get("written_files") or []) if p != "src/Main.lean"]
            if proj and stub_paths:
                try:
                    res["stub_audit"] = falsify_project_modules(
                        proj,
                        stub_paths,
                        config=FalsifyConfig.from_args(args),
                    )
                except Exception as exc:
                    logger.warning("Blueprint stub audit failed: %s", exc)
                    res["stub_audit"] = {"error": str(exc)}
        return _ok(res)
    except Exception as exc:
        return _err(str(exc))


def _handle_submit_disproof(args: dict[str, Any], **kwargs: Any) -> str:
    try:
        pid = str(args["project_id"]).strip()
        code = str(args["code"])
        disproof_theorem = str(args["disproof_theorem"]).strip()
        target_theorem = str(args.get("target_theorem") or "").strip()
        witness_summary = str(args.get("witness_summary") or "").strip()
        module_path = str(args.get("module_path") or "src/Lemmas/Disproof.lean").strip()
        worker_id = str(args.get("worker_id") or "").strip()
        res = submit_disproof(
            project_id=pid,
            code=code,
            disproof_theorem=disproof_theorem,
            target_theorem=target_theorem,
            witness_summary=witness_summary,
            module_path=module_path,
            worker_id=worker_id,
        )
        return _ok(res)
    except Exception as exc:
        return _err(str(exc))


def _handle_verify(args: dict[str, Any], **kwargs: Any) -> str:
    try:
        pid = str(args["project_id"]).strip()
        vid = args.get("verification_id")
        if vid is not None:
            v = store.get_verification(int(vid))
            if not v or v["project_id"] != pid:
                return _err(f"Verification {vid} not found for project {pid!r}.")
            return _ok({"verification": v})
        res = start_comparator(
            project_id=pid,
            mode=str(args.get("mode") or "plain").strip().lower(),
            wait_seconds=int(args.get("wait_seconds") or 0),
        )
        return _ok(res)
    except Exception as exc:
        return _err(str(exc))


TOOL_SPECS: list[tuple[str, dict[str, Any], Any]] = [
    (
        "proof_propose_challenge",
        {
            "name": "proof_propose_challenge",
            "description": (
                "Record a type-checked candidate Challenge.lean for user review and emit an interactive "
                "`::proof-draft{id=\"...\"}` card in chat (and on /proofs) so the user can approve, tweak "
                "slug/title/code, lock Challenge.lean, and start proving with one click — without locking yet."
            ),
            "parameters": {
                "type": "object",
                "properties": {
                    "slug": {"type": "string", "description": "Suggested lowercase project slug (e.g. even-barker)."},
                    "title": {"type": "string", "description": "Human-readable challenge title."},
                    "challenge_code": {"type": "string", "description": "Complete Challenge.lean ending in `:= by sorry`."},
                    "plain_english": {"type": "string", "description": "2-3 sentence plain-English explanation of what the theorem asserts."},
                    "checks_summary": {"type": "string", "description": "Brief summary of satisfiability / non-vacuity checks run."},
                    "description": {"type": "string", "description": "Optional notes, caveats, or source reference."},
                    "blind": {"type": "boolean", "description": "True if the user wants blind proof discovery (default false)."},
                    "theorem_names": {
                        "type": "array",
                        "items": {"type": "string"},
                        "description": "Optional explicit target theorem names; inferred from Challenge.lean when omitted.",
                    },
                    "skip_falsify": {
                        "type": "boolean",
                        "description": "Skip automated lean_falsify vacuity/counterexample audit (default false).",
                    },
                    "allow_falsify_warnings": {
                        "type": "boolean",
                        "description": "Allow proposing a draft even if lean_falsify flags a counterexample, refutation, or vacuity (default false).",
                    },
                },
                "required": ["slug", "challenge_code", "plain_english"],
            },
        },
        _handle_propose_challenge,
    ),
    (
        "proof_create_project",
        {
            "name": "proof_create_project",
            "description": (
                "Create a new Lean 4 proof-discovery project with a frozen Challenge.lean statement, "
                "hardlinked Mathlib workspace, comparator.json, and SQLite DAG ledger."
            ),
            "parameters": {
                "type": "object",
                "properties": {
                    "project_id": {"type": "string", "description": "Short lowercase slug (e.g. inf-primes, erdos-125)."},
                    "title": {"type": "string", "description": "Human-readable problem title."},
                    "description": {"type": "string", "description": "Optional problem background or source link."},
                    "challenge_code": {
                        "type": "string",
                        "description": "Complete Challenge.lean source importing Mathlib and stating the target theorem(s) with `by sorry`.",
                    },
                    "theorem_names": {
                        "type": "array",
                        "items": {"type": "string"},
                        "description": "Optional target theorem names; inferred from Challenge.lean when omitted.",
                    },
                    "initial_solution": {
                        "type": "string",
                        "description": "Optional initial src/Main.lean text (defaults to Challenge.lean).",
                    },
                    "verify_challenge": {
                        "type": "boolean",
                        "description": "Compile Challenge.lean via lake build before freezing SHA-256 and creating the project (default true).",
                    },
                },
                "required": ["project_id", "challenge_code"],
            },
        },
        _handle_create_project,
    ),
    (
        "proof_status",
        {
            "name": "proof_status",
            "description": (
                "Read proof-finder state: list all projects (omit project_id) or return one project's full "
                "lemma DAG, dependency edges, failed-approach attempt ledger, challenge integrity, and comparator verdicts."
            ),
            "parameters": {
                "type": "object",
                "properties": {
                    "project_id": {"type": "string", "description": "Optional project slug to inspect in detail."},
                    "lemma": {"type": "string", "description": "Optional lemma name or id to fetch with its full Lean source code and attempts."},
                    "manuscript_id": {"type": "integer", "description": "Optional manuscript id to fetch with its full markdown proof and referee report."},
                    "file": {"type": "string", "description": "Optional workspace-relative Lean file to read cleanly (e.g. 'Challenge.lean', 'src/Main.lean', 'src/Lemmas/Foo.lean') without touching host paths."},
                    "offset": {"type": "integer", "description": "1-based starting line number when reading a file via file= (default 1)."},
                    "limit": {"type": "integer", "description": "Max lines to return when reading a file via file= (default 300, max 600)."},
                    "include_code": {"type": "boolean", "description": "Include full Lean code for every lemma (default false — keeps large DAGs compact)."},
                    "all_lemmas": {"type": "boolean", "description": "Return every proved lemma in full instead of compact proved_index mode (default false)."},
                    "attempts_limit": {"type": "integer", "description": "Max recent attempts to include (default 20)."},
                    "include_environment": {"type": "boolean", "description": "Probe WSL/Lean/Mathlib runner health when listing projects."},
                },
            },
        },
        _handle_status,
    ),
    (
        "lean_check",
        {
            "name": "lean_check",
            "description": (
                "Check Lean 4 code in the persistent warm LSP server (Mathlib stays loaded in RAM). "
                "Omit project_id to check a standalone scratch snippet (e.g. drafting Challenge.lean, #check, #print axioms, "
                "or satisfiability examples) against the plugin's Mathlib base workspace. "
                "Returns compiler errors, warnings, info messages, explicit sorry_count, and elapsed_ms."
            ),
            "parameters": {
                "type": "object",
                "properties": {
                    "project_id": {
                        "type": "string",
                        "description": "Optional project slug. Omit to elaborate in standalone scratch mode against Mathlib.",
                    },
                    "rel_path": {"type": "string", "description": "Path under src/ (default src/Main.lean, or src/Scratch.lean in scratch mode)."},
                    "code": {"type": "string", "description": "Lean source to check (required in scratch mode; reads file from disk if omitted for a project)."},
                    "save": {"type": "boolean", "description": "Write code to rel_path on disk before checking (project mode only, default false)."},
                    "close": {"type": "boolean", "description": "Close the document in the LSP immediately after checking to free its Lean file worker memory (default false)."},
                    "timeout_seconds": {"type": "number", "description": "Optional timeout override."},
                },
            },
        },
        _handle_lean_check,
    ),
    (
        "lean_goal",
        {
            "name": "lean_goal",
            "description": (
                "Inspect the Lean 4 tactic goal state (`$/lean/plainGoal`), term goal, optional hover type, "
                "and optional code actions (`exact?`/`apply?` 'Try this:' edits) at a 1-indexed (line, col) "
                "position in the warm LSP server. Pass `end_line` to trace tactic goals after every non-blank "
                "line in `[line, end_line]` in one call. Omit project_id (and pass code) for scratch mode."
            ),
            "parameters": {
                "type": "object",
                "properties": {
                    "project_id": {"type": "string", "description": "Optional project slug (omit for scratch mode)."},
                    "rel_path": {"type": "string", "description": "Path under src/ (default src/Main.lean, or src/Scratch.lean in scratch mode)."},
                    "line": {"type": "integer", "description": "1-indexed line number (or start line when end_line is given)."},
                    "col": {"type": "integer", "description": "1-indexed column number (default 1; ignored when end_line is given)."},
                    "end_line": {"type": "integer", "description": "Optional 1-indexed inclusive end line to trace goals after every non-blank line in [line, end_line]."},
                    "code": {"type": "string", "description": "Lean source to sync before querying the goal (required in scratch mode)."},
                    "include_hover": {"type": "boolean", "description": "Also return textDocument/hover markdown (default false)."},
                    "include_code_actions": {"type": "boolean", "description": "Also return resolved textDocument/codeAction suggestions such as 'Try this:' edits (default false)."},
                    "timeout_seconds": {"type": "number", "description": "Optional timeout override."},
                },
                "required": ["line"],
            },
        },
        _handle_lean_goal,
    ),
    (
        "lean_attempts",
        {
            "name": "lean_attempts",
            "description": (
                "Try multiple candidate tactic/code replacements for 1-indexed lines [start_line, end_line] "
                "in memory inside the warm Lean LSP without modifying files on disk. Reuses elaboration snapshots "
                "before start_line across all candidates, returns diagnostics and resulting tactic goals for every "
                "attempt in one call, and restores the original document text afterwards."
            ),
            "parameters": {
                "type": "object",
                "properties": {
                    "project_id": {"type": "string", "description": "Optional project slug (omit for scratch mode)."},
                    "rel_path": {"type": "string", "description": "Path under src/ (default src/Main.lean, or src/Scratch.lean in scratch mode)."},
                    "start_line": {"type": "integer", "description": "1-indexed inclusive start line to replace."},
                    "end_line": {"type": "integer", "description": "1-indexed inclusive end line to replace."},
                    "attempts": {
                        "type": "array",
                        "items": {"type": "string"},
                        "description": "Candidate replacement blocks (up to 20), each possibly multi-line.",
                    },
                    "code": {"type": "string", "description": "Base Lean source (required in scratch mode; uses open doc or disk file if omitted in project mode)."},
                    "goal_line": {"type": "integer", "description": "Optional 1-indexed line where resulting goals are queried (defaults to end of replacement)."},
                    "goal_col": {"type": "integer", "description": "Optional 1-indexed column where resulting goals are queried."},
                    "timeout_seconds": {"type": "number", "description": "Optional overall batch timeout override."},
                    "per_attempt_timeout_seconds": {"type": "number", "description": "Optional per-attempt timeout cap (defaults to a fair share of the remaining batch budget when multiple attempts are given)."},
                },
                "required": ["start_line", "end_line", "attempts"],
            },
        },
        _handle_lean_attempts,
    ),
    (
        "lean_falsify",
        {
            "name": "lean_falsify",
            "description": (
                "Run automated counterexample search (`plausible`), vacuity auditing (proving hypotheses/domain imply False, "
                "plus duality witness search confirming hypothesis satisfiability even on undecidable conclusions), kernel "
                "refutation (`¬ T`), and triviality checks in memory inside the warm Lean LSP without modifying files on disk. "
                "Omit project_id (and pass code) for Phase 0 scratch mode."
            ),
            "parameters": {
                "type": "object",
                "properties": {
                    "project_id": {"type": "string", "description": "Optional project slug (omit for scratch mode)."},
                    "rel_path": {"type": "string", "description": "Readable workspace path when code is omitted (e.g. 'Challenge.lean', 'src/Main.lean', 'src/Lemmas/Foo.lean')."},
                    "code": {"type": "string", "description": "Lean source to audit (required in scratch mode; reads rel_path if omitted in project mode)."},
                    "theorem_names": {
                        "type": "array",
                        "items": {"type": "string"},
                        "description": "Optional target theorem names; inferred from code when omitted.",
                    },
                    "num_instances": {"type": "integer", "description": "Number of Plausible test instances per theorem (default 100, max 1000)."},
                    "max_size": {"type": "integer", "description": "Maximum Plausible sample size (default 100, max 1000)."},
                    "num_retries": {"type": "integer", "description": "Max Plausible precondition retries per instance (default 10, max 100)."},
                    "seed": {"type": "integer", "description": "Optional deterministic RNG seed for reproducible counterexamples."},
                    "check_vacuity": {"type": "boolean", "description": "Check whether hypotheses/domain imply False and seek a satisfiability witness when needed (default true)."},
                    "check_trivial": {"type": "boolean", "description": "Check whether theorems close immediately with fast core tactics (default true)."},
                    "timeout_seconds": {"type": "number", "description": "Optional timeout override."},
                },
            },
        },
        _handle_lean_falsify,
    ),
    (
        "lean_search",
        {
            "name": "lean_search",
            "description": (
                "Search Lean 4 declarations across Mathlib (and the project's src/ files when project_id is provided). "
                "Omit project_id to search Mathlib directly during Phase 0 drafting. "
                "Returns matching signatures and their exact `import Mathlib....` lines."
            ),
            "parameters": {
                "type": "object",
                "properties": {
                    "project_id": {"type": "string", "description": "Optional project slug; omit to search Mathlib directly."},
                    "query": {"type": "string", "description": "Space-separated tokens or name fragment to match on declaration lines."},
                    "scope": {"type": "string", "enum": ["all", "mathlib", "project"], "description": "Search scope (default all for a project, mathlib when project_id is omitted)."},
                    "limit": {"type": "integer", "description": "Max matches to return (default 25, max 100)."},
                },
                "required": ["query"],
            },
        },
        _handle_lean_search,
    ),
    (
        "proof_record_attempt",
        {
            "name": "proof_record_attempt",
            "description": (
                "Record a failed, stalled, partial, strategy_refuted, or disproved attempt in the project's persistent ledger "
                "so later workers avoid repeating dead ends. Use 'strategy_refuted' whenever a mathematical route/approach is killed "
                "(only use 'disproved' on a non-root sub-lemma whose statement itself is false; root Challenge.lean theorems are protected). "
                "Cannot promote a lemma to proved."
            ),
            "parameters": {
                "type": "object",
                "properties": {
                    "project_id": {"type": "string", "description": "Project slug."},
                    "lemma": {"type": "string", "description": "Lemma id or declaration name."},
                    "strategy": {"type": "string", "description": "Short description of the mathematical or tactic approach tried."},
                    "outcome": {
                        "type": "string",
                        "enum": ["failed", "stalled", "partial", "strategy_refuted", "disproved", "error"],
                    },
                    "lesson": {"type": "string", "description": "Concrete reason the approach failed or what partial fact was learned."},
                    "sorry_count": {"type": "integer", "description": "Remaining sorry count."},
                    "error_count": {"type": "integer", "description": "Compiler error count."},
                    "duration_ms": {"type": "integer", "description": "Elapsed attempt time in ms."},
                    "code": {"type": "string", "description": "Optional latest sketch text."},
                },
                "required": ["project_id", "lemma", "strategy", "outcome"],
            },
        },
        _handle_record_attempt,
    ),
    (
        "proof_decompose",
        {
            "name": "proof_decompose",
            "description": (
                "Decompose a stalled lemma into child sub-lemmas in the proof DAG. When parent_code is supplied, "
                "checks that the parent reduction skeleton compiles in Lean before adding the edges."
            ),
            "parameters": {
                "type": "object",
                "properties": {
                    "project_id": {"type": "string", "description": "Project slug."},
                    "parent_lemma": {"type": "string", "description": "Parent lemma id or declaration name."},
                    "sublemmas": {
                        "type": "array",
                        "items": {
                            "type": "object",
                            "properties": {
                                "name": {"type": "string"},
                                "statement": {"type": "string"},
                                "module_path": {"type": "string"},
                            },
                            "required": ["name", "statement"],
                        },
                        "description": "Child sub-lemmas needed to close parent_lemma.",
                    },
                    "parent_code": {"type": "string", "description": "Optional compiling parent skeleton referencing the sub-lemmas."},
                    "check_skeleton": {"type": "boolean", "description": "Compile-check parent_code via warm LSP first (default true)."},
                    "audit_stubs": {"type": "boolean", "description": "Run lean_falsify across the created sublemma stubs to catch false or vacuous statements before workers try to prove them (default false)."},
                },
                "required": ["project_id", "parent_lemma", "sublemmas"],
            },
        },
        _handle_decompose,
    ),
    (
        "proof_submit_lemma",
        {
            "name": "proof_submit_lemma",
            "description": (
                "Write a completed Lean proof under src/, run `lake build` and `#print axioms`, reject any `sorryAx` "
                "or non-standard axiom, and promote the lemma to `proved` in the ledger."
            ),
            "parameters": {
                "type": "object",
                "properties": {
                    "project_id": {"type": "string", "description": "Project slug."},
                    "lemma": {"type": "string", "description": "Lemma id or declaration name."},
                    "code": {"type": "string", "description": "Complete Lean module source proving the lemma without sorry."},
                    "module_path": {"type": "string", "description": "Optional path under src/*.lean (defaults to the lemma's module_path)."},
                },
                "required": ["project_id", "lemma", "code"],
            },
        },
        _handle_submit_lemma,
    ),
    (
        "proof_verify",
        {
            "name": "proof_verify",
            "description": (
                "Run or poll the final `lake comparator` verification gate inside `bwrap` (nanoda + Lean kernel, "
                "or `--paranoid` for all bundled checkers). Verifies Challenge.lean hash integrity first."
            ),
            "parameters": {
                "type": "object",
                "properties": {
                    "project_id": {"type": "string", "description": "Project slug."},
                    "mode": {"type": "string", "enum": ["plain", "paranoid"], "description": "Comparator mode (default plain)."},
                    "verification_id": {"type": "integer", "description": "Poll an existing verification run by id instead of starting a new one."},
                    "wait_seconds": {"type": "integer", "description": "Wait up to 45 seconds for fast runs to finish before returning (default 0)."},
                },
                "required": ["project_id"],
            },
        },
        _handle_verify,
    ),
    (
        "proof_write_manuscript",
        {
            "name": "proof_write_manuscript",
            "description": (
                "Save or revise a complete, self-contained informal proof manuscript in the project's research ledger "
                "(Phase A). Include the full end-to-end mathematical argument, explicit constants, named lemma breakdown, "
                "and the single hardest critical_bridge claim for the adversarial referee to stress-test."
            ),
            "parameters": {
                "type": "object",
                "properties": {
                    "project_id": {"type": "string", "description": "Project slug."},
                    "manuscript_id": {"type": "integer", "description": "Optional existing manuscript id to revise (bumps version)."},
                    "supersede_manuscript_id": {
                        "type": "integer",
                        "description": "Optional stalled drafting manuscript id to retire (mark 'superseded') atomically when opening a new drafting architecture (active draft cap is 2).",
                    },
                    "title": {"type": "string", "description": "Short descriptive title of this proof architecture."},
                    "architecture": {"type": "string", "description": "Mathematical lens (e.g. 'orthogonal graph / SDP', 'polynomial method', 'combinatorial counting')."},
                    "critical_bridge": {"type": "string", "description": "The single hardest load-bearing claim that the referee should try to falsify first."},
                    "body_markdown": {"type": "string", "description": "Complete self-contained proof manuscript in Markdown (definitions, lemmas, constants, full argument to Q.E.D.)."},
                    "status": {
                        "type": "string",
                        "enum": ["drafting", "under_review", "superseded"],
                        "description": "Set 'under_review' when ready for the adversarial referee (default), 'drafting' for an active WIP architecture (max 2 active drafts), or 'superseded' to retire a dead draft.",
                    },
                },
                "required": ["project_id", "title", "body_markdown"],
            },
        },
        _handle_write_manuscript,
    ),
    (
        "proof_review_manuscript",
        {
            "name": "proof_review_manuscript",
            "description": (
                "Record an independent Adversarial Referee verdict on a candidate proof manuscript. "
                "Use math_python to stress-test every quantitative bound and bridge claim before approving. "
                "Approving a manuscript automatically advances a research-phase campaign into Phase B (bulk Lean formalization)."
            ),
            "parameters": {
                "type": "object",
                "properties": {
                    "project_id": {"type": "string", "description": "Project slug."},
                    "manuscript_id": {"type": "integer", "description": "Manuscript id to review."},
                    "verdict": {"type": "string", "enum": ["approved", "needs_revision", "refuted"], "description": "Referee verdict."},
                    "referee_report": {"type": "string", "description": "Step-by-step audit: counterexamples found via math_python, exact gaps, or confirmation that every step holds."},
                    "referee_model": {"type": "string", "description": "Optional model identifier of the referee."},
                },
                "required": ["project_id", "manuscript_id", "verdict", "referee_report"],
            },
        },
        _handle_review_manuscript,
    ),
    (
        "proof_compile_blueprint",
        {
            "name": "proof_compile_blueprint",
            "description": (
                "Phase B top-down bulk blueprint compiler for 10-120 Lean modules. Writes stub .lean files under src/ "
                "(plus optional src/Main.lean wiring), verifies the entire skeleton compiles in a single locked `lake build`, "
                "resets the warm LSP, and registers the full multi-layer DAG so parallel workers can prove every layer simultaneously."
            ),
            "parameters": {
                "type": "object",
                "properties": {
                    "project_id": {"type": "string", "description": "Project slug."},
                    "modules": {
                        "type": "array",
                        "description": "Ordered list of blueprint module descriptors (from foundational leaves up to top-level reductions).",
                        "items": {
                            "type": "object",
                            "properties": {
                                "name": {"type": "string", "description": "Primary Lean theorem/lemma declaration name."},
                                "module_path": {"type": "string", "description": "Optional path under src/Lemmas/*.lean."},
                                "statement": {"type": "string", "description": "Lean theorem/lemma statement signature."},
                                "imports": {"type": "array", "items": {"type": "string"}, "description": "Lean imports (e.g. ['Mathlib', 'Lemmas.Base'])."},
                                "code": {"type": "string", "description": "Optional full Lean stub/module source (uses statement + sorry if omitted)."},
                                "parents": {"type": "array", "items": {"type": "string"}, "description": "Parent lemma names that depend on this module."},
                                "depends_on": {"type": "array", "items": {"type": "string"}, "description": "Child lemma names this module depends on."},
                            },
                            "required": ["name", "statement"],
                        },
                    },
                    "main_code": {"type": "string", "description": "Optional full src/Main.lean importing the top blueprint modules and proving the challenge theorem."},
                    "audit_stubs": {"type": "boolean", "description": "Run lean_falsify across written blueprint stubs (up to 25 modules) to catch false, vacuous, or 1-line trivial sublemmas before dispatching workers (default false)."},
                },
                "required": ["project_id", "modules"],
            },
        },
        _handle_compile_blueprint,
    ),
    (
        "proof_submit_disproof",
        {
            "name": "proof_submit_disproof",
            "description": (
                "Submit a formal Lean 4 counterexample / disproof of the frozen Challenge.lean root theorem. "
                "Writes src/Lemmas/Disproof.lean (which may `import Challenge` for definitions), runs `lake build`, "
                "verifies the Lean kernel contradiction bridge `(_root_.<disproof_theorem>) (_root_.<target_theorem>) : False`, "
                "and checks `#print axioms` allows ONLY standard axioms (zero sorryAx, zero native_decide). "
                "On acceptance, marks the project formally `disproved` and completes the campaign."
            ),
            "parameters": {
                "type": "object",
                "properties": {
                    "project_id": {"type": "string", "description": "Project slug."},
                    "code": {
                        "type": "string",
                        "description": "Complete Lean 4 source for src/Lemmas/Disproof.lean proving the negation of the target theorem.",
                    },
                    "disproof_theorem": {
                        "type": "string",
                        "description": "Fully qualified Lean theorem name in Disproof (e.g. Conway99Graph.disproof_main) having type `¬ <target_statement>`.",
                    },
                    "target_theorem": {
                        "type": "string",
                        "description": "Optional frozen Challenge.lean theorem name to refute (defaults to the project's primary theorem).",
                    },
                    "witness_summary": {
                        "type": "string",
                        "description": "Plain-English summary of the counterexample witness or refutation.",
                    },
                    "module_path": {
                        "type": "string",
                        "description": "Optional relative path under src/ (default src/Lemmas/Disproof.lean).",
                    },
                },
                "required": ["project_id", "code", "disproof_theorem"],
            },
        },
        _handle_submit_disproof,
    ),
    (
        "math_python",
        {
            "name": "math_python",
            "description": (
                "Run a sandboxed pure-Python mathematical experiment (read-only filesystem, network disabled via bwrap) "
                "for numerical conjectures, counterexample searches, symbolic algebra, linear algebra, or SMT queries. "
                "Uses sympy, numpy, mpmath, and z3 when installed in the runner's math venv, else Python stdlib. "
                "Use this instead of execute_code or terminal python for all autonomous experiments."
            ),
            "parameters": {
                "type": "object",
                "properties": {
                    "code": {"type": "string", "description": "Python code to execute; print concise results to stdout."},
                    "timeout_seconds": {"type": "number", "description": "Execution timeout in seconds (default 30, max 120)."},
                },
                "required": ["code"],
            },
        },
        _handle_math_python,
    ),
]
