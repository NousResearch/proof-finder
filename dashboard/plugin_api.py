"""Backend API routes for the proof-finder plugin, mounted at /api/plugins/proof-finder/.

Loaded standalone by Hermes's dashboard server, so sibling modules are imported through a
synthetic package bound to the plugin root. Long operations (``lake comparator``) run
asynchronously and return immediately so hosted routes never hit the 60-second deadline.
"""

from __future__ import annotations

import base64
import importlib
import sys
import types
from pathlib import Path
from typing import Any, Optional

from fastapi import APIRouter, Body, HTTPException
from fastapi.responses import Response

_PKG = "hermes_proof_finder_pkg"


def _mod(name: str):
    if _PKG not in sys.modules:
        pkg = types.ModuleType(_PKG)
        pkg.__path__ = [str(Path(__file__).resolve().parent.parent)]
        pkg.__package__ = _PKG
        sys.modules[_PKG] = pkg
    return importlib.import_module(f"{_PKG}.{name}")


router = APIRouter()


@router.get("/status")
def get_status() -> dict[str, Any]:
    runner_mod = _mod("runner")
    store_mod = _mod("store")
    lsp_mod = _mod("lean_lsp")

    r = runner_mod.LeanRunner(runner_mod.load_runner_config())
    env = r.probe_environment()
    projects = store_mod.list_projects()
    running_verifications = [
        p["latest_verification"]
        for p in projects
        if p.get("latest_verification") and p["latest_verification"].get("status") == "running"
    ]
    total_lemmas = sum(p["lemma_counts"]["total"] for p in projects)
    closed_lemmas = sum(p["lemma_counts"]["closed"] for p in projects)
    return {
        "environment": env,
        "projects_count": len(projects),
        "total_lemmas": total_lemmas,
        "closed_lemmas": closed_lemmas,
        "running_verifications": len(running_verifications),
        "active_lsp_workspaces": lsp_mod.get_lsp_pool().active_workspaces(),
    }


@router.post("/setup")
def start_setup(payload: Optional[dict[str, Any]] = Body(default=None)) -> dict[str, Any]:
    runner_mod = _mod("runner")
    body = payload or {}
    r = runner_mod.LeanRunner(runner_mod.load_runner_config())
    seed_from = str(body.get("seed_from") or "").strip() or None
    toolchain = (
        str(body.get("lean_toolchain") or "").strip()
        or r.config.lean_toolchain
        or runner_mod._DEFAULT_LEAN_TOOLCHAIN
    )
    try:
        return r.start_base_setup(seed_from=seed_from, lean_toolchain=toolchain)
    except Exception as exc:
        raise HTTPException(status_code=500, detail=str(exc)) from exc


@router.get("/drafts")
def list_drafts(status: Optional[str] = None) -> dict[str, Any]:
    store_mod = _mod("store")
    try:
        return {"drafts": store_mod.list_challenge_drafts(status=status)}
    except ValueError as exc:
        raise HTTPException(status_code=400, detail=str(exc)) from exc


@router.get("/drafts/{draft_id}")
def get_draft(draft_id: str) -> dict[str, Any]:
    store_mod = _mod("store")
    draft = store_mod.get_challenge_draft(draft_id)
    if not draft:
        raise HTTPException(status_code=404, detail=f"Draft {draft_id!r} not found.")
    return {"draft": draft}


@router.post("/drafts/{draft_id}/lock")
def lock_draft(draft_id: str, payload: Optional[dict[str, Any]] = Body(default=None)) -> dict[str, Any]:
    store_mod = _mod("store")
    proj_mod = _mod("lean_project")
    events_mod = _mod("events")
    draft = store_mod.get_challenge_draft(draft_id)
    if not draft:
        raise HTTPException(status_code=404, detail=f"Draft {draft_id!r} not found.")
    if draft["status"] == "locked" and draft["locked_project_id"]:
        existing = store_mod.get_project_detail(draft["locked_project_id"])
        return {"draft": draft, "project": existing, "already_locked": True}

    body = payload or {}
    slug = str(body.get("slug") or draft["slug"]).strip()
    title = str(body.get("title") or draft["title"]).strip()
    description = str(body.get("description") if body.get("description") is not None else draft["description"]).strip()
    challenge_code = str(body.get("challenge_code") or draft["challenge_code"])
    blind = bool(body["blind"]) if "blind" in body else bool(draft["blind"])
    theorem_names = body.get("theorem_names") or None
    try:
        parsed = proj_mod.parse_theorems_from_challenge(challenge_code, theorem_names)
        resolved_names = [item["name"] for item in parsed]
        project = proj_mod.init_project(
            project_id=slug,
            title=title or slug,
            description=description,
            challenge_code=challenge_code,
            theorem_names=resolved_names,
        )
        updated = store_mod.update_challenge_draft(
            draft_id,
            slug=project["id"],
            title=project["title"],
            description=description,
            challenge_code=challenge_code,
            theorem_names=resolved_names,
            blind=blind,
            status="locked",
            locked_project_id=project["id"],
        )
        events_mod.emit_event("draft.locked", {"draft_id": draft_id, "project_id": project["id"]})
        campaign = None
        if body.get("start_campaign"):
            camp_mod = _mod("campaigns")
            campaign = camp_mod.start_campaign(
                project["id"],
                max_rounds=int(body.get("max_rounds") or 6),
                workers_per_round=int(body.get("workers_per_round") or 6),
                max_cost_usd=float(body.get("max_cost_usd") or 0.0),
                plateau_rounds=int(body["plateau_rounds"]) if body.get("plateau_rounds") is not None else 3,
                model_override=str(body.get("model_override") or ""),
                provider_override=str(body.get("provider_override") or ""),
                reasoning_effort=str(body.get("reasoning_effort") or ""),
                phase=str(body.get("phase") or "research"),
                referee_model=str(body.get("referee_model") or ""),
                referee_provider=str(body.get("referee_provider") or ""),
                referee_effort=str(body.get("referee_effort") or ""),
                falsification_track=(
                    bool(body["falsification_track"]) if "falsification_track" in body else True
                ),
                blind=blind,
                hint=str(body.get("hint") or ""),
            )
        return {"draft": updated, "project": project, "campaign": campaign, "already_locked": False}
    except ValueError as exc:
        raise HTTPException(status_code=400, detail=str(exc)) from exc
    except Exception as exc:
        raise HTTPException(status_code=500, detail=str(exc)) from exc


@router.post("/drafts/{draft_id}/dismiss")
def dismiss_draft(draft_id: str) -> dict[str, Any]:
    store_mod = _mod("store")
    events_mod = _mod("events")
    try:
        updated = store_mod.update_challenge_draft(draft_id, status="dismissed")
        events_mod.emit_event("draft.dismissed", {"draft_id": draft_id})
        return {"draft": updated}
    except KeyError as exc:
        raise HTTPException(status_code=404, detail=str(exc)) from exc


@router.get("/projects")
def list_projects() -> dict[str, Any]:
    store_mod = _mod("store")
    return {"projects": store_mod.list_projects()}


@router.post("/projects")
def create_project(payload: dict[str, Any] = Body(...)) -> dict[str, Any]:
    proj_mod = _mod("lean_project")
    try:
        detail = proj_mod.init_project(
            project_id=str(payload.get("project_id") or ""),
            title=str(payload.get("title") or payload.get("project_id") or ""),
            description=str(payload.get("description") or ""),
            challenge_code=str(payload.get("challenge_code") or ""),
            theorem_names=payload.get("theorem_names"),
            initial_solution=payload.get("initial_solution"),
            verify_challenge=bool(payload.get("verify_challenge", True)),
        )
        return {"project": detail}
    except ValueError as exc:
        raise HTTPException(status_code=400, detail=str(exc)) from exc
    except Exception as exc:
        raise HTTPException(status_code=500, detail=str(exc)) from exc


@router.get("/projects/{project_id}")
def get_project(project_id: str, attempts_limit: int = 40) -> dict[str, Any]:
    store_mod = _mod("store")
    proj_mod = _mod("lean_project")
    runner_mod = _mod("runner")
    camp_mod = _mod("campaigns")
    r = runner_mod.LeanRunner(runner_mod.load_runner_config())
    try:
        proj_mod.reconcile_running_verification(project_id, runner=r)
    except Exception:
        pass
    try:
        detail = store_mod.get_project_detail(project_id, attempts_limit=max(1, min(attempts_limit, 200)))
    except KeyError as exc:
        raise HTTPException(status_code=404, detail=str(exc)) from exc

    detail["challenge_integrity"] = proj_mod.check_challenge_integrity(detail, runner=r)
    try:
        detail["challenge_code"] = r.read_text(f"{detail['workspace_path'].rstrip('/')}/Challenge.lean")
    except Exception:
        detail["challenge_code"] = ""
    try:
        detail["campaign"] = camp_mod.reconcile_campaign(project_id, auto_advance=True)
    except Exception:
        detail["campaign"] = store_mod.get_latest_campaign(project_id)
    try:
        paper_mod = _mod("paper_pipeline")
        detail["paper_run"] = paper_mod.reconcile_paper_run(project_id, auto_advance=True, runner=r)
    except Exception:
        detail["paper_run"] = store_mod.get_latest_paper_run(project_id)
    return {"project": detail}


@router.post("/projects/{project_id}/campaign/start")
def start_project_campaign(project_id: str, payload: Optional[dict[str, Any]] = Body(default=None)) -> dict[str, Any]:
    camp_mod = _mod("campaigns")
    body = payload or {}
    try:
        camp = camp_mod.start_campaign(
            project_id,
            max_rounds=int(body.get("max_rounds") or 5),
            workers_per_round=int(body.get("workers_per_round") or 3),
            max_cost_usd=float(body.get("max_cost_usd") or 0.0),
            plateau_rounds=int(body["plateau_rounds"]) if body.get("plateau_rounds") is not None else 2,
            model_override=str(body.get("model_override") or ""),
            provider_override=str(body.get("provider_override") or ""),
            reasoning_effort=str(body.get("reasoning_effort") or ""),
            phase=str(body.get("phase") or "direct"),
            referee_model=str(body.get("referee_model") or ""),
            referee_provider=str(body.get("referee_provider") or ""),
            referee_effort=str(body.get("referee_effort") or ""),
            blind=bool(body.get("blind", False)),
            falsification_track=bool(body.get("falsification_track", True)),
            hint=str(body.get("hint") or ""),
        )
        return {"campaign": camp}
    except KeyError as exc:
        raise HTTPException(status_code=404, detail=str(exc)) from exc
    except Exception as exc:
        raise HTTPException(status_code=500, detail=str(exc)) from exc


@router.post("/projects/{project_id}/campaign/pause")
def pause_project_campaign(project_id: str) -> dict[str, Any]:
    camp_mod = _mod("campaigns")
    try:
        camp = camp_mod.pause_campaign(project_id)
        return {"campaign": camp}
    except Exception as exc:
        raise HTTPException(status_code=500, detail=str(exc)) from exc


@router.post("/projects/{project_id}/campaign/continue")
def continue_project_campaign(project_id: str, payload: Optional[dict[str, Any]] = Body(default=None)) -> dict[str, Any]:
    camp_mod = _mod("campaigns")
    body = payload or {}
    try:
        camp = camp_mod.continue_campaign(
            project_id,
            add_rounds=int(body.get("add_rounds") or 3),
            workers_per_round=int(body["workers_per_round"]) if body.get("workers_per_round") is not None else None,
            max_cost_usd=float(body["max_cost_usd"]) if body.get("max_cost_usd") is not None else None,
            plateau_rounds=int(body["plateau_rounds"]) if body.get("plateau_rounds") is not None else None,
            phase=str(body["phase"]) if body.get("phase") is not None else None,
            referee_model=str(body["referee_model"]) if body.get("referee_model") is not None else None,
            referee_provider=str(body["referee_provider"]) if body.get("referee_provider") is not None else None,
            referee_effort=str(body["referee_effort"]) if body.get("referee_effort") is not None else None,
            hint=str(body.get("hint") or ""),
            model_override=str(body["model_override"]) if body.get("model_override") is not None else None,
            provider_override=str(body["provider_override"]) if body.get("provider_override") is not None else None,
            reasoning_effort=str(body["reasoning_effort"]) if body.get("reasoning_effort") is not None else None,
        )
        return {"campaign": camp}
    except KeyError as exc:
        raise HTTPException(status_code=404, detail=str(exc)) from exc
    except Exception as exc:
        raise HTTPException(status_code=500, detail=str(exc)) from exc


@router.post("/projects/{project_id}/campaign/hint")
def hint_project_campaign(project_id: str, payload: dict[str, Any] = Body(...)) -> dict[str, Any]:
    camp_mod = _mod("campaigns")
    try:
        camp = camp_mod.add_campaign_hint(project_id, str(payload.get("hint") or ""))
        return {"campaign": camp}
    except KeyError as exc:
        raise HTTPException(status_code=404, detail=str(exc)) from exc
    except ValueError as exc:
        raise HTTPException(status_code=400, detail=str(exc)) from exc


@router.delete("/projects/{project_id}/campaign/hint")
def remove_project_campaign_hint(project_id: str, index: Optional[int] = None) -> dict[str, Any]:
    camp_mod = _mod("campaigns")
    try:
        camp = camp_mod.remove_campaign_hint(project_id, index=index, clear_all=(index is None))
        return {"campaign": camp}
    except KeyError as exc:
        raise HTTPException(status_code=404, detail=str(exc)) from exc
    except ValueError as exc:
        raise HTTPException(status_code=400, detail=str(exc)) from exc


@router.patch("/projects/{project_id}/campaign/config")
def update_project_campaign_config(project_id: str, payload: dict[str, Any] = Body(...)) -> dict[str, Any]:
    camp_mod = _mod("campaigns")
    try:
        camp = camp_mod.update_campaign_config(
            project_id,
            workers_per_round=int(payload["workers_per_round"]) if payload.get("workers_per_round") is not None else None,
            max_rounds=int(payload["max_rounds"]) if payload.get("max_rounds") is not None else None,
            max_cost_usd=float(payload["max_cost_usd"]) if payload.get("max_cost_usd") is not None else None,
            plateau_rounds=int(payload["plateau_rounds"]) if payload.get("plateau_rounds") is not None else None,
            blind=bool(payload["blind"]) if payload.get("blind") is not None else None,
            falsification_track=(
                bool(payload["falsification_track"]) if payload.get("falsification_track") is not None else None
            ),
            phase=str(payload["phase"]) if payload.get("phase") is not None else None,
            model_override=str(payload["model_override"]) if payload.get("model_override") is not None else None,
            provider_override=str(payload["provider_override"]) if payload.get("provider_override") is not None else None,
            reasoning_effort=str(payload["reasoning_effort"]) if payload.get("reasoning_effort") is not None else None,
            referee_model=str(payload["referee_model"]) if payload.get("referee_model") is not None else None,
            referee_provider=str(payload["referee_provider"]) if payload.get("referee_provider") is not None else None,
            referee_effort=str(payload["referee_effort"]) if payload.get("referee_effort") is not None else None,
        )
        return {"campaign": camp}
    except KeyError as exc:
        raise HTTPException(status_code=404, detail=str(exc)) from exc
    except ValueError as exc:
        raise HTTPException(status_code=400, detail=str(exc)) from exc


@router.post("/projects/{project_id}/campaign/spawn-worker")
def spawn_project_campaign_worker(project_id: str, payload: Optional[dict[str, Any]] = Body(default=None)) -> dict[str, Any]:
    camp_mod = _mod("campaigns")
    body = payload or {}
    try:
        res = camp_mod.spawn_extra_worker(
            project_id,
            target_lemma=str(body.get("target_lemma") or ""),
            strategy=str(body.get("strategy") or ""),
        )
        return res
    except KeyError as exc:
        raise HTTPException(status_code=404, detail=str(exc)) from exc
    except ValueError as exc:
        raise HTTPException(status_code=400, detail=str(exc)) from exc


@router.get("/projects/{project_id}/campaign/log")
def get_project_campaign_log(project_id: str, tail_bytes: int = 16384) -> dict[str, Any]:
    camp_mod = _mod("campaigns")
    return camp_mod.read_live_campaign_log(project_id, tail_bytes=max(1024, min(int(tail_bytes), 131072)))


@router.get("/projects/{project_id}/campaign/activity")
def get_project_campaign_activity(project_id: str) -> dict[str, Any]:
    camp_mod = _mod("campaigns")
    return camp_mod.read_live_campaign_log(project_id, tail_bytes=4096)


@router.delete("/projects/{project_id}")
def delete_project(project_id: str) -> dict[str, Any]:
    store_mod = _mod("store")
    lsp_mod = _mod("lean_lsp")
    events_mod = _mod("events")
    camp_mod = _mod("campaigns")
    proj = store_mod.get_project(project_id)
    if not proj:
        raise HTTPException(status_code=404, detail=f"Project {project_id!r} not found.")
    try:
        camp_mod.pause_campaign(project_id, quiet=True)
    except Exception:
        pass
    lsp_mod.get_lsp_pool().reset_workspace(proj["workspace_path"])
    deleted = store_mod.delete_project(project_id)
    events_mod.emit_event("project.deleted", {"project_id": project_id})
    return {"deleted": deleted, "project_id": project_id}


@router.post("/projects/{project_id}/verify")
def verify_project(project_id: str, payload: Optional[dict[str, Any]] = Body(default=None)) -> dict[str, Any]:
    proj_mod = _mod("lean_project")
    body = payload or {}
    mode = str(body.get("mode") or "plain").strip().lower()
    try:
        # Always return immediately on HTTP routes to avoid the 60s hosted timeout.
        res = proj_mod.start_comparator(project_id=project_id, mode=mode, wait_seconds=0)
        return res
    except KeyError as exc:
        raise HTTPException(status_code=404, detail=str(exc)) from exc
    except ValueError as exc:
        raise HTTPException(status_code=400, detail=str(exc)) from exc
    except Exception as exc:
        raise HTTPException(status_code=500, detail=str(exc)) from exc


@router.get("/projects/{project_id}/verifications/{verification_id}")
def get_verification(project_id: str, verification_id: int) -> dict[str, Any]:
    store_mod = _mod("store")
    v = store_mod.get_verification(verification_id)
    if not v or v["project_id"] != project_id:
        raise HTTPException(status_code=404, detail=f"Verification {verification_id} not found.")
    return {"verification": v}


@router.get("/lemmas/{lemma_id:path}")
def get_lemma(lemma_id: str) -> dict[str, Any]:
    store_mod = _mod("store")
    try:
        return {"lemma": store_mod.get_lemma_detail(lemma_id)}
    except KeyError as exc:
        raise HTTPException(status_code=404, detail=str(exc)) from exc


@router.post("/lemmas/{lemma_id:path}/check")
def check_lemma(lemma_id: str, payload: Optional[dict[str, Any]] = Body(default=None)) -> dict[str, Any]:
    store_mod = _mod("store")
    lsp_mod = _mod("lean_lsp")
    runner_mod = _mod("runner")
    proj_mod = _mod("lean_project")
    lemma = store_mod.get_lemma(lemma_id)
    if not lemma:
        raise HTTPException(status_code=404, detail=f"Lemma {lemma_id!r} not found.")
    proj = store_mod.get_project(lemma["project_id"])
    if not proj:
        raise HTTPException(status_code=404, detail=f"Project {lemma['project_id']!r} not found.")
    body = payload or {}
    rel_path = proj_mod._validate_src_rel_path(lemma["module_path"])
    r = runner_mod.LeanRunner(runner_mod.load_runner_config())
    ws = proj["workspace_path"].rstrip("/")
    code = body.get("code")
    if code is None:
        try:
            code = r.read_text(f"{ws}/{rel_path}")
        except Exception:
            code = lemma["code"]
    try:
        sess = lsp_mod.get_lsp_pool().get(ws, runner=r)
        # Keep under the 60s hosted REST deadline.
        result = sess.check_code(rel_path, str(code), timeout=40.0)
        return {"check": result}
    except TimeoutError as exc:
        raise HTTPException(status_code=504, detail=str(exc)) from exc
    except Exception as exc:
        raise HTTPException(status_code=500, detail=str(exc)) from exc


# ---------------------------------------------------------------------------
# Phase C — Adversarial paper-building routes
# ---------------------------------------------------------------------------


@router.post("/projects/{project_id}/paper/start")
def start_project_paper(project_id: str, payload: Optional[dict[str, Any]] = Body(default=None)) -> dict[str, Any]:
    paper_mod = _mod("paper_pipeline")
    body = payload or {}
    try:
        raw_companions = body.get("companion_project_ids")
        companions = [str(c).strip() for c in raw_companions if str(c).strip()] if isinstance(raw_companions, list) else None
        run = paper_mod.start_paper_run(
            project_id,
            start_with_referee=bool(body.get("start_with_referee", False)),
            max_revisions=int(body["max_revisions"]) if body.get("max_revisions") is not None else 2,
            author_model=str(body.get("author_model") or ""),
            author_provider=str(body.get("author_provider") or ""),
            author_effort=str(body.get("author_effort") or ""),
            referee_model=str(body.get("referee_model") or ""),
            referee_provider=str(body.get("referee_provider") or ""),
            referee_effort=str(body.get("referee_effort") or ""),
            notes=str(body.get("notes") or ""),
            companion_project_ids=companions,
        )
        return {"paper_run": run}
    except KeyError as exc:
        raise HTTPException(status_code=404, detail=str(exc)) from exc
    except ValueError as exc:
        raise HTTPException(status_code=400, detail=str(exc)) from exc
    except Exception as exc:
        raise HTTPException(status_code=500, detail=str(exc)) from exc


@router.post("/projects/{project_id}/paper/pause")
def pause_project_paper(project_id: str) -> dict[str, Any]:
    paper_mod = _mod("paper_pipeline")
    try:
        run = paper_mod.pause_paper_run(project_id)
        return {"paper_run": run}
    except KeyError as exc:
        raise HTTPException(status_code=404, detail=str(exc)) from exc


@router.post("/projects/{project_id}/paper/continue")
def continue_project_paper(project_id: str, payload: Optional[dict[str, Any]] = Body(default=None)) -> dict[str, Any]:
    paper_mod = _mod("paper_pipeline")
    body = payload or {}
    try:
        run = paper_mod.continue_paper_run(
            project_id,
            extra_revisions=int(body["extra_revisions"]) if body.get("extra_revisions") is not None else 1,
            notes=str(body.get("notes") or ""),
        )
        return {"paper_run": run}
    except KeyError as exc:
        raise HTTPException(status_code=404, detail=str(exc)) from exc
    except Exception as exc:
        raise HTTPException(status_code=500, detail=str(exc)) from exc


@router.get("/projects/{project_id}/paper/artifacts")
def get_project_paper_artifacts(project_id: str) -> dict[str, Any]:
    paper_mod = _mod("paper_pipeline")
    try:
        paper_mod.reconcile_paper_run(project_id, auto_advance=True)
        return paper_mod.read_paper_artifacts(project_id)
    except KeyError as exc:
        raise HTTPException(status_code=404, detail=str(exc)) from exc
    except Exception as exc:
        raise HTTPException(status_code=500, detail=str(exc)) from exc


@router.get("/projects/{project_id}/paper/pdf")
def get_project_paper_pdf(project_id: str) -> Response:
    paper_mod = _mod("paper_pipeline")
    try:
        pdf_bytes = paper_mod.read_paper_pdf_bytes(project_id)
        return Response(
            content=pdf_bytes,
            media_type="application/pdf",
            headers={"Content-Disposition": f'inline; filename="{project_id}-paper.pdf"'},
        )
    except KeyError as exc:
        raise HTTPException(status_code=404, detail=str(exc)) from exc
    except FileNotFoundError as exc:
        raise HTTPException(status_code=404, detail=str(exc)) from exc
    except Exception as exc:
        raise HTTPException(status_code=500, detail=str(exc)) from exc


@router.get("/projects/{project_id}/paper/pdf/data")
def get_project_paper_pdf_data(project_id: str) -> dict[str, Any]:
    """The compiled PDF as base64 JSON, for the Desktop UI's ``ctx.rest`` door.

    ``ctx.rest`` is the only path that reaches the gateway with auth on every client (Desktop on a
    local or remote gateway, the Webapp with a session token or cookie login), and it speaks JSON,
    so the panel decodes this into a ``blob:`` URL instead of linking ``/paper/pdf`` directly.
    """
    paper_mod = _mod("paper_pipeline")
    max_bytes = getattr(paper_mod, "MAX_INLINE_PAPER_PDF_BYTES", 32 * 1024 * 1024)
    too_large_exc = getattr(paper_mod, "PaperPdfTooLargeError", ValueError)
    try:
        pdf_bytes = paper_mod.read_paper_pdf_bytes(project_id, max_bytes=max_bytes)
    except (KeyError, FileNotFoundError) as exc:
        raise HTTPException(status_code=404, detail=str(exc)) from exc
    except too_large_exc as exc:
        raise HTTPException(status_code=413, detail=str(exc)) from exc
    except Exception as exc:
        raise HTTPException(status_code=500, detail=str(exc)) from exc
    if len(pdf_bytes) > max_bytes:
        raise HTTPException(
            status_code=413,
            detail=f"Compiled PDF is too large for inline display ({len(pdf_bytes):,} bytes > {max_bytes:,} byte limit).",
        )
    return {
        "project_id": project_id,
        "filename": f"{project_id}-paper.pdf",
        "bytes": len(pdf_bytes),
        "pdf_base64": base64.b64encode(pdf_bytes).decode("ascii"),
    }
