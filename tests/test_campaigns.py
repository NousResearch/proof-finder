"""Offline unit and concurrency tests for campaigns.py lifecycle, usage, and stall-streak invariants."""

from __future__ import annotations

import importlib
import json
import sqlite3
import threading
import time
import types
from pathlib import Path

import pytest


def _load_mods(pf_pkg: str):
    store = importlib.import_module(f"{pf_pkg}.store")
    camp = importlib.import_module(f"{pf_pkg}.campaigns")
    return store, camp


@pytest.fixture(autouse=True)
def _clear_session_cache(pf_pkg):
    camp = importlib.import_module(f"{pf_pkg}.campaigns")
    camp._TASK_SESSION_CACHE.clear()
    yield
    camp._TASK_SESSION_CACHE.clear()


def _create_project(store, project_id: str = "camp-demo", *, status: str | None = None):
    store.create_project(
        project_id=project_id,
        title=f"Project {project_id}",
        description="",
        workspace_path=f"/tmp/{project_id}",
        runner_mode="local",
        wsl_distro="",
        challenge_sha256="a" * 64,
        theorem_names=["main_thm"],
        root_lemmas=[
            {
                "name": "main_thm",
                "module_path": "src/Main.lean",
                "statement": "theorem main_thm : True",
            }
        ],
    )
    if status is not None:
        with store.connect() as conn:
            conn.execute("UPDATE projects SET status = ? WHERE id = ?", (status, project_id))


def _make_fake_kanban(
    tasks: dict[str, dict],
    *,
    logs: dict[str, str] | None = None,
    log_dir: Path | None = None,
    archived: list[str] | None = None,
    created: list[dict] | None = None,
    with_log_path_helper: bool = False,
):
    logs_map = logs if logs is not None else {}
    archived_list = archived if archived is not None else []
    created_list = created if created is not None else []

    class _FakeTask:
        def __init__(self, data: dict):
            self.__dict__.update(data)

    class _FakeConn:
        def close(self) -> None:
            pass

    class _FakeKanbanDB:
        @staticmethod
        def create_task(conn, **kwargs):
            tid = f"tk-{len(tasks) + 1}"
            rec = {
                "id": tid,
                "title": kwargs.get("title", ""),
                "body": kwargs.get("body", ""),
                "status": "ready",
                "assignee": kwargs.get("assignee", "default"),
                "result": "",
                "model_override": kwargs.get("model_override", ""),
                "provider_override": kwargs.get("provider_override", ""),
                "reasoning_effort": kwargs.get("reasoning_effort", ""),
            }
            tasks[tid] = rec
            created_list.append(dict(rec))
            return tid

        @staticmethod
        def get_task(conn, tid: str):
            return _FakeTask(tasks[tid]) if tid in tasks else None

        @staticmethod
        def list_runs(conn, tid: str):
            return []

        @staticmethod
        def read_worker_log(tid: str, tail_bytes=None, board=None):
            raw = logs_map.get(tid, "")
            if tail_bytes is None:
                return raw
            encoded = raw.encode("utf-8")
            if len(encoded) <= tail_bytes:
                return raw
            return encoded[-tail_bytes:].decode("utf-8", errors="replace")

        @staticmethod
        def reclaim_task(conn, tid: str, reason=None):
            if tid in tasks:
                tasks[tid]["status"] = "ready"
            return True

        @staticmethod
        def archive_task(conn, tid: str):
            archived_list.append(tid)
            if tid in tasks:
                tasks[tid]["status"] = "archived"

        @staticmethod
        def add_comment(conn, tid: str, author: str, body: str):
            pass

    if with_log_path_helper and log_dir is not None:

        @staticmethod
        def _worker_log_path(tid: str, *, board=None) -> Path:
            return log_dir / f"{tid}.log"

        _FakeKanbanDB.worker_log_path = _worker_log_path

    fake_boards = types.SimpleNamespace(create_board=lambda slug, **kwargs: {"slug": slug})
    fake_connect = types.SimpleNamespace(connect=lambda board=None: _FakeConn())
    fake_dispatch = types.SimpleNamespace(dispatch_once=lambda conn, **kwargs: None)
    return _FakeKanbanDB, fake_boards, fake_connect, fake_dispatch


def _make_state_db(path: Path) -> Path:
    con = sqlite3.connect(path)
    con.executescript(
        """
        CREATE TABLE sessions (
            id TEXT PRIMARY KEY, parent_session_id TEXT, title TEXT, model TEXT,
            message_count INTEGER, tool_call_count INTEGER,
            input_tokens INTEGER, output_tokens INTEGER, cache_read_tokens INTEGER,
            estimated_cost_usd REAL, actual_cost_usd REAL,
            started_at REAL, ended_at REAL, last_activity_at REAL
        );
        CREATE TABLE messages (
            id INTEGER PRIMARY KEY AUTOINCREMENT, session_id TEXT, role TEXT,
            tool_name TEXT, tool_calls TEXT, content TEXT, timestamp REAL
        );
        """
    )
    con.execute(
        "INSERT INTO sessions VALUES ('s-r1', NULL, 'R1', 'test-model', 4, 2, 1000, 2000, 0, 10.0, 10.0, 1.0, NULL, 2.0)"
    )
    con.execute(
        "INSERT INTO messages (session_id, role, tool_name, content, timestamp) VALUES (?, 'tool', 'lean_search', ?, 1.5)",
        ("s-r1", json.dumps({"query": "Nat.add", "results": []})),
    )
    con.commit()
    con.close()
    return path


@pytest.mark.parametrize("with_log_path_helper", [True, False])
def test_session_id_head_parsing_enforces_max_cost_usd_and_activity(
    pf_db, pf_pkg, tmp_path: Path, monkeypatch, with_log_path_helper: bool
):
    store, camp_mod = _load_mods(pf_pkg)
    camp_mod._TASK_SESSION_CACHE.clear()

    sdb = _make_state_db(tmp_path / "state.db")
    log_text = "Session: s-r1\n" + ("worker progress line padding\n" * 240)
    assert len(log_text.encode("utf-8")) > 5120
    if with_log_path_helper:
        (tmp_path / "tk-1.log").write_text(log_text, encoding="utf-8")

    tasks: dict[str, dict] = {}
    logs = {"tk-1": log_text}
    fake_mods = _make_fake_kanban(
        tasks,
        logs=logs,
        log_dir=tmp_path,
        with_log_path_helper=with_log_path_helper,
    )
    monkeypatch.setattr(camp_mod, "_kanban_modules", lambda: fake_mods)
    monkeypatch.setattr(camp_mod, "_nudge_dispatcher_async", lambda board="proof-finder": None)

    _create_project(store, "spend-head")
    camp = camp_mod.start_campaign("spend-head", max_rounds=5, max_cost_usd=5.0, plateau_rounds=0)
    assert camp["current_round"] == 1

    # Clear cache to simulate a fresh process/plugin reload after a >5 KB log has been written.
    camp_mod._TASK_SESSION_CACHE.clear()
    tasks["tk-1"]["status"] = "done"

    usage = camp_mod.compute_campaign_usage(store.get_latest_campaign("spend-head"), state_db_path=sdb)
    assert usage["total_cost_usd"] == 10.0

    camp_mod._TASK_SESSION_CACHE.clear()
    rec = camp_mod.reconcile_campaign("spend-head", auto_advance=True, state_db_path=sdb)
    assert rec is not None
    assert rec["status"] == "paused"
    assert "budget cap" in rec["last_error"].lower()
    assert rec["current_round"] == 1
    assert rec["usage"]["total_cost_usd"] == 10.0
    assert rec["activity"]["session_id"] == "s-r1"
    assert rec["activity"]["orchestrator"]["status"] == "done"

    camp_mod._TASK_SESSION_CACHE.clear()
    live_log = camp_mod.read_live_campaign_log("spend-head", tail_bytes=2048, state_db_path=sdb)
    assert live_log["activity"]["session_id"] == "s-r1"
    assert live_log["activity"]["orchestrator"]["status"] == "done"


def test_pause_campaign_serializes_against_reconcile_auto_advance(pf_db, pf_pkg, monkeypatch):
    store, camp_mod = _load_mods(pf_pkg)
    camp_mod._TASK_SESSION_CACHE.clear()

    tasks: dict[str, dict] = {}
    archived: list[str] = []
    fake_mods = _make_fake_kanban(tasks, archived=archived)
    monkeypatch.setattr(camp_mod, "_kanban_modules", lambda: fake_mods)
    monkeypatch.setattr(camp_mod, "_nudge_dispatcher_async", lambda board="proof-finder": None)
    monkeypatch.setattr(camp_mod, "_state_db_path", lambda: None)

    _create_project(store, "race-demo")
    camp_mod.start_campaign("race-demo", max_rounds=5, plateau_rounds=0)
    tasks["tk-1"]["status"] = "done"

    entered_reconcile = threading.Event()
    reconcile_done = threading.Event()
    pause_finished_at: list[float] = []
    reconcile_exited_at: list[float] = []
    errors: list[BaseException] = []

    def _slow_usage(camp, *, state_db_path=None):
        entered_reconcile.set()
        time.sleep(0.2)
        return {
            "total_cost_usd": 0.0,
            "input_tokens": 0,
            "output_tokens": 0,
            "total_tokens": 0,
            "session_count": 0,
            "by_round": {},
        }

    monkeypatch.setattr(camp_mod, "compute_campaign_usage", _slow_usage)

    def _run_reconcile():
        try:
            camp_mod.reconcile_campaign("race-demo", auto_advance=True)
        except BaseException as exc:
            errors.append(exc)
        finally:
            reconcile_exited_at.append(time.monotonic())
            reconcile_done.set()

    def _run_pause():
        try:
            assert entered_reconcile.wait(timeout=2.0)
            camp_mod.pause_campaign("race-demo")
        except BaseException as exc:
            errors.append(exc)
        finally:
            pause_finished_at.append(time.monotonic())

    t_rec = threading.Thread(target=_run_reconcile)
    t_pause = threading.Thread(target=_run_pause)
    t_rec.start()
    t_pause.start()
    t_rec.join(timeout=5.0)
    t_pause.join(timeout=5.0)

    assert not errors, errors
    assert reconcile_done.is_set()
    assert pause_finished_at and reconcile_exited_at
    # pause_campaign must wait for reconcile_campaign to finish rather than racing between check and dispatch.
    assert pause_finished_at[0] >= reconcile_exited_at[0]

    final_camp = store.get_latest_campaign("race-demo")
    assert final_camp["status"] == "paused"
    active_rounds = [r for r in final_camp["rounds"] if r["status"] in ("queued", "running")]
    assert active_rounds == []
    for tid, tdata in tasks.items():
        if tid == "tk-1":
            assert tdata["status"] == "done"
        else:
            assert tid in archived


def test_continue_campaign_rolls_back_status_on_dispatch_failure(pf_db, pf_pkg, monkeypatch):
    store, camp_mod = _load_mods(pf_pkg)
    tasks: dict[str, dict] = {}
    fake_mods = _make_fake_kanban(tasks)
    monkeypatch.setattr(camp_mod, "_kanban_modules", lambda: fake_mods)
    monkeypatch.setattr(camp_mod, "_nudge_dispatcher_async", lambda board="proof-finder": None)
    monkeypatch.setattr(camp_mod, "_state_db_path", lambda: None)

    _create_project(store, "rollback-demo")
    camp_mod.start_campaign("rollback-demo", max_rounds=3, plateau_rounds=0)
    paused = camp_mod.pause_campaign("rollback-demo")
    assert paused["status"] == "paused"
    assert paused["max_rounds"] == 3

    def _boom(*args, **kwargs):
        raise RuntimeError("kanban db locked")

    monkeypatch.setattr(camp_mod, "dispatch_round", _boom)

    with pytest.raises(RuntimeError, match="kanban db locked"):
        camp_mod.continue_campaign("rollback-demo", add_rounds=5)

    after = store.get_latest_campaign("rollback-demo")
    assert after["status"] == "paused"
    assert after["max_rounds"] == 3
    assert "Failed to dispatch round" in after["last_error"]
    assert "kanban db locked" in after["last_error"]


@pytest.mark.parametrize(
    ("project_status", "campaign_status"),
    [
        ("verified", "verified"),
        ("disproved", "disproved"),
        ("verified", "paused"),
    ],
)
def test_continue_campaign_does_not_spawn_task_when_verified_or_disproved(
    pf_db, pf_pkg, monkeypatch, project_status: str, campaign_status: str
):
    store, camp_mod = _load_mods(pf_pkg)
    tasks: dict[str, dict] = {}
    created: list[dict] = []
    fake_mods = _make_fake_kanban(tasks, created=created)
    monkeypatch.setattr(camp_mod, "_kanban_modules", lambda: fake_mods)
    monkeypatch.setattr(camp_mod, "_nudge_dispatcher_async", lambda board="proof-finder": None)
    monkeypatch.setattr(camp_mod, "_state_db_path", lambda: None)

    _create_project(store, "terminal-demo", status=project_status)
    camp = store.create_campaign(project_id="terminal-demo", max_rounds=3)
    store.update_campaign(camp["id"], status=campaign_status, finished=(campaign_status in ("verified", "disproved")))

    dispatch_calls: list[tuple] = []
    monkeypatch.setattr(camp_mod, "dispatch_round", lambda *a, **kw: dispatch_calls.append((a, kw)))

    res = camp_mod.continue_campaign("terminal-demo", add_rounds=3)
    assert res["status"] == campaign_status
    assert res["status"] != "running"
    assert dispatch_calls == []
    assert created == []
    assert store.get_latest_campaign("terminal-demo")["rounds"] == []


def test_frontier_stall_streak_resets_across_phase_b_to_phase_a_escalation(pf_db, pf_pkg, monkeypatch):
    store, camp_mod = _load_mods(pf_pkg)

    # 1. Direct unit checks on compute_frontier_stall_streak.
    assert (
        camp_mod.compute_frontier_stall_streak(
            [
                {"status": "completed", "frontier_before": "hA", "frontier_after": "hA"},
                {"status": "completed", "frontier_before": "hA", "frontier_after": "hA"},
            ]
        )
        == 2
    )
    assert (
        camp_mod.compute_frontier_stall_streak(
            [
                {"status": "completed", "frontier_before": "phaseB", "frontier_after": "phaseB"},
                {"status": "completed", "frontier_before": "phaseB", "frontier_after": "phaseB"},
                {"status": "completed", "frontier_before": "phaseA", "frontier_after": "phaseA"},
            ]
        )
        == 1
    )
    # Legacy rounds with empty frontier hashes retain lemmas_closed fallback.
    assert (
        camp_mod.compute_frontier_stall_streak(
            [
                {"status": "completed", "frontier_before": "", "frontier_after": "", "lemmas_closed_before": 1, "lemmas_closed_after": 1},
                {"status": "completed", "frontier_before": "", "frontier_after": "", "lemmas_closed_before": 1, "lemmas_closed_after": 1},
            ]
        )
        == 2
    )

    # 2. End-to-end Phase B -> Phase A symbiotic escalation via reconcile_campaign.
    tasks: dict[str, dict] = {}
    fake_mods = _make_fake_kanban(tasks)
    monkeypatch.setattr(camp_mod, "_kanban_modules", lambda: fake_mods)
    monkeypatch.setattr(camp_mod, "_nudge_dispatcher_async", lambda board="proof-finder": None)
    monkeypatch.setattr(camp_mod, "_state_db_path", lambda: None)

    _create_project(store, "escalate-demo")
    ms = store.create_or_update_manuscript(
        project_id="escalate-demo",
        title="Candidate Proof",
        architecture="direct",
        critical_bridge="step 2",
        body_markdown="# Proof\nComplete proof sketch.",
        status="under_review",
    )
    store.review_manuscript(
        project_id="escalate-demo",
        manuscript_id=ms["id"],
        verdict="approved",
        referee_report="Looks solid.",
        referee_model="ref-model",
    )

    camp_mod.start_campaign("escalate-demo", max_rounds=6, plateau_rounds=2, phase="formalize")

    # Round 1 (Phase B) finishes unchanged -> Round 2 dispatched.
    tasks["tk-1"]["status"] = "done"
    r1 = camp_mod.reconcile_campaign("escalate-demo", auto_advance=True)
    assert r1["status"] == "running"
    assert r1["phase"] == "formalize"
    assert r1["current_round"] == 2

    # Round 2 (Phase B) finishes unchanged -> escalates to Phase A and dispatches Round 3.
    tasks["tk-2"]["status"] = "done"
    r2 = camp_mod.reconcile_campaign("escalate-demo", auto_advance=True)
    assert r2["status"] == "running"
    assert r2["phase"] == "research"
    assert r2["current_round"] == 3
    assert store.get_manuscript(ms["id"])["status"] == "needs_revision"

    # Round 3 (Phase A) finishes unchanged in Phase A -> streak MUST be 1 (< 2), dispatching Round 4!
    tasks["tk-3"]["status"] = "done"
    r3 = camp_mod.reconcile_campaign("escalate-demo", auto_advance=True)
    assert r3["frontier_stall_streak"] == 1
    assert r3["status"] == "running"
    assert r3["current_round"] == 4
