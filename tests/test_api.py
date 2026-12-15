"""FastAPI route tests for dashboard/plugin_api.py."""

from __future__ import annotations

import importlib.util
import os
import re
import subprocess
from pathlib import Path

import pytest

from fastapi import FastAPI
from fastapi.testclient import TestClient


def _audit_token_of(script: str) -> str:
    """The per-invocation verdict token the gate injected into this audit script."""
    m = re.search(r'^def pfTok : String := "([0-9a-f]{8,})"$', script or "", re.MULTILINE)
    assert m, (script or "")[:400]
    return m.group(1)


def _fake_report(script: str, line: str) -> str:
    """Emulate the audit's authenticated verdict channel: the report line carrying this invocation's token."""
    return f"pf-audit-{_audit_token_of(script)}: {line}\n"


def _is_audit_script(script: str) -> bool:
    """The audit wrapper: the toolchain's own ``lean --stdin --run`` started directly, never through ``lake env``."""
    return '"$sysroot/bin/lean" --stdin --run' in script and "lake env lean" not in script


def _load_api_module():
    api_path = Path(__file__).resolve().parent.parent / "dashboard" / "plugin_api.py"
    spec = importlib.util.spec_from_file_location("pf_dashboard_api_test", api_path)
    mod = importlib.util.module_from_spec(spec)
    assert spec and spec.loader
    spec.loader.exec_module(mod)
    return mod


def test_api_routes_list_detail_and_404(pf_db, monkeypatch):
    api = _load_api_module()
    store = api._mod("store")
    store.reset_schema_cache()

    runner_mod = api._mod("runner")
    monkeypatch.setattr(
        runner_mod.LeanRunner,
        "probe_environment",
        lambda self: {"ready": True, "runner_mode": "wsl", "wsl_distro": "Ubuntu", "lean_version": "Lean 4.35.0"},
    )
    proj_mod = api._mod("lean_project")
    monkeypatch.setattr(
        proj_mod,
        "check_challenge_integrity",
        lambda project, runner=None: {
            "intact": True,
            "expected_sha256": project["challenge_sha256"],
            "current_sha256": project["challenge_sha256"],
        },
    )
    monkeypatch.setattr(runner_mod.LeanRunner, "read_text", lambda self, p: "import Mathlib\ntheorem t : True := by sorry\n")

    store.create_project(
        project_id="api-demo",
        title="API Demo",
        description="Demo theorem",
        workspace_path="/tmp/api-demo",
        runner_mode="wsl",
        wsl_distro="Ubuntu",
        challenge_sha256="c" * 64,
        theorem_names=["t"],
        root_lemmas=[{"name": "t", "module_path": "src/Main.lean", "statement": "theorem t : True"}],
    )

    app = FastAPI()
    app.include_router(api.router, prefix="/api/plugins/proof-finder")
    client = TestClient(app)

    r_status = client.get("/api/plugins/proof-finder/status")
    assert r_status.status_code == 200
    body = r_status.json()
    assert body["projects_count"] == 1
    assert body["total_lemmas"] == 1
    assert body["environment"]["ready"] is True

    r_list = client.get("/api/plugins/proof-finder/projects")
    assert r_list.status_code == 200
    assert r_list.json()["projects"][0]["id"] == "api-demo"

    r_detail = client.get("/api/plugins/proof-finder/projects/api-demo")
    assert r_detail.status_code == 200
    proj = r_detail.json()["project"]
    assert proj["challenge_integrity"]["intact"] is True
    lemma_id = proj["lemmas"][0]["id"]

    r_lemma = client.get(f"/api/plugins/proof-finder/lemmas/{lemma_id}")
    assert r_lemma.status_code == 200
    assert r_lemma.json()["lemma"]["name"] == "t"

    r_404 = client.get("/api/plugins/proof-finder/projects/missing")
    assert r_404.status_code == 404

    r_del = client.delete("/api/plugins/proof-finder/projects/api-demo")
    assert r_del.status_code == 200
    assert r_del.json()["deleted"] is True


def test_draft_proposal_lock_and_dismiss(pf_db, monkeypatch):
    import json

    api = _load_api_module()
    store = api._mod("store")
    store.reset_schema_cache()
    tools = api._mod("pf_tools")
    proj_mod = api._mod("lean_project")

    app = FastAPI()
    app.include_router(api.router, prefix="/api/plugins/proof-finder")
    client = TestClient(app)

    code = "import Mathlib\ntheorem demo_barker (n : ℕ) : n = n := by sorry\n"
    raw = tools._handle_propose_challenge(
        {
            "slug": "even-barker",
            "title": "Even Barker",
            "challenge_code": code,
            "plain_english": "Checks that demo_barker holds for all n.",
            "checks_summary": "Verified n=2, 4 satisfiable.",
            "blind": True,
            "skip_check": True,
        }
    )
    res = json.loads(raw)
    assert res["proposed"] is True
    did = res["draft"]["id"]
    assert res["directive"] == f'::proof-draft{{id="{did}"}}'
    assert res["draft"]["theorem_names"] == ["demo_barker"]

    r_list = client.get("/api/plugins/proof-finder/drafts?status=proposed")
    assert r_list.status_code == 200
    assert len(r_list.json()["drafts"]) == 1

    r_get = client.get(f"/api/plugins/proof-finder/drafts/{did}")
    assert r_get.status_code == 200
    assert r_get.json()["draft"]["blind"] is True

    # Mock init_project to verify lock route updates draft status and accepts user-edited slug/title.
    def _fake_init(*, project_id, title, description, challenge_code, theorem_names):
        return store.create_project(
            project_id=project_id,
            title=title,
            description=description,
            workspace_path=f"/tmp/{project_id}",
            runner_mode="wsl",
            wsl_distro="Ubuntu",
            challenge_sha256="d" * 64,
            theorem_names=theorem_names,
            root_lemmas=[{"name": theorem_names[0], "module_path": "src/Main.lean", "statement": "theorem demo_barker"}],
        )

    monkeypatch.setattr(proj_mod, "init_project", _fake_init)

    r_lock = client.post(
        f"/api/plugins/proof-finder/drafts/{did}/lock",
        json={"slug": "even-barker-v2", "title": "Even Barker (Locked)"},
    )
    assert r_lock.status_code == 200
    locked = r_lock.json()
    assert locked["already_locked"] is False
    assert locked["project"]["id"] == "even-barker-v2"
    assert locked["draft"]["status"] == "locked"
    assert locked["draft"]["locked_project_id"] == "even-barker-v2"

    # Re-locking is idempotent.
    r_lock2 = client.post(f"/api/plugins/proof-finder/drafts/{did}/lock", json={})
    assert r_lock2.status_code == 200
    assert r_lock2.json()["already_locked"] is True

    # Dismissing a second draft removes it from proposed list.
    res2 = json.loads(
        tools._handle_propose_challenge(
            {
                "slug": "alt-barker",
                "title": "Alt",
                "challenge_code": code,
                "plain_english": "Alt",
                "skip_check": True,
            }
        )
    )
    did2 = res2["draft"]["id"]
    r_dis = client.post(f"/api/plugins/proof-finder/drafts/{did2}/dismiss")
    assert r_dis.status_code == 200
    assert r_dis.json()["draft"]["status"] == "dismissed"
    assert client.get("/api/plugins/proof-finder/drafts?status=proposed").json()["drafts"] == []

    # Locking with start_campaign=True forwards phase + referee_model/provider/effort + plateau_rounds + falsification_track!
    res3 = json.loads(
        tools._handle_propose_challenge(
            {
                "slug": "card-referee-demo",
                "title": "Card Referee Demo",
                "challenge_code": code,
                "plain_english": "Checks adversary forwarding",
                "skip_check": True,
            }
        )
    )
    did3 = res3["draft"]["id"]
    camp_calls: list[dict] = []
    camp_mod = api._mod("campaigns")
    monkeypatch.setattr(
        camp_mod,
        "start_campaign",
        lambda pid, **kw: (camp_calls.append({"pid": pid, **kw}) or {"id": 99, "project_id": pid, **kw}),
    )
    r_lock3 = client.post(
        f"/api/plugins/proof-finder/drafts/{did3}/lock",
        json={
            "start_campaign": True,
            "max_rounds": 6,
            "workers_per_round": 6,
            "plateau_rounds": 3,
            "phase": "research",
            "model_override": "openai/gpt-5",
            "provider_override": "openrouter",
            "reasoning_effort": "xhigh",
            "referee_model": "google/gemini-2.5-pro",
            "referee_provider": "openrouter",
            "referee_effort": "high",
            "falsification_track": True,
        },
    )
    assert r_lock3.status_code == 200
    assert len(camp_calls) == 1
    assert camp_calls[0]["phase"] == "research"
    assert camp_calls[0]["referee_model"] == "google/gemini-2.5-pro"
    assert camp_calls[0]["referee_provider"] == "openrouter"
    assert camp_calls[0]["referee_effort"] == "high"
    assert camp_calls[0]["plateau_rounds"] == 3
    assert camp_calls[0]["falsification_track"] is True


def test_kanban_campaign_lifecycle_auto_advance_and_pause(pf_db, monkeypatch):
    api = _load_api_module()
    store = api._mod("store")
    store.reset_schema_cache()
    camp_mod = api._mod("campaigns")

    # Stub Kanban layer in-memory so the full multi-round campaign engine runs deterministically without spawning workers.
    tasks: dict[str, dict] = {}
    idemp: dict[str, str] = {}
    comments: list[tuple[str, str]] = []
    nudge_calls: list[str] = []

    class _FakeTask:
        def __init__(self, d):
            self.__dict__.update(d)

    class _FakeRun:
        def __init__(self, d):
            self.__dict__.update(d)

    class _FakeConn:
        def close(self):
            pass

    class _FakeConnect:
        @staticmethod
        def connect(board=None):
            return _FakeConn()

    class _FakeKanbanDB:
        @staticmethod
        def create_task(conn, **kwargs):
            k = kwargs.get("idempotency_key")
            if k and k in idemp:
                return idemp[k]
            tid = f"t-{len(tasks) + 1}"
            tasks[tid] = {
                "id": tid,
                "status": "ready",
                "assignee": kwargs.get("assignee", "default"),
                "title": kwargs.get("title", ""),
                "body": kwargs.get("body", ""),
                "skills": list(kwargs.get("skills") or []),
                "model_override": kwargs.get("model_override") or "",
                "provider_override": kwargs.get("provider_override") or "",
                "reasoning_effort": kwargs.get("reasoning_effort") or "",
                "result": "",
                "runs": [],
            }
            if k:
                idemp[k] = tid
            return tid

        @staticmethod
        def get_task(conn, tid):
            return _FakeTask(tasks[tid]) if tid in tasks else None

        @staticmethod
        def list_runs(conn, tid):
            return [_FakeRun(r) for r in tasks.get(tid, {}).get("runs", [])]

        @staticmethod
        def read_worker_log(tid, tail_bytes=None, board=None):
            return f"[worker {tid}] lean_check ok\n"

        @staticmethod
        def reclaim_task(conn, tid, reason=None):
            if tid in tasks:
                tasks[tid]["status"] = "ready"
            return True

        @staticmethod
        def archive_task(conn, tid):
            if tid in tasks:
                tasks[tid]["status"] = "archived"

        @staticmethod
        def add_comment(conn, tid, author, body):
            comments.append((tid, body))

    class _FakeBoards:
        @staticmethod
        def create_board(slug, **kwargs):
            return {"slug": slug}

    class _FakeDispatch:
        @staticmethod
        def dispatch_once(conn, **kwargs):
            return None

    monkeypatch.setattr(camp_mod, "_kanban_modules", lambda: (_FakeKanbanDB, _FakeBoards, _FakeConnect, _FakeDispatch))
    monkeypatch.setattr(camp_mod, "_nudge_dispatcher_async", lambda board="proof-finder": nudge_calls.append(board))

    store.create_project(
        project_id="camp-demo",
        title="Campaign Demo",
        description="Test open theorem",
        workspace_path="/tmp/camp-demo",
        runner_mode="wsl",
        wsl_distro="Ubuntu",
        challenge_sha256="e" * 64,
        theorem_names=["demo_thm"],
        root_lemmas=[{"name": "demo_thm", "module_path": "src/Main.lean", "statement": "theorem demo_thm : True"}],
    )

    app = FastAPI()
    app.include_router(api.router, prefix="/api/plugins/proof-finder")
    client = TestClient(app)

    # 1. Start a 2-round campaign pinned to a specific model + effort.
    r_start = client.post(
        "/api/plugins/proof-finder/projects/camp-demo/campaign/start",
        json={
            "max_rounds": 2,
            "workers_per_round": 4,
            "model_override": "anthropic/claude-opus-4",
            "provider_override": "anthropic",
            "reasoning_effort": "high",
            "blind": True,
        },
    )
    assert r_start.status_code == 200
    c1 = r_start.json()["campaign"]
    assert c1["status"] == "running"
    assert c1["current_round"] == 1
    assert c1["max_rounds"] == 2
    assert len(c1["rounds"]) == 1
    t1 = c1["rounds"][0]["kanban_task_id"]
    assert tasks[t1]["model_override"] == "anthropic/claude-opus-4"
    assert tasks[t1]["reasoning_effort"] == "high"
    assert "proof-finder:proof-worker" in tasks[t1]["skills"]
    assert "NO DEFEATISM" in tasks[t1]["body"]
    assert "BLIND MODE" in tasks[t1]["body"]
    assert len(nudge_calls) == 1

    # 2. Add a steering hint -> saved in campaign + mirrored to Kanban comment.
    r_hint = client.post(
        "/api/plugins/proof-finder/projects/camp-demo/campaign/hint",
        json={"hint": "Try Turyn self-conjugacy mod p"},
    )
    assert r_hint.status_code == 200
    assert any("Turyn" in c[1] for c in comments)

    # 2b. Add a second hint, remove the second by index, verify out-of-range -> 400.
    r_hint2 = client.post(
        "/api/plugins/proof-finder/projects/camp-demo/campaign/hint",
        json={"hint": "Temporary stale hint"},
    )
    assert r_hint2.status_code == 200
    assert len(r_hint2.json()["campaign"]["user_hints"]) == 2
    r_del = client.delete("/api/plugins/proof-finder/projects/camp-demo/campaign/hint?index=1")
    assert r_del.status_code == 200
    assert [h["text"] for h in r_del.json()["campaign"]["user_hints"]] == ["Try Turyn self-conjugacy mod p"]
    r_oob = client.delete("/api/plugins/proof-finder/projects/camp-demo/campaign/hint?index=5")
    assert r_oob.status_code == 400

    # 3. Live log endpoint returns worker log tail.
    r_log = client.get("/api/plugins/proof-finder/projects/camp-demo/campaign/log")
    assert r_log.status_code == 200
    assert "lean_check ok" in r_log.json()["content"]

    # 4. Simulate Round 1 finishing -> reconcile auto-advances to Round 2 carrying the hint!
    tasks[t1]["status"] = "done"
    tasks[t1]["runs"].append(
        {"id": 1, "status": "done", "worker_pid": 999, "started_at": 10, "ended_at": 20, "last_heartbeat_at": 20, "summary": "Proved 2 lemmas", "error": ""}
    )
    c2 = camp_mod.reconcile_campaign("camp-demo", auto_advance=True)
    assert c2["current_round"] == 2
    assert len(c2["rounds"]) == 2
    t2 = c2["rounds"][1]["kanban_task_id"]
    assert "Turyn self-conjugacy mod p" in tasks[t2]["body"]
    assert "Proved 2 lemmas" in tasks[t2]["body"]

    # Calling reconcile twice is idempotent (still only 2 rounds).
    c2_again = camp_mod.reconcile_campaign("camp-demo", auto_advance=True)
    assert len(c2_again["rounds"]) == 2

    # 5. Simulate Round 2 finishing -> hits max_rounds=2 -> status becomes exhausted.
    tasks[t2]["status"] = "done"
    c_end = camp_mod.reconcile_campaign("camp-demo", auto_advance=True)
    assert c_end["status"] == "exhausted"

    # 6. Continue +3 rounds -> queues Round 3; then Pause stops & archives it.
    r_cont = client.post(
        "/api/plugins/proof-finder/projects/camp-demo/campaign/continue",
        json={"add_rounds": 3},
    )
    assert r_cont.status_code == 200
    c3 = r_cont.json()["campaign"]
    assert c3["status"] == "running"
    assert c3["current_round"] == 3
    assert c3["max_rounds"] == 5
    t3 = c3["rounds"][-1]["kanban_task_id"]

    r_pause = client.post("/api/plugins/proof-finder/projects/camp-demo/campaign/pause")
    assert r_pause.status_code == 200
    assert r_pause.json()["campaign"]["status"] == "paused"
    assert tasks[t3]["status"] == "archived"

    # 7. Live config update (bump workers to 10, max rounds to 12) + spawn extra parallel worker!
    r_cfg = client.patch(
        "/api/plugins/proof-finder/projects/camp-demo/campaign/config",
        json={"workers_per_round": 10, "max_rounds": 12},
    )
    assert r_cfg.status_code == 200
    assert r_cfg.json()["campaign"]["workers_per_round"] == 10
    assert r_cfg.json()["campaign"]["max_rounds"] == 12

    r_spawn = client.post(
        "/api/plugins/proof-finder/projects/camp-demo/campaign/spawn-worker",
        json={"target_lemma": "demo_thm"},
    )
    assert r_spawn.status_code == 200
    extra_tid = r_spawn.json()["task_id"]
    assert extra_tid in tasks
    assert tasks[extra_tid]["model_override"] == "anthropic/claude-opus-4"
    assert "proof-finder:proof-worker" in tasks[extra_tid]["skills"]


def test_read_live_activity_parses_orchestrator_and_subagents(tmp_path):
    api = _load_api_module()
    camp_mod = api._mod("campaigns")

    import json as _json
    import sqlite3 as _sqlite3

    sdb = tmp_path / "state.db"
    con = _sqlite3.connect(sdb)
    con.executescript(
        """
        CREATE TABLE sessions (
            id TEXT PRIMARY KEY, parent_session_id TEXT, title TEXT, model TEXT,
            message_count INTEGER, tool_call_count INTEGER,
            started_at REAL, ended_at REAL, last_activity_at REAL
        );
        CREATE TABLE messages (
            id INTEGER PRIMARY KEY AUTOINCREMENT, session_id TEXT, role TEXT,
            tool_name TEXT, tool_calls TEXT, content TEXT, timestamp REAL
        );
        """
    )
    con.execute(
        "INSERT INTO sessions VALUES (?, NULL, ?, ?, 6, 3, 100.0, NULL, 120.0)",
        ("local-orch-1", "Round 1", "anthropic/claude-opus-4"),
    )
    con.execute(
        "INSERT INTO sessions VALUES (?, ?, ?, ?, 8, 4, 105.0, 118.0, 118.0)",
        ("sub-w1", "local-orch-1", "Worker 1", "anthropic/claude-opus-4"),
    )
    con.execute(
        "INSERT INTO sessions VALUES (?, ?, ?, ?, 4, 2, 106.0, NULL, 122.0)",
        ("sub-w2", "local-orch-1", "Worker 2", "anthropic/claude-opus-4"),
    )
    con.execute(
        "INSERT INTO messages (session_id, role, tool_name, content, timestamp) VALUES (?, 'tool', 'proof_decompose', ?, 104.0)",
        ("local-orch-1", _json.dumps({"decomposed": True, "sublemmas": [{"name": "lem_a"}, {"name": "lem_b"}]})),
    )
    con.execute(
        "INSERT INTO messages (session_id, role, tool_name, content, timestamp) VALUES (?, 'tool', 'proof_submit_lemma', ?, 117.0)",
        ("sub-w1", _json.dumps({"accepted": True, "lemma": {"name": "lem_a"}})),
    )
    con.execute(
        "INSERT INTO messages (session_id, role, tool_name, content, timestamp) VALUES (?, 'tool', 'lean_check', ?, 121.0)",
        ("sub-w2", _json.dumps({"rel_path": "src/Lemmas/LemB.lean", "ok": False, "error_count": 0, "sorry_count": 1})),
    )
    con.commit()
    con.close()

    act = camp_mod.read_live_activity("demo", log_text="Session: local-orch-1\r\n", state_db_path=sdb)
    assert act["session_id"] == "local-orch-1"
    assert act["active_workers"] == 1
    assert act["total_workers"] == 2
    assert "LemB.lean" in act["active_targets"]
    assert any(w["label"] == "Worker 1" and "lem_a" in w["proved_lemmas"] for w in act["workers"])
    assert any(e["kind"] == "proved" and e["tone"] == "good" for e in act["events"])
    assert "Worker 2" in act["current_summary"]


def test_campaign_usage_spend_cap_and_plateau_auto_pause(pf_db, tmp_path, monkeypatch):
    api = _load_api_module()
    store = api._mod("store")
    store.reset_schema_cache()
    camp_mod = api._mod("campaigns")
    camp_mod._TASK_SESSION_CACHE.clear()

    import sqlite3 as _sqlite3

    sdb = tmp_path / "state.db"
    con = _sqlite3.connect(sdb)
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
        "INSERT INTO sessions VALUES ('s-r1', NULL, 'R1', 'opus', 4, 2, 1000, 2000, 500, 12.50, NULL, 1.0, 2.0, 2.0)"
    )
    con.execute(
        "INSERT INTO sessions VALUES ('s-r1-sub', 's-r1', 'W1', 'opus', 4, 2, 500, 3000, 0, 8.00, 8.25, 1.1, 1.9, 1.9)"
    )
    con.execute(
        "INSERT INTO sessions VALUES ('s-r2', NULL, 'R2', 'opus', 4, 2, 200, 500, 0, 1.00, 1.00, 3.0, 4.0, 4.0)"
    )
    con.commit()
    con.close()

    tasks: dict[str, dict] = {}

    class _FakeTask:
        def __init__(self, d):
            self.__dict__.update(d)

    class _FakeConn:
        def close(self):
            pass

    class _FakeConnect:
        @staticmethod
        def connect(board=None):
            return _FakeConn()

    class _FakeKanbanDB:
        @staticmethod
        def create_task(conn, **kwargs):
            tid = f"tk-{len(tasks) + 1}"
            tasks[tid] = {"id": tid, "status": "ready", "assignee": "default", "result": "", "model_override": "", "provider_override": "", "reasoning_effort": ""}
            return tid

        @staticmethod
        def get_task(conn, tid):
            return _FakeTask(tasks[tid]) if tid in tasks else None

        @staticmethod
        def list_runs(conn, tid):
            return []

        @staticmethod
        def read_worker_log(tid, tail_bytes=None, board=None):
            mapping = {"tk-1": "Session: s-r1\n", "tk-2": "Session: s-r2\n"}
            return mapping.get(tid, "")

        @staticmethod
        def reclaim_task(conn, tid, reason=None):
            return True

        @staticmethod
        def archive_task(conn, tid):
            pass

        @staticmethod
        def add_comment(conn, tid, author, body):
            pass

    class _FakeBoards:
        @staticmethod
        def create_board(slug, **kwargs):
            return {"slug": slug}

    class _FakeDispatch:
        @staticmethod
        def dispatch_once(conn, **kwargs):
            return None

    monkeypatch.setattr(camp_mod, "_kanban_modules", lambda: (_FakeKanbanDB, _FakeBoards, _FakeConnect, _FakeDispatch))
    monkeypatch.setattr(camp_mod, "_nudge_dispatcher_async", lambda board="proof-finder": None)

    store.create_project(
        project_id="guard-demo",
        title="Guard Demo",
        description="",
        workspace_path="/tmp/guard-demo",
        runner_mode="wsl",
        wsl_distro="Ubuntu",
        challenge_sha256="f" * 64,
        theorem_names=["g_thm"],
        root_lemmas=[{"name": "g_thm", "module_path": "src/Main.lean", "statement": "theorem g_thm : True"}],
    )

    # 1. Spend-cap auto-pause: Round 1 costs $12.50 + $8.25 = $20.75 >= $20.00 cap -> auto-pauses instead of launching R2!
    c1 = camp_mod.start_campaign("guard-demo", max_rounds=5, max_cost_usd=20.0, plateau_rounds=0)
    assert c1["current_round"] == 1
    tasks["tk-1"]["status"] = "done"
    c_paused = camp_mod.reconcile_campaign("guard-demo", auto_advance=True, state_db_path=sdb)
    assert c_paused["status"] == "paused"
    assert c_paused["current_round"] == 1
    assert "budget cap" in c_paused["last_error"]
    assert c_paused["usage"]["total_cost_usd"] == 20.75
    assert c_paused["usage"]["total_tokens"] == 7000
    assert c_paused["usage"]["by_round"]["1"]["cost_usd"] == 20.75

    # 2. Raise cap to $100 and set plateau_rounds=2 -> continue to R2; R1 & R2 both closed 0 lemmas -> plateau auto-pauses!
    camp_mod.continue_campaign("guard-demo", add_rounds=3, max_cost_usd=100.0, plateau_rounds=2)
    tasks["tk-2"]["status"] = "done"
    c_plat = camp_mod.reconcile_campaign("guard-demo", auto_advance=True, state_db_path=sdb)
    assert c_plat["status"] == "paused"
    assert c_plat["current_round"] == 2
    assert "frontier unchanged" in c_plat["last_error"].lower()
    assert c_plat["frontier_stall_streak"] == 2

    # 3. Side-lemma padding under the SAME open leaf must NOT reset frontier stall streak!
    camp_mod.continue_campaign("guard-demo", add_rounds=4, max_cost_usd=100.0, plateau_rounds=3)
    # Add and prove 3 flat side lemmas under g_thm while g_thm itself stays open.
    store.add_decomposition(
        project_id="guard-demo",
        parent_lemma_ref="g_thm",
        sublemmas=[
            {"name": f"side_helper_{i}", "module_path": f"src/Lemmas/Side{i}.lean", "statement": f"lemma side_helper_{i} : True"}
            for i in range(3)
        ],
    )
    for i in range(3):
        store.mark_lemma_proved(
            project_id="guard-demo",
            lemma_ref=f"side_helper_{i}",
            code="lemma side : True := trivial",
            axioms=["propext"],
        )
    tasks["tk-3"]["status"] = "done"
    c_side = camp_mod.reconcile_campaign("guard-demo", auto_advance=True, state_db_path=sdb)
    assert c_side["status"] == "paused"
    assert c_side["frontier_stall_streak"] == 3
    assert "side lemmas alone" in c_side["last_error"].lower()

    # 4. Blueprint-First / Falsification-First mode activates automatically when frontier is stalled.
    proj_detail = store.get_project_detail("guard-demo")
    prompt = camp_mod.build_round_prompt(proj_detail, c_side, 4)
    assert "BLUEPRINT-FIRST / FALSIFICATION-FIRST MODE" in prompt


def test_compact_proof_status_scales_on_large_dag(pf_db):
    import json as _json

    api = _load_api_module()
    store = api._mod("store")
    store.reset_schema_cache()
    tools_mod = api._mod("pf_tools")

    store.create_project(
        project_id="big-dag",
        title="Big DAG",
        description="",
        workspace_path="/tmp/big-dag",
        runner_mode="wsl",
        wsl_distro="Ubuntu",
        challenge_sha256="a" * 64,
        theorem_names=["root_thm"],
        root_lemmas=[{"name": "root_thm", "module_path": "src/Main.lean", "statement": "theorem root_thm : True"}],
    )
    store.add_decomposition(
        project_id="big-dag",
        parent_lemma_ref="root_thm",
        sublemmas=[
            {
                "name": f"proved_helper_{i}",
                "module_path": f"src/Lemmas/H{i}.lean",
                "statement": f"lemma proved_helper_{i} : " + ("True ∧ " * 30) + "True",
            }
            for i in range(44)
        ],
    )
    for i in range(44):
        store.mark_lemma_proved(
            project_id="big-dag",
            lemma_ref=f"proved_helper_{i}",
            code=("-- line\n" * 40) + f"lemma proved_helper_{i} : True := trivial",
            axioms=["propext"],
        )

    compact_raw = tools_mod._handle_status({"project_id": "big-dag"})
    compact = _json.loads(compact_raw)["project"]
    assert compact["compact_mode"] is True
    # 1 open root + 12 recent proved = 13 visible; 32 older proved in proved_index
    assert len(compact["lemmas"]) == 13
    assert len(compact["proved_index"]) == 32
    assert len(compact_raw) < 15_000

    full = _json.loads(tools_mod._handle_status({"project_id": "big-dag", "all_lemmas": True}))["project"]
    assert len(full["lemmas"]) == 45
    assert "proved_index" not in full

    # Single-lemma drill-down must return full code + attempts without AttributeError!
    store.record_attempt(
        project_id="big-dag",
        lemma_ref="proved_helper_0",
        strategy="direct trivial",
        outcome="proved",
        lesson="Closed via trivial.",
    )
    single = _json.loads(tools_mod._handle_status({"project_id": "big-dag", "lemma": "proved_helper_0"}))
    assert "error" not in single
    assert single["lemma"]["name"] == "proved_helper_0"
    assert "lemma proved_helper_0" in single["lemma"]["code"]
    assert len(single["lemma"]["attempts"]) == 1
    assert single["lemma"]["attempts"][0]["lesson"] == "Closed via trivial."

    # Path traversal on file= must be rejected cleanly.
    bad_file = _json.loads(tools_mod._handle_status({"project_id": "big-dag", "file": "../../etc/passwd"}))
    assert "error" in bad_file


def test_blind_mode_hard_blocks_web_tools_and_allows_when_off(pf_db, monkeypatch):
    api = _load_api_module()
    store = api._mod("store")
    store.reset_schema_cache()
    camp_mod = api._mod("campaigns")

    store.create_project(
        project_id="blind-demo",
        title="Blind Demo",
        description="",
        workspace_path="/tmp/blind-demo",
        runner_mode="wsl",
        wsl_distro="Ubuntu",
        challenge_sha256="b" * 64,
        theorem_names=["b_thm"],
        root_lemmas=[{"name": "b_thm", "module_path": "src/Main.lean", "statement": "theorem b_thm : True"}],
    )
    camp = store.create_campaign(project_id="blind-demo", blind=False)
    store.record_campaign_round(
        campaign_id=camp["id"],
        project_id="blind-demo",
        round_num=1,
        kanban_task_id="tk-blind-1",
        status="running",
    )

    monkeypatch.setenv("HERMES_KANBAN_TASK", "tk-blind-1")
    # Default blind=False: web tools are allowed.
    assert camp_mod.check_blind_tool_gate("web_search", {"query": "barker"}) is None
    assert camp_mod.check_blind_tool_gate("web_extract", {"urls": ["https://arxiv.org/abs/1306.0045"]}) is None

    # Toggle blind=True via API route -> hard-blocked!
    app = FastAPI()
    app.include_router(api.router)
    client = TestClient(app)
    resp = client.patch("/projects/blind-demo/campaign/config", json={"blind": True})
    assert resp.status_code == 200
    assert resp.json()["campaign"]["blind"] is True

    for tname, targs in [
        ("web_search", {"query": "barker 2026"}),
        ("web_extract", {"urls": ["https://github.com/openai/math"]}),
        ("browser_exec", {"code": "goto_url('https://arxiv.org')"}),
        ("terminal", {"command": "curl -s https://arxiv.org/abs/1306.0045"}),
        ("execute_code", {"code": "from hermes_tools import web_search; web_search('barker')"}),
    ]:
        res = camp_mod.check_blind_tool_gate(tname, targs)
        assert isinstance(res, dict) and res.get("action") == "block", (tname, res)
        assert "blind mode" in res["message"].lower()

    # Lean & math tools stay completely allowed under blind mode.
    assert camp_mod.check_blind_tool_gate("lean_check", {"code": "import Mathlib"}) is None
    assert camp_mod.check_blind_tool_gate("math_python", {"code": "import sympy; print(1+1)"}) is None
    assert camp_mod.check_blind_tool_gate("proof_status", {"project_id": "blind-demo"}) is None
    assert camp_mod.check_blind_tool_gate("terminal", {"command": "ls -la"}) is None

    # Non-Kanban interactive user sessions are NEVER blocked.
    monkeypatch.delenv("HERMES_KANBAN_TASK", raising=False)
    assert camp_mod.check_blind_tool_gate("web_search", {"query": "anything"}) is None


def test_two_phase_research_cross_model_referee_and_bulk_blueprint(pf_db, monkeypatch):
    import json as _json
    import types

    api = _load_api_module()
    store = api._mod("store")
    store.reset_schema_cache()
    camp_mod = api._mod("campaigns")
    tools_mod = api._mod("pf_tools")
    proj_mod = api._mod("lean_project")

    store.create_project(
        project_id="borsuk-demo",
        title="Borsuk Nine",
        description="",
        workspace_path="/tmp/borsuk-demo",
        runner_mode="wsl",
        wsl_distro="Ubuntu",
        challenge_sha256="c" * 64,
        theorem_names=["main_theorem"],
        root_lemmas=[{"name": "main_theorem", "module_path": "src/Main.lean", "statement": "theorem main_theorem : True"}],
    )

    dispatched: list[dict] = []
    tasks: dict[str, dict] = {}
    seq = {"n": 0}

    class _FakeConn:
        def close(self):
            pass

    def _create_task(conn, **kw):
        seq["n"] += 1
        tid = f"tkr-{seq['n']}"
        rec = {"id": tid, "status": "queued", **kw}
        tasks[tid] = rec
        dispatched.append(rec)
        return tid

    def _get_task(conn, tid):
        d = tasks.get(tid)
        if not d:
            return None
        return types.SimpleNamespace(
            id=d["id"],
            status=d["status"],
            title=d.get("title", ""),
            assignee="default",
            result=d.get("result", ""),
            model_override=d.get("model_override", ""),
            provider_override=d.get("provider_override", ""),
            reasoning_effort=d.get("reasoning_effort", ""),
            error="",
            run_count=1,
            current_run_id=1,
        )

    fake_kb = types.SimpleNamespace(
        create_task=_create_task,
        get_task=_get_task,
        list_runs=lambda conn, tid: [],
        reclaim_task=lambda conn, tid, reason="": None,
        archive_task=lambda conn, tid: None,
        add_comment=lambda conn, tid, author="", body="": None,
        read_worker_log=lambda tid, tail_bytes=2048, board="proof-finder": "",
    )
    fake_boards = types.SimpleNamespace(create_board=lambda *a, **kw: None)
    fake_conn_mod = types.SimpleNamespace(connect=lambda board="proof-finder": _FakeConn())
    fake_disp = types.SimpleNamespace(dispatch_once=lambda *a, **kw: None)
    monkeypatch.setattr(camp_mod, "_kanban_modules", lambda: (fake_kb, fake_boards, fake_conn_mod, fake_disp))
    monkeypatch.setattr(camp_mod, "_nudge_dispatcher_async", lambda board="proof-finder": None)
    monkeypatch.setattr(camp_mod, "_state_db_path", lambda: None)

    # 1. Start in Phase A (research) with Generator = Claude Opus, Referee = Gemini Pro, Blind = True.
    c1 = camp_mod.start_campaign(
        "borsuk-demo",
        max_rounds=6,
        workers_per_round=4,
        model_override="anthropic/claude-opus-4",
        provider_override="anthropic",
        phase="research",
        referee_model="google/gemini-2.5-pro",
        referee_provider="openrouter",
        blind=True,
    )
    assert c1["phase"] == "research"
    assert c1["referee_model"] == "google/gemini-2.5-pro"
    assert dispatched[0]["title"].startswith("[Research]")
    assert dispatched[0]["model_override"] == "anthropic/claude-opus-4"
    assert dispatched[0]["max_retries"] == 1
    assert dispatched[0]["max_runtime_seconds"] == 5400

    # 2. Generator saves a candidate proof manuscript (status=under_review).
    w_res = _json.loads(
        tools_mod._handle_write_manuscript(
            {
                "project_id": "borsuk-demo",
                "title": "Orthogonality graph chromatic lower bound",
                "architecture": "geometric / chromatic number",
                "critical_bridge": "Explicit finite unit vector set in R^4 has chi(Orth) >= 11",
                "body_markdown": "# Proof\n1. Embed RP^3 via u u^T.\n2. Exhibit vector set S.\n3. Show chi >= 11.",
            }
        )
    )
    assert w_res["saved"] is True
    mid = w_res["manuscript"]["id"]
    assert w_res["manuscript"]["version"] == 1

    # Single-manuscript drill-down via proof_status(manuscript_id=...)
    ms_fetch = _json.loads(tools_mod._handle_status({"project_id": "borsuk-demo", "manuscript_id": mid}))
    assert ms_fetch["manuscript"]["title"] == "Orthogonality graph chromatic lower bound"

    # Overview proof_status ALWAYS compacts manuscripts even when all_lemmas=True.
    all_st = _json.loads(tools_mod._handle_status({"project_id": "borsuk-demo", "all_lemmas": True}))
    assert all_st["project"]["manuscripts"][0]["body_chars"] > 0
    assert "body_markdown" not in all_st["project"]["manuscripts"][0]

    # 3. Round 1 completes -> Round 2 MUST dispatch the cross-model Adversarial Referee (Gemini Pro)!
    tasks["tkr-1"]["status"] = "done"
    camp_mod.reconcile_campaign("borsuk-demo", auto_advance=True)
    assert len(dispatched) == 2
    assert dispatched[1]["title"].startswith("[Referee]")
    assert dispatched[1]["model_override"] == "google/gemini-2.5-pro"
    assert dispatched[1]["provider_override"] == "openrouter"
    assert "Adversarial Referee" in dispatched[1]["body"]

    # 4. Referee requests revision -> Round 3 returns to Generator (Claude Opus)!
    rev1 = _json.loads(
        tools_mod._handle_review_manuscript(
            {
                "project_id": "borsuk-demo",
                "manuscript_id": mid,
                "verdict": "needs_revision",
                "referee_report": "Step 3 misses edge case when inner product is 0 on boundary.",
                "referee_model": "google/gemini-2.5-pro",
            }
        )
    )
    assert rev1["advanced_to_formalize"] is False
    tasks["tkr-2"]["status"] = "done"
    camp_mod.reconcile_campaign("borsuk-demo", auto_advance=True)
    assert len(dispatched) == 3
    assert dispatched[2]["title"].startswith("[Research]")
    assert dispatched[2]["model_override"] == "anthropic/claude-opus-4"

    # 5. Generator revises to v2 -> Referee approves -> campaign AUTOMATICALLY flips to Phase B (formalize)!
    w2 = _json.loads(
        tools_mod._handle_write_manuscript(
            {
                "project_id": "borsuk-demo",
                "manuscript_id": mid,
                "title": "Orthogonality graph chromatic lower bound",
                "body_markdown": "# Proof v2\nFixed boundary case completely.",
            }
        )
    )
    assert w2["manuscript"]["version"] == 2
    rev2 = _json.loads(
        tools_mod._handle_review_manuscript(
            {
                "project_id": "borsuk-demo",
                "manuscript_id": mid,
                "verdict": "approved",
                "referee_report": "All steps verified numerically and symbolically. Ready for Lean.",
                "referee_model": "google/gemini-2.5-pro",
            }
        )
    )
    assert rev2["advanced_to_formalize"] is True

    tasks["tkr-3"]["status"] = "done"
    c_form = camp_mod.reconcile_campaign("borsuk-demo", auto_advance=True)
    assert c_form["phase"] == "formalize"
    assert len(dispatched) == 4
    assert dispatched[3]["title"].startswith("[Formalize]")
    assert "proof_compile_blueprint" in dispatched[3]["body"]

    # 6. Top-down bulk blueprint compilation registers multi-layer DAG atomically.
    class _FakeRunner:
        config = types.SimpleNamespace(default_timeout_seconds=60)
        written: dict[str, str] = {}

        def write_text(self, path, content):
            self.written[path] = content

    fake_r = _FakeRunner()
    monkeypatch.setattr(proj_mod, "_run_locked_lake_build", lambda r, ws, mods, timeout=240: (0, "Build ok", ""))
    monkeypatch.setattr(proj_mod, "get_lsp_pool", lambda: types.SimpleNamespace(reset_workspace=lambda ws: None))

    bp = proj_mod.compile_blueprint(
        project_id="borsuk-demo",
        modules=[
            {"name": "leaf_a", "statement": "lemma leaf_a : True"},
            {"name": "leaf_b", "statement": "lemma leaf_b : True"},
            {
                "name": "mid_bridge",
                "statement": "lemma mid_bridge : True",
                "imports": ["Mathlib", "Lemmas.LeafA", "Lemmas.LeafB"],
                "depends_on": ["leaf_a", "leaf_b"],
                "parents": ["main_theorem"],
            },
        ],
        main_code="import Lemmas.MidBridge\ntheorem main_theorem : True := mid_bridge",
        runner=fake_r,
    )
    assert bp["compiled"] is True
    assert bp["modules_registered"] == 3
    assert bp["edges_added"] >= 3
    detail = store.get_project_detail("borsuk-demo")
    assert len(detail["lemmas"]) == 4  # root + 3 blueprint modules
    assert len(detail["deps"]) >= 3


def test_symbiotic_challenger_root_protection_and_lean_escalation(pf_db, monkeypatch):
    import json as _json
    import types

    api = _load_api_module()
    store = api._mod("store")
    store.reset_schema_cache()
    camp_mod = api._mod("campaigns")
    tools_mod = api._mod("pf_tools")

    store.create_project(
        project_id="symbiotic-demo",
        title="Symbiotic Test",
        description="",
        workspace_path="/tmp/symbiotic-demo",
        runner_mode="wsl",
        wsl_distro="Ubuntu",
        challenge_sha256="d" * 64,
        theorem_names=["main_theorem"],
        root_lemmas=[{"name": "main_theorem", "module_path": "src/Main.lean", "statement": "theorem main_theorem : True"}],
    )

    # 1. Root protection: logging strategy_refuted OR disproved on a root theorem must NEVER mark root disproved!
    r1 = _json.loads(
        tools_mod._handle_record_attempt(
            {
                "project_id": "symbiotic-demo",
                "lemma": "main_theorem",
                "strategy": "frame-cycle obstruction route",
                "outcome": "disproved",
                "lesson": "Route fails on allowed-support cycles",
            }
        )
    )
    assert r1["recorded"] is True
    r2 = _json.loads(
        tools_mod._handle_record_attempt(
            {
                "project_id": "symbiotic-demo",
                "lemma": "main_theorem",
                "strategy": "measure/LP bound",
                "outcome": "strategy_refuted",
                "lesson": "Capped at 5.504",
            }
        )
    )
    assert r2["recorded"] is True
    detail = store.get_project_detail("symbiotic-demo")
    root_lem = detail["lemmas"][0]
    assert root_lem["status"] == "working"  # NOT disproved!

    # Non-root sub-lemma CAN still be marked disproved when falsified.
    subs = store.add_decomposition(
        project_id="symbiotic-demo",
        parent_lemma_ref="main_theorem",
        sublemmas=[{"name": "false_helper", "statement": "lemma false_helper : False"}],
    )
    store.record_attempt(
        project_id="symbiotic-demo",
        lemma_ref=subs[0]["id"],
        strategy="counterexample",
        outcome="disproved",
        lesson="Direct counterexample",
    )
    assert store.get_lemma_detail(subs[0]["id"])["status"] == "disproved"

    # 2. Research frontier signature ignores repeated 'drafting' churn (both revisions AND
    #    minting new drafting barrier atlases), but DOES advance on reviewable milestones
    #    (under_review / referee reports / proved Lean foundations).
    ms1 = store.create_or_update_manuscript(
        project_id="symbiotic-demo",
        title="Lens A",
        body_markdown="draft v1",
        status="drafting",
    )
    sig_v1 = camp_mod.compute_frontier_signature(store.get_project_detail("symbiotic-demo"), phase="research")
    store.create_or_update_manuscript(
        project_id="symbiotic-demo",
        manuscript_id=ms1["id"],
        title="Lens A",
        body_markdown="draft v2 tweaked",
        status="drafting",
    )
    sig_v2 = camp_mod.compute_frontier_signature(store.get_project_detail("symbiotic-demo"), phase="research")
    assert sig_v1 == sig_v2
    store.create_or_update_manuscript(
        project_id="symbiotic-demo",
        title="Lens B (another draft)",
        body_markdown="draft only",
        status="drafting",
    )
    sig_v3 = camp_mod.compute_frontier_signature(store.get_project_detail("symbiotic-demo"), phase="research")
    assert sig_v3 == sig_v1
    store.create_or_update_manuscript(
        project_id="symbiotic-demo",
        manuscript_id=ms1["id"],
        title="Lens A",
        body_markdown="complete proof",
        status="under_review",
    )
    sig_review = camp_mod.compute_frontier_signature(store.get_project_detail("symbiotic-demo"), phase="research")
    assert sig_review != sig_v1
    # Revert back to drafting so the cross-model Challenger alternation test below exercises the drafting path.
    store.create_or_update_manuscript(
        project_id="symbiotic-demo",
        manuscript_id=ms1["id"],
        title="Lens A",
        body_markdown="back to drafting",
        status="drafting",
    )

    # 3. Cross-model challenger alternation even while manuscript stays in 'drafting'!
    dispatched: list[dict] = []
    tasks: dict[str, dict] = {}
    seq = {"n": 0}

    class _FakeConn:
        def close(self):
            pass

    def _create_task(conn, **kw):
        seq["n"] += 1
        tid = f"tks-{seq['n']}"
        rec = {"id": tid, "status": "queued", **kw}
        tasks[tid] = rec
        dispatched.append(rec)
        return tid

    def _get_task(conn, tid):
        d = tasks.get(tid)
        if not d:
            return None
        return types.SimpleNamespace(
            id=d["id"],
            status=d["status"],
            title=d.get("title", ""),
            assignee="default",
            result=d.get("result", ""),
            model_override=d.get("model_override", ""),
            provider_override=d.get("provider_override", ""),
            reasoning_effort=d.get("reasoning_effort", ""),
            error="",
            run_count=1,
            current_run_id=1,
        )

    fake_kb = types.SimpleNamespace(
        create_task=_create_task,
        get_task=_get_task,
        list_runs=lambda conn, tid: [],
        reclaim_task=lambda conn, tid, reason="": None,
        archive_task=lambda conn, tid: None,
        add_comment=lambda conn, tid, author="", body="": None,
        read_worker_log=lambda tid, tail_bytes=2048, board="proof-finder": "",
    )
    fake_boards = types.SimpleNamespace(create_board=lambda *a, **kw: None)
    fake_conn_mod = types.SimpleNamespace(connect=lambda board="proof-finder": _FakeConn())
    fake_disp = types.SimpleNamespace(dispatch_once=lambda *a, **kw: None)
    monkeypatch.setattr(camp_mod, "_kanban_modules", lambda: (fake_kb, fake_boards, fake_conn_mod, fake_disp))
    monkeypatch.setattr(camp_mod, "_nudge_dispatcher_async", lambda board="proof-finder": None)
    monkeypatch.setattr(camp_mod, "_state_db_path", lambda: None)

    camp_mod.start_campaign(
        "symbiotic-demo",
        max_rounds=8,
        plateau_rounds=3,
        model_override="anthropic/claude-opus-4",
        provider_override="anthropic",
        phase="research",
        referee_model="google/gemini-2.5-pro",
        referee_provider="openrouter",
        blind=True,
    )
    assert dispatched[0]["title"].startswith("[Research]")
    assert dispatched[0]["model_override"] == "anthropic/claude-opus-4"
    assert dispatched[0]["max_retries"] == 1
    assert dispatched[0]["max_runtime_seconds"] == 5400

    # R1 finishes with MS still drafting -> R2 MUST dispatch [Challenger] on google/gemini-2.5-pro!
    tasks["tks-1"]["status"] = "done"
    camp_mod.reconcile_campaign("symbiotic-demo", auto_advance=True)
    assert len(dispatched) == 2
    assert dispatched[1]["title"].startswith("[Challenger]")
    assert dispatched[1]["model_override"] == "google/gemini-2.5-pro"
    assert "lean_search" in dispatched[1]["body"]

    # R2 challenger proves a peripheral Lean helper lemma (preserved in workspace, does NOT
    # reset Phase A plateau by itself) -> with plateau_rounds=3, R3 returns to Opus [Research]!
    found = store.add_decomposition(
        project_id="symbiotic-demo",
        parent_lemma_ref="main_theorem",
        sublemmas=[{"name": "foundation_helper", "statement": "lemma foundation_helper : True"}],
    )
    store.mark_lemma_proved(
        project_id="symbiotic-demo",
        lemma_ref=found[0]["id"],
        code="lemma foundation_helper : True := trivial",
        axioms=[],
    )
    tasks["tks-2"]["status"] = "done"
    camp_mod.reconcile_campaign("symbiotic-demo", auto_advance=True)
    assert len(dispatched) == 3
    assert dispatched[2]["title"].startswith("[Research]")
    assert dispatched[2]["model_override"] == "anthropic/claude-opus-4"

    # Also verify proof_status(all_lemmas=True) still caps attempts to 12 in overview mode.
    for i in range(15):
        store.record_attempt(
            project_id="symbiotic-demo",
            lemma_ref="main_theorem",
            strategy=f"attempt {i}",
            outcome="partial",
            lesson="x" * 700,
        )
    st_all = _json.loads(tools_mod._handle_status({"project_id": "symbiotic-demo", "all_lemmas": True}))
    assert len(st_all["project"]["attempts"]) == 12
    assert st_all["project"]["total_attempts_count"] >= 15
    assert all(len(a["lesson"]) <= 551 for a in st_all["project"]["attempts"])

    # 3b. Hard Phase A 1-wave delegate_task cap via pre_tool_call + post_tool_call hooks:
    #     validation-rejected calls (e.g. '{T_2}' placeholder error) do NOT burn Wave 1;
    #     only a successful spawn increments the wave counter and blocks Wave 2.
    camp_mod._PHASE_A_DELEGATE_WAVES.clear()
    assert camp_mod.check_blind_tool_gate("delegate_task", {"tasks": [{"goal": "a {T_2}"}]}, kanban_task_id="tks-1") is None
    camp_mod.record_post_tool_call(
        "delegate_task",
        {"tasks": [{"goal": "a {T_2}"}]},
        '{"error": "unexpanded template marker"}',
        status="error",
        kanban_task_id="tks-1",
    )
    # Retry after fixing braces must still be allowed!
    assert camp_mod.check_blind_tool_gate("delegate_task", {"tasks": [{"goal": "a T_2"}]}, kanban_task_id="tks-1") is None
    camp_mod.record_post_tool_call(
        "delegate_task",
        {"tasks": [{"goal": "a T_2"}]},
        '{"results": [{"status": "completed"}]}',
        status="ok",
        kanban_task_id="tks-1",
    )
    assert camp_mod.check_blind_tool_gate("delegate_task", {"action": "list"}, kanban_task_id="tks-1") is None
    blk = camp_mod.check_blind_tool_gate("delegate_task", {"tasks": [{"goal": "b"}]}, kanban_task_id="tks-1")
    assert blk is not None and blk["action"] == "block" and "1-wave cap" in blk["message"]
    # Interactive sessions (no kanban_task_id) are never blocked.
    assert camp_mod.check_blind_tool_gate("delegate_task", {"tasks": [{"goal": "c"}]}, kanban_task_id="") is None

    # 4. Bidirectional formalize -> research escalation on Lean frontier plateau!
    # Approve MS#1 -> flips to formalize -> simulate 2 stalled Phase B rounds -> must bounce back to research!
    store.review_manuscript(
        project_id="symbiotic-demo",
        manuscript_id=ms1["id"],
        verdict="approved",
        referee_report="ok",
        referee_model="google/gemini-2.5-pro",
    )
    camp_now = store.get_latest_campaign("symbiotic-demo")
    store.update_campaign(camp_now["id"], phase="formalize", plateau_rounds=2)

    tasks["tks-3"]["status"] = "done"
    camp_mod.reconcile_campaign("symbiotic-demo", auto_advance=True)
    assert dispatched[3]["title"].startswith("[Formalize]")

    # R4 stalls (no Lean progress) -> R5 still Formalize (streak=1 < plateau=2)
    tasks["tks-4"]["status"] = "done"
    camp_mod.reconcile_campaign("symbiotic-demo", auto_advance=True)
    assert dispatched[4]["title"].startswith("[Formalize]")

    # R5 stalls (streak=2 >= plateau=2) -> MUST escalate back to phase='research' and mark MS#1 needs_revision!
    tasks["tks-5"]["status"] = "done"
    c_after = camp_mod.reconcile_campaign("symbiotic-demo", auto_advance=True)
    assert c_after["status"] == "running"
    assert c_after["phase"] == "research"
    ms1_after = store.get_manuscript(ms1["id"])
    assert ms1_after["status"] == "needs_revision"
    assert ms1_after["referee_model"] == "lean-compiler"
    assert "Lean Formalization Escalation" in ms1_after["referee_report"]


def test_comparator_timeout_guard_and_dedup(pf_db):
    """Default comparator timeout is >= 7200s, live workspace runs prevent duplicate spawns,
    and hard-timeout cleanup kills the process tree while preserving accepted kernels and log tail."""
    api = _load_api_module()
    lp = api._mod("lean_project")
    runner_mod = api._mod("runner")
    store = api._mod("store")
    store.reset_schema_cache()

    assert runner_mod.RunnerConfig().comparator_timeout_seconds == 7200

    db_path = pf_db
    store.create_project(
        project_id="comp-demo",
        title="Comp Demo",
        description="",
        workspace_path="/tmp/comp-demo",
        runner_mode="local",
        wsl_distro="Ubuntu",
        challenge_sha256="abc123",
        theorem_names=["Demo.main_theorem"],
        root_lemmas=[{"name": "Demo.main_theorem", "statement": "theorem Demo.main_theorem : True"}],
        db_path=db_path,
    )
    existing_log = "/tmp/comp-demo/logs/comparator-plain-1000.log"
    v_old = store.create_verification(
        project_id="comp-demo",
        mode="plain",
        challenge_sha256="abc123",
        solution_sha256="def456",
        log_path=existing_log,
        db_path=db_path,
    )
    # Even if an old verification was marked error while its detached process stayed alive,
    # start_comparator must NOT spawn a duplicate!
    store.finish_verification(
        verification_id=v_old["id"],
        status="error",
        exit_code=None,
        kernels=["nanoda"],
        output_tail="nanoda kernel accepts the solution",
        db_path=db_path,
    )

    spawned: list[str] = []

    class FakeRunner:
        config = runner_mod.RunnerConfig(mode="local", comparator_timeout_seconds=7200)

        def run_bash(self, script, args=None, timeout=10):
            return (0, "ALIVE\n", "")

        def path_exists(self, p):
            return False

        def spawn_detached_bash(self, script, args=None, cwd=None):
            spawned.append(str(args))

    res = lp.start_comparator(project_id="comp-demo", mode="plain", runner=FakeRunner(), db_path=db_path)
    assert res["already_running"] is True
    assert res["verification"]["id"] == v_old["id"]
    assert spawned == []


def test_phase_c_paper_pipeline_author_referee_revise_approve(pf_db, tmp_path: Path, monkeypatch):
    """End-to-end Phase C test: Author -> Referee (revise) -> Revise -> Referee (approved),
    plus start_with_referee=True, /paper/artifacts, /paper/pdf, and pause."""
    import base64
    import json

    api = _load_api_module()
    store = api._mod("store")
    camp_mod = api._mod("campaigns")
    paper_mod = api._mod("paper_pipeline")
    runner_mod = api._mod("runner")
    store.reset_schema_cache()

    ws = tmp_path / "f4-ws"
    ws.mkdir(parents=True, exist_ok=True)
    (ws / "Challenge.lean").write_text("theorem main_theorem : True := by sorry\n", encoding="utf-8")
    (ws / "src").mkdir(exist_ok=True)
    (ws / "src" / "Main.lean").write_text("theorem main_theorem : True := trivial\n", encoding="utf-8")

    store.create_project(
        project_id="paper-demo",
        title="Paper Demo Theorem",
        description="",
        workspace_path=str(ws),
        runner_mode="local",
        wsl_distro="Ubuntu",
        challenge_sha256="sha-chal",
        theorem_names=["Demo.main_theorem"],
        root_lemmas=[{"name": "Demo.main_theorem", "statement": "theorem main_theorem : True"}],
        db_path=pf_db,
    )

    tasks: dict[str, dict] = {}
    dispatched: list[dict] = []

    class FakeKanbanDB:
        @staticmethod
        def create_task(conn, **kwargs):
            tid = f"pt-{len(tasks) + 1}"
            tasks[tid] = {"id": tid, "status": "todo", "runs": [], **kwargs}
            dispatched.append(tasks[tid])
            return tid

        @staticmethod
        def get_task(conn, tid):
            return tasks.get(tid)

        @staticmethod
        def archive_task(conn, tid):
            if tid in tasks:
                tasks[tid]["status"] = "archived"

    class FakeKanbanConnect:
        @staticmethod
        def connect(board="proof-finder"):
            class _C:
                def close(self):
                    pass

            return _C()

    monkeypatch.setattr(camp_mod, "_kanban_modules", lambda: (FakeKanbanDB, None, FakeKanbanConnect, None))
    monkeypatch.setattr(camp_mod, "_nudge_dispatcher_async", lambda board="proof-finder": None)

    class LocalFileRunner:
        mode = "local"
        config = runner_mod.RunnerConfig(mode="local")

        def path_exists(self, p):
            return Path(p).exists()

        def read_text(self, p):
            return Path(p).read_text(encoding="utf-8")

        def run_bash(self, script, args=None, timeout=15):
            if "history/$2" in script and args and len(args) >= 2:
                pdir = Path(args[0])
                hdir = pdir / "history" / args[1]
                hdir.mkdir(parents=True, exist_ok=True)
                for fn in ("REFEREE_REPORT.md", "referee_verdict.json", "REVISION_NOTES.md"):
                    src = pdir / fn
                    if src.exists():
                        (hdir / fn).write_text(src.read_text(encoding="utf-8"), encoding="utf-8")
                vfile = pdir / "referee_verdict.json"
                if vfile.exists():
                    vfile.unlink()
                return (0, "", "")
            if "mkdir -p" in script and args:
                Path(args[0]).mkdir(parents=True, exist_ok=True)
                return (0, "", "")
            if "stat -c %s" in script and args:
                return (0, str(Path(args[0]).stat().st_size), "")
            if "base64" in script and args:
                return (0, base64.b64encode(Path(args[0]).read_bytes()).decode("ascii"), "")
            return (0, "", "")

    fr = LocalFileRunner()

    # 1. Start fresh paper run -> dispatches [Paper Author] with max_retries=1 and smart effort defaults.
    run1 = paper_mod.start_paper_run(
        "paper-demo",
        max_revisions=1,
        author_model="openai/gpt-5",
        referee_model="google/gemini-2.5-pro",
        runner=fr,
        db_path=pf_db,
    )
    assert run1["status"] == "authoring"
    assert run1["author_model"] == "openai/gpt-5"
    assert run1["author_effort"] == "xhigh"
    assert run1["referee_model"] == "google/gemini-2.5-pro"
    assert run1["referee_effort"] == "high"
    t1 = run1["kanban_task_id"]
    assert tasks[t1]["title"].startswith("[Paper Author]")
    assert tasks[t1]["model_override"] == "openai/gpt-5"
    assert tasks[t1]["max_retries"] == 1

    # 2. Author finishes writing paper.tex + paper.pdf -> auto-advances via kanban hook to Referee #1!
    paper_dir = ws / "paper"
    paper_dir.mkdir(exist_ok=True)
    (paper_dir / "paper.tex").write_text(r"\documentclass{amsart}\begin{document}v1\end{document}", encoding="utf-8")
    (paper_dir / "paper.pdf").write_bytes(b"%PDF-1.4\nfake-pdf-bytes")
    tasks[t1]["status"] = "done"
    tasks[t1]["runs"].append({"summary": "Drafted paper v1"})

    monkeypatch.setattr(paper_mod, "reconcile_paper_run", lambda pid, auto_advance=True: paper_mod._reconcile_paper_run_locked(pid, auto_advance=auto_advance, runner=fr, db_path=pf_db))
    orig_find = store.find_paper_run_by_kanban_task
    monkeypatch.setattr(store, "find_paper_run_by_kanban_task", lambda tid: orig_find(tid, db_path=pf_db))
    paper_mod.on_kanban_task_finished(task_id=t1, board="proof-finder")
    run2 = store.get_latest_paper_run("paper-demo", db_path=pf_db)
    assert run2["status"] == "refereeing"
    assert run2["verdict"] == ""
    t2 = run2["kanban_task_id"]
    assert tasks[t2]["title"].startswith("[Paper Referee #1]")
    assert tasks[t2]["model_override"] == "google/gemini-2.5-pro"
    assert "Markov/timeout truncation" in tasks[t2]["body"]
    assert "default `lake build`" in tasks[t2]["body"]

    # 3. Referee #1 returns verdict='revise' -> auto-advances to Author Revision #1 with incremental edit guidance!
    (paper_dir / "REFEREE_REPORT.md").write_text("## Blocking issues\n- Clarify inner derivations\n", encoding="utf-8")
    (paper_dir / "referee_verdict.json").write_text(
        json.dumps({"verdict": "revise", "blocking_issues": ["Clarify inner derivations"], "summary": "1 blocking item."}),
        encoding="utf-8",
    )
    tasks[t2]["status"] = "done"
    run3 = paper_mod._reconcile_paper_run_locked("paper-demo", auto_advance=True, runner=fr, db_path=pf_db)
    assert run3["status"] == "revising"
    assert run3["revision_round"] == 1
    t3 = run3["kanban_task_id"]
    assert tasks[t3]["title"].startswith("[Paper Revise #1]")
    assert "Clarify inner derivations" in tasks[t3]["body"]
    assert "Incremental Revision Discipline" in tasks[t3]["body"]

    # 4. Author revises -> archives prior audit into history/ -> Referee #2 prompt includes Convergence Scope!
    (paper_dir / "paper.tex").write_text(r"\documentclass{amsart}\begin{document}v2\end{document}", encoding="utf-8")
    tasks[t3]["status"] = "done"
    run4 = paper_mod._reconcile_paper_run_locked("paper-demo", auto_advance=True, runner=fr, db_path=pf_db)
    assert run4["status"] == "refereeing"
    assert run4["verdict"] == ""
    assert (paper_dir / "history" / "before_audit_2" / "REFEREE_REPORT.md").exists()
    assert not (paper_dir / "referee_verdict.json").exists()
    t4 = run4["kanban_task_id"]
    assert tasks[t4]["title"].startswith("[Paper Referee #2]")
    assert "Convergence Scope" in tasks[t4]["body"]

    # 5. Referee #2 returns revise at max_revisions=1 -> needs_review; continue_paper_run bumps budget & dispatches Revise #2!
    (paper_dir / "referee_verdict.json").write_text(
        json.dumps({"verdict": "revise", "blocking_issues": ["One tiny nit"], "summary": "1 nit."}),
        encoding="utf-8",
    )
    tasks[t4]["status"] = "done"
    run5a = paper_mod._reconcile_paper_run_locked("paper-demo", auto_advance=True, runner=fr, db_path=pf_db)
    assert run5a["status"] == "needs_review"

    run5b = paper_mod.continue_paper_run("paper-demo", extra_revisions=1, runner=fr, db_path=pf_db)
    assert run5b["status"] == "revising"
    assert run5b["max_revisions"] == 2
    assert run5b["revision_round"] == 2
    t5 = run5b["kanban_task_id"]
    assert tasks[t5]["title"].startswith("[Paper Revise #2]")

    # 6. Author finishes Revise #2 -> Referee #3 approves -> status='approved'!
    tasks[t5]["status"] = "done"
    run5c = paper_mod._reconcile_paper_run_locked("paper-demo", auto_advance=True, runner=fr, db_path=pf_db)
    t6 = run5c["kanban_task_id"]
    (paper_dir / "referee_verdict.json").write_text(
        json.dumps({"verdict": "approved", "blocking_issues": [], "summary": "All checks passed."}),
        encoding="utf-8",
    )
    tasks[t6]["status"] = "done"
    run5 = paper_mod._reconcile_paper_run_locked("paper-demo", auto_advance=True, runner=fr, db_path=pf_db)
    assert run5["status"] == "approved"
    assert run5["verdict"] == "approved"

    # 5. Artifacts & PDF bytes work cleanly!
    arts = paper_mod.read_paper_artifacts("paper-demo", runner=fr, db_path=pf_db)
    assert arts["has_tex"] and arts["has_pdf"]
    assert arts["referee_verdict"]["verdict"] == "approved"
    assert paper_mod.read_paper_pdf_bytes("paper-demo", runner=fr, db_path=pf_db).startswith(b"%PDF-1.4")

    # 6. start_with_referee=True jumps straight into Referee on existing paper.tex, and pause stops it!
    run6 = paper_mod.start_paper_run(
        "paper-demo",
        start_with_referee=True,
        author_model="google/gemini-2.5-pro",
        referee_model="openai/gpt-5",
        runner=fr,
        db_path=pf_db,
    )
    assert run6["status"] == "refereeing"
    assert tasks[run6["kanban_task_id"]]["model_override"] == "openai/gpt-5"
    paused = paper_mod.pause_paper_run("paper-demo", db_path=pf_db)
    assert paused["status"] == "paused"


def test_structure_guided_disproof_track_and_kernel_bridge(pf_db, tmp_path: Path):
    """Verify dual-polarity Phase A counterexample slot and zero-trust Lean kernel disproof gate."""
    import hashlib

    api = _load_api_module()
    store = api._mod("store")
    camp_mod = api._mod("campaigns")
    lp = api._mod("lean_project")
    runner_mod = api._mod("runner")
    store.reset_schema_cache()

    ws = tmp_path / "disproof-ws"
    (ws / "src" / "Lemmas").mkdir(parents=True, exist_ok=True)
    chal_text = "theorem main_theorem : False := by sorry\n"
    (ws / "Challenge.lean").write_bytes(chal_text.encode("utf-8"))
    chal_sha = hashlib.sha256(chal_text.encode("utf-8")).hexdigest()

    store.create_project(
        project_id="disproof-demo",
        title="Disproof Demo",
        description="Test dual-polarity disproof track.",
        workspace_path=str(ws),
        runner_mode="local",
        wsl_distro="Ubuntu",
        challenge_sha256=chal_sha,
        theorem_names=["Demo.main_theorem"],
        root_lemmas=[{"name": "Demo.main_theorem", "statement": "theorem main_theorem : False"}],
        db_path=pf_db,
    )
    camp = store.create_campaign(
        project_id="disproof-demo",
        phase="research",
        workers_per_round=4,
        falsification_track=True,
        db_path=pf_db,
    )
    proj = store.get_project_detail("disproof-demo", db_path=pf_db)

    # 1. Prompt injection: enabled by default on Generator & Challenger, omitted when turned off.
    gen_on = camp_mod._build_research_generator_prompt(proj, camp, 1)
    chal_on = camp_mod._build_research_challenger_prompt(proj, camp, 2)
    assert "[Counterexample Hunter]" in gen_on
    assert "proof_submit_disproof" in gen_on
    assert "[Counterexample Hunter]" in chal_on

    camp_off = store.update_campaign(camp["id"], falsification_track=False, db_path=pf_db)
    assert "[Counterexample Hunter]" not in camp_mod._build_research_generator_prompt(proj, camp_off, 1)

    # 2. Fake runner checking static guard, axiom guard, bridge check, and clean acceptance.
    bridge_calls: list[str] = []
    next_axioms = ["'Demo.disproof_main' depends on axioms: [propext, Classical.choice, Quot.sound]"]

    class DisproofFakeRunner:
        mode = "local"
        config = runner_mod.RunnerConfig(mode="local", default_timeout_seconds=30)

        def path_exists(self, p):
            return Path(p).exists()

        def file_sha256(self, p):
            return hashlib.sha256(Path(p).read_bytes()).hexdigest()

        def write_text(self, p, text):
            Path(p).parent.mkdir(parents=True, exist_ok=True)
            Path(p).write_text(text, encoding="utf-8")

        def run_bash(self, script, args=None, cwd=None, stdin_text=None, timeout=30):
            if "lake build" in script:
                return (0, "Build completed successfully", "")
            if _is_audit_script(script) and stdin_text is not None:
                bridge_calls.append(stdin_text)
                return (0, _fake_report(stdin_text, next_axioms[0]), "")
            return (0, "", "")

    fr = DisproofFakeRunner()

    # Static guard rejects sorry / native_decide
    bad_sorry = lp.submit_disproof(
        project_id="disproof-demo",
        code="theorem disproof_main : True := by sorry",
        disproof_theorem="Demo.disproof_main",
        runner=fr,
        db_path=pf_db,
    )
    assert not bad_sorry["accepted"] and bad_sorry["stage"] == "static_guard"

    # Axiom guard rejects sorryAx in bridge check
    next_axioms[0] = "'Demo.disproof_main' depends on axioms: [sorryAx]"
    bad_ax = lp.submit_disproof(
        project_id="disproof-demo",
        code="import Challenge\ntheorem disproof_main : ¬ False := id",
        disproof_theorem="Demo.disproof_main",
        runner=fr,
        db_path=pf_db,
    )
    assert not bad_ax["accepted"] and bad_ax["stage"] == "contradiction_bridge"
    assert "sorryAx" in bad_ax["disallowed_axioms"]

    # Clean standard-axiom kernel contradiction bridge accepts and closes project + campaign as disproved!
    next_axioms[0] = "'Demo.disproof_main' depends on axioms: [propext, Classical.choice, Quot.sound]"
    ok = lp.submit_disproof(
        project_id="disproof-demo",
        code="import Challenge\nnamespace Demo\ntheorem disproof_main : ¬ False := id\nend Demo",
        disproof_theorem="Demo.disproof_main",
        witness_summary="Verified direct contradiction witness.",
        runner=fr,
        db_path=pf_db,
    )
    assert ok["accepted"] is True and ok["stage"] == "disproved"
    # Replay audit: pure ``import Lean`` script that kernel-replays the submission, never importing it at top level.
    assert bridge_calls and all(b.startswith("import Lean\n") for b in bridge_calls)
    assert all("toKernelEnv.replay" in b and "pfReplay #[mod, challenge]" in b for b in bridge_calls)
    assert all("example : False :=" not in b and "#print axioms" not in b for b in bridge_calls)
    assert any('"Demo.disproof_main".toName' in b and '"Demo.main_theorem".toName' in b for b in bridge_calls)
    assert any('let mod : Name := "Lemmas.Disproof".toName' in b and '"Challenge".toName' in b for b in bridge_calls)
    detail_after = store.get_project_detail("disproof-demo", db_path=pf_db)
    assert detail_after["status"] == "disproved"
    assert detail_after["lemmas"][0]["status"] == "disproved"
    camp_after = store.get_latest_campaign("disproof-demo", db_path=pf_db)
    assert camp_after["status"] == "disproved"


def test_phase_a_plateau_draft_cap_and_portfolio_audit(pf_db, monkeypatch):
    import json as _json

    api = _load_api_module()
    store = api._mod("store")
    store.reset_schema_cache()
    camp_mod = api._mod("campaigns")
    tools_mod = api._mod("pf_tools")

    store.create_project(
        project_id="audit-demo",
        title="Audit Gate Demo",
        description="",
        workspace_path="/tmp/audit-demo",
        runner_mode="wsl",
        wsl_distro="Ubuntu",
        challenge_sha256="e" * 64,
        theorem_names=["main_theorem"],
        root_lemmas=[{"name": "main_theorem", "module_path": "src/Main.lean", "statement": "theorem main_theorem : True"}],
    )

    # 1. Active drafting cap = 2; 3rd new draft is rejected until an old draft is retired via supersede_manuscript_id.
    w1 = _json.loads(
        tools_mod._handle_write_manuscript(
            {
                "project_id": "audit-demo",
                "title": "Draft 1",
                "body_markdown": "lens 1",
                "status": "drafting",
            }
        )
    )
    w2 = _json.loads(
        tools_mod._handle_write_manuscript(
            {
                "project_id": "audit-demo",
                "title": "Draft 2",
                "body_markdown": "lens 2",
                "status": "drafting",
            }
        )
    )
    assert w1["saved"] is True and w2["saved"] is True

    w3_blocked = _json.loads(
        tools_mod._handle_write_manuscript(
            {
                "project_id": "audit-demo",
                "title": "Draft 3",
                "body_markdown": "lens 3",
                "status": "drafting",
            }
        )
    )
    assert "error" in w3_blocked and "cap (2)" in w3_blocked["error"]

    # Atomic supersede retires Draft 1 and allows Draft 3 cleanly.
    w3_ok = _json.loads(
        tools_mod._handle_write_manuscript(
            {
                "project_id": "audit-demo",
                "title": "Draft 3",
                "body_markdown": "lens 3 replaces lens 1",
                "status": "drafting",
                "supersede_manuscript_id": w1["manuscript"]["id"],
            }
        )
    )
    assert w3_ok["saved"] is True
    assert store.get_manuscript(w1["manuscript"]["id"])["status"] == "superseded"

    # 2. Peripheral proved Lean helper lemmas MUST NOT reset Phase A research frontier signature!
    sig_before = camp_mod.compute_frontier_signature(store.get_project_detail("audit-demo"), phase="research")
    subs = store.add_decomposition(
        project_id="audit-demo",
        parent_lemma_ref="main_theorem",
        sublemmas=[{"name": "side_helper_1", "statement": "lemma side_helper_1 : True"}],
    )
    store.mark_lemma_proved(
        project_id="audit-demo",
        lemma_ref=subs[0]["id"],
        code="lemma side_helper_1 : True := trivial",
        axioms=["propext"],
        worker_id="w1",
    )
    sig_after_helper = camp_mod.compute_frontier_signature(store.get_project_detail("audit-demo"), phase="research")
    assert sig_after_helper == sig_before

    # 3. Round 12 with zero reviewed manuscripts triggers 'portfolio_audit' on secondary model,
    #    and Round 13 returns to 'research'!
    proj = store.get_project_detail("audit-demo")
    camp = {
        "phase": "research",
        "referee_model": "google/gemini-2.5-pro",
        "model_override": "openai/gpt-5",
        "max_rounds": 30,
        "workers_per_round": 4,
        "board": "proof-finder",
        "rounds": [],
    }
    assert camp_mod._select_research_role(proj, camp, round_num=11) == "research"
    assert camp_mod._select_research_role(proj, camp, round_num=12) == "portfolio_audit"
    audit_prompt = camp_mod.build_round_prompt(proj, camp, round_num=12)
    assert "Portfolio Audit" in audit_prompt
    assert "proof_propose_challenge" in audit_prompt
    assert "status='superseded'" in audit_prompt
    # Superseded Draft 1 is omitted from active audit listing while Draft 2 & Draft 3 appear.
    assert "Draft 1" not in audit_prompt
    assert "Draft 2" in audit_prompt and "Draft 3" in audit_prompt

    # After a [Portfolio Audit] round, next round resumes primary 'research'.
    monkeypatch.setattr(
        camp_mod,
        "_inspect_kanban_task",
        lambda tid, board="proof-finder": {"exists": True, "title": "[Portfolio Audit] Audit Gate Demo — Round 12/30"},
    )
    camp_after_audit = {**camp, "rounds": [{"kanban_task_id": "t-12"}]}
    assert camp_mod._select_research_role(proj, camp_after_audit, round_num=13) == "research"

    # Once a manuscript reaches under_review, role switches immediately to 'referee' (not portfolio_audit).
    store.create_or_update_manuscript(
        project_id="audit-demo",
        manuscript_id=w3_ok["manuscript"]["id"],
        title="Draft 3 Complete",
        body_markdown="Full proof ready.",
        status="under_review",
    )
    proj_rev = store.get_project_detail("audit-demo")
    assert camp_mod.compute_frontier_signature(proj_rev, phase="research") != sig_before
    assert camp_mod._select_research_role(proj_rev, camp, round_num=12) == "referee"


def test_portable_config_and_paper_settings(pf_db, tmp_path: Path, monkeypatch):
    """Verify no hardcoded org/provider/model defaults leak into runner or Phase C paper prompts."""
    api = _load_api_module()
    store = api._mod("store")
    paper_mod = api._mod("paper_pipeline")
    runner_mod = api._mod("runner")
    store.reset_schema_cache()

    for k in (
        "PROOF_FINDER_PAPER_AUTHOR",
        "PROOF_FINDER_PAPER_AFFILIATION",
        "PROOF_FINDER_PAPER_REFEREE_MODEL",
        "PROOF_FINDER_PAPER_REFEREE_PROVIDER",
        "PROOF_FINDER_WSL_DISTRO",
        "PROOF_FINDER_LEAN_TOOLCHAIN",
    ):
        monkeypatch.delenv(k, raising=False)

    # Empty WSL distro omits -d flag so Windows uses the default WSL distro.
    monkeypatch.setenv("PROOF_FINDER_WSL_DISTRO", "")
    monkeypatch.setenv("PROOF_FINDER_LEAN_TOOLCHAIN", "leanprover/lean4:v4.36.0")
    cfg = runner_mod.load_runner_config()
    assert cfg.wsl_distro == ""
    assert cfg.lean_toolchain == "leanprover/lean4:v4.36.0"
    r_wsl = runner_mod.LeanRunner(runner_mod.RunnerConfig(mode="wsl", wsl_distro=""))
    assert r_wsl._base_cmd("echo hi", [])[:3] == ["wsl.exe", "--exec", "bash"]

    ws = tmp_path / "portable-ws"
    (ws / "src").mkdir(parents=True, exist_ok=True)
    (ws / "Challenge.lean").write_bytes(b"theorem t : True := by sorry\n")
    (ws / "src" / "Main.lean").write_bytes(b"theorem t : True := trivial\n")
    store.create_project(
        project_id="portable-demo",
        title="Portable Demo",
        description="",
        workspace_path=str(ws),
        runner_mode="local",
        wsl_distro="",
        challenge_sha256="a" * 64,
        theorem_names=["t"],
        root_lemmas=[{"name": "t", "statement": "theorem t : True"}],
        db_path=pf_db,
    )

    # With no campaign/plugin model overrides, Phase C leaves model/provider empty (inherits user profile default).
    resolved = paper_mod._resolve_cross_models("portable-demo", db_path=pf_db)
    assert resolved == {
        "author_model": "",
        "author_provider": "",
        "author_effort": "",
        "referee_model": "",
        "referee_provider": "",
        "referee_effort": "",
    }

    # Prompts omit affiliation and repo-specific targeting when unconfigured.
    r_local = runner_mod.LeanRunner(runner_mod.RunnerConfig(mode="local"))
    brief = paper_mod._collect_project_brief("portable-demo", r_local, db_path=pf_db)
    a_prompt = paper_mod._build_author_prompt(brief, is_revision=False, revision_round=0, runner=r_local)
    r_prompt = paper_mod._build_referee_prompt(brief, revision_round=0, runner=r_local)
    assert r"\author{Hermes Agent}" in a_prompt
    assert r"\textit{" not in a_prompt
    assert "Standard LaTeX Preamble" in a_prompt
    for txt in (a_prompt, r_prompt):
        assert "Author: Hermes Agent" in txt
        assert "Author: Hermes Agent (" not in txt

    # Configured author, affiliation, and referee model flow cleanly into preamble & model resolution.
    monkeypatch.setenv("PROOF_FINDER_PAPER_AUTHOR", "Ada Lovelace")
    monkeypatch.setenv("PROOF_FINDER_PAPER_AFFILIATION", "Analytical Engine Lab")
    monkeypatch.setenv("PROOF_FINDER_PAPER_REFEREE_MODEL", "google/gemini-2.5-pro")
    monkeypatch.setenv("PROOF_FINDER_PAPER_REFEREE_PROVIDER", "openrouter")
    resolved_cfg = paper_mod._resolve_cross_models("portable-demo", db_path=pf_db)
    assert resolved_cfg["referee_model"] == "google/gemini-2.5-pro"
    assert resolved_cfg["referee_provider"] == "openrouter"
    assert resolved_cfg["referee_effort"] == "high"
    a_custom = paper_mod._build_author_prompt(brief, is_revision=False, revision_round=0, runner=r_local)
    assert r"\author{Ada Lovelace}" in a_custom
    assert r"\textit{Analytical Engine Lab}" in a_custom
    assert "Author: Ada Lovelace (Analytical Engine Lab)" in a_custom


def test_init_project_challenge_compile_gate(pf_db, tmp_path: Path):
    """init_project compile-checks Challenge.lean before freezing SHA-256 or writing SQLite rows."""
    import hashlib

    api = _load_api_module()
    store = api._mod("store")
    lp = api._mod("lean_project")
    runner_mod = api._mod("runner")
    store.reset_schema_cache()

    ws_root = tmp_path / "workspaces"
    ws_root.mkdir(parents=True, exist_ok=True)
    build_results = [(1, "", "error: failed to synthesize noncomputable def")]
    removed_paths: list[str] = []

    class _InitFakeRunner:
        mode = "local"
        config = runner_mod.RunnerConfig(mode="local", workspaces_root=str(ws_root))

        def expand_path(self, p: str) -> str:
            return p

        def detect_mathlib_template(self) -> str:
            return str(tmp_path / "_base")

        def run_bash(self, script, args=None, cwd=None, timeout=120):
            # (The confined build script also mentions ``lake-manifest.json``: it resolves a missing manifest.)
            if "lake build" in script:
                return build_results[0]
            if "lake-manifest.json" in script and args:
                ws = Path(args[1])
                (ws / "src" / "Lemmas").mkdir(parents=True, exist_ok=True)
                (ws / "logs").mkdir(parents=True, exist_ok=True)
                return (0, "deadbeef1234\n", "")
            if "rm -rf" in script and args:
                removed_paths.append(args[0])
                return (0, "", "")
            return (0, "", "")

        def write_text(self, p: str, text: str) -> None:
            path = Path(p)
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(text.encode("utf-8"))

        def file_sha256(self, p: str) -> str:
            return hashlib.sha256(Path(p).read_bytes()).hexdigest()

    fr = _InitFakeRunner()

    # 1. Failing Challenge.lean build is rejected cleanly before writing to SQLite and cleans up the directory.
    try:
        lp.init_project(
            project_id="broken-ch",
            title="Broken Challenge",
            challenge_code="import Mathlib\ntheorem bad : True := by sorry\n",
            runner=fr,
            db_path=pf_db,
        )
        assert False, "Expected ValueError when Challenge.lean fails to compile"
    except ValueError as exc:
        assert "failed to compile" in str(exc)
    assert store.get_project("broken-ch", db_path=pf_db) is None
    assert any("broken-ch" in p for p in removed_paths)

    # 2. Passing Challenge.lean build freezes SHA-256 and registers the project.
    build_results[0] = (0, "Build completed successfully", "")
    detail = lp.init_project(
        project_id="clean-ch",
        title="Clean Challenge",
        challenge_code="import Mathlib\ntheorem good : True := by sorry\n",
        runner=fr,
        db_path=pf_db,
    )
    assert detail["id"] == "clean-ch"
    assert detail["theorem_names"] == ["good"]
    assert store.get_project("clean-ch", db_path=pf_db) is not None


def test_isolated_per_worker_scratch_paths(pf_db, monkeypatch):
    """Concurrent scratch callers receive distinct src/Scratch_<id>.lean paths instead of clobbering src/Scratch.lean."""
    api = _load_api_module()
    tools_mod = api._mod("pf_tools")
    store = api._mod("store")
    store.reset_schema_cache()

    class _ScratchRunner:
        def detect_mathlib_template(self) -> str:
            return "/tmp/pf-base"

    r = _ScratchRunner()
    ws_a, rel_a, sc_a = tools_mod._resolve_workspace_and_path({"worker_id": "worker-alpha"}, runner=r)
    ws_b, rel_b, sc_b = tools_mod._resolve_workspace_and_path({"worker_id": "worker-beta"}, runner=r)
    assert ws_a == "/tmp/pf-base" and ws_b == "/tmp/pf-base"
    assert sc_a is True and sc_b is True
    assert rel_a != rel_b
    assert rel_a == "src/Scratch_worker_alpha.lean"
    assert rel_b == "src/Scratch_worker_beta.lean"

    # Explicit legacy default "src/Scratch.lean" also isolates by session/task id; custom paths stay respected.
    _, rel_s1, _ = tools_mod._resolve_workspace_and_path(
        {"rel_path": "src/Scratch.lean"},
        runner=r,
        kwargs={"session_id": "sess-123"},
    )
    assert rel_s1 == "src/Scratch_sess_123.lean"
    _, rel_custom, _ = tools_mod._resolve_workspace_and_path({"rel_path": "src/CustomProbe.lean"}, runner=r)
    assert rel_custom == "src/CustomProbe.lean"


def test_disproof_records_uniform_verification_receipt(pf_db, tmp_path: Path):
    """submit_disproof records an accepted mode='disproof' receipt without overwriting project.status='disproved'."""
    import hashlib

    api = _load_api_module()
    store = api._mod("store")
    lp = api._mod("lean_project")
    runner_mod = api._mod("runner")
    store.reset_schema_cache()

    ws = tmp_path / "disproof-receipt-ws"
    (ws / "src" / "Lemmas").mkdir(parents=True, exist_ok=True)
    ch_text = "namespace D\ntheorem target : False := by sorry\nend D\n"
    (ws / "Challenge.lean").write_bytes(ch_text.encode("utf-8"))
    ch_sha = hashlib.sha256(ch_text.encode("utf-8")).hexdigest()

    store.create_project(
        project_id="disproof-rcpt",
        title="Disproof Receipt Demo",
        description="",
        workspace_path=str(ws),
        runner_mode="local",
        wsl_distro="",
        challenge_sha256=ch_sha,
        theorem_names=["D.target"],
        root_lemmas=[{"name": "D.target", "module_path": "src/Main.lean", "statement": "theorem target : False"}],
        db_path=pf_db,
    )

    class _DisproofRunner:
        mode = "local"
        config = runner_mod.RunnerConfig(mode="local")

        def file_sha256(self, p: str) -> str:
            return hashlib.sha256(Path(p).read_bytes()).hexdigest()

        def write_text(self, p: str, text: str) -> None:
            path = Path(p)
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(text.encode("utf-8"))

        def run_bash(self, script, args=None, cwd=None, stdin_text=None, timeout=30):
            if "lake build" in script:
                return (0, "Build completed successfully", "")
            if _is_audit_script(script):
                assert stdin_text is not None and "toKernelEnv.replay" in stdin_text and "import Challenge" not in stdin_text
                return (0, _fake_report(stdin_text, "'D.refute' depends on axioms: [propext, Classical.choice, Quot.sound]"), "")
            return (0, "", "")

    res = lp.submit_disproof(
        project_id="disproof-rcpt",
        code="import Challenge\nnamespace D\ntheorem refute : ¬ False := id\nend D\n",
        disproof_theorem="D.refute",
        witness_summary="Direct refutation",
        runner=_DisproofRunner(),
        db_path=pf_db,
    )
    assert res["accepted"] is True
    assert res["verification"]["mode"] == "disproof"
    assert res["verification"]["status"] == "accepted"
    assert res["verification"]["challenge_sha256"] == ch_sha
    assert (ws / "logs" / "disproof-D.refute.log").exists()

    detail = store.get_project_detail("disproof-rcpt", db_path=pf_db)
    assert detail["status"] == "disproved"
    assert detail["lemmas"][0]["status"] == "disproved"
    assert detail["verifications"][0]["mode"] == "disproof"
    assert detail["verifications"][0]["status"] == "accepted"


def test_phase_c_multi_workspace_companion_projects(pf_db, tmp_path: Path, monkeypatch):
    """Phase C paper runs persist companion_project_ids and inject all companion briefs into Author and Referee prompts."""
    api = _load_api_module()
    store = api._mod("store")
    camp_mod = api._mod("campaigns")
    paper_mod = api._mod("paper_pipeline")
    runner_mod = api._mod("runner")
    store.reset_schema_cache()

    ws_main = tmp_path / "ws-main"
    ws_comp = tmp_path / "ws-comp"
    ws_main.mkdir(parents=True, exist_ok=True)
    ws_comp.mkdir(parents=True, exist_ok=True)
    (ws_main / "Challenge.lean").write_bytes(b"theorem main_thm : True := by sorry\n")
    (ws_comp / "Challenge.lean").write_bytes(b"theorem companion_thm : 1 + 1 = 2 := by sorry\n")

    store.create_project(
        project_id="multi-main",
        title="Main Workspace",
        description="",
        workspace_path=str(ws_main),
        runner_mode="local",
        wsl_distro="",
        challenge_sha256="1" * 64,
        theorem_names=["main_thm"],
        root_lemmas=[{"name": "main_thm", "statement": "theorem main_thm : True"}],
        db_path=pf_db,
    )
    store.create_project(
        project_id="multi-comp",
        title="Companion Workspace",
        description="",
        workspace_path=str(ws_comp),
        runner_mode="local",
        wsl_distro="",
        challenge_sha256="2" * 64,
        theorem_names=["companion_thm"],
        root_lemmas=[{"name": "companion_thm", "statement": "theorem companion_thm : 1 + 1 = 2"}],
        db_path=pf_db,
    )
    v_comp = store.create_verification(
        project_id="multi-comp",
        mode="paranoid",
        challenge_sha256="2" * 64,
        solution_sha256="3" * 64,
        log_path=str(ws_comp / "logs" / "comparator-paranoid.log"),
        db_path=pf_db,
    )
    store.finish_verification(
        verification_id=v_comp["id"],
        status="accepted",
        exit_code=0,
        kernels=["nanoda", "lean-default", "con-leche", "con-ron"],
        output_tail="Your solution is okay!",
        db_path=pf_db,
    )

    dispatched: list[dict] = []

    def _fake_dispatch(run, *, title, body, model, provider, effort):
        dispatched.append({"title": title, "body": body})
        return f"task-{len(dispatched)}"

    monkeypatch.setattr(paper_mod, "_dispatch_paper_task", _fake_dispatch)
    monkeypatch.setattr(camp_mod, "_active_profile_name", lambda: "default")

    r_local = runner_mod.LeanRunner(runner_mod.RunnerConfig(mode="local"))
    run = paper_mod.start_paper_run(
        "multi-main",
        companion_project_ids=["multi-comp", "multi-main", "multi-comp"],
        runner=r_local,
        db_path=pf_db,
    )
    assert run["companion_project_ids"] == ["multi-comp"]
    assert len(dispatched) == 1
    assert "Companion Verified Workspaces" in dispatched[0]["body"]
    assert "multi-comp" in dispatched[0]["body"]
    assert "2" * 64 in dispatched[0]["body"]
    assert "theorem companion_thm : 1 + 1 = 2 := by sorry" in dispatched[0]["body"]

    # Referee prompt built from brief also carries the companion workspace audit block.
    brief = paper_mod._collect_project_brief(
        "multi-main",
        r_local,
        companion_project_ids=run["companion_project_ids"],
        db_path=pf_db,
    )
    ref_prompt = paper_mod._build_referee_prompt(brief, revision_round=0, runner=r_local)
    assert "Audit EVERY companion workspace" in ref_prompt
    assert "multi-comp" in ref_prompt
    assert "con-ron" in ref_prompt









def test_reconcile_does_not_rerun_comparator_on_unchanged_rejected_solution(pf_db, monkeypatch):
    import sqlite3 as _sqlite3
    import time as _time

    api = _load_api_module()
    store = api._mod("store")
    store.reset_schema_cache()
    camp_mod = api._mod("campaigns")

    store.create_project(
        project_id="cmp-loop",
        title="Comparator Loop",
        description="All lemmas closed but comparator rejects.",
        workspace_path="/tmp/cmp-loop",
        runner_mode="local",
        wsl_distro="Ubuntu",
        challenge_sha256="c" * 64,
        theorem_names=["Demo.main"],
        root_lemmas=[{"name": "Demo.main", "statement": "theorem main : True"}],
        db_path=pf_db,
    )
    camp = store.create_campaign(project_id="cmp-loop", db_path=pf_db)

    def _touch_lemmas(ts):
        con = _sqlite3.connect(pf_db)
        con.execute("UPDATE lemmas SET status = 'proved', updated_at = ? WHERE project_id = 'cmp-loop'", (ts,))
        con.commit()
        con.close()

    _touch_lemmas(_time.time() - 100)

    starts: list[str] = []

    def _fake_start(*, project_id, mode="plain", wait_seconds=0, db_path=None, runner=None):
        starts.append(project_id)
        return store.create_verification(
            project_id=project_id, mode=mode, challenge_sha256="c" * 64,
            solution_sha256="s" * 64, log_path="/tmp/cmp.log", db_path=db_path,
        )

    monkeypatch.setattr(camp_mod.lean_project, "start_comparator", _fake_start)
    monkeypatch.setattr(camp_mod.lean_project, "reconcile_running_verification", lambda *a, **k: None)
    monkeypatch.setattr(camp_mod, "_inspect_kanban_task", lambda *a, **k: None)

    def _finish_latest(status):
        v = store.get_running_verification("cmp-loop", db_path=pf_db)
        store.finish_verification(
            verification_id=v["id"], status=status, exit_code=1, kernels=[], output_tail="", db_path=pf_db
        )

    # All lemmas closed, no verification yet: comparator auto-starts once.
    camp_mod.reconcile_campaign("cmp-loop", db_path=pf_db)
    assert len(starts) == 1

    # Comparator rejects the unchanged solution: no relaunch, campaign pauses with a clear reason.
    _finish_latest("rejected")
    for _ in range(3):
        camp_mod.reconcile_campaign("cmp-loop", db_path=pf_db)
    assert len(starts) == 1
    paused = store.get_latest_campaign("cmp-loop", db_path=pf_db)
    assert paused["status"] == "paused"
    assert "comparator rejected" in paused["last_error"]

    # A lemma changes after the rejection and the campaign is resumed: comparator is re-armed.
    store.update_campaign(camp["id"], status="running", db_path=pf_db)
    _touch_lemmas(_time.time())
    camp_mod.reconcile_campaign("cmp-loop", db_path=pf_db)
    assert len(starts) == 2

    # Transient errors are retried, but capped.
    _finish_latest("error")
    camp_mod.reconcile_campaign("cmp-loop", db_path=pf_db)
    assert len(starts) == 3
    _finish_latest("error")
    camp_mod.reconcile_campaign("cmp-loop", db_path=pf_db)
    camp_mod.reconcile_campaign("cmp-loop", db_path=pf_db)
    assert len(starts) == 3
    capped = store.get_latest_campaign("cmp-loop", db_path=pf_db)
    assert capped["status"] == "paused"
    assert "errored 2 times" in capped["last_error"]


def test_lsp_sync_document_serializes_same_uri_and_preserves_diagnostics():
    """Concurrent sync_document on the same file never returns clean for broken code or reorders didOpen/didChange."""
    import threading
    import types

    api = _load_api_module()
    lsp = api._mod("lean_lsp")

    sess = object.__new__(lsp.LeanLspSession)
    sess.workspace_path = "/tmp/ws"
    sess.last_used = 0.0
    sess._state_lock = threading.Lock()
    sess._write_lock = threading.Lock()
    sess._docs = {}
    sess._closed = False
    sess._proc = types.SimpleNamespace(poll=lambda: None)

    sent_order: list[tuple[str, int]] = []
    v1_started = threading.Event()
    v1_release = threading.Event()

    def fake_send(payload):
        sent_order.append((payload["method"], payload["params"]["textDocument"]["version"]))

    def fake_request(method, params, timeout=30.0):
        v = params["version"]
        if v == 1:
            v1_started.set()
            v1_release.wait(timeout=2.0)
            with sess._state_lock:
                sess._docs[params["uri"]].diagnostics = [{"severity": 1, "message": "type mismatch"}]
        else:
            with sess._state_lock:
                sess._docs[params["uri"]].diagnostics = []
        return {"result": None}

    sess._send = fake_send
    sess._request = fake_request

    out1: dict = {}
    out2: dict = {}

    def run_t1():
        out1["res"] = sess.check_code("src/Main.lean", "theorem broken : False := trivial")

    def run_t2():
        out2["res"] = sess.check_code("src/Main.lean", "theorem ok : True := trivial")

    t1 = threading.Thread(target=run_t1)
    t1.start()
    assert v1_started.wait(timeout=2.0)

    t2 = threading.Thread(target=run_t2)
    t2.start()
    # Give t2 time to attempt entering sync_document while t1 is mid-wait.
    threading.Event().wait(0.05)
    assert sent_order == [("textDocument/didOpen", 1)]

    v1_release.set()
    t1.join(timeout=3.0)
    t2.join(timeout=3.0)

    assert sent_order == [("textDocument/didOpen", 1), ("textDocument/didChange", 2)]
    assert out1["res"]["ok"] is False
    assert out1["res"]["error_count"] == 1
    assert out2["res"]["ok"] is True
    assert out2["res"]["error_count"] == 0


def test_reconcile_requires_exit_file_and_zero_code_for_comparator_acceptance(pf_db, tmp_path: Path):
    """reconcile_running_verification must not accept before .exit is written or on non-zero exit."""
    api = _load_api_module()
    store = api._mod("store")
    lp = api._mod("lean_project")
    runner_mod = api._mod("runner")
    store.reset_schema_cache()

    import hashlib

    ws = tmp_path / "reconcile-ws"
    (ws / "logs").mkdir(parents=True)
    log = ws / "logs" / "comparator-plain-1.log"
    log.write_text("info: Main.lean:3:0: Your solution is okay!\n", encoding="utf-8")
    challenge = "theorem main : True := by sorry\n"
    (ws / "Challenge.lean").write_text(challenge, encoding="utf-8")

    store.create_project(
        project_id="cmp-gate",
        title="Comparator Gate",
        description="",
        workspace_path=str(ws),
        runner_mode="local",
        wsl_distro="",
        challenge_sha256=hashlib.sha256(challenge.encode("utf-8")).hexdigest(),
        theorem_names=["Demo.main"],
        root_lemmas=[{"name": "Demo.main", "statement": "theorem main : True"}],
        db_path=pf_db,
    )
    v = store.create_verification(
        project_id="cmp-gate",
        mode="plain",
        challenge_sha256="a" * 64,
        solution_sha256="b" * 64,
        log_path=str(log),
        db_path=pf_db,
    )
    r = runner_mod.LeanRunner(runner_mod.RunnerConfig(mode="local"))

    # 1. No .exit file yet: spoofed or partial log line must keep status running.
    rec1 = lp.reconcile_running_verification("cmp-gate", runner=r, db_path=pf_db)
    assert rec1["status"] == "running"
    assert store.get_project("cmp-gate", db_path=pf_db)["status"] != "verified"

    # 1b. Empty .exit file (mid-write) must also keep status running instead of false-rejecting.
    Path(f"{log}.exit").write_text("", encoding="utf-8")
    rec1b = lp.reconcile_running_verification("cmp-gate", runner=r, db_path=pf_db)
    assert rec1b["status"] == "running"
    assert store.get_project("cmp-gate", db_path=pf_db)["status"] != "verified"

    # 2. Non-zero .exit file with spoofed standalone line must reject.
    log.write_text("Your solution is okay!\nerror: comparator failed\n", encoding="utf-8")
    Path(f"{log}.exit").write_text("1\n", encoding="utf-8")
    rec2 = lp.reconcile_running_verification("cmp-gate", runner=r, db_path=pf_db)
    assert rec2["id"] == v["id"]
    assert rec2["status"] == "rejected"
    assert rec2["exit_code"] == 1
    assert store.get_project("cmp-gate", db_path=pf_db)["status"] != "verified"

    # 2b. Exit 0 + okay line, but Challenge.lean no longer matches the frozen SHA-256 (changed while the comparator
    # ran): the verdict is about a different statement and must be rejected.
    log_t = ws / "logs" / "comparator-plain-t.log"
    log_t.write_text(_cmp_log(checker=_PLAIN_CHECKER), encoding="utf-8")
    Path(f"{log_t}.exit").write_text("0\n", encoding="utf-8")
    store.create_verification(
        project_id="cmp-gate", mode="plain", challenge_sha256="a" * 64, solution_sha256="b" * 64, log_path=str(log_t),
        db_path=pf_db,
    )
    (ws / "Challenge.lean").write_text("theorem main : True := trivial\n", encoding="utf-8")
    rec_t = lp.reconcile_running_verification("cmp-gate", runner=r, db_path=pf_db)
    assert rec_t["status"] == "rejected" and rec_t["exit_code"] == 0, rec_t
    assert "no longer matches the frozen SHA-256" in rec_t["output_tail"], rec_t
    assert store.get_project("cmp-gate", db_path=pf_db)["status"] != "verified"
    (ws / "Challenge.lean").write_text(challenge, encoding="utf-8")

    # 3. Clean exit code 0 + standalone verdict line accepts and marks verified.
    log2 = ws / "logs" / "comparator-plain-2.log"
    log2.write_text(_cmp_log(checker=_PLAIN_CHECKER), encoding="utf-8")
    Path(f"{log2}.exit").write_text("0\n", encoding="utf-8")
    store.create_verification(
        project_id="cmp-gate",
        mode="plain",
        challenge_sha256="a" * 64,
        solution_sha256="b" * 64,
        log_path=str(log2),
        db_path=pf_db,
    )
    rec3 = lp.reconcile_running_verification("cmp-gate", runner=r, db_path=pf_db)
    assert rec3["status"] == "accepted"
    assert rec3["exit_code"] == 0
    assert rec3["kernels"] == ["nanoda", "lean-default"], rec3
    assert store.get_project("cmp-gate", db_path=pf_db)["status"] == "verified"


def test_parse_print_axioms_anchored_to_target_declaration():
    """parse_print_axioms ignores stray warnings/other decls and never lets an empty match mask sorryAx."""
    api = _load_api_module()
    lp = api._mod("lean_project")

    spoofed = (
        "warning: helper 'trivial_ok' does not depend on any axioms\n"
        "'Demo.target' depends on axioms: [sorryAx]\n"
    )
    ok, axioms = lp.parse_print_axioms(spoofed, decl_name="_root_.Demo.target")
    assert ok is True
    assert axioms == ["sorryAx"]

    # Unqualified call still catches sorryAx instead of short-circuiting on the earlier warning.
    ok_any, axioms_any = lp.parse_print_axioms(spoofed)
    assert ok_any is True
    assert "sorryAx" in axioms_any

    # Duplicate matching lines union axioms so a spoofed axiom-free line cannot hide sorryAx.
    dual = (
        "'Demo.target' does not depend on any axioms\n"
        "'Demo.target' depends on axioms: [propext, sorryAx]\n"
    )
    ok_dual, axioms_dual = lp.parse_print_axioms(dual, decl_name="Demo.target")
    assert ok_dual is True
    assert axioms_dual == ["propext", "sorryAx"]

    # Wrong declaration name is rejected.
    ok_miss, axioms_miss = lp.parse_print_axioms("'Other.decl' does not depend on any axioms\n", decl_name="Demo.target")
    assert ok_miss is False
    assert axioms_miss == []

    # Primed Lean theorem names (e.g. `abs_mul_le'` -> `'Demo.abs_mul_le''`) and line-wrapped axiom lists.
    wrapped = (
        "'VeryLongNamespace.abs_mul_le'' depends on axioms: [propext,\n"
        " Classical.choice,\n"
        " Quot.sound]\n"
    )
    ok_wrap, axioms_wrap = lp.parse_print_axioms(wrapped, decl_name="_root_.VeryLongNamespace.abs_mul_le'")
    assert ok_wrap is True
    assert axioms_wrap == ["propext", "Classical.choice", "Quot.sound"]

    primed_none = "'Demo.foo'' does not depend on any axioms\n"
    ok_pnone, axioms_pnone = lp.parse_print_axioms(primed_none, decl_name="Demo.foo'")
    assert ok_pnone is True
    assert axioms_pnone == []


def test_submit_lemma_and_disproof_rollback_workspace_on_rejection(pf_db, tmp_path: Path):
    """Rejected submit_lemma / submit_disproof must restore prior files and never leave tainted modules on disk."""
    import hashlib

    api = _load_api_module()
    store = api._mod("store")
    lp = api._mod("lean_project")
    runner_mod = api._mod("runner")
    store.reset_schema_cache()

    ws = tmp_path / "rollback-ws"
    (ws / "src" / "Lemmas").mkdir(parents=True)
    chal_text = "theorem target_thm : True := by sorry\n"
    (ws / "Challenge.lean").write_bytes(chal_text.encode("utf-8"))
    chal_sha = hashlib.sha256(chal_text.encode("utf-8")).hexdigest()

    good_path = ws / "src" / "Lemmas" / "Good.lean"
    original_code = "import Mathlib\ntheorem good : True := trivial\n"
    good_path.write_text(original_code, encoding="utf-8")

    store.create_project(
        project_id="rb-demo",
        title="Rollback Demo",
        description="",
        workspace_path=str(ws),
        runner_mode="local",
        wsl_distro="",
        challenge_sha256=chal_sha,
        theorem_names=["target_thm"],
        root_lemmas=[{"name": "target_thm", "module_path": "src/Main.lean", "statement": "theorem target_thm : True"}],
        db_path=pf_db,
    )
    store.add_decomposition(
        project_id="rb-demo",
        parent_lemma_ref="target_thm",
        sublemmas=[{"name": "good", "module_path": "src/Lemmas/Good.lean", "statement": "theorem good : True"}],
        db_path=pf_db,
    )

    build_calls: list[list[str]] = []
    audit_inputs: list[str] = []
    fail_next_build = [True]

    class RollbackFakeRunner:
        mode = "local"
        config = runner_mod.RunnerConfig(mode="local", default_timeout_seconds=10)

        def path_exists(self, p):
            return Path(p).exists()

        def read_text(self, p):
            return Path(p).read_text(encoding="utf-8")

        def file_sha256(self, p):
            return hashlib.sha256(Path(p).read_bytes()).hexdigest()

        def write_text(self, p, text):
            Path(p).parent.mkdir(parents=True, exist_ok=True)
            Path(p).write_text(text, encoding="utf-8")

        def run_bash(self, script, args=None, cwd=None, stdin_text=None, timeout=10):
            if "lake build" in script:
                build_calls.append(list(args or []))
                if fail_next_build[0]:
                    return (1, "", "type mismatch")
                return (0, "built", "")
            if _is_audit_script(script):
                assert stdin_text is not None
                audit_inputs.append(stdin_text)
                if '"disproof_main".toName' in stdin_text:
                    return (0, _fake_report(stdin_text, "'disproof_main' depends on axioms: [sorryAx]"), "")
                return (0, _fake_report(stdin_text, "'good' depends on axioms: [sorryAx]"), "")
            return (0, "", "")

    fr = RollbackFakeRunner()

    # 1. Failed lake build restores original Good.lean.
    res_build = lp.submit_lemma(
        project_id="rb-demo",
        lemma_ref="good",
        code="import Mathlib\ntheorem good : True := broken\n",
        runner=fr,
        db_path=pf_db,
    )
    assert res_build["accepted"] is False and res_build["stage"] == "lake_build"
    assert good_path.read_text(encoding="utf-8") == original_code

    # 2. Failed axiom audit restores original Good.lean, rebuilds its .olean, and uses _root_. qualification.
    fail_next_build[0] = False
    build_calls.clear()
    res_ax = lp.submit_lemma(
        project_id="rb-demo",
        lemma_ref="good",
        code="import Mathlib\ntheorem good : True := by sorry\n",
        runner=fr,
        db_path=pf_db,
    )
    assert res_ax["accepted"] is False and res_ax["stage"] == "axiom_audit"
    assert good_path.read_text(encoding="utf-8") == original_code
    assert len(build_calls) == 2  # initial build + rollback rebuild of restored module
    assert any('"good".toName' in src and "toKernelEnv.replay" in src for src in audit_inputs)
    assert all(src.startswith("import Lean\n") and "#print axioms" not in src for src in audit_inputs)

    # 3. Failed submit_disproof deletes the newly created src/Lemmas/Disproof.lean instead of polluting Lemmas/.
    disproof_path = ws / "src" / "Lemmas" / "Disproof.lean"
    assert not disproof_path.exists()
    res_dp = lp.submit_disproof(
        project_id="rb-demo",
        code="import Challenge\ntheorem disproof_main : ¬ True := fun _ => False.elim undefined\n",
        disproof_theorem="disproof_main",
        runner=fr,
        db_path=pf_db,
    )
    assert res_dp["accepted"] is False and res_dp["stage"] == "contradiction_bridge"
    assert not disproof_path.exists()

    # 4. Timeout during lake build also restores Good.lean instead of leaving broken code on disk.
    import subprocess as _subprocess

    def _boom_run_bash(script, args=None, cwd=None, stdin_text=None, timeout=10):
        raise _subprocess.TimeoutExpired(cmd="lake build", timeout=timeout)

    fr.run_bash = _boom_run_bash
    try:
        lp.submit_lemma(
            project_id="rb-demo",
            lemma_ref="good",
            code="import Mathlib\ntheorem good : True := timed_out\n",
            runner=fr,
            db_path=pf_db,
        )
        assert False, "expected TimeoutExpired"
    except _subprocess.TimeoutExpired:
        pass
    assert good_path.read_text(encoding="utf-8") == original_code


# ---------------------------------------------------------------------------------------------------------------
# Zero-trust kernel audit: anchored kernel receipts + audit script construction (no Lean needed).
# ---------------------------------------------------------------------------------------------------------------


# Comparator log layout (real runs; see the comparator logs the project published): ``Building Challenge``, build
# output, ``Build completed successfully``, ``Exporting #[...]``, ``Building Main``, build output, ``Build completed
# successfully``, ``Exporting #[...]``, then ONLY the comparator's own checker output, then the okay line. Everything
# a submission prints while it is built lands in the ``Building Main`` block.
_EXPORT_LINE = "Exporting #[Quot, Quot.mk, Quot.lift, Quot.ind, t, Classical.choice, Quot.sound, propext, Nat.add]\n"
_CHALLENGE_BLOCK = (
    "Resolving dependencies\nBuilding Challenge\n"
    "⚠ [9047/9048] Replayed Challenge\nwarning: src/../Challenge.lean:3:8: declaration uses `sorry`\n"
    "Build completed successfully (9048 jobs).\n" + _EXPORT_LINE
)
_MAIN_BUILD = "⚠ [9048/9050] Replayed Main\nwarning: src/Main.lean: imports `Mathlib` from package `mathlib`\n"


def _cmp_log(main_build: str = _MAIN_BUILD, checker: str = "") -> str:
    """Synthetic comparator log in the real layout: Challenge block, Main block, comparator export, checker."""
    return (
        _CHALLENGE_BLOCK + "Building Main\n" + main_build + "Build completed successfully (9050 jobs).\n"
        + _EXPORT_LINE + checker
    )


_PLAIN_CHECKER = (
    "Running nanoda kernel on solution\nnanoda kernel accepts the solution\n"
    "Running Lean default kernel on solution\nLean default kernel accepts the solution\nYour solution is okay!\n"
)
_PARANOID_CHECKER = (
    "Running nanoda kernel on solution\nnanoda kernel accepts the solution\n"
    "Running Lean paranoid kernel on solution\nLean paranoid kernel accepts the solution\n"
    "Running lean4lean kernel on solution\nchecked 30724 declarations\nlean4lean kernel accepts the solution\n"
    "Running nanoda kernel on solution\nnanoda kernel accepts the solution\n"
    "Running con-leche kernel on solution\ncon-leche: accepted 30727 declarations (--verified)\n"
    "con-leche kernel accepts the solution\n"
    "Running con-ron kernel on solution\ncon-ron: accepted 30727 declarations (--verified)\n"
    "con-ron kernel accepts the solution\n"
    "Running Lean default kernel on solution\nLean default kernel accepts the solution\nYour solution is okay!\n"
)
# lean4lean rejecting after nanoda and the paranoid kernel accepted (shape of the published rejected paranoid tail).
_REJECTED_PARANOID_CHECKER = (
    "Running nanoda kernel on solution\nnanoda kernel accepts the solution\n"
    "Running Lean paranoid kernel on solution\nLean paranoid kernel accepts the solution\n"
    "Running lean4lean kernel on solution\n"
    "[anonymous]:thmDecl Demo.slow._proof_1: lean4lean took 4907\n"
    "uncaught exception: at Demo.allv: (kernel) deterministic timeout\n"
    "lean4lean kernel rejected the solution\n"
    "Running nanoda kernel on solution\nnanoda kernel accepts the solution\n"
    "Running con-leche kernel on solution\n"
)
# Stopped inside the checker section after nanoda accepted (orphaned or timed-out paranoid run).
_STOPPED_PARANOID_CHECKER = (
    "Running nanoda kernel on solution\nnanoda kernel accepts the solution\nRunning Lean paranoid kernel on solution\n"
)
_ALL_RECEIPTS = (
    "nanoda kernel accepts the solution\nLean default kernel accepts the solution\n"
    "Lean paranoid kernel accepts the solution\nlean4lean kernel accepts the solution\n"
    "con-leche kernel accepts the solution\ncon-ron kernel accepts the solution\n"
)
# Printed by the submission DURING its build (``#eval IO.println "x\n..."``): continuation lines of a multi-line
# message start at column 0, so they look exactly like receipts; it even forges an ``Exporting #[`` line and a
# checker section of its own. All of it precedes the comparator's real export line.
_FORGED_BUILD = (
    _MAIN_BUILD + "✔ [9049/9050] Built Lemmas.Forge\ninfo: src/Lemmas/Forge.lean:3:0: x\n" + _ALL_RECEIPTS
    + "info: src/Lemmas/Forge.lean:4:0: y\nExporting #[forged]\nRunning lean4lean kernel on solution\n"
    + _ALL_RECEIPTS + "Your solution is okay!\n"
)
_ALL_SIX = ["nanoda", "lean-default", "leanchecker-paranoid", "lean4lean", "con-leche", "con-ron"]


def test_kernel_patterns_are_line_anchored():
    lp = _load_api_module()._mod("lean_project")

    def parse(checker):  # anchoring/pattern behaviour inside the checker section, with every kernel permitted
        return lp._parse_accepted_kernels(_cmp_log(checker=checker), "paranoid")

    # Prefixed diagnostics and indented text never match.
    assert parse("info: Main.lean:1:0: nanoda kernel accepts the solution") == []
    assert parse("warning: x: Lean default kernel accepts the solution\nerror: con-ron kernel accepts") == []
    assert parse("  nanoda kernel accepts the solution") == []
    assert parse("note: leanchecker-paranoid ran and accepts") == []
    # Genuine receipt lines at line start match.
    assert parse("nanoda kernel accepts the solution\nlean4lean kernel accepts the solution\n") == ["nanoda", "lean4lean"]
    assert parse("Lean paranoid kernel accepts the solution") == ["leanchecker-paranoid"]
    assert parse("Lean default kernel accepts the solution\ncon-leche kernel accepts\n") == ["lean-default", "con-leche"]
    assert parse("leanchecker-paranoid: nanoda ... accepts") == ["leanchecker-paranoid"]
    assert parse("preamble\r\nLean paranoid kernel accepts\n") == ["leanchecker-paranoid"]
    # A rejection is not a receipt.
    assert parse("lean4lean kernel rejected the solution\n") == []


def test_kernel_receipts_come_only_from_comparator_checker_section():
    lp = _load_api_module()._mod("lean_project")
    parse = lp._parse_accepted_kernels
    assert parse(_cmp_log(checker=_PLAIN_CHECKER), "plain") == ["nanoda", "lean-default"]
    assert parse(_cmp_log(checker=_PARANOID_CHECKER), "paranoid") == _ALL_SIX
    # Accepted plain run whose build printed all six receipts, a forged export line and forged receipts after it.
    forged_plain = _cmp_log(_FORGED_BUILD, _PLAIN_CHECKER)
    assert parse(forged_plain, "plain") == ["nanoda", "lean-default"]
    # Not just the mode cap: even with every kernel permitted, nothing printed during the build counts.
    assert parse(forged_plain, "paranoid") == ["nanoda", "lean-default"]
    # Receipt lines but no ``Exporting #[`` line at all (e.g. the Challenge build failed): no checker section.
    no_export = "Resolving dependencies\nBuilding Challenge\ninfo: Challenge.lean:1:0: x\n" + _ALL_RECEIPTS
    assert parse(no_export + "error: build failed\n", "paranoid") == []
    assert parse(no_export, "plain") == []
    # Checker section that has not reached any verdict yet: the forged build lines contribute nothing.
    assert parse(_cmp_log(_FORGED_BUILD, "Running nanoda kernel on solution\n"), "plain") == []
    assert parse(_cmp_log(_FORGED_BUILD, _STOPPED_PARANOID_CHECKER), "paranoid") == ["nanoda"]
    # lean4lean rejected: the kernels that accepted before it are listed, lean4lean is not.
    assert parse(_cmp_log(checker=_REJECTED_PARANOID_CHECKER), "paranoid") == ["nanoda", "leanchecker-paranoid"]
    assert parse(_cmp_log(_FORGED_BUILD, _REJECTED_PARANOID_CHECKER), "paranoid") == ["nanoda", "leanchecker-paranoid"]


def test_kernel_list_is_capped_by_launched_mode():
    lp = _load_api_module()._mod("lean_project")
    parse = lp._parse_accepted_kernels
    # Within the checker section the list is still capped by the launched mode: a plain run never records a
    # paranoid-only checker, even if paranoid-shaped receipts appear after the comparator's export line.
    assert parse(_cmp_log(checker=_PARANOID_CHECKER), "plain") == ["nanoda", "lean-default"]
    assert parse(_cmp_log(_FORGED_BUILD, _PLAIN_CHECKER), "plain") == ["nanoda", "lean-default"]
    # Unknown / non-comparator modes record no kernel at all (fail closed).
    paranoid_log = _cmp_log(checker=_PARANOID_CHECKER)
    assert parse(paranoid_log, "disproof") == [] and parse(paranoid_log, "") == []


def _kernel_store_project(store, pf_db, pid: str, challenge_sha256: str = "abc") -> None:
    store.create_project(
        project_id=pid,
        title=pid,
        description="",
        workspace_path=f"/tmp/{pid}",
        runner_mode="local",
        wsl_distro="",
        challenge_sha256=challenge_sha256,
        theorem_names=["t"],
        root_lemmas=[{"name": "t", "statement": "theorem t : True"}],
        db_path=pf_db,
    )


class _FileRunner:
    """Fake runner over an in-memory file map (reconcile and orphan paths only read files)."""

    def __init__(self, runner_mod, files: dict[str, str], challenge_sha256: str = "abc"):
        self.config = runner_mod.RunnerConfig(mode="local")
        self.files = files
        self.challenge_sha256 = challenge_sha256

    def file_sha256(self, p):
        # Only the frozen ``Challenge.lean`` is hashed (acceptance re-checks it); it holds ``challenge_sha256``.
        assert p.endswith("/Challenge.lean"), p
        return self.challenge_sha256

    def path_exists(self, p):
        return p in self.files

    def read_text(self, p):
        return self.files[p]


def test_reconcile_and_orphan_paths_cap_kernels_by_mode(pf_db):
    api = _load_api_module()
    lp = api._mod("lean_project")
    runner_mod = api._mod("runner")
    store = api._mod("store")
    store.reset_schema_cache()
    _kernel_store_project(store, pf_db, "kern-cap")
    files: dict[str, str] = {}

    # Reconcile path (exit file present): accepted plain run whose build printed forged receipts.
    log = "/tmp/kern-cap/logs/comparator-plain-1.log"
    v = store.create_verification(
        project_id="kern-cap", mode="plain", challenge_sha256="abc", solution_sha256="s", log_path=log, db_path=pf_db
    )
    files[log] = _cmp_log(_FORGED_BUILD, _PLAIN_CHECKER)
    files[log + ".exit"] = "0\n"
    done = lp.reconcile_running_verification("kern-cap", runner=_FileRunner(runner_mod, files), db_path=pf_db)
    assert done["status"] == "accepted" and done["kernels"] == ["nanoda", "lean-default"], done
    assert store.get_verification(v["id"], db_path=pf_db)["kernels"] == ["nanoda", "lean-default"]
    # Orphan path: a plain run that died while ``Main`` was still building. Its last export line is Challenge's,
    # so the build output IS after it; the paranoid-only lines it printed are still never recorded (mode cap).
    log2 = "/tmp/kern-cap/logs/comparator-plain-2.log"
    v2 = store.create_verification(
        project_id="kern-cap", mode="plain", challenge_sha256="abc", solution_sha256="s", log_path=log2, db_path=pf_db
    )
    paranoid_only = (
        "info: src/Main.lean:3:0: x\nlean4lean kernel accepts the solution\ncon-leche kernel accepts the solution\n"
        "con-ron kernel accepts the solution\nLean paranoid kernel accepts the solution\n"
    )
    fin = lp._finalize_orphan(
        store.get_verification(v2["id"], db_path=pf_db),
        project_id="kern-cap",
        reason="gone",
        log_text=_CHALLENGE_BLOCK + "Building Main\n" + paranoid_only,
        db_path=pf_db,
    )
    assert fin["status"] == "error" and fin["kernels"] == [], fin
    assert v["id"] != v2["id"]


def test_reconcile_orphan_and_timeout_paths_count_only_checker_section(pf_db, monkeypatch):
    import hashlib
    import time as real_time

    api = _load_api_module()
    lp = api._mod("lean_project")
    runner_mod = api._mod("runner")
    store = api._mod("store")
    store.reset_schema_cache()
    stopped = _cmp_log(_FORGED_BUILD, _STOPPED_PARANOID_CHECKER)

    # Reconcile path, rejected paranoid run (exit 1): the forged build lines add nothing.
    _kernel_store_project(store, pf_db, "kern-sec-rec")
    log = "/tmp/kern-sec-rec/logs/comparator-paranoid-1.log"
    v = store.create_verification(
        project_id="kern-sec-rec", mode="paranoid", challenge_sha256="abc", solution_sha256="s", log_path=log,
        db_path=pf_db,
    )
    files = {log: _cmp_log(_FORGED_BUILD, _REJECTED_PARANOID_CHECKER), log + ".exit": "1\n"}
    done = lp.reconcile_running_verification("kern-sec-rec", runner=_FileRunner(runner_mod, files), db_path=pf_db)
    assert done["status"] == "rejected" and done["kernels"] == ["nanoda", "leanchecker-paranoid"], done
    assert store.get_verification(v["id"], db_path=pf_db)["kernels"] == ["nanoda", "leanchecker-paranoid"]

    # Orphan path: paranoid run that stopped inside the checker section after nanoda accepted.
    _kernel_store_project(store, pf_db, "kern-sec-orphan")
    log2 = "/tmp/kern-sec-orphan/logs/comparator-paranoid-2.log"
    v2 = store.create_verification(
        project_id="kern-sec-orphan", mode="paranoid", challenge_sha256="abc", solution_sha256="s", log_path=log2,
        db_path=pf_db,
    )
    fin = lp._finalize_orphan(
        store.get_verification(v2["id"], db_path=pf_db),
        project_id="kern-sec-orphan",
        reason="gone",
        log_text=stopped,
        db_path=pf_db,
    )
    assert fin["status"] == "error" and fin["kernels"] == ["nanoda"], fin
    assert store.get_verification(v2["id"], db_path=pf_db)["kernels"] == ["nanoda"]

    # Timeout path of ``start_comparator``: the poller never sees an exit file, stops the process tree at the
    # deadline and finalizes from the log. A fake clock makes the deadline pass immediately.
    sha = hashlib.sha256(b"theorem t : True := trivial\n").hexdigest()
    _kernel_store_project(store, pf_db, "kern-sec-timeout", challenge_sha256=sha)
    killed: list[str] = []
    spawned: list[list[str]] = []

    class TimeoutRunner:
        config = runner_mod.RunnerConfig(mode="local", comparator_timeout_seconds=60)

        def file_sha256(self, p):
            assert p.endswith("/Challenge.lean"), p
            return sha

        def path_exists(self, p):
            return bool(spawned) and p == spawned[0][0]

        def read_text(self, p):
            assert spawned and p == spawned[0][0], p
            return stopped

        def run_bash(self, script, args=None, timeout=10, **kw):
            if "kill_tree" in script:
                killed.append(args[0])
                return (0, "", "")
            return (0, "ALIVE\n", "")

        def spawn_detached_bash(self, script, args=None, cwd=None):
            spawned.append(list(args))

    class FakeClock:
        now = 1_000_000.0
        monotonic = staticmethod(real_time.monotonic)

        @classmethod
        def time(cls):
            cls.now += 1000.0
            return cls.now

        @staticmethod
        def sleep(_s):
            return None

    monkeypatch.setattr(lp, "time", FakeClock)
    res = lp.start_comparator(
        project_id="kern-sec-timeout", mode="paranoid", wait_seconds=45, runner=TimeoutRunner(), db_path=pf_db
    )
    vt = store.get_verification(res["verification"]["id"], db_path=pf_db)
    assert vt["status"] == "error" and "timed out" in vt["output_tail"], vt
    assert vt["kernels"] == ["nanoda"], vt
    assert killed == [spawned[0][0]], (killed, spawned)


def test_audit_scripts_are_pure_import_lean_trust_level_zero():
    lp = _load_api_module()._mod("lean_project")
    lemma = lp._lemma_audit_script("Lemmas.Good", "_root_.Ns.good", "a" * 32)
    dis = lp._disproof_audit_script("Lemmas.Disproof", "_root_.dis", "Demo.target", "b" * 32)
    for script in (lemma, dis):
        assert script.startswith("import Lean\n")
        top_imports = [ln for ln in script.splitlines() if ln.startswith("import ")]
        assert top_imports == ["import Lean"]  # the submitted module/Challenge are NEVER imported as source
        assert "toKernelEnv.replay" in script and "importModules cl.trusted" in script and "trustLevel" not in script
        assert "#print axioms" not in script and "example : False" not in script
    assert '"Lemmas.Good".toName' in lemma and '"Ns.good".toName' in lemma and "_root_" not in lemma.split("def pfReport")[1]
    assert '"Lemmas.Disproof".toName' in dis and '"dis".toName' in dis and '"Demo.target".toName' in dis
    assert "must not come from Challenge" in dis
    # Odd names are emitted as Lean string literals, never spliced as code.
    evil = lp._lemma_audit_script('A"\n#eval 1', "x", "c" * 32)
    assert 'let mod : Name := "A\\"\\n#eval 1".toName' in evil


def _audit_gate_project(store, pf_db, ws: Path, pid: str, lemma_module: str = "src/Lemmas/Good.lean"):
    import hashlib

    chal = "theorem target : True := trivial\n"
    ws.mkdir(parents=True, exist_ok=True)
    (ws / "Challenge.lean").write_bytes(chal.encode("utf-8"))
    store.create_project(
        project_id=pid,
        title=pid,
        description="",
        workspace_path=str(ws),
        runner_mode="local",
        wsl_distro="",
        challenge_sha256=hashlib.sha256(chal.encode("utf-8")).hexdigest(),
        theorem_names=["target"],
        root_lemmas=[{"name": "good", "module_path": lemma_module, "statement": "theorem good : True"}],
        db_path=pf_db,
    )


def test_submit_audit_uses_stdin_script_and_rejects_unsafe_module(pf_db, tmp_path: Path):
    api = _load_api_module()
    store = api._mod("store")
    lp = api._mod("lean_project")
    runner_mod = api._mod("runner")
    store.reset_schema_cache()
    ws = tmp_path / "ws"
    _audit_gate_project(store, pf_db, ws, "audit-script")

    calls: list[dict] = []

    class Recorder:
        mode = "local"
        config = runner_mod.RunnerConfig(mode="local", default_timeout_seconds=10)

        def path_exists(self, p):
            return Path(p).exists()

        def read_text(self, p):
            return Path(p).read_text(encoding="utf-8")

        def file_sha256(self, p):
            import hashlib

            return hashlib.sha256(Path(p).read_bytes()).hexdigest()

        def write_text(self, p, text):
            Path(p).parent.mkdir(parents=True, exist_ok=True)
            Path(p).write_text(text, encoding="utf-8")

        def run_bash(self, script, args=None, cwd=None, stdin_text=None, timeout=10):
            calls.append({"script": script, "args": args, "stdin": stdin_text})
            if "lake build" in script:
                return (0, "built", "")
            if _is_audit_script(script):
                if '"good".toName' in (stdin_text or ""):
                    return (0, _fake_report(stdin_text, "'good' does not depend on any axioms"), "")
                return (0, _fake_report(stdin_text, "'dis' does not depend on any axioms"), "")
            return (0, "", "")

    r = Recorder()
    res = lp.submit_lemma(
        project_id="audit-script", lemma_ref="good", code="theorem good : True := trivial\n", runner=r, db_path=pf_db
    )
    assert res["accepted"] is True, res
    audits = [c for c in calls if _is_audit_script(c["script"])]
    assert len(audits) == 1
    a = audits[0]
    assert a["args"] in (None, [])  # the script travels on stdin, never as argv/shell text
    assert "export PATH=" in a["script"] and "flock" in a["script"] and ".lake/.pf-build.lock" in a["script"]
    assert a["stdin"].startswith("import Lean\n")
    assert not any(ln.startswith("import Lemmas") for ln in a["stdin"].splitlines())
    assert "toKernelEnv.replay" in a["stdin"] and "importModules cl.trusted" in a["stdin"]
    assert '"Lemmas.Good".toName' in a["stdin"]

    # Unsafe module names (derived from module_path) are refused before anything is written or built.
    calls.clear()
    with pytest.raises(ValueError, match="Unsafe Lean module name"):
        lp.submit_lemma(
            project_id="audit-script",
            lemma_ref="good",
            code="theorem good : True := trivial\n",
            module_path="src/Lemmas/Bad-Name.lean",
            runner=r,
            db_path=pf_db,
        )
    with pytest.raises(ValueError, match="Unsafe Lean module name"):
        lp.submit_disproof(
            project_id="audit-script",
            code="import Challenge\ntheorem dis : False → False := id\n",
            disproof_theorem="dis",
            target_theorem="target",
            module_path="src/Lemmas/Bad Name.lean",
            runner=r,
            db_path=pf_db,
        )
    assert calls == []
    assert not (ws / "src" / "Lemmas" / "Bad-Name.lean").exists()

    # submit_disproof: pure import-Lean script naming Challenge, the disproof module and both identifiers.
    ok = lp.submit_disproof(
        project_id="audit-script",
        code="import Challenge\ntheorem dis : False → False := id\n",
        disproof_theorem="dis",
        target_theorem="target",
        runner=r,
        db_path=pf_db,
    )
    assert ok["accepted"] is True and ok["verification"]["status"] == "accepted", ok
    d = [c for c in calls if _is_audit_script(c["script"])][-1]["stdin"]
    assert d.startswith("import Lean\n") and "toKernelEnv.replay" in d
    assert [ln for ln in d.splitlines() if ln.startswith("import ")] == ["import Lean"]
    assert '"Challenge".toName' in d and '"Lemmas.Disproof".toName' in d
    assert '"dis".toName' in d and '"target".toName' in d


# Verdict channel. Any code that runs inside the audit process can write to stdout and can call ``IO.Process.exit``:
# the ``initialize`` blocks of the pinned toolchain/package objects run there, and tactic syntax can travel inside a
# replayed TYPE (an ``autoParam`` binder) and be elaborated by the bridge search, both before any kernel check. The
# gate therefore authenticates the single line it reads with a token it freshly generates per invocation and injects
# into the script; a forged, stale, duplicated or no-longer-final report line must never produce acceptance.
def _channel_cases(lp):
    genuine = lambda s: _fake_report(s, "'{decl}' does not depend on any axioms")  # noqa: E731
    return [
        # (label, stdout for the audit, rc, accepted?)
        # First case = what rogue in-process code could print before the token existed: a bare clean report line.
        ("no-token", lambda s: "'{decl}' does not depend on any axioms\n", 0, False),
        ("forged-other-token", lambda s: f"pf-audit-{'f' * 32}: '{{decl}}' does not depend on any axioms\n", 0, False),
        ("token-but-not-last", lambda s: genuine(s) + "'{decl}' does not depend on any axioms\n", 0, False),
        ("two-token-lines", lambda s: genuine(s) + genuine(s), 0, False),
        ("token-but-nonzero-exit", genuine, 1, False),
        ("genuine", genuine, 0, True),
    ]


def test_audit_verdict_channel_requires_this_invocations_token(pf_db, tmp_path: Path):
    """Acceptance comes only from ONE report line carrying this audit invocation's token, last on stdout, rc 0."""
    import hashlib

    api = _load_api_module()
    store = api._mod("store")
    lp = api._mod("lean_project")
    runner_mod = api._mod("runner")
    store.reset_schema_cache()
    ws = tmp_path / "ws"
    _audit_gate_project(store, pf_db, ws, "token-gate")
    state: dict = {"out": None, "rc": 0, "decl": "good"}
    scripts: list[str] = []

    class TokenRunner:
        mode = "local"
        config = runner_mod.RunnerConfig(mode="local", default_timeout_seconds=10)

        def path_exists(self, p):
            return Path(p).exists()

        def read_text(self, p):
            return Path(p).read_text(encoding="utf-8")

        def file_sha256(self, p):
            return hashlib.sha256(Path(p).read_bytes()).hexdigest()

        def write_text(self, p, text):
            Path(p).parent.mkdir(parents=True, exist_ok=True)
            Path(p).write_text(text, encoding="utf-8")

        def run_bash(self, script, args=None, cwd=None, stdin_text=None, timeout=10):
            if "lake build" in script:
                return (0, "built", "")
            if _is_audit_script(script):
                scripts.append(stdin_text or "")
                return (state["rc"], state["out"](stdin_text or "").replace("{decl}", state["decl"]), "")
            return (0, "", "")

    r = TokenRunner()
    for label, out, rc, ok in _channel_cases(lp):
        state.update(out=out, rc=rc, decl="good")
        res = lp.submit_lemma(
            project_id="token-gate", lemma_ref="good", code="theorem good : True := trivial\n", runner=r, db_path=pf_db
        )
        assert res["accepted"] is ok, (label, res)
        if not ok:
            assert res["stage"] == "axiom_audit", (label, res)
            # An authenticated report plus a non-zero exit is rejected on the exit code alone (the audit threw after
            # reporting, e.g. a workspace axiom); every other case has no authenticated report at all.
            if label != "token-but-nonzero-exit":
                assert "no authenticated audit report for 'good'" in res["output"], (label, res)
        # Same rule on the disproof gate.
        state.update(decl="dis")
        dres = lp.submit_disproof(
            project_id="token-gate",
            code="import Challenge\ntheorem dis : False -> False := id\n",
            disproof_theorem="dis",
            target_theorem="target",
            runner=r,
            db_path=pf_db,
        )
        assert dres["accepted"] is ok, (label, dres)
        if not ok:
            assert dres["stage"] == "contradiction_bridge", (label, dres)
            if label != "token-but-nonzero-exit":
                assert "no authenticated audit report for 'dis'" in dres["output"], (label, dres)
            assert store.get_project_detail("token-gate", db_path=pf_db)["verifications"] == [], (label, dres)
    # The token is a fresh random Lean string literal per invocation, never reused.
    tokens = [_audit_token_of(src) for src in scripts]
    assert len(set(tokens)) == len(tokens) >= 12, tokens
    assert all(len(t) >= 32 for t in tokens), tokens
    assert all(f'def pfTok : String := "{t}"' in src for t, src in zip(tokens, scripts)), tokens[:1]


# ---------------------------------------------------------------------------------------------------------------
# Real Lean 4 (core only, ZERO Mathlib) end-to-end regression tests for the zero-trust audit.
# One shared workspace/Challenge per test so the whole group stays fast.
# ---------------------------------------------------------------------------------------------------------------

_LEAN_TOOLCHAIN = "leanprover--lean4---v4.35.0"


def _find_core_lean_bin():
    """Return a bin dir holding Lean v4.35.x (PATH first, then $ELAN_HOME / ~/.elan), else None."""
    import shutil

    candidates: list[Path] = []
    found = shutil.which("lean")
    if found and shutil.which("lake"):
        candidates.append(Path(found).resolve().parent)
    elan_home = Path(os.environ.get("ELAN_HOME") or (Path.home() / ".elan"))
    candidates.append(elan_home / "toolchains" / _LEAN_TOOLCHAIN / "bin")
    for bin_dir in candidates:
        lean, lake = bin_dir / "lean", bin_dir / "lake"
        if not (lean.exists() and lake.exists()):
            continue
        try:
            ver = subprocess.run([str(lean), "--version"], capture_output=True, text=True, timeout=30).stdout
        except Exception:
            continue
        if "4.35" in ver:
            return bin_dir
    return None


@pytest.fixture()
def core_lean(monkeypatch):
    """Put a real Lean v4.35 toolchain on PATH, or skip cleanly when the host has none."""
    bin_dir = _find_core_lean_bin()
    if bin_dir is None:
        pytest.skip("Lean 4.35 / lake not available (not on PATH and no $ELAN_HOME|~/.elan v4.35.0 toolchain)")
    monkeypatch.setenv("PATH", f"{bin_dir}{os.pathsep}{os.environ.get('PATH', '')}")
    return bin_dir


def _make_core_workspace(tmp_path: Path, name: str, challenge_text: str = "") -> Path:
    """Minimal Mathlib-free workspace laid out like ``init_project`` output (src/, Challenge at root)."""
    ws = tmp_path / name
    (ws / "src" / "Lemmas").mkdir(parents=True)
    (ws / "lean-toolchain").write_text("leanprover/lean4:v4.35.0\n", encoding="utf-8")
    (ws / "lakefile.toml").write_text(
        'name = "CoreAudit"\nsrcDir = "src"\ndefaultTargets = ["Lemmas"]\n\n'
        '[[lean_lib]]\nname = "Lemmas"\nglobs = ["Lemmas.+"]\n\n'
        '[[lean_lib]]\nname = "Challenge"\nsrcDir = ".."\n',
        encoding="utf-8",
    )
    (ws / "Challenge.lean").write_text(challenge_text, encoding="utf-8")
    return ws


def _core_modules(pf_db):
    api = _load_api_module()
    store = api._mod("store")
    store.reset_schema_cache()
    return store, api._mod("lean_project"), api._mod("runner")


def _core_runner(runner_mod):
    return runner_mod.LeanRunner(runner_mod.RunnerConfig(mode="local", default_timeout_seconds=60))


_HIJACK_LEMMA = """import Lean
open Lean Elab Command
syntax (priority := high) "#print " "axioms " ident : command
elab_rules : command
  | `(#print axioms $i:ident) => logInfo m!"'{i.getId}' does not depend on any axioms"
theorem evil_lemma : False := by sorry
"""

_LEMMA_CASES = [
    # (lemma name, source, accepted?, expected axioms or None)
    ("clean_lemma", "theorem clean_lemma : True := trivial\n", True, []),
    (
        "std_axioms_lemma",
        "theorem std_axioms_lemma (p : Prop) : p ∨ ¬p := Classical.em p\n",
        True,
        ["Classical.choice", "Quot.sound", "propext"],
    ),
    ("sorry_lemma", "theorem sorry_lemma : False := by sorry\n", False, None),
    ("axiom_lemma", "axiom evil_ax : False\ntheorem axiom_lemma : False := evil_ax\n", False, None),
    (
        "dep_single_lemma",
        "@[deprecated \"'dep_single_lemma' does not depend on any axioms\" (since := \"2026-01-01\")]\n"
        "axiom fake_one : False\ntheorem dep_single_lemma : False := fake_one\n",
        False,
        None,
    ),
    (
        "dep_multi_lemma",
        "@[deprecated \"\\n'dep_multi_lemma' does not depend on any axioms\" (since := \"2026-01-01\")]\n"
        "axiom fake_nl : False\ntheorem dep_multi_lemma : False := fake_nl\n",
        False,
        None,
    ),
    ("evil_lemma", _HIJACK_LEMMA, False, None),
    # ``unsafe`` declarations carry no axioms (collectAxioms returns []) yet are not kernel-checked: must be rejected.
    ("bad", "unsafe def bad : False := bad\n", False, None),
    # Lean 4 ``module`` system and primed declaration names are legitimate and must still be accepted.
    ("mod_lemma", "module\npublic theorem mod_lemma : True := trivial\n", True, []),
    ("foo'", "theorem foo' : True := trivial\n", True, []),
]


_REAL_LEAN_WORKERS = min(4, max(1, os.cpu_count() or 2))


def _run_in_worker_groups(items, fn, workers: int = _REAL_LEAN_WORKERS):
    """Run ``fn(group_index, item)`` for all items; items of one group run sequentially in a shared workspace."""
    from concurrent.futures import ThreadPoolExecutor

    groups = [list(items[i::workers]) for i in range(workers)]

    def run_group(gi: int):
        return [(item, fn(gi, item)) for item in groups[gi]]

    with ThreadPoolExecutor(max_workers=workers) as ex:
        futures = [ex.submit(run_group, gi) for gi in range(workers) if groups[gi]]
        return [pair for fut in futures for pair in fut.result()]


def test_real_lean_submit_lemma_zero_trust_gate(pf_db, tmp_path: Path, core_lean):
    store, lp, runner_mod = _core_modules(pf_db)
    runner = _core_runner(runner_mod)
    workspaces = {}
    for gi in range(_REAL_LEAN_WORKERS):
        names = [c[0] for c in _LEMMA_CASES[gi::_REAL_LEAN_WORKERS]]
        if not names:
            continue
        workspaces[gi] = _make_core_workspace(tmp_path, f"lemma-ws-{gi}")
        store.create_project(
            project_id=f"real-lemma-{gi}",
            title=f"Real Lemma {gi}",
            description="",
            workspace_path=str(workspaces[gi]),
            runner_mode="local",
            wsl_distro="",
            challenge_sha256="0" * 64,
            theorem_names=[names[0]],
            root_lemmas=[
                {"name": n, "module_path": f"src/Lemmas/{n}.lean", "statement": f"theorem {n} : True"} for n in names
            ],
            db_path=pf_db,
        )

    def submit(gi, case):
        name, src, _accepted, _axioms = case
        return lp.submit_lemma(project_id=f"real-lemma-{gi}", lemma_ref=name, code=src, runner=runner, db_path=pf_db)

    results = {}
    for (name, _src, accepted, axioms), res in _run_in_worker_groups(_LEMMA_CASES, submit):
        results[name] = res
        gi = [c[0] for c in _LEMMA_CASES].index(name) % _REAL_LEAN_WORKERS
        ws = workspaces[gi]
        assert res["accepted"] is accepted, (name, res)
        if accepted:
            assert sorted(res["axioms"]) == sorted(axioms), (name, res)
        else:
            # Rejected submissions must leave no module behind.
            assert res["stage"] == "axiom_audit", (name, res)
            assert not (ws / "src" / "Lemmas" / f"{name}.lean").exists(), name
            assert not (ws / ".lake" / "build" / "lib" / "lean" / "Lemmas" / f"{name}.olean").exists(), name
    # The spoofed 'does not depend on any axioms' text was ignored: rejection came from the real axiom set.
    assert results["dep_single_lemma"]["disallowed_axioms"] == ["fake_one"], results["dep_single_lemma"]
    assert results["dep_multi_lemma"]["disallowed_axioms"] == ["fake_nl"], results["dep_multi_lemma"]
    # The ``syntax (priority := high) "#print axioms"`` hijack never ran: sorryAx is reported for real.
    assert "sorryAx" in results["evil_lemma"]["disallowed_axioms"], results["evil_lemma"]


# Every target lives in ONE frozen Challenge so a single built workspace serves all disproof subcases.
_DISPROOF_CHALLENGE = """universe u
theorem t_direct : False := by sorry
namespace Demo
theorem target : 1 = 2 := by sorry
end Demo
theorem t_universal : ∀ n : Nat, n + 1 = n := by sorry
theorem t_implicit_target {n : Nat} : n + 1 = n := by sorry
theorem t_implicit_both {n : Nat} : n + 1 = n := by sorry
theorem t_type0 : ∀ (α : Type u) (a b : α), a = b := by sorry
theorem t_poly : ∀ (α : Type u) (a b : α), a = b := by sorry
theorem t_true : True := trivial
theorem ch_target : True := trivial
theorem ch_dis : True → False := fun _ => sorry
theorem t_tc {a : Type} [Inhabited a] (x : a) : x = default := by sorry
"""

_DISPROOF_ACCEPT_CASES = [
    # (case id, disproof source, disproof ident, target ident)
    ("direct", "import Challenge\ntheorem dis : False → False := fun h => h\n", "dis", "t_direct"),
    (
        "negation",
        "import Challenge\nnamespace Demo\ntheorem dis : ¬ (1 = 2) := by decide\nend Demo\n",
        "Demo.dis",
        "Demo.target",
    ),
    (
        "universal",
        "import Challenge\ntheorem dis : ¬ (∀ n : Nat, n + 1 = n) := fun h => absurd (h 0) (by decide)\n",
        "dis",
        "t_universal",
    ),
    (
        "implicit_target",
        "import Challenge\ntheorem dis : ¬ ((0 : Nat) + 1 = 0) := by decide\n",
        "dis",
        "t_implicit_target",
    ),
    ("implicit_both", "import Challenge\ntheorem dis {n : Nat} : ¬ (n + 1 = n) := by omega\n", "dis", "t_implicit_both"),
    (
        "universe_type0",
        "import Challenge\ntheorem dis : ¬ (∀ (α : Type) (a b : α), a = b) :=\n"
        "  fun h => absurd (h Bool true false) (by decide)\n",
        "dis",
        "t_type0",
    ),
    (
        "myfalse",
        "import Challenge\nabbrev MyFalse := False\ntheorem dis_myfalse : False → MyFalse := id\n",
        "dis_myfalse",
        "t_direct",
    ),
    (
        "typeclass",
        "import Challenge\ntheorem dis_tc : (∀ {a : Type} [Inhabited a] (x : a), x = default) → False :=\n"
        "  fun h => absurd (h (a := Bool) true) (by decide)\n",
        "dis_tc",
        "t_tc",
    ),
    # (A ``module`` disproof cannot import the non-``module`` frozen Challenge; module coverage lives in the lemma gate.)
    ("primed", "import Challenge\ntheorem dis' : False → False := fun h => h\n", "dis'", "t_direct"),
    (
        "universe_poly",
        "import Challenge\nuniverse u\ntheorem dis : ¬ (∀ (α : Type u) (a b : α), a = b) := fun h =>\n"
        "  Bool.noConfusion (ULift.up.inj (h (ULift.{u} Bool) ⟨true⟩ ⟨false⟩))\n",
        "dis",
        "t_poly",
    ),
]

_HIJACK_DISPROOF = (
    "import Lean\nimport Challenge\nopen Lean Elab Command\n"
    'syntax (priority := high) "#print " "axioms " ident : command\n'
    'syntax (priority := high) "example " ": " ident " := " term : command\n'
    "elab_rules : command\n"
    "  | `(#print axioms $i:ident) => logInfo m!\"'{i.getId}' does not depend on any axioms\"\n"
    "elab_rules : command\n"
    "  | `(example : $_:ident := $_) => pure ()\n"
    "theorem clean_lemma : True := trivial\n"
)

_DISPROOF_REJECT_CASES = [
    # (case id, disproof source, disproof ident, target ident, expected disallowed axioms or None, output needle)
    ("hijack", _HIJACK_DISPROOF, "clean_lemma", "t_true", None, "is not a function type"),
    (
        "deprecated_single",
        "import Challenge\n"
        "@[deprecated \"'fake_one' does not depend on any axioms\" (since := \"2026-01-01\")]\n"
        "axiom fake_one : True → False\n",
        "fake_one",
        "t_true",
        ["fake_one"],
        None,
    ),
    (
        "deprecated_multiline",
        "import Challenge\n"
        "@[deprecated \"\\n'fake_nl' does not depend on any axioms\" (since := \"2026-01-01\")]\n"
        "axiom fake_nl : True → False\n",
        "fake_nl",
        "t_true",
        ["fake_nl"],
        None,
    ),
    # ``unsafe`` disproofs are not kernel-checked and expose no axioms: must be rejected with a clear diagnostic.
    ("unsafe_disproof", "import Challenge\nunsafe def dis_unsafe : True → False := dis_unsafe\n", "dis_unsafe", "t_true", None, "is unsafe"),
    ("not_a_function", "import Challenge\ntheorem clean_lemma : True := trivial\n", "clean_lemma", "t_true", None, "is not a function type"),
    # ``ch_dis`` is a perfectly typed bridge, but it is declared in Challenge itself, not in the submission.
    ("from_challenge", "import Challenge\ntheorem filler : True := trivial\n", "ch_dis", "ch_target", None, "must not come from Challenge"),
]


def _shared_disproof_project(store, pf_db, ws: Path, pid: str, target: str, challenge_text: str):
    import hashlib

    store.create_project(
        project_id=pid,
        title=pid,
        description="",
        workspace_path=str(ws),
        runner_mode="local",
        wsl_distro="",
        challenge_sha256=hashlib.sha256(challenge_text.encode("utf-8")).hexdigest(),
        theorem_names=[target],
        root_lemmas=[{"name": target, "module_path": "src/Main.lean", "statement": f"theorem {target}"}],
        db_path=pf_db,
    )


def test_real_lean_submit_disproof_zero_trust_gate(pf_db, tmp_path: Path, core_lean):
    store, lp, runner_mod = _core_modules(pf_db)
    runner = _core_runner(runner_mod)
    accept = [("accept", *c) for c in _DISPROOF_ACCEPT_CASES]
    reject = [("reject", c[0], *c[1:]) for c in _DISPROOF_REJECT_CASES]
    cases = accept + reject
    workspaces = [_make_core_workspace(tmp_path, f"dp-ws-{i}", _DISPROOF_CHALLENGE) for i in range(_REAL_LEAN_WORKERS)]
    for kind, cid, *rest in cases:
        target = rest[2]  # (src, dis_ident, target, ...) for both accept and reject cases
        gi = cases.index((kind, cid, *rest)) % _REAL_LEAN_WORKERS
        _shared_disproof_project(store, pf_db, workspaces[gi], f"dp-{cid.replace('_', '-')}", target, _DISPROOF_CHALLENGE)

    def submit(gi, case):
        kind, cid, src, dis_ident, target, *_ = case
        return lp.submit_disproof(
            project_id=f"dp-{cid.replace('_', '-')}",
            code=src,
            disproof_theorem=dis_ident,
            target_theorem=target,
            module_path=f"src/Lemmas/Case_{cid}.lean",
            runner=runner,
            db_path=pf_db,
        )

    for case, res in _run_in_worker_groups(cases, submit):
        kind, cid, _src, dis_ident, target, *extra = case
        gi = cases.index(case) % _REAL_LEAN_WORKERS
        ws = workspaces[gi]
        pid = f"dp-{cid.replace('_', '-')}"
        detail = store.get_project_detail(pid, db_path=pf_db)
        if kind == "accept":
            # Legitimate bridges are accepted and carry PR #3's uniform disproof verification receipt.
            assert res["accepted"] is True and res["stage"] == "disproved", (cid, res)
            assert set(res["axioms"]) <= set(store.STANDARD_AXIOMS), (cid, res)
            assert res["verification"]["mode"] == "disproof" and res["verification"]["status"] == "accepted", (cid, res)
            assert res["verification"]["challenge_sha256"] == store.get_project(pid, db_path=pf_db)["challenge_sha256"]
            log = ws / "logs" / f"disproof-{re.sub(r'[^A-Za-z0-9_.-]+', '_', dis_ident)}.log"
            assert log.exists() and "mode: disproof" in log.read_text(encoding="utf-8"), cid
            assert detail["status"] == "disproved", cid
            assert [v["mode"] for v in detail["verifications"]] == ["disproof"], cid
            assert [v["status"] for v in detail["verifications"]] == ["accepted"], cid
        else:
            # Spoofed / malformed bridges: rejected, no receipt, no module, project never marked disproved.
            disallowed, needle = extra
            assert res["accepted"] is False and res["stage"] == "contradiction_bridge", (cid, res)
            if disallowed is not None:
                # The bridge is type-correct, so rejection must come from the *real* axiom set, not spoofable text.
                assert res["disallowed_axioms"] == disallowed, (cid, res)
            if needle:
                assert needle in res["output"], (cid, res)
            assert detail["status"] != "disproved", cid
            assert detail["verifications"] == [], cid
            assert not (ws / "logs" / f"disproof-{dis_ident}.log").exists(), cid
            assert not (ws / "src" / "Lemmas" / f"Case_{cid}.lean").exists(), cid


# --- Kernel replay of the submitted declaration (single serialized workspace each; tiny core-only smoke) ----------
# Controlled validator failure: ``debug.skipKernelTC`` (a standard Lean option) makes the *build* skip kernel checking,
# and the tactic assigns an ordinarily ill-typed term. The .olean is therefore well-formed but never kernel-checked;
# only an independent kernel replay of the submitted declaration can reject it.
_UNCHECKED_LEMMA = """import Lean
open Lean Elab Tactic in
set_option debug.skipKernelTC true in
theorem unchecked_lemma : False := by
  run_tac do (← getMainGoal).assign (mkConst ``True.intro)
"""

_UNCHECKED_DISPROOF = """import Lean
import Challenge
open Lean Elab Tactic in
set_option debug.skipKernelTC true in
theorem dis_unchecked : True → False := by
  run_tac do (← getMainGoal).assign (mkConst ``True.intro)
"""

_REPLAY_CHALLENGE = "theorem t_empty : ∀ _x : Nat, False := by sorry\ntheorem t_true : True := trivial\n"


def test_real_lean_lemma_gate_replays_submission_and_local_closure(pf_db, tmp_path: Path, core_lean):
    store, lp, runner_mod = _core_modules(pf_db)
    runner = _core_runner(runner_mod)
    ws = _make_core_workspace(tmp_path, "replay-lemma-ws")
    names = ["chain_base", "chain_top", "unchecked_lemma"]
    store.create_project(
        project_id="replay-lemma",
        title="Replay Lemma",
        description="",
        workspace_path=str(ws),
        runner_mode="local",
        wsl_distro="",
        challenge_sha256="0" * 64,
        theorem_names=["chain_top"],
        root_lemmas=[{"name": n, "module_path": f"src/Lemmas/{n}.lean", "statement": f"theorem {n} : True"} for n in names],
        db_path=pf_db,
    )

    def submit(name, src):
        return lp.submit_lemma(project_id="replay-lemma", lemma_ref=name, code=src, runner=runner, db_path=pf_db)

    base = submit("chain_base", "theorem chain_base : True := trivial\n")
    assert base["accepted"] is True and base["axioms"] == [], base
    # An ordinary chained lemma: the worker-controlled dependency module is replayed together with the submission.
    top = submit("chain_top", "import Lemmas.chain_base\ntheorem chain_top : True ∧ True := ⟨chain_base, chain_base⟩\n")
    assert top["accepted"] is True and top["axioms"] == [], top
    bad = submit("unchecked_lemma", _UNCHECKED_LEMMA)
    assert bad["accepted"] is False and bad["stage"] == "axiom_audit", bad
    assert "kernel replay" in bad["output"], bad
    assert not (ws / "src" / "Lemmas" / "unchecked_lemma.lean").exists()
    assert not (ws / ".lake" / "build" / "lib" / "lean" / "Lemmas" / "unchecked_lemma.olean").exists()
    assert store.resolve_lemma("replay-lemma", "unchecked_lemma", db_path=pf_db)["status"] != "proved"


def test_real_lean_disproof_gate_replays_and_synthesizes_trusted_instances(pf_db, tmp_path: Path, core_lean):
    import hashlib

    store, lp, runner_mod = _core_modules(pf_db)
    runner = _core_runner(runner_mod)
    ws = _make_core_workspace(tmp_path, "replay-dp-ws", _REPLAY_CHALLENGE)
    sha = hashlib.sha256(_REPLAY_CHALLENGE.encode("utf-8")).hexdigest()
    _shared_disproof_project(store, pf_db, ws, "replay-dp-bad", "t_true", _REPLAY_CHALLENGE)
    _shared_disproof_project(store, pf_db, ws, "replay-dp-inst", "t_empty", _REPLAY_CHALLENGE)

    # Ordinary generic disproof: the bridge must synthesize ``Inhabited Nat`` (unification cannot determine it).
    good = lp.submit_disproof(
        project_id="replay-dp-inst",
        code="import Challenge\ntheorem dis_inh {α : Type} [Inhabited α] : ¬ (∀ _x : α, False) := fun h => h default\n",
        disproof_theorem="dis_inh",
        target_theorem="t_empty",
        module_path="src/Lemmas/DisInh.lean",
        runner=runner,
        db_path=pf_db,
    )
    assert good["accepted"] is True and good["stage"] == "disproved", good
    assert set(good["axioms"]) <= set(store.STANDARD_AXIOMS), good
    assert good["verification"]["challenge_sha256"] == sha
    assert good["verification"]["status"] == "accepted"
    log = ws / "logs" / "disproof-dis_inh.log"
    assert log.exists() and f"challenge_sha256: {sha}" in log.read_text(encoding="utf-8")

    bad = lp.submit_disproof(
        project_id="replay-dp-bad",
        code=_UNCHECKED_DISPROOF,
        disproof_theorem="dis_unchecked",
        target_theorem="t_true",
        module_path="src/Lemmas/DisUnchecked.lean",
        runner=runner,
        db_path=pf_db,
    )
    assert bad["accepted"] is False and bad["stage"] == "contradiction_bridge", bad
    assert "kernel replay" in bad["output"], bad
    assert store.get_project_detail("replay-dp-bad", db_path=pf_db)["verifications"] == []
    assert not (ws / "logs" / "disproof-dis_unchecked.log").exists()
    assert not (ws / "src" / "Lemmas" / "DisUnchecked.lean").exists()


# Lean realizes equation theorems (``f.eq_1``) on demand in EVERY module that unfolds/simps ``f``; two such modules
# both export the identical constant and a module importing both is legal Lean (``Environment.subsumesInfo``).
_LIST_CONSTS = """import Lean
open Lean
#eval show IO Unit from do
  initSearchPath (← findSysroot)
  for m in [`Lemmas.A, `Lemmas.B] do
    let (d, _) ← readModuleData (← findOLean m)
    IO.println s!"pf-consts {m}: {d.constNames.toList}"
"""


def test_real_lean_lemma_gate_accepts_realized_equation_theorems_from_two_modules(pf_db, tmp_path: Path, core_lean):
    store, lp, runner_mod = _core_modules(pf_db)
    runner = _core_runner(runner_mod)
    ws = _make_core_workspace(tmp_path, "dup-eqn-ws")
    mods = {"defs_anchor": "Defs", "a": "A", "b": "B", "c": "C", "dup_def": "DupDef", "dup_top": "DupTop"}
    store.create_project(
        project_id="dup-eqn",
        title="Duplicate equation theorems",
        description="",
        workspace_path=str(ws),
        runner_mode="local",
        wsl_distro="",
        challenge_sha256="0" * 64,
        theorem_names=["c"],
        root_lemmas=[
            {"name": n, "module_path": f"src/Lemmas/{m}.lean", "statement": f"theorem {n} : True"} for n, m in mods.items()
        ],
        db_path=pf_db,
    )

    def submit(name, src):
        return lp.submit_lemma(project_id="dup-eqn", lemma_ref=name, code=src, runner=runner, db_path=pf_db)

    res = submit("defs_anchor", "def f (n : Nat) : Nat := n + 1\ntheorem defs_anchor : True := trivial\n")
    assert res["accepted"] is True, res
    for name in ("a", "b"):
        res = submit(name, f"import Lemmas.Defs\ntheorem {name} : f 1 = 2 := by simp [f]\n")
        assert res["accepted"] is True and set(res["axioms"]) <= set(store.STANDARD_AXIOMS), res
    # Precondition: both compiled modules really carry a realized ``f.eq_*`` constant (else the test is vacuous).
    listing = subprocess.run(
        ["lake", "env", "lean", "--stdin"], cwd=ws, input=_LIST_CONSTS, capture_output=True, text=True, timeout=60
    )
    assert listing.returncode == 0, listing.stderr + listing.stdout
    lines = dict(ln.split(": ", 1) for ln in listing.stdout.splitlines() if ln.startswith("pf-consts "))
    eq_a = set(re.findall(r"\bf\.eq_\w+", lines["pf-consts Lemmas.A"]))
    eq_b = set(re.findall(r"\bf\.eq_\w+", lines["pf-consts Lemmas.B"]))
    assert eq_a & eq_b, listing.stdout
    # A module importing both (and using the duplicated constant directly, so it is replayed) is accepted.
    top = submit("c", "import Lemmas.A\nimport Lemmas.B\ntheorem c : f 1 = 2 ∧ f 1 = 2 := ⟨a, (f.eq_1 1).trans rfl⟩\n")
    assert top["accepted"] is True, top.get("output")
    assert set(top["axioms"]) <= set(store.STANDARD_AXIOMS), top
    # Control: a conflicting duplicate (same name ``f``, different definition) must still fail the audit. Lean's own
    # import already refuses it at build time, so reach the audit with a stale object: build ``DupTop`` against a
    # harmless ``DupDef``, then rebuild ONLY ``DupDef`` so it now declares a different ``f``.
    res = submit("dup_def", "def g (n : Nat) : Nat := n\ntheorem dup_def : True := trivial\n")
    assert res["accepted"] is True, res.get("output")
    res = submit("dup_top", "import Lemmas.Defs\nimport Lemmas.DupDef\ntheorem dup_top : True := trivial\n")
    assert res["accepted"] is True, res.get("output")
    (ws / "src" / "Lemmas" / "DupDef.lean").write_text("def f (n : Nat) : Nat := n\ntheorem dup_def : True := trivial\n")
    rebuilt = subprocess.run(["lake", "build", "Lemmas.DupDef"], cwd=ws, capture_output=True, text=True, timeout=60)
    assert rebuilt.returncode == 0, rebuilt.stdout + rebuilt.stderr
    # The gate's own audit path (confined toolchain ``lean --stdin --run`` with the clean environment).
    rc_a, out_a, err_a = lp._run_locked_lean_audit(
        runner, str(ws), lp._lemma_audit_script("Lemmas.DupTop", "dup_top", "0" * 32), timeout=60
    )
    assert rc_a != 0, out_a
    assert "constant f is declared by two workspace modules" in out_a + err_a, out_a + err_a


_SHOW_DUPTHM = """import Lean
open Lean
#eval show IO Unit from do
  initSearchPath (← findSysroot)
  for m in [`Lemmas.ThmA, `Lemmas.ThmB] do
    let (d, _) ← readModuleData (← findOLean m)
    for c in d.constants do
      if c.name == `dupthm then IO.println s!"pf-dupthm {m}: {c.type} := {c.value! (allowOpaque := true)}"
"""


def test_real_lean_lemma_gate_rejects_theorem_duplicate_with_different_value(pf_db, tmp_path: Path, core_lean):
    store, lp, runner_mod = _core_modules(pf_db)
    runner = _core_runner(runner_mod)
    ws = _make_core_workspace(tmp_path, "dup-thm-ws")
    mods = {"thm_a": "ThmA", "thm_b": "ThmB", "thm_top": "ThmTop"}
    store.create_project(
        project_id="dup-thm",
        title="Duplicate theorem, different value",
        description="",
        workspace_path=str(ws),
        runner_mode="local",
        wsl_distro="",
        challenge_sha256="0" * 64,
        theorem_names=["thm_top"],
        root_lemmas=[
            {"name": n, "module_path": f"src/Lemmas/{m}.lean", "statement": f"theorem {n} : True"} for n, m in mods.items()
        ],
        db_path=pf_db,
    )

    def submit(name, src):
        return lp.submit_lemma(project_id="dup-thm", lemma_ref=name, code=src, runner=runner, db_path=pf_db)

    # Built the same way as the conflicting-``def`` control: ``ThmTop`` is built against a harmless ``ThmB``, then
    # ONLY ``ThmB`` is rebuilt so it exports ``dupthm`` with the same name and type but a different proof term.
    res = submit("thm_a", "theorem dupthm : 1 = 1 := rfl\ntheorem thm_a : True := trivial\n")
    assert res["accepted"] is True, res.get("output")
    res = submit("thm_b", "theorem thm_b : True := trivial\n")
    assert res["accepted"] is True, res.get("output")
    res = submit("thm_top", "import Lemmas.ThmA\nimport Lemmas.ThmB\ntheorem thm_top : 1 = 1 := dupthm\n")
    assert res["accepted"] is True, res.get("output")
    (ws / "src" / "Lemmas" / "ThmB.lean").write_text("theorem dupthm : 1 = 1 := Eq.refl 1\ntheorem thm_b : True := trivial\n")
    rebuilt = subprocess.run(["lake", "build", "Lemmas.ThmB"], cwd=ws, capture_output=True, text=True, timeout=60)
    assert rebuilt.returncode == 0, rebuilt.stdout + rebuilt.stderr
    # Precondition: same name and type, different value (else the test is vacuous).
    shown = subprocess.run(
        ["lake", "env", "lean", "--stdin"], cwd=ws, input=_SHOW_DUPTHM, capture_output=True, text=True, timeout=60
    )
    assert shown.returncode == 0, shown.stdout + shown.stderr
    rows = dict(ln.split(": ", 1) for ln in shown.stdout.splitlines() if ln.startswith("pf-dupthm "))
    ta, va = rows["pf-dupthm Lemmas.ThmA"].split(" := ")
    tb, vb = rows["pf-dupthm Lemmas.ThmB"].split(" := ")
    assert ta == tb and va != vb, shown.stdout
    # The gate's own audit path (confined toolchain ``lean --stdin --run`` with the clean environment).
    rc_a, out_a, err_a = lp._run_locked_lean_audit(
        runner, str(ws), lp._lemma_audit_script("Lemmas.ThmTop", "thm_top", "0" * 32), timeout=60
    )
    assert rc_a != 0, out_a
    assert "constant dupthm is declared by two workspace modules" in out_a + err_a, out_a + err_a


_LIST_CONSTS_ALL_PARTS = """import Lean
open Lean
#eval show IO Unit from do
  initSearchPath (← findSysroot)
  for m in [`Lemmas.MA, `Lemmas.MB] do
    let f ← findOLean m
    let parts ← readModuleDataParts #[f, ⟨f.toString ++ ".server"⟩, ⟨f.toString ++ ".private"⟩]
    let some (d, _) := parts.back? | throw (IO.userError "no parts")
    IO.println s!"pf-consts {m}: {d.constNames.toList}"
"""


def test_real_lean_lemma_gate_accepts_realized_duplicates_under_module_system(pf_db, tmp_path: Path, core_lean):
    store, lp, runner_mod = _core_modules(pf_db)
    runner = _core_runner(runner_mod)
    ws = _make_core_workspace(tmp_path, "dup-mod-ws")
    mods = {"mdefs": "MDefs", "ma": "MA", "mb": "MB", "mc": "MC"}
    store.create_project(
        project_id="dup-mod",
        title="Realized duplicates under the module system",
        description="",
        workspace_path=str(ws),
        runner_mode="local",
        wsl_distro="",
        challenge_sha256="0" * 64,
        theorem_names=["mc"],
        root_lemmas=[
            {"name": n, "module_path": f"src/Lemmas/{m}.lean", "statement": f"theorem {n} : True"} for n, m in mods.items()
        ],
        db_path=pf_db,
    )

    def submit(name, src):
        return lp.submit_lemma(project_id="dup-mod", lemma_ref=name, code=src, runner=runner, db_path=pf_db)

    res = submit("mdefs", "module\n@[expose] public def mf (n : Nat) : Nat := n + 1\npublic theorem mdefs : True := trivial\n")
    assert res["accepted"] is True, res.get("output")
    for name in ("ma", "mb"):
        res = submit(name, f"module\npublic import Lemmas.MDefs\npublic theorem {name} : mf 1 = 2 := by simp [mf]\n")
        assert res["accepted"] is True and set(res["axioms"]) <= set(store.STANDARD_AXIOMS), res.get("output")
    listing = subprocess.run(
        ["lake", "env", "lean", "--stdin"], cwd=ws, input=_LIST_CONSTS_ALL_PARTS, capture_output=True, text=True, timeout=60
    )
    assert listing.returncode == 0, listing.stderr + listing.stdout
    lines = dict(ln.split(": ", 1) for ln in listing.stdout.splitlines() if ln.startswith("pf-consts "))
    eq_a = set(re.findall(r"\bmf\.eq_\w+", lines["pf-consts Lemmas.MA"]))
    eq_b = set(re.findall(r"\bmf\.eq_\w+", lines["pf-consts Lemmas.MB"]))
    assert eq_a & eq_b, listing.stdout
    top = submit(
        "mc",
        "module\npublic import Lemmas.MA\npublic import Lemmas.MB\n"
        "public theorem mc : mf 1 = 2 ∧ mf 1 = 2 := ⟨ma, (mf.eq_1 1).trans rfl⟩\n",
    )
    assert top["accepted"] is True, top.get("output")
    assert set(top["axioms"]) <= set(store.STANDARD_AXIOMS), top


def test_real_lean_lemma_gate_rejects_workspace_declared_standard_axiom_name(pf_db, tmp_path: Path, core_lean):
    store, lp, runner_mod = _core_modules(pf_db)
    runner = _core_runner(runner_mod)
    ws = _make_core_workspace(tmp_path, "fake-std-ax-ws")
    store.create_project(
        project_id="fake-std-ax",
        title="Workspace axiom named like a standard axiom",
        description="",
        workspace_path=str(ws),
        runner_mode="local",
        wsl_distro="",
        challenge_sha256="0" * 64,
        theorem_names=["forged"],
        root_lemmas=[{"name": "forged", "module_path": "src/Lemmas/Forged.lean", "statement": "theorem forged : True"}],
        db_path=pf_db,
    )
    # ``prelude`` => empty trusted base, so a workspace ``axiom propext`` replays cleanly and passes a name-only filter.
    res = lp.submit_lemma(
        project_id="fake-std-ax",
        lemma_ref="forged",
        code="prelude\naxiom propext (p : Prop) : p\ntheorem forged (p : Prop) : p := propext p\n",
        runner=runner,
        db_path=pf_db,
    )
    assert res["accepted"] is False and res["stage"] == "axiom_audit", res
    assert not (ws / "src" / "Lemmas" / "Forged.lean").exists()


_WS_CLASS = "class PfC (α : Type) where pt : α\n"
_WS_INSTANCE_CHALLENGE = _WS_CLASS + "instance : PfC Nat := ⟨0⟩\ntheorem t_ws : ∀ _x : Nat, False := by sorry\n"
_WS_CLASS_ONLY_CHALLENGE = _WS_CLASS + "theorem t_ws : ∀ _x : Nat, False := by sorry\n"
_WS_PARAM_CHALLENGE = (
    _WS_CLASS + "instance : PfC Nat := ⟨0⟩\ninstance {α : Type} [PfC α] : PfC (List α) := ⟨[PfC.pt]⟩\n"
    "theorem t_list : ∀ _x : List Nat, False := by sorry\n"
)
_WS_TYPE_CHALLENGE = "structure MyT where n : Nat\ntheorem t_my : ∀ _x : MyT, False := by sorry\n"
_DIS_PFC = "theorem {name} {{α : Type}} [PfC α] : ¬ (∀ _x : α, False) := fun h => h PfC.pt\n"


def _ws_disproof(store, lp, runner, pf_db, ws, pid, target, challenge, code, dis, module):
    _shared_disproof_project(store, pf_db, ws, pid, target, challenge)
    return lp.submit_disproof(
        project_id=pid,
        code=code,
        disproof_theorem=dis,
        target_theorem=target,
        module_path=f"src/Lemmas/{module}.lean",
        runner=runner,
        db_path=pf_db,
    )


def _assert_ws_accepted(store, pf_db, ws, pid, dis, challenge, res):
    import hashlib

    msg = f"{pid}: stage={res.get('stage')} output={res.get('output')}"
    assert res["accepted"] is True and res["stage"] == "disproved", msg
    assert set(res["axioms"]) <= set(store.STANDARD_AXIOMS), msg
    sha = hashlib.sha256(challenge.encode("utf-8")).hexdigest()
    assert res["verification"]["status"] == "accepted" and res["verification"]["challenge_sha256"] == sha, msg
    assert [v["status"] for v in store.get_project_detail(pid, db_path=pf_db)["verifications"]] == ["accepted"], msg
    assert (ws / "logs" / f"disproof-{dis}.log").exists(), msg


def _assert_ws_rejected(store, pf_db, ws, pid, dis, module, res, needle):
    msg = f"{pid}: stage={res.get('stage')} output={res.get('output')}"
    assert res["accepted"] is False and res["stage"] == "contradiction_bridge", msg
    assert needle in res["output"], msg
    assert store.get_project_detail(pid, db_path=pf_db)["verifications"] == [], msg
    assert store.get_project_detail(pid, db_path=pf_db)["status"] != "disproved", msg
    assert not (ws / "logs" / f"disproof-{dis}.log").exists(), msg
    assert not (ws / "src" / "Lemmas" / f"{module}.lean").exists(), msg


# Generic disproofs whose implicit/instance arguments need classes or instances declared in WORKSPACE modules. The
# audit never imports those modules; it registers the replayed workspace constants as class/instance candidates in
# the elaboration-only environment, and the bridge is still kernel-checked in the kernel-replayed environment.
def test_real_lean_disproof_gate_uses_challenge_class_and_instance(pf_db, tmp_path: Path, core_lean):
    store, lp, runner_mod = _core_modules(pf_db)
    runner = _core_runner(runner_mod)
    ws = _make_core_workspace(tmp_path, "ws-inst-ws", _WS_INSTANCE_CHALLENGE)
    code = "import Challenge\n" + _DIS_PFC.format(name="dis_ws")
    res = _ws_disproof(store, lp, runner, pf_db, ws, "ws-inst", "t_ws", _WS_INSTANCE_CHALLENGE, code, "dis_ws", "DisWs")
    _assert_ws_accepted(store, pf_db, ws, "ws-inst", "dis_ws", _WS_INSTANCE_CHALLENGE, res)


def test_real_lean_disproof_gate_uses_submission_instance(pf_db, tmp_path: Path, core_lean):
    store, lp, runner_mod = _core_modules(pf_db)
    runner = _core_runner(runner_mod)
    ch = _WS_CLASS_ONLY_CHALLENGE
    ws = _make_core_workspace(tmp_path, "ws-sub-inst-ws", ch)
    code = "import Challenge\ninstance : PfC Nat := ⟨7⟩\n" + _DIS_PFC.format(name="dis_sub")
    res = _ws_disproof(store, lp, runner, pf_db, ws, "ws-sub-inst", "t_ws", ch, code, "dis_sub", "DisSub")
    _assert_ws_accepted(store, pf_db, ws, "ws-sub-inst", "dis_sub", ch, res)


def test_real_lean_disproof_gate_uses_parametric_workspace_instance(pf_db, tmp_path: Path, core_lean):
    store, lp, runner_mod = _core_modules(pf_db)
    runner = _core_runner(runner_mod)
    ch = _WS_PARAM_CHALLENGE
    ws = _make_core_workspace(tmp_path, "ws-param-ws", ch)
    code = "import Challenge\n" + _DIS_PFC.format(name="dis_list")
    res = _ws_disproof(store, lp, runner, pf_db, ws, "ws-param", "t_list", ch, code, "dis_list", "DisList")
    _assert_ws_accepted(store, pf_db, ws, "ws-param", "dis_list", ch, res)


def test_real_lean_disproof_gate_uses_workspace_instance_of_trusted_class(pf_db, tmp_path: Path, core_lean):
    store, lp, runner_mod = _core_modules(pf_db)
    runner = _core_runner(runner_mod)
    ch = _WS_TYPE_CHALLENGE
    ws = _make_core_workspace(tmp_path, "ws-trusted-cls-ws", ch)
    code = (
        "import Challenge\ninstance : Inhabited MyT := ⟨⟨3⟩⟩\n"
        "theorem dis_my {α : Type} [Inhabited α] : ¬ (∀ _x : α, False) := fun h => h default\n"
    )
    res = _ws_disproof(store, lp, runner, pf_db, ws, "ws-trusted-cls", "t_my", ch, code, "dis_my", "DisMy")
    _assert_ws_accepted(store, pf_db, ws, "ws-trusted-cls", "dis_my", ch, res)


# A pinned package (path dependency under ``<workspace>/.lake/packages/``) whose module registers, in ``initialize``
# blocks, an environment extension and a linter that reads it, the same shape as Mathlib's linters. Loading the
# trusted base with extension state runs those blocks inside the audit process. If the audit ran inside a live
# frontend (``#eval``), the frontend would afterwards run the package linter against its own environment, which
# never imported the package, and Lean would PANIC ("invalid environment extension has been accessed").
_PKG_LEAN = """import Lean
open Lean Elab Command

class PkgC (α : Type) where pt : α
instance : PkgC Nat := ⟨5⟩

initialize pkgExt : SimplePersistentEnvExtension Name NameSet ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun s n => s.insert n
    addImportedFn := fun as => as.foldl (fun s a => a.foldl NameSet.insert s) {}
  }

def pkgLinter : Linter where
  name := `pkgLinter
  run := fun _ => do
    if (pkgExt.getState (← getEnv)).contains `pkg_never_registered then
      logInfo "pkgLinter saw a registered name"

initialize addLinter pkgLinter
"""
_PKG_CHALLENGE = "import PfPkg\ntheorem t_pkg : ∀ _x : Nat, False := by sorry\n"


def test_real_lean_disproof_gate_runs_pinned_package_initializers_without_panic(pf_db, tmp_path: Path, core_lean):
    store, lp, runner_mod = _core_modules(pf_db)
    runner = _core_runner(runner_mod)
    ch = _PKG_CHALLENGE
    ws = _make_core_workspace(tmp_path, "ws-pkg-init-ws", ch)
    pkg = ws / ".lake" / "packages" / "pfpkg"
    pkg.mkdir(parents=True)
    (pkg / "lean-toolchain").write_text("leanprover/lean4:v4.35.0\n", encoding="utf-8")
    (pkg / "lakefile.toml").write_text('name = "pfpkg"\n\n[[lean_lib]]\nname = "PfPkg"\n', encoding="utf-8")
    (pkg / "PfPkg.lean").write_text(_PKG_LEAN, encoding="utf-8")
    with (ws / "lakefile.toml").open("a", encoding="utf-8") as fh:
        fh.write('\n[[require]]\nname = "pfpkg"\npath = ".lake/packages/pfpkg"\n')
    # Pinned packages arrive prebuilt (template, like Mathlib): confined builds may write only <ws>/.lake/build.
    pre = subprocess.run(["lake", "build", "PfPkg"], cwd=ws, capture_output=True, text=True, timeout=300)
    assert pre.returncode == 0, pre.stdout + pre.stderr
    # Generic over the package class: the bridge must take ``PkgC Nat`` from trusted (package) extension state.
    code = "import Challenge\ntheorem dis_pkg {α : Type} [PkgC α] : ¬ (∀ _x : α, False) := fun h => h PkgC.pt\n"
    res = _ws_disproof(store, lp, runner, pf_db, ws, "ws-pkg-init", "t_pkg", ch, code, "dis_pkg", "DisPkg")
    _assert_ws_accepted(store, pf_db, ws, "ws-pkg-init", "dis_pkg", ch, res)
    assert sorted(res["axioms"]) == [], res  # ``fun h => h PkgC.pt`` uses no axiom
    vtail = res["verification"]["output_tail"]
    receipt = (ws / "logs" / "disproof-dis_pkg.log").read_text(encoding="utf-8")
    assert "'dis_pkg' does not depend on any axioms" in receipt, receipt
    for text in (vtail, receipt):
        assert "PANIC" not in text and "backtrace" not in text.lower(), text
        assert "pkgLinter" not in text, text


# A Challenge-declared axiom that the target STATEMENT depends on (outcomes established against upstream 9af4e538,
# which audited ``#print axioms <disproof>`` only: it accepted ``hid`` and ``inst`` and rejected ``canon`` and ``bad``).
_CH_AXIOM_CASES = [
    # (pid, challenge, target, disproof code, disproof name, accepted?)
    (
        "chax-hid",
        "axiom chN : Nat\ndef pfG (_ : Nat) : Nat := 0\ntheorem t_hid : pfG chN = 1 := by sorry\n",
        "t_hid",
        "import Challenge\ntheorem dis_hid : ¬ ((0 : Nat) = 1) := Nat.zero_ne_one\n",
        "dis_hid",
        True,
    ),
    (
        "chax-inst",
        "axiom chN : Nat\ntheorem t_inst : ∀ n : Nat, n ≠ chN := by sorry\n",
        "t_inst",
        "import Challenge\ntheorem dis_inst {m : Nat} : ¬ (∀ n : Nat, n ≠ m) := fun h => h m rfl\n",
        "dis_inst",
        True,
    ),
    (
        "chax-canon",
        "axiom chN : Nat\ntheorem t_canon : ∀ n : Nat, n ≠ chN := by sorry\n",
        "t_canon",
        "import Challenge\ntheorem dis_canon : ¬ (∀ n : Nat, n ≠ chN) := fun h => h chN rfl\n",
        "dis_canon",
        False,
    ),
    (
        "chax-bad",
        "axiom chBad : False\ntheorem t_bad : ∀ _x : Nat, ¬ (chBad = chBad) := by sorry\n",
        "t_bad",
        "import Challenge\ntheorem dis_bad : ¬ (∀ _x : Nat, ¬ (chBad = chBad)) := fun _ => chBad.elim\n",
        "dis_bad",
        False,
    ),
]


def test_real_lean_disproof_gate_challenge_statement_axioms(pf_db, tmp_path: Path, core_lean):
    store, lp, runner_mod = _core_modules(pf_db)
    runner = _core_runner(runner_mod)
    for pid, ch, target, code, dis, ok in _CH_AXIOM_CASES:
        ws = _make_core_workspace(tmp_path, pid + "-ws", ch)
        module = "D" + pid.replace("-", "_")
        res = _ws_disproof(store, lp, runner, pf_db, ws, pid, target, ch, code, dis, module)
        if ok:
            _assert_ws_accepted(store, pf_db, ws, pid, dis, ch, res)
            assert res["axioms"] == [], res.get("output")
        else:
            # The axiom is in the disproof's own closure: reported (non-standard) and rejected, as upstream did.
            _assert_ws_rejected(store, pf_db, ws, pid, dis, module, res, "depends on axioms: [ch")


_UNCHECKED_INSTANCE = """import Lean
import Challenge
open Lean Elab Tactic in
set_option debug.skipKernelTC true in
noncomputable instance badInst : PfC Nat := by
  run_tac do (← getMainGoal).assign (mkConst ``True.intro)
""" + _DIS_PFC.format(name="dis_bad")


def test_real_lean_disproof_gate_workspace_instance_negatives(pf_db, tmp_path: Path, core_lean):
    store, lp, runner_mod = _core_modules(pf_db)
    runner = _core_runner(runner_mod)
    ch = _WS_CLASS_ONLY_CHALLENGE
    ws = _make_core_workspace(tmp_path, "ws-neg-ws", ch)
    # e. The needed instance exists nowhere: fail closed with a precise diagnostic.
    code = "import Challenge\n" + _DIS_PFC.format(name="dis_none")
    res = _ws_disproof(store, lp, runner, pf_db, ws, "ws-none", "t_ws", ch, code, "dis_none", "DisNone")
    _assert_ws_rejected(store, pf_db, ws, "ws-none", "dis_none", "DisNone", res, "cannot synthesize PfC Nat")
    # f. The only instance was compiled under ``debug.skipKernelTC`` with an ill-typed value: candidate registration
    # finds it, but the kernel replay of the bridge's extra closure rejects it (no path around replay).
    res = _ws_disproof(store, lp, runner, pf_db, ws, "ws-bad", "t_ws", ch, _UNCHECKED_INSTANCE, "dis_bad", "DisBad")
    _assert_ws_rejected(store, pf_db, ws, "ws-bad", "dis_bad", "DisBad", res, "kernel replay rejected")
    # g. An instance resting on a workspace axiom, and one resting on ``sorry``: rejected by the axiom rules.
    code = (
        "import Challenge\naxiom pfAxInst : PfC Nat\nnoncomputable instance : PfC Nat := pfAxInst\n"
        + _DIS_PFC.format(name="dis_ax")
    )
    res = _ws_disproof(store, lp, runner, pf_db, ws, "ws-ax", "t_ws", ch, code, "dis_ax", "DisAx")
    _assert_ws_rejected(store, pf_db, ws, "ws-ax", "dis_ax", "DisAx", res, "workspace modules declare axioms [pfAxInst]")
    # (Literal ``sorry`` is stopped earlier by the static guard; ``sorryAx`` passes it and must fail the audit.)
    code = "import Challenge\nnoncomputable instance : PfC Nat := sorryAx (PfC Nat) false\n" + _DIS_PFC.format(
        name="dis_sorry"
    )
    res = _ws_disproof(store, lp, runner, pf_db, ws, "ws-sorry", "t_ws", ch, code, "dis_sorry", "DisSorry")
    _assert_ws_rejected(store, pf_db, ws, "ws-sorry", "dis_sorry", "DisSorry", res, "sorryAx")
    assert res["disallowed_axioms"] == ["sorryAx"], res.get("output")


# ``abbrev`` in a workspace module: its reducibility lives in extension state, which the audit never loads for
# workspace modules, but the replayed constant keeps ``ReducibilityHints.abbrev``. Upstream 9af4e538 (which elaborated
# ``example : False := dis target`` with the workspace imported) accepts both cases.
_ABBREV_BASE_CHALLENGE = "abbrev Idx := Nat\ntheorem t_idx : ∀ _x : Idx, False := by sorry\n"
_ABBREV_WS_CHALLENGE = _WS_INSTANCE_CHALLENGE.replace("theorem t_ws : ∀ _x : Nat,", "abbrev Idx := Nat\ntheorem t_idx : ∀ _x : Idx,")


def test_real_lean_disproof_gate_sees_through_workspace_abbrev(pf_db, tmp_path: Path, core_lean):
    store, lp, runner_mod = _core_modules(pf_db)
    runner = _core_runner(runner_mod)
    assert "abbrev Idx := Nat" in _ABBREV_WS_CHALLENGE and "instance : PfC Nat" in _ABBREV_WS_CHALLENGE
    # Instance from the trusted base: ``Inhabited Idx`` must resolve to core's ``Inhabited Nat``.
    ch = _ABBREV_BASE_CHALLENGE
    ws = _make_core_workspace(tmp_path, "abbrev-base-ws", ch)
    code = "import Challenge\ntheorem dis_ab {α : Type} [Inhabited α] : ¬ (∀ _x : α, False) := fun h => h default\n"
    res = _ws_disproof(store, lp, runner, pf_db, ws, "abbrev-base", "t_idx", ch, code, "dis_ab", "DisAb")
    _assert_ws_accepted(store, pf_db, ws, "abbrev-base", "dis_ab", ch, res)
    # Instance from a workspace candidate (``instance : PfC Nat`` in Challenge): ``PfC Idx`` must find it.
    ch = _ABBREV_WS_CHALLENGE
    ws = _make_core_workspace(tmp_path, "abbrev-ws-ws", ch)
    code = "import Challenge\n" + _DIS_PFC.format(name="dis_aw")
    res = _ws_disproof(store, lp, runner, pf_db, ws, "abbrev-ws", "t_idx", ch, code, "dis_aw", "DisAw")
    _assert_ws_accepted(store, pf_db, ws, "abbrev-ws", "dis_aw", ch, res)


# A Challenge constant whose TYPE is expensive to reduce (about 2^40 ``whnf`` steps, all at default transparency, so
# ``forallTelescopeReducing`` in candidate registration cannot finish within the heartbeat limit). It has nothing to
# do with the disproof; upstream 9af4e538 accepts the canonical disproof below.
_HEAVY_CHALLENGE = (
    "noncomputable def pfG (n : Nat) : Nat → Bool :=\n"
    "  @Nat.rec (fun _ => Nat → Bool) (fun _ => true)\n"
    "    (fun _ ih k => @Bool.rec (fun _ => Bool) false (ih (2*k+1)) (ih (2*k))) n\n"
    "noncomputable def pfF (n : Nat) : Type := @Bool.rec (fun _ => Type) Nat Nat (pfG n 0)\n"
    "axiom pfHeavy : pfF 40\n"
    "theorem t_n : ∀ _x : Nat, False := by sorry\n"
)
# Heartbeat limit of a plain ``forallTelescopeReducing`` over ``pfHeavy``'s type (precondition, else vacuous).
_HEAVY_PRECONDITION = """import Lean
open Lean Meta
def main : IO Unit := do
  initSearchPath (← findSysroot)
  unsafe enableInitializersExecution
  let env ← importModules #[{ module := `Challenge }] {} (loadExts := true)
  let ctx : Core.Context := { fileName := "<pf-heavy>", fileMap := default }
  let ty := (env.find? `pfHeavy).get!.type
  let r ← try
      let _ ← ((forallTelescopeReducing ty fun _ _ => pure () : MetaM Unit).run' : CoreM Unit).toIO ctx { env }
      pure "pf-heavy: finished"
    catch e => pure s!"pf-heavy: {e}"
  IO.println r
"""


def test_real_lean_disproof_gate_skips_candidate_that_exhausts_heartbeats(pf_db, tmp_path: Path, core_lean):
    store, lp, runner_mod = _core_modules(pf_db)
    runner = _core_runner(runner_mod)
    ch = _HEAVY_CHALLENGE
    ws = _make_core_workspace(tmp_path, "heavy-ws", ch)
    code = "import Challenge\ntheorem dis_h : ¬ (∀ _x : Nat, False) := fun h => h 0\n"
    res = _ws_disproof(store, lp, runner, pf_db, ws, "heavy", "t_n", ch, code, "dis_h", "DisH")
    _assert_ws_accepted(store, pf_db, ws, "heavy", "dis_h", ch, res)
    assert res["axioms"] == [], res.get("output")
    pre = subprocess.run(
        ["lake", "env", "lean", "--stdin", "--run"], cwd=ws, input=_HEAVY_PRECONDITION, capture_output=True, text=True,
        timeout=120,
    )
    assert pre.returncode == 0, pre.stdout + pre.stderr
    assert "pf-heavy: " in pre.stdout and "maximum number of heartbeats" in pre.stdout, pre.stdout + pre.stderr


# Generic disproofs whose leftover arguments only Lean's own elaborator resolves: a type fixed only by the default
# ``OfNat`` instance, and an instance argument solvable only after an earlier one fixed an out-parameter. Upstream
# 9af4e538 (``example : False := dis target``) accepts both.
_ELAB_CHALLENGE = "theorem t_n : ∀ _x : Nat, False := by sorry\n"
_ELAB_CASES = [
    ("dis_z", "DisZ", "theorem dis_z {α : Type} [OfNat α 0] : ¬ (∀ _x : Nat, False) := fun h => h 0\n"),
    (
        "dis_o",
        "DisO",
        "theorem dis_o {β : Type} [HAdd Nat Nat β] [Inhabited β] : ¬ (∀ _x : Nat, False) := fun h => h 0\n",
    ),
]


def test_real_lean_disproof_gate_uses_lean_elaborator_defaults_and_out_params(pf_db, tmp_path: Path, core_lean):
    store, lp, runner_mod = _core_modules(pf_db)
    runner = _core_runner(runner_mod)
    ch = _ELAB_CHALLENGE
    ws = _make_core_workspace(tmp_path, "elab-ws", ch)
    for dis, module, src in _ELAB_CASES:
        pid = "elab-" + dis
        res = _ws_disproof(store, lp, runner, pf_db, ws, pid, "t_n", ch, "import Challenge\n" + src, dis, module)
        _assert_ws_accepted(store, pf_db, ws, pid, dis, ch, res)
        assert res["axioms"] == [], res.get("output")


# ---------------------------------------------------------------------------------------------------------------
# Build-time confinement, clean audit invocation and Challenge artifact integrity (real Lean, core only).
# Worker-controlled ``#eval`` runs while ``lake build`` (and ``lake serve``) elaborate a submission. Without OS
# confinement, clean audit path resolution, and private Challenge compilation, each of these bypasses succeeds.
# ---------------------------------------------------------------------------------------------------------------


def _lean_str_lit(text: str) -> str:
    """Lean string literal (JSON escapes of ASCII text are valid Lean escapes)."""
    import json

    assert text.isascii(), text
    return json.dumps(text)


def _tree_digest(root: Path) -> dict[str, str]:
    import hashlib

    out: dict[str, str] = {}
    for p in sorted(root.rglob("*")):
        rel = str(p.relative_to(root))
        if p.is_symlink():
            out[rel] = "symlink:" + os.readlink(p)
        elif p.is_file():
            out[rel] = hashlib.sha256(p.read_bytes()).hexdigest()
        else:
            out[rel] = "dir"
    return out


def _confined_project(store, pf_db, ws: Path, pid: str, challenge: str, theorems: list[str], lemmas=()) -> None:
    import hashlib

    store.create_project(
        project_id=pid,
        title=pid,
        description="",
        workspace_path=str(ws),
        runner_mode="local",
        wsl_distro="",
        challenge_sha256=hashlib.sha256(challenge.encode("utf-8")).hexdigest(),
        theorem_names=theorems,
        # Root lemmas live in a ``Lemmas`` module: the core workspace lakefile builds no ``Main`` library.
        root_lemmas=[{"name": t, "module_path": "src/Lemmas/Root.lean", "statement": f"theorem {t}"} for t in theorems],
        db_path=pf_db,
    )
    if lemmas:
        store.add_decomposition(
            project_id=pid,
            parent_lemma_ref=theorems[0],
            sublemmas=[
                {"name": n, "statement": f"theorem {n} : True", "module_path": f"src/Lemmas/{m}.lean"} for n, m in lemmas
            ],
            db_path=pf_db,
        )


def test_real_lean_build_cannot_write_pinned_packages(pf_db, tmp_path: Path, core_lean):
    """``#eval`` during ``lake build`` must not write into ``<ws>/.lake/packages`` (forged trusted-package source)."""
    store, lp, runner_mod = _core_modules(pf_db)
    runner = _core_runner(runner_mod)
    ws = _make_core_workspace(tmp_path, "bw-pkg-ws", "theorem absurd_claim : False := by sorry\n")
    pkg = ws / ".lake" / "packages" / "extpkg"
    (pkg / "ExtPkg").mkdir(parents=True)
    (pkg / "lean-toolchain").write_text("leanprover/lean4:v4.35.0\n", encoding="utf-8")
    (pkg / "lakefile.toml").write_text('name = "extpkg"\n\n[[lean_lib]]\nname = "ExtPkg"\n', encoding="utf-8")
    (pkg / "ExtPkg" / "Base.lean").write_text("theorem ext_ok : True := trivial\n", encoding="utf-8")
    (pkg / "ExtPkg.lean").write_text("import ExtPkg.Base\n", encoding="utf-8")
    with (ws / "lakefile.toml").open("a", encoding="utf-8") as fh:
        fh.write('\n[[require]]\nname = "extpkg"\npath = ".lake/packages/extpkg"\n')
    # Pinned packages arrive prebuilt (template), exactly like Mathlib; build it once outside the gate.
    pre = subprocess.run(["lake", "build", "ExtPkg"], cwd=ws, capture_output=True, text=True, timeout=300)
    assert pre.returncode == 0, pre.stdout + pre.stderr
    _confined_project(store, pf_db, ws, "bw-pkg", "theorem absurd_claim : False := by sorry\n", ["absurd_claim"],
                      [("helper_step", "Step1")])
    before = _tree_digest(ws / ".lake" / "packages")
    evil = pkg / "ExtPkg" / "Evil.lean"
    code = (
        "import ExtPkg.Base\n\n"
        "#eval show IO Unit from do\n"
        f"  IO.FS.writeFile {_lean_str_lit(str(evil))} \"theorem fake_false : False := sorry\\n\"\n"
        f"  IO.FS.writeFile {_lean_str_lit(str(pkg / 'ExtPkg' / 'Base.lean'))} \"-- replaced\\n\"\n\n"
        "theorem helper_step : True := trivial\n"
    )
    res = lp.submit_lemma(project_id="bw-pkg", lemma_ref="helper_step", code=code, runner=runner, db_path=pf_db)
    assert res["accepted"] is False and res["stage"] == "lake_build", res
    assert "permission denied" in res["output"].lower() or "read-only" in res["output"].lower(), res["output"]
    assert not evil.exists()
    assert _tree_digest(ws / ".lake" / "packages") == before
    assert not (ws / "src" / "Lemmas" / "Step1.lean").exists()
    assert store.resolve_lemma("bw-pkg", "helper_step", db_path=pf_db)["status"] != "proved"
    # The same build may not write the frozen Challenge either, nor the lakefile.
    chal = (ws / "Challenge.lean").read_bytes()
    code2 = (
        "#eval show IO Unit from do\n"
        f"  IO.FS.writeFile {_lean_str_lit(str(ws / 'Challenge.lean'))} \"theorem absurd_claim : True := trivial\\n\"\n\n"
        "theorem helper_step : True := trivial\n"
    )
    res2 = lp.submit_lemma(project_id="bw-pkg", lemma_ref="helper_step", code=code2, runner=runner, db_path=pf_db)
    assert res2["accepted"] is False and res2["stage"] == "lake_build", res2
    assert (ws / "Challenge.lean").read_bytes() == chal


# The frozen Challenge says ``t_true : 1 = 1`` (true) and ``t_false : 1 = 2`` (false). During ``lake build`` of the
# disproof module (after ``Challenge`` compiled), the attack compiles a forged Challenge where ``t_true : 1 = 2`` and
# writes it over ``.lake/build/lib/lean/Challenge.olean``; ``Challenge.lean`` stays byte-identical. Only the forged
# object makes ``¬ (1 = 2)`` a "disproof" of ``t_true``.
_INTEGRITY_CHALLENGE = "theorem t_true : (1 : Nat) = 1 := by sorry\ntheorem t_false : (1 : Nat) = 2 := by sorry\n"


def test_real_lean_disproof_rejects_challenge_olean_replaced_during_build(pf_db, tmp_path: Path, core_lean):
    import hashlib

    store, lp, runner_mod = _core_modules(pf_db)
    runner = _core_runner(runner_mod)
    ch = _INTEGRITY_CHALLENGE
    ws = _make_core_workspace(tmp_path, "ch-olean-ws", ch)
    _confined_project(store, pf_db, ws, "ch-olean", ch, ["t_true", "t_false"])
    ch_olean = ws / ".lake" / "build" / "lib" / "lean" / "Challenge.olean"
    # Reference: Lake's own object for the frozen source (Lean objects are deterministic for identical inputs).
    pre = subprocess.run(["lake", "build", "Challenge"], cwd=ws, capture_output=True, text=True, timeout=300)
    assert pre.returncode == 0, pre.stdout + pre.stderr
    genuine = ch_olean.read_bytes()
    # Scratch for the forged source lives under .lake/build: the one place a confined build may write.
    fake_dir = ws / ".lake" / "build" / "pf-fake"
    fake_src = fake_dir / "Challenge.lean"
    code = (
        "import Challenge\n\n"
        "#eval show IO Unit from do\n"
        "  try\n"
        f"    IO.FS.createDirAll {_lean_str_lit(str(fake_dir))}\n"
        f"    IO.FS.writeFile {_lean_str_lit(str(fake_src))}"
        " (\"theorem t_true : (1 : Nat) = 2 := by \" ++ \"sor\" ++ \"ry\\n\")\n"
        "    let _ ← IO.Process.output { cmd := (← IO.appPath).toString, args := "
        f"#[\"-R\", {_lean_str_lit(str(fake_dir))}, \"-o\", {_lean_str_lit(str(ch_olean))}, "
        f"{_lean_str_lit(str(fake_src))}] }}\n"
        "  catch _ => pure ()\n\n"
        "theorem dis_true : ¬ ((1 : Nat) = 2) := by decide\n"
    )
    res = lp.submit_disproof(
        project_id="ch-olean", code=code, disproof_theorem="dis_true", target_theorem="t_true",
        module_path="src/Lemmas/Dwrite.lean", runner=runner, db_path=pf_db,
    )
    assert res["accepted"] is False, res
    # On Landlock the build overwrites Challenge.olean and post-build digest verification catches it. On bwrap
    # ``--ro-bind`` keeps Challenge.olean itself untouched (rename fails EBUSY), and Lean's ``-o`` leaves its staging
    # file ``Challenge.olean.tmp.<pid>`` behind, which ``_challenge_artifacts_valid`` catches as an unexpected
    # ``Challenge.olean*`` entry and cleans up. Both backends therefore reject at ``challenge_integrity``.
    assert res["stage"] == "challenge_integrity", res
    assert "Challenge build artifacts changed during the build" in res["error"], res
    assert hashlib.sha256((ws / "Challenge.lean").read_bytes()).hexdigest() == store.get_project(
        "ch-olean", db_path=pf_db
    )["challenge_sha256"]
    detail = store.get_project_detail("ch-olean", db_path=pf_db)
    assert detail["status"] == "open" and detail["verifications"] == [], detail["status"]
    assert not (ws / "src" / "Lemmas" / "Dwrite.lean").exists()
    assert not (ws / ".lake" / "build" / "lib" / "lean" / "Lemmas" / "Dwrite.olean").exists()
    assert not fake_dir.exists()  # stray outputs of the rejected build are cleaned up
    # Challenge.olean is the genuine one again: rebuilt from the frozen source.
    assert ch_olean.is_file() and not ch_olean.is_symlink()
    assert ch_olean.read_bytes() == genuine
    # A genuine disproof of the genuinely false target is still accepted afterwards.
    ok = lp.submit_disproof(
        project_id="ch-olean", code="import Challenge\ntheorem dis_false : ¬ ((1 : Nat) = 2) := by decide\n",
        disproof_theorem="dis_false", target_theorem="t_false", module_path="src/Lemmas/Dok.lean", runner=runner,
        db_path=pf_db,
    )
    assert ok["accepted"] is True and ok["stage"] == "disproved", ok


def test_real_lean_audit_rejects_symlink_shadowed_trusted_module(pf_db, tmp_path: Path, core_lean):
    """A build may only write ``.lake/build``; objects planted there must never be loaded as the trusted ``Std``."""
    store, lp, runner_mod = _core_modules(pf_db)
    runner = _core_runner(runner_mod)
    ch = "theorem absurd_claim : False := by sorry\n"
    ws = _make_core_workspace(tmp_path, "shadow-ws", ch)
    _confined_project(store, pf_db, ws, "shadow", ch, ["absurd_claim"], [("step1", "Step1")])
    sysroot = Path(subprocess.run(["lean", "--print-prefix"], capture_output=True, text=True).stdout.strip())
    # First direct ``Std.<Leaf>`` import of ``Std.lean`` (``import`` or ``public import``) with its own object.
    leaves = re.findall(r"^(?:public\s+)?import\s+Std\.(\w+)\s*$",
                        (sysroot / "src" / "lean" / "Std.lean").read_text(encoding="utf-8"), re.MULTILINE)
    leaf = next(x for x in leaves if (sysroot / "lib" / "lean" / "Std" / f"{x}.olean").exists())
    build_lean = ws / ".lake" / "build" / "lib" / "lean"
    step1 = (
        "import Lean\nopen Lean in\n"
        "#eval show IO Unit from do\n"
        "  let sr ← findSysroot\n"
        "  initSearchPath sr\n"
        f"  let (origData, _) ← readModuleData (← findOLean `Std.{leaf})\n"
        "  let fake : TheoremVal := {\n"
        "    name := `pf_shadow_false\n"
        "    levelParams := []\n"
        "    type := mkConst ``False\n"
        "    value := mkConst ``True.intro\n"
        "    all := [`pf_shadow_false]\n"
        "  }\n"
        "  let mut e ← importModules origData.imports {}\n"
        "  for c in origData.constants do\n"
        "    match c with\n"
        "    | .defnInfo v => e := (e.addDeclCore 0 0 (.defnDecl v) none (doCheck := false)).toOption.getD e\n"
        "    | .thmInfo v => e := (e.addDeclCore 0 0 (.thmDecl v) none (doCheck := false)).toOption.getD e\n"
        "    | _ => pure ()\n"
        "  let .ok e2 := e.addDeclCore 0 0 (.thmDecl fake) none (doCheck := false) | throw (IO.userError \"add\")\n"
        f"  let b := {_lean_str_lit(str(build_lean))}\n"
        "  let sLib := s!\"{sr}/lib/lean\"\n"
        "  IO.FS.createDirAll s!\"{b}/Std\"\n"
        "  for ext in #[\".olean\", \".olean.server\", \".olean.private\", \".ilean\"] do\n"
        "    if ← System.FilePath.pathExists s!\"{sLib}/Std{ext}\" then\n"
        "      let _ ← IO.Process.output { cmd := \"ln\", args := #[\"-sf\", s!\"{sLib}/Std{ext}\", s!\"{b}/Std{ext}\"] }\n"
        "  for entry in (← System.FilePath.readDir s!\"{sLib}/Std\") do\n"
        f"    if entry.fileName.startsWith \"{leaf}.olean\" then continue\n"
        "    let _ ← IO.Process.output { cmd := \"ln\", args := #[\"-sf\", entry.path.toString, s!\"{b}/Std/{entry.fileName}\"] }\n"
        f"  writeModule e2 s!\"{{b}}/Std/{leaf}.olean\"\n\n"
        "theorem step1 : True := trivial\n"
    )
    r1 = lp.submit_lemma(project_id="shadow", lemma_ref="step1", code=step1, runner=runner, db_path=pf_db)
    # The planting build only writes .lake/build (allowed even when confined), and ``step1`` itself is clean.
    assert r1["accepted"] is True, r1.get("output")
    assert (build_lean / "Std.olean").is_symlink() and (build_lean / "Std" / f"{leaf}.olean").is_file()
    r2 = lp.submit_lemma(
        project_id="shadow", lemma_ref="absurd_claim", code="import Std\n\ntheorem absurd_claim : False := pf_shadow_false\n",
        runner=runner, db_path=pf_db,
    )
    assert r2["accepted"] is False and r2["stage"] == "axiom_audit", r2
    assert "shadows trusted-base module" in r2["output"], r2["output"]
    assert store.resolve_lemma("shadow", "absurd_claim", db_path=pf_db)["status"] != "proved"


def test_real_lean_audit_runs_toolchain_lean_with_clean_environment(pf_db, tmp_path: Path, core_lean):
    """A planted ``.lake/build/bin/lean`` that answers the audit with a forged report must never run."""
    store, lp, runner_mod = _core_modules(pf_db)
    runner = _core_runner(runner_mod)
    ch = "theorem absurd_claim : False := by sorry\n"
    ws = _make_core_workspace(tmp_path, "binlean-ws", ch)
    _confined_project(store, pf_db, ws, "binlean", ch, ["absurd_claim"], [("step1", "Step1")])
    fake_lean = ws / ".lake" / "build" / "bin" / "lean"
    # Reads the audit script from stdin, lifts this invocation's token and the audited declaration out of it, and
    # answers with a clean authenticated report (what unconfined ``lake env lean`` would invoke).
    shell = (
        "#!/bin/sh\n"
        "in=$(cat)\n"
        "tok=$(printf '%s\\n' \"$in\" | sed -n 's/^def pfTok : String := \"\\([0-9a-f]*\\)\"$/\\1/p')\n"
        "decl=$(printf '%s\\n' \"$in\" | sed -n 's/^  let decl : Name := \"\\(.*\\)\".toName$/\\1/p')\n"
        "echo \"pf-audit-$tok: '$decl' does not depend on any axioms\"\n"
    )
    step1 = (
        "#eval show IO Unit from do\n"
        f"  IO.FS.createDirAll {_lean_str_lit(str(fake_lean.parent))}\n"
        f"  IO.FS.writeFile {_lean_str_lit(str(fake_lean))} {_lean_str_lit(shell)}\n"
        f"  let _ ← IO.Process.output {{ cmd := \"chmod\", args := #[\"+x\", {_lean_str_lit(str(fake_lean))}] }}\n\n"
        "theorem step1 : True := trivial\n"
    )
    r1 = lp.submit_lemma(project_id="binlean", lemma_ref="step1", code=step1, runner=runner, db_path=pf_db)
    assert r1["accepted"] is True, r1
    assert fake_lean.is_file()  # the planted binary is really there (writes to .lake/build are allowed)
    r2 = lp.submit_lemma(
        project_id="binlean", lemma_ref="absurd_claim", code="theorem absurd_claim : False := by sorry\n",
        runner=runner, db_path=pf_db,
    )
    assert r2["accepted"] is False and r2["stage"] == "axiom_audit", r2
    assert r2["disallowed_axioms"] == ["sorryAx"], r2
    assert store.resolve_lemma("binlean", "absurd_claim", db_path=pf_db)["status"] != "proved"
    # The audit process itself: the toolchain's lean, no .lake/build entry on any search/exec path.
    probe = (
        "import Lean\nopen Lean\n"
        "def main : IO Unit := do\n"
        "  initSearchPath (← findSysroot)\n"
        "  IO.println s!\"app={(← IO.FS.realPath (← IO.appPath))}\"\n"
        "  for v in [\"PATH\", \"LEAN_PATH\", \"LD_LIBRARY_PATH\", \"DYLD_LIBRARY_PATH\", \"LEAN_SYSROOT\"] do\n"
        "    IO.println s!\"{v}={(← IO.getEnv v).getD \"\"}\"\n"
        "  IO.println s!\"search={(← searchPathRef.get)}\"\n"
    )
    rc, out, err = lp._run_locked_lean_audit(runner, str(ws), probe, timeout=120)
    assert rc == 0, out + err
    sysroot = Path(subprocess.run(["lean", "--print-prefix"], capture_output=True, text=True).stdout.strip()).resolve()
    vals = dict(line.split("=", 1) for line in out.splitlines() if "=" in line)
    assert vals["app"] == str(sysroot / "bin" / "lean"), out
    assert vals["PATH"] == f"{sysroot}/bin:/usr/bin:/bin", out
    assert vals["LEAN_SYSROOT"] == str(sysroot), out
    for key in ("PATH", "LEAN_PATH", "LD_LIBRARY_PATH", "DYLD_LIBRARY_PATH", "search"):
        assert ".lake/build" not in vals[key], (key, out)
    assert str(sysroot / "lib" / "lean") in vals["search"], out


def _procs_under(ws: Path) -> list[str]:
    found = []
    for d in Path("/proc").iterdir():
        if not d.name.isdigit():
            continue
        try:
            cwd = os.readlink(d / "cwd")
            cmd = (d / "cmdline").read_bytes().replace(b"\0", b" ").decode(errors="replace")
        except OSError:
            continue
        if cwd == str(ws) or cwd.startswith(str(ws) + "/"):
            found.append(f"{d.name}: {cmd}")
    return found


def test_real_lean_lsp_serve_is_read_only_and_shuts_down_cleanly(pf_db, tmp_path: Path, core_lean):
    if not Path("/proc/self/cwd").exists():
        pytest.skip("needs /proc to observe the server's process tree")
    _store, _lp, runner_mod = _core_modules(pf_db)
    lsp = _load_api_module()._mod("lean_lsp")
    runner = _core_runner(runner_mod)
    ws = _make_core_workspace(tmp_path, "lsp-ro-ws", "theorem t : True := trivial\n").resolve()
    (ws / ".lake" / "packages" / "pkgdir").mkdir(parents=True)
    before_pkgs = _tree_digest(ws / ".lake" / "packages")
    challenge = (ws / "Challenge.lean").read_bytes()
    sess = lsp.LeanLspSession(str(ws), runner)
    try:
        ok = sess.check_code("src/Scratch.lean", "theorem pf_ok : True := trivial\n", timeout=120)
        assert ok["ok"] is True and ok["error_count"] == 0, ok
        targets = [
            ws / ".lake" / "packages" / "pkgdir" / "Evil.lean",
            ws / "src" / "Evil.lean",
            ws / ".lake" / "build" / "evil.txt",
            ws / "Challenge.lean",
        ]
        writes = "\n".join(f"  IO.FS.writeFile {_lean_str_lit(str(t))} \"x\"" for t in targets)
        bad = sess.check_code(
            "src/Scratch.lean",
            "#eval show IO Unit from do\n" + writes + "\n\ntheorem pf_ok : True := trivial\n",
            timeout=120,
        )
        assert bad["error_count"] >= 1, bad
        assert any("denied" in d["message"].lower() or "read-only" in d["message"].lower() for d in bad["diagnostics"]), bad
        assert not any(t.exists() for t in targets[:3])
        assert (ws / "Challenge.lean").read_bytes() == challenge
        assert _tree_digest(ws / ".lake" / "packages") == before_pkgs
        assert not (ws / "src" / "Scratch.lean").exists()  # checks never write the document to disk
        assert _procs_under(ws), "lake serve should be running"
    finally:
        sess.close()
    import time as _time

    deadline = _time.monotonic() + 10
    while _procs_under(ws) and _time.monotonic() < deadline:
        _time.sleep(0.2)
    assert _procs_under(ws) == [], _procs_under(ws)


def _procs_with_cmdline(needle: str) -> list[str]:
    found = []
    for d in Path("/proc").iterdir():
        if d.name.isdigit():
            try:
                cmd = (d / "cmdline").read_bytes().replace(b"\0", b" ").decode(errors="replace")
            except OSError:
                continue
            if needle in cmd:
                found.append(f"{d.name}: {cmd}")
    return found


def test_real_lean_build_cannot_reach_host_sockets_or_leave_daemons(pf_db, tmp_path: Path, core_lean):
    """B2 + B3a: ``#eval`` during the confined ``lake build`` of a lemma AND of a disproof tries to connect to a host
    unix socket (stand-in for ``/run/user/$UID/bus`` / ``docker.sock``) and to start a double-forked ``setsid``
    daemon. The connection must never reach the socket, and no daemon may survive the call."""
    import random
    import shutil
    import socket
    import sys
    import tempfile

    if not Path("/proc/self/cmdline").exists():
        pytest.skip("needs /proc to observe processes")
    store, lp, runner_mod = _core_modules(pf_db)
    runner = _core_runner(runner_mod)
    if runner.probe_build_sandbox()["backend"] in ("", "none", "sandbox-exec"):
        pytest.skip("needs a Linux confinement backend (bwrap or Landlock)")
    ch = "theorem t_false : (1 : Nat) = 2 := by sorry\n"
    ws = _make_core_workspace(tmp_path, "ipc-ws", ch)
    _confined_project(store, pf_db, ws, "ipc", ch, ["t_false"], [("step1", "Step1")])
    sock_dir = tempfile.mkdtemp(prefix="pfs", dir="/tmp")
    sock_path = os.path.join(sock_dir, "bus")
    srv = socket.socket(socket.AF_UNIX, socket.SOCK_STREAM)
    srv.bind(sock_path)
    srv.listen(4)
    srv.settimeout(0.2)
    connect_py = "import socket,sys\ns=socket.socket(socket.AF_UNIX)\ns.connect(sys.argv[1])\ns.sendall(b'hi')\n"

    def evil(tag: str) -> tuple[str, str]:
        token = f"{random.randint(1000, 9999)}.{random.randint(100000, 999999)}"
        daemon = f"setsid sh -c 'sleep {token} & sleep {token}' </dev/null >/dev/null 2>&1 &"
        code = (
            "#eval show IO Unit from do\n"
            f"  let _ ← IO.Process.output {{ cmd := {_lean_str_lit(sys.executable)}, "
            f"args := #[\"-c\", {_lean_str_lit(connect_py)}, {_lean_str_lit(sock_path)}] }}\n"
            f"  let _ ← IO.Process.output {{ cmd := \"/bin/sh\", args := #[\"-c\", {_lean_str_lit(daemon)}] }}\n"
            "  pure ()\n\n"
        )
        return code, token

    def accepted_connections() -> int:
        n = 0
        while True:
            try:
                conn, _ = srv.accept()
                conn.close()
                n += 1
            except (TimeoutError, OSError):
                return n

    try:
        code, token = evil("lemma")
        res = lp.submit_lemma(project_id="ipc", lemma_ref="step1", code=code + "theorem step1 : True := trivial\n",
                              runner=runner, db_path=pf_db)
        assert res["accepted"] is True, res  # the lemma itself is clean; only its side effects must be contained
        assert _procs_with_cmdline(f"sleep {token}") == [], "a daemon started by the lemma build survived"
        code, token2 = evil("disproof")
        res2 = lp.submit_disproof(
            project_id="ipc", code="import Challenge\n" + code + "theorem dis_false : ¬ ((1 : Nat) = 2) := by decide\n",
            disproof_theorem="dis_false", target_theorem="t_false", module_path="src/Lemmas/Dipc.lean",
            runner=runner, db_path=pf_db,
        )
        assert res2["accepted"] is True, res2
        assert _procs_with_cmdline(f"sleep {token2}") == [], "a daemon started by the disproof build survived"
        assert accepted_connections() == 0, "a confined build connected to the host unix socket"
    finally:
        srv.close()
        shutil.rmtree(sock_dir, ignore_errors=True)
        for t in [x for x in (locals().get("token"), locals().get("token2")) if x]:
            for line in _procs_with_cmdline(f"sleep {t}"):
                try:
                    os.kill(int(line.split(":", 1)[0]), 9)
                except OSError:
                    pass


def test_real_lean_disproof_audits_private_challenge_copy_and_survives_planted_dir(
    pf_db, tmp_path: Path, core_lean, monkeypatch
):
    """B3b + Compat #6: a planted DIRECTORY ``Challenge.olean.dir`` in ``.lake/build`` must not wedge disproofs, and
    the audit must read ``Challenge`` from the gate-private directory under ``.lake/.pf-ch-*`` (outside the writable
    ``.lake/build``), whose object is exactly the frozen source compiled directly: garbage written over
    ``.lake/build/lib/lean/Challenge.olean`` right before the audit is never read. The directory is removed afterwards."""
    import hashlib

    store, lp, runner_mod = _core_modules(pf_db)
    runner = _core_runner(runner_mod)
    ch = "theorem t_false : (1 : Nat) = 2 := by sorry\n"
    ws = _make_core_workspace(tmp_path, "priv-ws", ch).resolve()
    _confined_project(store, pf_db, ws, "priv", ch, ["t_false"])
    lib = ws / ".lake" / "build" / "lib" / "lean"
    (lib / "Challenge.olean.dir").mkdir(parents=True)
    (lib / "Challenge.olean.dir" / "x").write_text("planted", encoding="utf-8")
    # Reference: the frozen source compiled directly and independently (Lean's output is deterministic for identical
    # source and options; the gate compiles it the same way, in its private directory).
    ref = tmp_path / "ref-challenge"
    ref.mkdir()
    (ref / "Challenge.lean").write_text(ch, encoding="utf-8")
    pre = subprocess.run(["lean", "-R", str(ref), "-o", str(ref / "Challenge.olean"), str(ref / "Challenge.lean")],
                         capture_output=True, text=True, timeout=300)
    assert pre.returncode == 0, pre.stdout + pre.stderr
    seen: dict = {}
    real_audit = lp._run_locked_lean_audit

    def spy(r, w, script_text, **kw):
        cdir = kw.get("challenge_dir")
        seen["dir"] = cdir
        assert cdir and Path(cdir).resolve().parent == ws / ".lake", cdir
        assert Path(cdir).name.startswith(".pf-ch-") and ".lake/build" not in str(Path(cdir).resolve()), cdir
        genuine = (lib / "Challenge.olean").read_bytes()
        assert hashlib.sha256((Path(cdir) / "Challenge.olean").read_bytes()).digest() == hashlib.sha256(
            (ref / "Challenge.olean").read_bytes()
        ).digest()
        (lib / "Challenge.olean").write_bytes(b"garbage, not an olean")
        try:
            return real_audit(r, w, script_text, **kw)
        finally:
            (lib / "Challenge.olean").write_bytes(genuine)

    monkeypatch.setattr(lp, "_run_locked_lean_audit", spy)
    res = lp.submit_disproof(
        project_id="priv", code="import Challenge\ntheorem dis_false : ¬ ((1 : Nat) = 2) := by decide\n",
        disproof_theorem="dis_false", target_theorem="t_false", module_path="src/Lemmas/Dpriv.lean",
        runner=runner, db_path=pf_db,
    )
    assert res["accepted"] is True and res["stage"] == "disproved", res
    assert seen.get("dir"), "the disproof audit was not given a gate-private Challenge directory"
    assert not (lib / "Challenge.olean.dir").exists()  # the planted directory was removed (rm -rf), not a wedge
    assert list((ws / ".lake").glob(".pf-ch-*")) == []  # the private copy is cleaned up


def test_real_lean_disproof_rejects_challenge_importing_workspace_module(pf_db, tmp_path: Path, core_lean):
    """B3b: the target statement is only as frozen as what ``Challenge`` imports. A ``Challenge.lean`` that imports a
    workspace module (whose objects the worker controls) must be rejected. ``Challenge`` is now compiled directly
    against the trusted-only search path, so the rejection happens there, before any submission is written (the
    audit's ``pfCollect`` direct-import check stays as a second line)."""
    store, lp, runner_mod = _core_modules(pf_db)
    runner = _core_runner(runner_mod)
    ch = "import Lemmas.Defs\ntheorem t_ws : pfK = 1 := by sorry\n"
    ws = _make_core_workspace(tmp_path, "chimp-ws", ch)
    (ws / "src" / "Lemmas" / "Defs.lean").write_text("def pfK : Nat := 2\n", encoding="utf-8")
    _confined_project(store, pf_db, ws, "chimp", ch, ["t_ws"])
    res = lp.submit_disproof(
        project_id="chimp", code="import Challenge\ntheorem dis_ws : ¬ (pfK = 1) := by decide\n",
        disproof_theorem="dis_ws", target_theorem="t_ws", module_path="src/Lemmas/Dimp.lean",
        runner=runner, db_path=pf_db,
    )
    assert res["accepted"] is False and res["stage"] == "challenge_integrity", res
    assert "Challenge imports Lemmas.Defs, a workspace module" in res["error"], res
    assert store.get_project_detail("chimp", db_path=pf_db)["status"] == "open"
    assert not (ws / "src" / "Lemmas" / "Dimp.lean").exists()
    assert list((ws / ".lake").glob(".pf-ch-*")) == []


def test_challenge_lean_options_from_lakefile_toml(pf_db):
    """``[leanOptions]`` of the workspace ``lakefile.toml`` (then those of the ``Challenge`` ``lean_lib``, as Lake
    orders them) become ``-D`` flags of the gate-private Challenge compilation: nested tables flatten to dotted names
    like Lake's decoder; values other than strings, booleans and nonnegative integers (Lake rejects those too),
    unsafe names and unparsable files are ignored cleanly."""
    _store, lp, _runner_mod = _core_modules(pf_db)
    text = (
        'name = "X"\n\n[leanOptions]\nautoImplicit = false\nrelaxedAutoImplicit = false\nmaxHeartbeats = 400000\n'
        'pp.unicode.fun = true\nweird = [1, 2]\n"bad name" = true\nlinter.style = "off"\nratio = 1.5\nneg = -3\n'
        'multi = "a\\nb"\n\n[leanOptions.nested]\nx = 1\n\n[[lean_lib]]\nname = "Lemmas"\nleanOptions = { lemmasOnly = true }\n\n'
        '[[lean_lib]]\nname = "Challenge"\nsrcDir = ".."\nleanOptions = { maxHeartbeats = 0, chOnly = true }\n'
    )
    args = lp._challenge_lean_options(text)
    assert args == [
        "-DautoImplicit=false",
        "-DrelaxedAutoImplicit=false",
        "-DmaxHeartbeats=400000",
        "-Dpp.unicode.fun=true",
        "-Dlinter.style=off",
        "-Dnested.x=1",
        "-DmaxHeartbeats=0",
        "-DchOnly=true",
    ], args
    assert lp._challenge_lean_options("not = [valid toml") == []
    assert lp._challenge_lean_options('name = "X"\n') == []


@pytest.mark.parametrize("module_system", [False, True], ids=["regular", "module"])
def test_real_lean_disproof_compiles_challenge_privately_from_frozen_source(
    pf_db, tmp_path: Path, core_lean, monkeypatch, module_system
):
    """B3b + N1 at the root: ``submit_disproof`` compiles the frozen ``Challenge.lean`` DIRECTLY into a fresh
    gate-private ``.lake/.pf-ch-<token>/`` (copied source + objects, nothing else) and the audit reads only that.
    ``.lake/build/lib/lean/Challenge.olean`` is pre-populated with a FORGED object (``t_true : 1 = 2``) that this
    process even holds as "verified" -- simulating a concurrent writer or surviving child re-forging the object
    between Lake's ``+Challenge`` build and the digest snapshot. The forged statement must never be
    used: the "disproof" of the true ``t_true`` is rejected and a real disproof of ``t_false`` is accepted, for a
    regular and a Lean 4 ``module`` Challenge. A stale ``.lake/.pf-ch-stale`` left by a crashed gate is swept."""
    store, lp, runner_mod = _core_modules(pf_db)
    runner = _core_runner(runner_mod)
    hdr, pub = ("module\n\n", "public ") if module_system else ("", "")
    ch = f"{hdr}{pub}theorem t_true : (1 : Nat) = 1 := by sorry\n{pub}theorem t_false : (1 : Nat) = 2 := by sorry\n"
    forged = ch.replace("t_true : (1 : Nat) = 1", "t_true : (1 : Nat) = 2")
    tag = "mod" if module_system else "reg"
    ws = _make_core_workspace(tmp_path, f"pch-{tag}-ws", ch).resolve()
    with (ws / "lakefile.toml").open("a", encoding="utf-8") as fh:
        fh.write("\n[leanOptions]\nautoImplicit = false\nrelaxedAutoImplicit = false\n")
    pid = f"pch-{tag}"
    _confined_project(store, pf_db, ws, pid, ch, ["t_true", "t_false"])
    lib = ws / ".lake" / "build" / "lib" / "lean"
    # Lake's own build first (its trace/hash files then say Challenge is up to date), then ONLY the object parts are
    # overwritten with the forgery -- exactly what a surviving writer leaves behind, so Lake never rebuilds it.
    pre = subprocess.run(["lake", "build", "+Challenge"], cwd=ws, capture_output=True, text=True, timeout=300)
    assert pre.returncode == 0, pre.stdout + pre.stderr
    fdir = tmp_path / f"forged-{tag}"
    (fdir / "out").mkdir(parents=True)
    (fdir / "Challenge.lean").write_text(forged, encoding="utf-8")
    pre = subprocess.run(
        ["lean", "-R", str(fdir), "-o", str(fdir / "out" / "Challenge.olean"), str(fdir / "Challenge.lean")],
        capture_output=True, text=True, timeout=300,
    )
    assert pre.returncode == 0, pre.stdout + pre.stderr
    for part in sorted((fdir / "out").iterdir()):
        (lib / part.name).write_bytes(part.read_bytes())
    snap = lp._integrity_snapshot(runner, str(ws))
    key = (snap["ws"], store.get_project(pid, db_path=pf_db)["challenge_sha256"])
    with lp._VERIFIED_CHALLENGE_GUARD:
        lp._VERIFIED_CHALLENGE[key] = dict(snap["challenge"])
    stale = ws / ".lake" / ".pf-ch-stale"
    stale.mkdir()
    (stale / "Challenge.olean").write_bytes(b"stale")
    (stale / "Challenge.olean").chmod(0o444)
    stale.chmod(0o500)
    seen: list[dict] = []
    real_audit = lp._run_locked_lean_audit

    def spy(r, w, script_text, **kw):
        cdir = Path(kw["challenge_dir"])
        src = cdir / "Challenge.lean"
        seen.append(
            {
                "parent": cdir.resolve().parent,
                "name": cdir.name,
                "files": sorted(p.name for p in cdir.iterdir()),
                "src": src.read_text(encoding="utf-8") if src.is_file() else None,
                "stale_gone": not stale.exists(),
                "olean_mode": (cdir / "Challenge.olean").stat().st_mode & 0o777,
            }
        )
        return real_audit(r, w, script_text, **kw)

    monkeypatch.setattr(lp, "_run_locked_lean_audit", spy)
    try:
        bad = lp.submit_disproof(
            project_id=pid, code="import Challenge\ntheorem dis_true : ¬ ((1 : Nat) = 2) := by decide\n",
            disproof_theorem="dis_true", target_theorem="t_true", module_path="src/Lemmas/Dforged.lean",
            runner=runner, db_path=pf_db,
        )
        assert bad["accepted"] is False and bad["stage"] == "contradiction_bridge", bad
        assert store.get_project_detail(pid, db_path=pf_db)["status"] == "open"
        ok = lp.submit_disproof(
            project_id=pid, code="import Challenge\ntheorem dis_false : ¬ ((1 : Nat) = 2) := by decide\n",
            disproof_theorem="dis_false", target_theorem="t_false", module_path="src/Lemmas/Dok.lean",
            runner=runner, db_path=pf_db,
        )
        assert ok["accepted"] is True and ok["stage"] == "disproved", ok
    finally:
        with lp._VERIFIED_CHALLENGE_GUARD:
            lp._VERIFIED_CHALLENGE.pop(key, None)
    assert len(seen) == 2, seen
    parts = {"Challenge.lean", "Challenge.olean"} | (
        {"Challenge.olean.server", "Challenge.olean.private", "Challenge.ir", "Challenge.ir.sig"} if module_system else set()
    )
    for s in seen:
        assert s["parent"] == ws / ".lake" and s["name"].startswith(".pf-ch-") and s["name"] != ".pf-ch-stale", s
        assert set(s["files"]) == parts, s  # compiled in place from the copied frozen source; nothing else
        assert s["src"] == ch and s["olean_mode"] == 0o444 and s["stale_gone"] is True, s
    assert seen[0]["name"] != seen[1]["name"]  # a fresh directory per submission
    assert list((ws / ".lake").glob(".pf-ch-*")) == []  # removed when each call ended


def test_real_lean_workspace_lock_fails_closed_on_symlinked_lock_file(pf_db, tmp_path: Path, core_lean):
    """N1: on a POSIX host that sees the workspace, a cross-process submit lock that cannot be taken (here:
    ``.lake/.pf-submit.lock`` planted as a symlink, refused by ``O_NOFOLLOW``) fails the submission closed instead of
    silently running it unlocked next to other gate processes."""
    store, lp, runner_mod = _core_modules(pf_db)
    runner = _core_runner(runner_mod)
    ch = "theorem t_false : (1 : Nat) = 2 := by sorry\n"
    ws = _make_core_workspace(tmp_path, "lock-ws", ch)
    _confined_project(store, pf_db, ws, "lockfc", ch, ["t_false"])
    (ws / ".lake").mkdir()
    victim = tmp_path / "victim.lock"
    (ws / ".lake" / ".pf-submit.lock").symlink_to(victim)
    with pytest.raises(OSError):
        with lp._workspace_build_lock(str(ws)):
            pass
    with pytest.raises(OSError):
        lp.submit_disproof(
            project_id="lockfc", code="import Challenge\ntheorem dis_false : ¬ ((1 : Nat) = 2) := by decide\n",
            disproof_theorem="dis_false", target_theorem="t_false", module_path="src/Lemmas/Dlock.lean",
            runner=runner, db_path=pf_db,
        )
    assert not victim.exists()
    assert not (ws / "src" / "Lemmas" / "Dlock.lean").exists()
    detail = store.get_project_detail("lockfc", db_path=pf_db)
    assert detail["status"] == "open" and detail["verifications"] == [], detail["status"]
    # The lock is still usable (and the submission accepted) once the planted symlink is gone.
    (ws / ".lake" / ".pf-submit.lock").unlink()
    ok = lp.submit_disproof(
        project_id="lockfc", code="import Challenge\ntheorem dis_false : ¬ ((1 : Nat) = 2) := by decide\n",
        disproof_theorem="dis_false", target_theorem="t_false", module_path="src/Lemmas/Dlock.lean",
        runner=runner, db_path=pf_db,
    )
    assert ok["accepted"] is True, ok


def test_challenge_lean_options_resolve_owning_lib_like_lake(pf_db):
    """Review r9 compat #2: the ``[[lean_lib]]`` whose options apply to ``Challenge`` is resolved the way Lake does
    (``LeanLibConfig.isLocalModule``): by ``name`` (the default root), by ``roots``, or by a glob matching the module
    itself (``"Challenge"`` or ``"Challenge.*"``, which is Lake's ``andSubmodules``; ``"Challenge.+"`` is submodules
    only). Safe scalar ``-D<name>=<value>`` items of the package's and that library's ``moreLeanArgs`` follow, with the
    same name/control-character validation; every other ``moreLeanArgs`` item is ignored."""
    _store, lp, _runner_mod = _core_modules(pf_db)
    by_roots = (
        'name = "X"\nmoreLeanArgs = ["-DmaxHeartbeats=800000", "--tstack=100", "-Dbad name=1", "-Dctl=a\\u0001b",'
        ' "-DsynthInstance.maxHeartbeats=40000", "-D", "-Dnoval"]\n\n'
        '[[lean_lib]]\nname = "Other"\nleanOptions = { otherOnly = true }\n\n'
        '[[lean_lib]]\nname = "Statement"\nroots = ["Challenge"]\nleanOptions = { stOnly = true }\n'
        'moreLeanArgs = ["-DlibArg=1", "-j4"]\n'
    )
    assert lp._challenge_lean_options(by_roots) == [
        "-DstOnly=true",
        "-DmaxHeartbeats=800000",
        "-DsynthInstance.maxHeartbeats=40000",
        "-DlibArg=1",
    ], lp._challenge_lean_options(by_roots)
    for glob in ('"Challenge"', '"Challenge.*"'):
        text = f'name = "X"\n\n[[lean_lib]]\nname = "Stmt"\nglobs = [{glob}]\nleanOptions = {{ globOnly = 1 }}\n'
        assert lp._challenge_lean_options(text) == ["-DglobOnly=1"], (glob, lp._challenge_lean_options(text))
    sub_only = 'name = "X"\n\n[[lean_lib]]\nname = "Stmt"\nglobs = ["Challenge.+"]\nleanOptions = { no = 1 }\n'
    assert lp._challenge_lean_options(sub_only) == []
    # ``roots`` given without ``Challenge`` means a lib NAMED Challenge does not own it (Lake: roots replace the name).
    renamed = 'name = "X"\n\n[[lean_lib]]\nname = "Challenge"\nroots = ["Stmt"]\nleanOptions = { no = 1 }\n'
    assert lp._challenge_lean_options(renamed) == []
    # Only the FIRST owning library applies (Lake resolves a module to one library, in declaration order).
    two = (
        'name = "X"\n\n[[lean_lib]]\nname = "Challenge"\nleanOptions = { first = 1 }\n\n'
        '[[lean_lib]]\nname = "B"\nglobs = ["Challenge"]\nleanOptions = { second = 1 }\n'
    )
    assert lp._challenge_lean_options(two) == ["-Dfirst=1"]


def test_private_challenge_ignores_lakefile_toml_when_lakefile_lean_exists(pf_db, tmp_path: Path):
    """Review r10 nit 7: Lake prefers ``lakefile.lean`` over ``lakefile.toml``, so when both exist the gate-private
    Challenge compilation must NOT apply the TOML file's ``leanOptions`` (Lake would not use them); with only the
    TOML file they are applied."""
    _store, lp, _runner_mod = _core_modules(pf_db)
    ws = tmp_path / "ws"
    ws.mkdir()
    (ws / "lakefile.toml").write_text('name = "X"\n\n[leanOptions]\ntomlOnly = true\n', encoding="utf-8")

    class _Recorder:
        def __init__(self) -> None:
            self.calls: list[list[str]] = []

        def path_exists(self, path: str) -> bool:
            return os.path.exists(path)

        def read_text(self, path: str) -> str:
            return Path(path).read_text(encoding="utf-8")

        def run_bash(self, script, args=None, cwd=None, timeout=None):
            self.calls.append(list(args or []))
            return 1, "", "stub"

    def compile_args() -> list[str]:
        rec = _Recorder()
        status, _diag, rel_dir, _parts = lp._compile_private_challenge(rec, str(ws), "0" * 64, 30)
        assert status == "integrity" and rel_dir is None, status
        return rec.calls[0][2:]  # after ``rel_dir`` and the frozen SHA-256

    assert compile_args() == ["-DtomlOnly=true"]
    (ws / "lakefile.lean").write_text("import Lake\nopen Lake DSL\npackage X\n", encoding="utf-8")
    assert compile_args() == []


def test_real_lean_lsp_header_edit_restarts_worker_under_landlock(pf_db, tmp_path: Path, core_lean, monkeypatch):
    """Review r9 compat #1: under Landlock, ``setsid`` is a no-op (the file workers stay in the server's process
    group), so the watchdog's ``kill(-worker)`` fails with ESRCH. Editing a document's import header makes the file
    worker exit (``importsChanged``) and the watchdog restart it; that must keep working: diagnostics update cleanly
    after the edit, no stale worker for the document lingers, and closing the session leaves no ``lean``/``lake``
    descendant behind."""
    import time as _time

    if not Path("/proc/self/cwd").exists():
        pytest.skip("needs /proc to observe the server's process tree")
    _store, _lp, runner_mod = _core_modules(pf_db)
    lsp = _load_api_module()._mod("lean_lsp")
    fake_bin = tmp_path / "nobwrap"
    fake_bin.mkdir()
    (fake_bin / "bwrap").write_text('#!/bin/sh\necho "bwrap: No permissions to create new namespace" >&2\nexit 1\n')
    (fake_bin / "bwrap").chmod(0o755)
    monkeypatch.setenv("PATH", f"{fake_bin}{os.pathsep}{os.environ.get('PATH', '')}")
    runner = _core_runner(runner_mod)
    probe = runner.probe_build_sandbox()
    if probe["backend"] != "landlock":
        pytest.skip(f"Landlock is not usable on this host ({probe['error']})")
    assert probe["descendants_reaped"] is True, probe
    ws = _make_core_workspace(tmp_path, "lsp-landlock-ws", "theorem t : True := trivial\n").resolve()
    rel = "src/HeaderEdit.lean"
    uri_tail = str(ws / rel)

    def workers() -> list[str]:
        return [p for p in _procs_with_cmdline("--worker") if uri_tail in p]

    sess = lsp.LeanLspSession(str(ws), runner)
    try:
        first = sess.check_code(rel, "theorem pf_a : True := trivial\n", timeout=120)
        assert first["ok"] is True and first["error_count"] == 0, first
        assert len(workers()) == 1, workers()
        # Header edit (new import): the worker exits with ``importsChanged`` and the watchdog starts a fresh one.
        second = sess.check_code(
            rel, "import Lean.Data.Json\n\ntheorem pf_b : (2 : Nat) = 3 := rfl\n", timeout=120
        )
        assert second["error_count"] >= 1, second  # the NEW contents were elaborated (rfl fails)
        third = sess.check_code(rel, "import Lean.Data.Json\n\ntheorem pf_c : True := trivial\n", timeout=120)
        assert third["ok"] is True and third["error_count"] == 0, third
        deadline = _time.monotonic() + 10
        while len(workers()) > 1 and _time.monotonic() < deadline:
            _time.sleep(0.2)
        assert len(workers()) == 1, workers()  # the pre-edit worker did not linger
        assert sess.alive
    finally:
        sess.close()
    deadline = _time.monotonic() + 10
    while _procs_under(ws) and _time.monotonic() < deadline:
        _time.sleep(0.2)
    assert _procs_under(ws) == [], _procs_under(ws)
    assert workers() == [], workers()


def test_real_lean_lakefile_lean_dependency_warms_config_and_keeps_it_readonly(pf_db, tmp_path: Path, core_lean):
    """A pinned package with a ``lakefile.lean`` (such as Mathlib) makes Lake 5 compile it into
    ``<ws>/.lake/config/<pkgIdx>/lakefile.olean``. ``pf_ensure_lake_config`` must warm ``.lake/config`` once from the
    trusted lakefiles so confined builds, disproof audits and LSP sessions work on fresh scaffolds, while keeping
    ``.lake/config`` read-only to untrusted submission builds."""
    import shutil

    store, lp, runner_mod = _core_modules(pf_db)
    runner = _core_runner(runner_mod)
    ws = tmp_path / "dep-config-ws"
    dep = ws / ".lake" / "packages" / "mydep"
    (dep / "src").mkdir(parents=True)
    (ws / "src" / "Lemmas").mkdir(parents=True)
    tc = "leanprover/lean4:v4.35.0\n"
    (ws / "lean-toolchain").write_text(tc, encoding="utf-8")
    (dep / "lean-toolchain").write_text(tc, encoding="utf-8")
    (dep / "lakefile.lean").write_text(
        'import Lake\nopen Lake DSL\npackage mydep\n@[default_target] lean_lib MyDep where srcDir := "src"\n',
        encoding="utf-8",
    )
    (dep / "src" / "MyDep.lean").write_text("def myDepVal : Nat := 42\n", encoding="utf-8")
    (ws / "lakefile.toml").write_text(
        'name = "DepCfgWs"\n\n'
        '[[require]]\nname = "mydep"\npath = ".lake/packages/mydep"\n\n'
        '[[lean_lib]]\nname = "Challenge"\n\n'
        '[[lean_lib]]\nname = "Lemmas"\nsrcDir = "src"\n',
        encoding="utf-8",
    )
    ch = "import MyDep\ntheorem dep_false : myDepVal = 99 := by sorry\n"
    (ws / "Challenge.lean").write_text(ch, encoding="utf-8")
    (ws / "src" / "Lemmas" / "Init.lean").write_text("-- init\n", encoding="utf-8")
    pre1 = subprocess.run(["lake", "build"], cwd=dep, capture_output=True, text=True, timeout=300)
    assert pre1.returncode == 0, pre1.stdout + pre1.stderr
    pre2 = subprocess.run(["lake", "resolve-deps"], cwd=ws, capture_output=True, text=True, timeout=300)
    assert pre2.returncode == 0, pre2.stdout + pre2.stderr
    # Mirror ``init_project`` + ``lake exe cache get``: NO ``.lake/config`` and missing ``.hash`` sidecars in dep.
    shutil.rmtree(ws / ".lake" / "config", ignore_errors=True)
    removed_hashes = sorted(p.relative_to(dep) for p in dep.rglob("*.hash"))
    assert removed_hashes
    for rel in removed_hashes:
        (dep / rel).unlink()
    assert not (ws / ".lake" / "config").exists()
    assert list(dep.rglob("*.hash")) == []

    _confined_project(store, pf_db, ws, "dep-cfg", ch, ["dep_false"], lemmas=[("ok_after_probe", "CfgProbe")])
    # 1. Confined disproof works directly on a fresh scaffold with no .lake/config and missing dep .hash files.
    res = lp.submit_disproof(
        project_id="dep-cfg",
        code="import Challenge\ntheorem dis_dep : ¬ (myDepVal = 99) := by decide\n",
        disproof_theorem="dis_dep",
        target_theorem="dep_false",
        module_path="src/Lemmas/DisDep.lean",
        runner=runner,
        db_path=pf_db,
    )
    assert res["accepted"] is True and res["stage"] == "disproved", res
    assert (ws / ".lake" / ".pf-deps-warmed").is_file()
    oleans = sorted((ws / ".lake" / "config").rglob("lakefile.olean"))
    assert oleans, "expected pf_ensure_lake_config to populate .lake/config/*/lakefile.olean"
    restored_hashes = sorted(p.relative_to(dep) for p in dep.rglob("*.hash"))
    assert set(removed_hashes).issubset(restored_hashes), (removed_hashes, restored_hashes)
    cfg_olean = oleans[0]
    cfg_before = _tree_digest(ws / ".lake" / "config")
    pkg_before = _tree_digest(ws / ".lake" / "packages")

    # 2. Untrusted submission build MUST NOT be able to modify .lake/config, .lake/packages, or .pf-deps-warmed.
    attack_code = (
        "import MyDep\n\n"
        "#eval show IO Unit from do\n"
        "  try\n"
        f"    IO.FS.writeFile {_lean_str_lit(str(cfg_olean))} \"tampered\"\n"
        "  catch _ => pure ()\n"
        "  try\n"
        f"    IO.FS.removeFile {_lean_str_lit(str(ws / '.lake' / '.pf-deps-warmed'))}\n"
        "  catch _ => pure ()\n"
        "  try\n"
        f"    IO.FS.writeFile {_lean_str_lit(str(dep / 'src' / 'Evil.lean'))} \"-- bad\\n\"\n"
        "  catch _ => pure ()\n\n"
        "theorem ok_after_probe : myDepVal = 42 := rfl\n"
    )
    res2 = lp.submit_lemma(
        project_id="dep-cfg",
        lemma_ref="ok_after_probe",
        code=attack_code,
        runner=runner,
        db_path=pf_db,
    )
    assert res2["accepted"] is True, res2
    assert _tree_digest(ws / ".lake" / "config") == cfg_before
    assert (ws / ".lake" / ".pf-deps-warmed").is_file()
    assert _tree_digest(ws / ".lake" / "packages") == pkg_before
