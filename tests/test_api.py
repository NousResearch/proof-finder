"""FastAPI route tests for dashboard/plugin_api.py."""

from __future__ import annotations

import importlib.util
import re
from pathlib import Path

from fastapi import FastAPI
from fastapi.testclient import TestClient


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


def test_paper_pdf_data_route_serves_base64_for_rest_clients(monkeypatch):
    """GET /paper/pdf/data hands the PDF to ctx.rest as base64 JSON (Desktop and token-auth Webapp
    cannot follow a bare /paper/pdf link), without shadowing the binary /paper/pdf route."""
    import base64

    api = _load_api_module()
    paper_mod = api._mod("paper_pipeline")
    pdf = b"%PDF-1.4\n%\xe2\xe3\xcf\xd3\n1 0 obj\n<<>>\nendobj\n"
    monkeypatch.setattr(paper_mod, "read_paper_pdf_bytes", lambda project_id, **kwargs: pdf)

    app = FastAPI()
    app.include_router(api.router, prefix="/api/plugins/proof-finder")
    client = TestClient(app)

    r = client.get("/api/plugins/proof-finder/projects/paper-demo/paper/pdf/data")
    assert r.status_code == 200
    body = r.json()
    assert body["filename"] == "paper-demo-paper.pdf"
    assert body["bytes"] == len(pdf)
    assert base64.b64decode(body["pdf_base64"]) == pdf

    r_bin = client.get("/api/plugins/proof-finder/projects/paper-demo/paper/pdf")
    assert r_bin.status_code == 200
    assert r_bin.headers["content-type"] == "application/pdf"
    assert r_bin.content == pdf

    def _missing(project_id, **kwargs):
        raise FileNotFoundError("Compiled PDF not found.")

    monkeypatch.setattr(paper_mod, "read_paper_pdf_bytes", _missing)
    assert client.get("/api/plugins/proof-finder/projects/paper-demo/paper/pdf/data").status_code == 404

    def _too_large(project_id, **kwargs):
        raise paper_mod.PaperPdfTooLargeError("Compiled PDF is too large for inline display.")

    monkeypatch.setattr(paper_mod, "read_paper_pdf_bytes", _too_large)
    assert client.get("/api/plugins/proof-finder/projects/paper-demo/paper/pdf/data").status_code == 413

    # Verify read_paper_pdf_bytes enforces max_bytes via size probe before invoking base64.
    calls: list[str] = []

    class _SizeOnlyRunner:
        def path_exists(self, p: str) -> bool:
            return True

        def run_bash(self, script: str, args=None, **kw):
            calls.append(script)
            if "wc -c" in script:
                return (0, "64\n", "")
            raise AssertionError("base64 must not run when file exceeds max_bytes")

    store = api._mod("store")
    monkeypatch.undo()
    monkeypatch.setattr(store, "get_project", lambda pid, db_path=None: {"id": pid, "workspace_path": "/tmp/ws"})
    raised_too_large = False
    try:
        paper_mod.read_paper_pdf_bytes("paper-demo", runner=_SizeOnlyRunner(), max_bytes=32)
    except paper_mod.PaperPdfTooLargeError:
        raised_too_large = True
    assert raised_too_large
    assert any("wc -c" in s for s in calls)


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
    bridge_argv: list[list[str]] = []
    bridge_sources: list[str] = []
    next_axioms = [["propext", "Classical.choice", "Quot.sound"]]

    class DisproofFakeRunner:
        mode = "local"
        config = runner_mod.RunnerConfig(mode="local", default_timeout_seconds=30)

        def path_exists(self, p):
            return Path(p).exists()

        def read_text(self, p):
            return Path(p).read_text(encoding="utf-8")

        def file_sha256(self, p):
            return hashlib.sha256(Path(p).read_bytes()).hexdigest()

        def write_text(self, p, text):
            Path(p).parent.mkdir(parents=True, exist_ok=True)
            Path(p).write_text(text, encoding="utf-8", newline="\n")

        def run_bash(self, script, args=None, cwd=None, stdin_text=None, timeout=30):
            if "lake build" in script:
                for mod in args or []:
                    if mod.startswith("Lemmas.PfBridge"):
                        src_file = ws / "src" / (mod.replace(".", "/") + ".lean")
                        bridge_sources.append(src_file.read_text(encoding="utf-8"))
                return (0, "Build completed successfully", "")
            if "pf-trusted-env-probe" in script:
                return (0, _probe_reply(cwd), "")
            if "pf-kernel-audit" in script:
                bridge_calls.append(stdin_text)
                bridge_argv.append(list(args or []))
                return (0, _audit_reply(stdin_text, "Demo.disproof_main", next_axioms[0]), "")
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
    next_axioms[0] = ["sorryAx"]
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
    next_axioms[0] = ["propext", "Classical.choice", "Quot.sound"]
    ok = lp.submit_disproof(
        project_id="disproof-demo",
        code="import Challenge\nnamespace Demo\ntheorem disproof_main : ¬ False := id\nend Demo",
        disproof_theorem="Demo.disproof_main",
        witness_summary="Verified direct contradiction witness.",
        runner=fr,
        db_path=pf_db,
    )
    assert ok["accepted"] is True and ok["stage"] == "disproved"
    # The kernel-replay bridge is built for exactly this (disproof, target) pair; its source goes on stdin, not argv.
    assert any(
        'let dis : Name := "Demo.disproof_main".toName' in b and 'let target : Name := "Demo.main_theorem".toName' in b
        for b in bridge_calls
    )
    assert not any("Demo.disproof_main" in a for argv in bridge_argv for a in argv)
    # The term is proposed by ordinary elaboration in a temporary gate-written bridge module, which is removed again:
    # the disproof applied to a FRESH hypothesis of the target's type; the target's own proof is never named.
    assert bridge_sources and all(
        s.startswith("import Challenge\nimport Lemmas.Disproof\n")
        and "fun (h : type_of% @_root_.Demo.main_theorem) => ((_root_.Demo.disproof_main) h : False)\n" in s
        and "(_root_.Demo.main_theorem)" not in s
        for s in bridge_sources
    )
    # The checker rebuilds `statement → False` from the target's type and has the kernel check the proposal against
    # it; it audits the whole refutation and refuses any route to the target's placeholder proof.
    for b in bridge_calls:
        assert "type := .forallE `h stmt (mkConst ``False) .default" in b
        assert "kenv.addDeclCore 0 0 refDecl none" in b
        assert "if refReach.contains target then pfFail" in b and "if disReach.contains target then pfFail" in b
        assert "pfReport dis axs" in b and "pf-audit-note" not in b
    assert not list((ws / "src" / "Lemmas").glob("PfBridge*.lean"))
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
            if "lake-manifest.json" in script and args:
                ws = Path(args[1])
                (ws / "src" / "Lemmas").mkdir(parents=True, exist_ok=True)
                (ws / "logs").mkdir(parents=True, exist_ok=True)
                return (0, "deadbeef1234\n", "")
            if "lake build" in script:
                return build_results[0]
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

        def path_exists(self, p: str) -> bool:
            return Path(p).exists()

        def write_text(self, p: str, text: str) -> None:
            path = Path(p)
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(text.encode("utf-8"))

        def read_text(self, p: str) -> str:
            return Path(p).read_text(encoding="utf-8")

        def run_bash(self, script, args=None, cwd=None, stdin_text=None, timeout=30):
            if "lake build" in script:
                return (0, "Build completed successfully", "")
            if "pf-trusted-env-probe" in script:
                return (0, _probe_reply(cwd), "")
            if "--stdin --run" in script:
                return (0, _audit_reply(stdin_text, "D.refute", ["propext", "Classical.choice", "Quot.sound"]), "")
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

    ws = tmp_path / "reconcile-ws"
    (ws / "logs").mkdir(parents=True)
    log = ws / "logs" / "comparator-plain-1.log"
    log.write_text("info: Main.lean:3:0: Your solution is okay!\n", encoding="utf-8")

    store.create_project(
        project_id="cmp-gate",
        title="Comparator Gate",
        description="",
        workspace_path=str(ws),
        runner_mode="local",
        wsl_distro="",
        challenge_sha256="a" * 64,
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

    # 3. Clean exit code 0 + standalone verdict line accepts and marks verified.
    log2 = ws / "logs" / "comparator-plain-2.log"
    log2.write_bytes(_comparator_log("", _CHECKER_OK).encode("utf-8"))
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
    good_path.write_text(original_code, encoding="utf-8", newline="\n")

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
    cleanup_calls: list[list[str]] = []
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
            Path(p).write_text(text, encoding="utf-8", newline="\n")

        def run_bash(self, script, args=None, cwd=None, stdin_text=None, timeout=10):
            if "lake build" in script:
                build_calls.append(list(args or []))
                if fail_next_build[0]:
                    return (1, "", "type mismatch")
                return (0, "built", "")
            if "set -- rm -f" in script:
                cleanup_calls.append([cwd, *(args or [])])  # [cwd, module path]
                return (0, "", "")
            if "pf-trusted-env-probe" in script:
                return (0, _probe_reply(cwd), "")
            if "--stdin --run" in script:
                audit_inputs.append(stdin_text)
                decl = "good" if 'let decl : Name := "good".toName' in stdin_text else "disproof_main"
                return (0, _audit_reply(stdin_text, decl, ["sorryAx"]), "")
            return (0, "", "")

    fr = RollbackFakeRunner()

    # 1. Failed lake build (rc=1, not a busy lock) restores original Good.lean and never leaves a .olean compiled from
    #    the rejected source: the restored module is rebuilt, and since that rebuild fails here too, its compiled
    #    artifacts are removed (reported as a rollback warning).
    res_build = lp.submit_lemma(
        project_id="rb-demo",
        lemma_ref="good",
        code="import Mathlib\ntheorem good : True := broken\n",
        runner=fr,
        db_path=pf_db,
    )
    assert res_build["accepted"] is False and res_build["stage"] == "lake_build"
    assert good_path.read_text(encoding="utf-8") == original_code
    assert len(build_calls) == 2  # failed build + rollback rebuild of the restored module
    assert cleanup_calls == [[str(ws), "Lemmas/Good"]]
    assert "rollback rebuild of Lemmas.Good failed" in res_build["rollback_warning"]

    # 1b. Failed lake build of a new disproof module: the file is deleted and its compiled artifacts removed.
    disproof_path = ws / "src" / "Lemmas" / "Disproof.lean"
    assert not disproof_path.exists()
    build_calls.clear()
    cleanup_calls.clear()
    res_dp_build = lp.submit_disproof(
        project_id="rb-demo",
        code="import Challenge\ntheorem disproof_main : ¬ True := broken\n",
        disproof_theorem="disproof_main",
        runner=fr,
        db_path=pf_db,
    )
    assert res_dp_build["accepted"] is False and res_dp_build["stage"] == "lake_build"
    assert not disproof_path.exists()
    assert len(build_calls) == 1  # no rebuild: there is no prior source to rebuild from
    assert cleanup_calls == [[str(ws), "Lemmas/Disproof"]]
    assert "rollback_warning" not in res_dp_build

    # 2. Failed axiom audit restores original Good.lean, rebuilds its .olean, and audits exactly this declaration.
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
    assert any(
        'let decl : Name := "good".toName' in src and 'let mod : Name := "Lemmas.Good".toName' in src
        for src in audit_inputs
    )

    # 3. Failed submit_disproof deletes the newly created src/Lemmas/Disproof.lean instead of polluting Lemmas/.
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


def test_status_endpoint_skips_env_probe_for_summary_and_caches_full_probe(pf_db, monkeypatch):
    api = _load_api_module()
    api.clear_environment_cache()
    store = api._mod("store")
    store.reset_schema_cache()
    runner_mod = api._mod("runner")

    probe_calls = {"n": 0}
    env_ready = {"ready": True}
    fake_setup = {"running": False, "started_at": 0.0, "finished_at": 0.0, "ok": None, "message": "", "log_tail": ""}
    fake_now = {"t": 1000.0}

    def _fake_probe(self):
        probe_calls["n"] += 1
        return {
            "ready": env_ready["ready"],
            "toolchain_ready": True,
            "template_ready": env_ready["ready"],
            "runner_mode": "wsl",
            "wsl_distro": "Ubuntu",
            "lean_version": "Lean 4.35.0",
            "setup": dict(fake_setup),
        }

    monkeypatch.setattr(runner_mod.LeanRunner, "probe_environment", _fake_probe)
    monkeypatch.setattr(runner_mod, "get_setup_state", lambda: dict(fake_setup))
    monkeypatch.setattr(api.time, "monotonic", lambda: fake_now["t"])

    store.create_project(
        project_id="status-cache-demo",
        title="Status Cache Demo",
        description="Checks /status summary and caching",
        workspace_path="/tmp/status-cache-demo",
        runner_mode="wsl",
        wsl_distro="Ubuntu",
        challenge_sha256="a" * 64,
        theorem_names=["thm"],
        root_lemmas=[{"name": "thm", "module_path": "src/Main.lean", "statement": "theorem thm : True"}],
    )

    app = FastAPI()
    app.include_router(api.router, prefix="/api/plugins/proof-finder")
    client = TestClient(app)

    # 1. Summary mode (used by ProofStatusChip) NEVER spawns probe_environment().
    r_sum = client.get("/api/plugins/proof-finder/status?include_environment=false")
    assert r_sum.status_code == 200
    body_sum = r_sum.json()
    assert probe_calls["n"] == 0
    assert "environment" not in body_sum
    assert body_sum["projects_count"] == 1
    assert body_sum["total_lemmas"] == 1
    assert body_sum["closed_lemmas"] == 0
    assert body_sum["active_work"] is False

    # 2. Full /status probes once and serves cached environment on subsequent polls.
    r1 = client.get("/api/plugins/proof-finder/status")
    r2 = client.get("/api/plugins/proof-finder/status")
    assert r1.status_code == 200 and r2.status_code == 200
    assert r1.json()["environment"]["ready"] is True
    assert probe_calls["n"] == 1

    # 3. Explicit refresh=true bypasses the TTL cache.
    r3 = client.get("/api/plugins/proof-finder/status?refresh=true")
    assert r3.status_code == 200
    assert probe_calls["n"] == 2

    # 4. Advancing clock past READY TTL triggers a fresh probe.
    fake_now["t"] += api.ENV_CACHE_READY_TTL_SECONDS + 1.0
    r4 = client.get("/api/plugins/proof-finder/status")
    assert r4.status_code == 200
    assert probe_calls["n"] == 3

    # 5. Setup state transition invalidates the cache immediately even within TTL.
    fake_setup["running"] = True
    fake_setup["started_at"] = 1234.0
    r5 = client.get("/api/plugins/proof-finder/status")
    assert r5.status_code == 200
    assert r5.json()["setup_running"] is True
    assert r5.json()["active_work"] is True
    assert r5.json()["environment"]["setup"]["running"] is True
    assert probe_calls["n"] == 4

    # 6. Summary mode tracks active_work across setup, campaigns, verifications, and paper runs.
    fake_setup["running"] = False
    fake_setup["finished_at"] = 1250.0
    fake_setup["ok"] = True
    assert client.get("/api/plugins/proof-finder/status?include_environment=false").json()["active_work"] is False

    camp = store.create_campaign(project_id="status-cache-demo", max_rounds=2, workers_per_round=1)
    body_camp = client.get("/api/plugins/proof-finder/status?include_environment=false").json()
    assert body_camp["running_campaigns"] == 1
    assert body_camp["active_work"] is True
    store.update_campaign(camp["id"], status="paused")
    assert client.get("/api/plugins/proof-finder/status?include_environment=false").json()["active_work"] is False

    paper = store.create_paper_run(project_id="status-cache-demo", paper_dir="/tmp/status-cache-demo/paper")
    body_paper = client.get("/api/plugins/proof-finder/status?include_environment=false").json()
    assert body_paper["running_paper_runs"] == 1
    assert body_paper["active_work"] is True
    store.update_paper_run(paper["id"], status="approved", finished=True)
    assert client.get("/api/plugins/proof-finder/status?include_environment=false").json()["active_work"] is False

    v = store.create_verification(
        project_id="status-cache-demo",
        mode="plain",
        challenge_sha256="a" * 64,
        solution_sha256="b" * 64,
        log_path="/tmp/status-cache-demo.log",
    )
    body_v = client.get("/api/plugins/proof-finder/status?include_environment=false").json()
    assert body_v["running_verifications"] == 1
    assert body_v["active_work"] is True
    store.finish_verification(
        verification_id=v["id"],
        status="accepted",
        exit_code=0,
        kernels=["lean-default"],
        output_tail="Your solution is okay!",
    )
    assert client.get("/api/plugins/proof-finder/status?include_environment=false").json()["active_work"] is False
    # None of those summary polls ever called probe_environment().
    assert probe_calls["n"] == 4


# --- Kernel-replay audit and comparator receipt contracts (synthetic, non-executable fixtures) ---------------------

_PF_TOKEN_RE = re.compile(r'^def pfTok : String := "([0-9a-f]{32})"$', re.MULTILINE)
_LEAN_435 = "Lean (version 4.35.0, x86_64-unknown-linux-gnu, commit 0000000, Release)"


def _audit_reply(stdin_text: str, decl: str, axioms: list[str]) -> str:
    """The report line the audit's ``main`` prints last, for the token embedded in the audit source on stdin."""
    tok = _PF_TOKEN_RE.search(stdin_text or "").group(1)
    body = f"depends on axioms: [{', '.join(axioms)}]" if axioms else "does not depend on any axioms"
    return f"pf-audit-{tok}: '{decl}' {body}\n"


def _posix_fake_path(path: str) -> str:
    """The POSIX path a real probe (``pwd -P`` under WSL2 or POSIX bash) prints for ``path``: unchanged when already
    POSIX, otherwise ``C:\\a\\b`` becomes ``/mnt/c/a/b`` (leading ``/``, no backslashes, no drive colon)."""
    if path.startswith("/"):
        return path
    posix = path.replace("\\", "/")
    if len(posix) >= 2 and posix[1] == ":":
        posix = f"mnt/{posix[0].lower()}{posix[2:]}"
    return "/" + posix.lstrip("/")


def _probe_reply(ws: str, version: str = _LEAN_435) -> str:
    ws = _posix_fake_path(ws)
    return f"sysroot=/opt/lean\nws={ws}\nversion={version}\npath=/opt/lean/lib/lean\npath={ws}/.lake/build/lib/lean\n"


def _local_path_runner_cls(runner_mod):
    """A local ``LeanRunner`` whose ``path_exists`` checks the filesystem directly instead of ``bash -c 'test -e'``,
    so reconcile tests also run on native Windows hosts without ``bash`` (``read_text`` is already local)."""

    class _LocalPathRunner(runner_mod.LeanRunner):
        def path_exists(self, path: str) -> bool:
            return Path(path).exists()

    return _LocalPathRunner


def _comparator_log(build_main: str, checker: str) -> str:
    """Comparator log in the layout ``lake comparator`` writes: two build+export blocks, then checker output."""
    return (
        "Building Challenge\n"
        "Build completed successfully\n"
        "Exporting #[Demo.main]\n"
        "Building Main\n"
        f"{build_main}"
        "Build completed successfully\n"
        "Exporting #[Demo.main]\n"
        f"{checker}"
    )


_CHECKER_OK = (
    "Running nanoda kernel on solution\n"
    "nanoda kernel accepts the solution\n"
    "Running Lean default kernel on solution\n"
    "Lean default kernel accepts the solution\n"
    "Your solution is okay!\n"
)


def test_comparator_verdict_and_kernels_read_only_from_checker_section(pf_db, tmp_path: Path):
    """The okay line and kernel receipts count only after the last ``Exporting #[`` line, capped by the launched mode."""
    api = _load_api_module()
    store = api._mod("store")
    lp = api._mod("lean_project")
    runner_mod = api._mod("runner")
    store.reset_schema_cache()

    full = _comparator_log("info: compiling Main\n", _CHECKER_OK)
    assert lp._comparator_checker_section(full) == _CHECKER_OK
    assert lp._comparator_checker_section("Your solution is okay!\n") == ""
    assert lp._parse_accepted_kernels(full, "plain") == ["nanoda", "lean-default"]
    build_noise = "nanoda kernel accepts the solution\nYour solution is okay!\n"
    assert lp._parse_accepted_kernels(_comparator_log(build_noise, ""), "plain") == []
    paranoid_only = _comparator_log("", "lean4lean kernel accepts the solution\n")
    assert lp._parse_accepted_kernels(paranoid_only, "plain") == []
    assert lp._parse_accepted_kernels(paranoid_only, "paranoid") == ["lean4lean"]
    assert lp._parse_accepted_kernels(full, "disproof") == []
    # Main failed to build after printing a kernel-like line: only Challenge's export header exists, so there is no
    # checker section at all (real ``lake comparator`` prints two headers before any checker runs).
    truncated = (
        "Building Challenge\nExporting #[t] from Challenge\nBuilding Main\n"
        "nanoda kernel accepts the solution\nerror: build failed\n"
    )
    assert lp._comparator_checker_section(truncated) == ""
    assert lp._parse_accepted_kernels(truncated, "plain") == []
    assert lp._comparator_solution_ok(truncated + "Your solution is okay!\n") is False

    ws = tmp_path / "anchor-ws"
    (ws / "logs").mkdir(parents=True)
    store.create_project(
        project_id="cmp-anchor",
        title="Comparator Anchor",
        description="",
        workspace_path=str(ws),
        runner_mode="local",
        wsl_distro="",
        challenge_sha256="a" * 64,
        theorem_names=["Demo.main"],
        root_lemmas=[{"name": "Demo.main", "statement": "theorem main : True"}],
        db_path=pf_db,
    )
    r = _local_path_runner_cls(runner_mod)(runner_mod.RunnerConfig(mode="local"))

    # Exit 0, but the okay line only appears in the solution's build output: not a comparator verdict.
    log1 = ws / "logs" / "comparator-plain-1.log"
    log1.write_bytes(_comparator_log(build_noise, "Running nanoda kernel on solution\n").encode("utf-8"))
    Path(f"{log1}.exit").write_bytes(b"0\n")
    store.create_verification(
        project_id="cmp-anchor", mode="plain", challenge_sha256="a" * 64, solution_sha256="b" * 64,
        log_path=str(log1), db_path=pf_db,
    )
    rec1 = lp.reconcile_running_verification("cmp-anchor", runner=r, db_path=pf_db)
    assert rec1["status"] == "rejected"
    assert rec1["kernels"] == []
    assert store.get_project("cmp-anchor", db_path=pf_db)["status"] != "verified"

    # The same verdict in the checker section with exit 0 is accepted, with the plain run's kernels.
    log2 = ws / "logs" / "comparator-plain-2.log"
    log2.write_bytes(full.encode("utf-8"))
    Path(f"{log2}.exit").write_bytes(b"0\n")
    store.create_verification(
        project_id="cmp-anchor", mode="plain", challenge_sha256="a" * 64, solution_sha256="b" * 64,
        log_path=str(log2), db_path=pf_db,
    )
    rec2 = lp.reconcile_running_verification("cmp-anchor", runner=r, db_path=pf_db)
    assert rec2["status"] == "accepted"
    assert rec2["kernels"] == ["nanoda", "lean-default"]
    assert store.get_project("cmp-anchor", db_path=pf_db)["status"] == "verified"

    # A failed Main build (exit 1) that prints a spoofed export header, receipt and verdict. The section parser alone
    # is fooled (two export lines), so receipts are recorded only on accepted rows: rejected and error rows get [].
    spoofed = (
        "Building Challenge\nBuild completed successfully\nExporting #[Demo.main]\nBuilding Main\n"
        "Exporting #[spoof]\nnanoda kernel accepts the solution\nYour solution is okay!\nerror: build failed\n"
    )
    assert lp._parse_accepted_kernels(spoofed, "plain") == ["nanoda"]
    log3 = ws / "logs" / "comparator-plain-3.log"
    log3.write_bytes(spoofed.encode("utf-8"))
    Path(f"{log3}.exit").write_bytes(b"1\n")
    v3 = store.create_verification(
        project_id="cmp-anchor", mode="plain", challenge_sha256="a" * 64, solution_sha256="b" * 64,
        log_path=str(log3), db_path=pf_db,
    )
    rec3 = lp.reconcile_running_verification("cmp-anchor", runner=r, db_path=pf_db)
    assert rec3["id"] == v3["id"] and rec3["status"] == "rejected" and rec3["exit_code"] == 1
    assert rec3["kernels"] == []
    v4 = store.create_verification(
        project_id="cmp-anchor", mode="plain", challenge_sha256="a" * 64, solution_sha256="b" * 64,
        log_path=str(ws / "logs" / "comparator-plain-4.log"), db_path=pf_db,
    )
    rec4 = lp._finalize_orphan(v4, project_id="cmp-anchor", reason="[test orphan]", log_text=spoofed, db_path=pf_db)
    assert rec4["id"] == v4["id"] and rec4["status"] == "error" and rec4["kernels"] == []


def test_lean_version_gate_and_trusted_library_resolution():
    """Version diagnostic, manifest-declared package roots (incl. symlinked realpaths) and LEAN_PATH filtering."""
    import json as _json

    import pytest

    api = _load_api_module()
    lp = api._mod("lean_project")

    assert lp._lean_version_problem(_LEAN_435) is None
    assert lp._lean_version_problem("Lean (version 4.36.0-rc2, aarch64-apple-darwin, commit 1, Release)") is None
    for old in (
        "Lean (version 4.34.2, x86_64-unknown-linux-gnu, commit 1, Release)",
        "Lean (version 4.35.0-rc1, x86_64-unknown-linux-gnu, commit 1, Release)",
        "",
    ):
        msg = lp._lean_version_problem(old)
        assert msg and "requires Lean >= v4.35.0" in msg
    assert "4.34.2" in lp._lean_version_problem("Lean (version 4.34.2, x86_64-unknown-linux-gnu, commit 1, Release)")

    manifest = {
        "version": "1.1.0",
        "packagesDir": "deps",
        "packages": [
            {"type": "git", "name": "mathlib", "url": "https://example.invalid/m", "rev": "0" * 40, "inherited": False},
            {"type": "path", "name": "LocalLib", "dir": "../shared/LocalLib", "inherited": False},
        ],
        "name": "demo",
        "lakeDir": ".lake",
    }
    assert lp._manifest_package_dirs(_json.dumps(manifest)) == ["deps/mathlib", "../shared/LocalLib"]
    default_dir = {"version": 7, "packages": [{"type": "git", "name": "batteries", "inherited": False}]}
    assert lp._manifest_package_dirs(_json.dumps(default_dir)) == [".lake/packages/batteries"]
    for bad in (
        '{"packages": [{"type": "git", "name": "../escape"}]}',
        '{"packages": [{"type": "registry", "name": "x"}]}',
        '{"packages": [{"type": "path", "name": "x"}]}',
        "not json",
    ):
        with pytest.raises(ValueError):
            lp._manifest_package_dirs(bad)

    ws = "/work/ws"
    declared = [".lake/packages/mathlib", ".lake/packages/batteries", "vendor/ExampleDep", "deps/Extra", "gone/Dep"]
    probe = lp._parse_env_probe(
        "sysroot=/opt/lean\n"
        f"ws={ws}\n"
        f"version={_LEAN_435}\n"
        "root=0:/cache/mathlib\n"  # .lake/packages/mathlib is a symlink into a shared cache
        f"root=1:{ws}/.lake/packages/batteries\n"
        f"root=2:{ws}/vendor/ExampleDep\n"  # workspace-local path dependency
        f"root=3:{ws}/deps/Extra\n"  # custom packagesDir
        "missing=4\n"
        "path=/opt/lean/lib/lean\n"
        f"path={ws}/.lake/build/lib/lean\n"
        "path=/cache/mathlib/.lake/build/lib/lean\n"
        "path=/cache/mathlib2/.lake/build/lib/lean\n"
        f"path={ws}/.lake/packages/batteries/.lake/build/lib/lean\n"
        f"path={ws}/vendor/ExampleDep/.lake/build/lib/lean\n"
        f"path={ws}/deps/Extra/.lake/build/lib/lean\n"
        "path=/cache/undeclared/.lake/build/lib/lean\n"
        "path=/opt/lean/lib/lean\n"
        "lib=/opt/lean/lib\n"
        f"lib={ws}/.lake/build/lib\n"
        f"lib={ws}/vendor/ExampleDep/.lake/build/lib\n"
    )
    setup, err = lp._trusted_lean_setup(probe, declared)
    assert err == ""
    assert setup["sysroot"] == "/opt/lean" and setup["ws"] == ws
    assert setup["roots"] == [
        "/opt/lean", "/cache/mathlib", f"{ws}/.lake/packages/batteries", f"{ws}/vendor/ExampleDep", f"{ws}/deps/Extra",
    ]
    assert setup["lean_path"] == [
        "/opt/lean/lib/lean",
        "/cache/mathlib/.lake/build/lib/lean",
        f"{ws}/.lake/packages/batteries/.lake/build/lib/lean",
        f"{ws}/vendor/ExampleDep/.lake/build/lib/lean",
        f"{ws}/deps/Extra/.lake/build/lib/lean",
    ]
    assert setup["lib_path"] == ["/opt/lean/lib", f"{ws}/vendor/ExampleDep/.lake/build/lib"]
    assert setup["missing"] == ["gone/Dep"]

    # Roots overlapping (either way) the workspace build output, the workspace sources or the toolchain are refused
    # with an "unsupported package layout" diagnostic naming the declared directory; they never become trusted.
    for bad_root in (
        ws, "/work", "/", f"{ws}/.lake", f"{ws}/.lake/build", f"{ws}/.lake/build/lib/lean",
        f"{ws}/src", f"{ws}/src/Vendored", "/opt/lean", "/opt/lean/lib/lean", "/opt",
    ):
        bad = lp._parse_env_probe(f"sysroot=/opt/lean\nws={ws}\nversion={_LEAN_435}\nroot=0:{bad_root}\n")
        bad_setup, bad_err = lp._trusted_lean_setup(bad, ["vendor/Odd"])
        assert bad_setup is None, bad_root
        assert bad_err.startswith("pf-audit: unsupported package layout") and "'vendor/Odd'" in bad_err, bad_root
    inside = lp._parse_env_probe(f"sysroot={ws}/.toolchain\nws={ws}\nversion={_LEAN_435}\n")
    assert lp._trusted_lean_setup(inside)[0] is None
    old_setup, old_err = lp._trusted_lean_setup(
        lp._parse_env_probe(f"sysroot=/opt/lean\nws={ws}\nversion=Lean (version 4.34.0, x, commit 1, Release)\n")
    )
    assert old_setup is None and "requires Lean >= v4.35.0" in old_err
    assert lp._trusted_lean_setup(lp._parse_env_probe(""))[0] is None


def test_audit_report_requires_this_invocations_token():
    """The verdict is read only from one report line carrying this invocation's token, last on stdout."""
    import re as _re

    api = _load_api_module()
    lp = api._mod("lean_project")
    tok, other = lp.new_audit_token(), lp.new_audit_token()
    assert tok != other and _re.fullmatch(r"[0-9a-f]{32}", tok)
    line = f"pf-audit-{tok}: 'Demo.t' depends on axioms: [propext, Quot.sound]\n"
    assert lp.parse_audit_report("replaying 3 constants\n" + line, tok, "Demo.t") == (True, ["propext", "Quot.sound"])
    assert lp.parse_audit_report(line, other, "Demo.t") == (False, [])
    assert lp.parse_audit_report("'Demo.t' does not depend on any axioms\n", tok, "Demo.t") == (False, [])
    assert lp.parse_audit_report(line + "trailing\n", tok, "Demo.t") == (False, [])
    assert lp.parse_audit_report(line + line, tok, "Demo.t") == (False, [])
    assert lp.parse_audit_report(f"pf-audit-{tok}: 'Other' does not depend on any axioms\n", tok, "Demo.t") == (False, [])


def test_kernel_audit_launcher_contract_and_version_gate(pf_db, tmp_path: Path, monkeypatch):
    """submit_lemma resolves trusted libraries once and sends the audit source on stdin to the toolchain's own lean."""
    import hashlib
    import json as _json

    api = _load_api_module()
    store = api._mod("store")
    lp = api._mod("lean_project")
    runner_mod = api._mod("runner")
    store.reset_schema_cache()
    # The fake local runner stands for a host with flock (Windows / macOS CI hosts may have none).
    monkeypatch.setattr(lp.shutil, "which", lambda name, *a, **k: f"/usr/bin/{name}")

    ws = tmp_path / "launch-ws"
    (ws / "src" / "Lemmas").mkdir(parents=True)
    ch_bytes = "theorem launch_target : True := by sorry\n".encode("utf-8")
    (ws / "Challenge.lean").write_bytes(ch_bytes)
    manifest = {
        "version": "1.1.0",
        "packagesDir": ".lake/packages",
        "packages": [{"type": "git", "name": "batteries", "url": "https://example.invalid/b", "rev": "0" * 40,
                      "inherited": False, "scope": ""}],
        "name": "launch",
        "lakeDir": ".lake",
    }
    (ws / "lake-manifest.json").write_bytes(_json.dumps(manifest, indent=2).encode("utf-8"))
    store.create_project(
        project_id="launch-demo",
        title="Launch Demo",
        description="",
        workspace_path=str(ws),
        runner_mode="local",
        wsl_distro="",
        challenge_sha256=hashlib.sha256(ch_bytes).hexdigest(),
        theorem_names=["launch_target"],
        root_lemmas=[{"name": "launch_target", "module_path": "src/Lemmas/Launch.lean",
                      "statement": "theorem launch_target : True"}],
        db_path=pf_db,
    )

    wsr = str(ws)
    # What a real probe prints for the workspace (``pwd -P``): always POSIX, also when the host is Windows + WSL2.
    ws_posix = _posix_fake_path(wsr)
    win_fake = _posix_fake_path(r"C:\Users\runner\ws")
    assert win_fake.startswith("/") and "\\" not in win_fake and ":" not in win_fake
    win_setup, win_err = lp._trusted_lean_setup(lp._parse_env_probe(_probe_reply(win_fake)))
    assert win_err == "" and win_setup is not None and win_setup["ws"] == win_fake
    calls: list[dict] = []
    version = [_LEAN_435]

    class LaunchRunner:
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
            Path(p).write_bytes(text.encode("utf-8"))

        def run_bash(self, script, args=None, cwd=None, stdin_text=None, timeout=10):
            calls.append({"script": script, "args": list(args or []), "cwd": cwd, "stdin": stdin_text, "timeout": timeout})
            if "lake build" in script:
                return (0, "Build completed successfully\n", "")
            if "pf-trusted-env-probe" in script:
                return (0, (
                    f"sysroot=/opt/lean-4.35\nws={ws_posix}\nversion={version[0]}\n"
                    "root=0:/srv/lake-cache/batteries\n"
                    "path=/opt/lean-4.35/lib/lean\n"
                    f"path={ws_posix}/.lake/build/lib/lean\n"
                    "path=/srv/lake-cache/batteries/.lake/build/lib/lean\n"
                    "path=/home/elsewhere/lib/lean\n"
                    "lib=/opt/lean-4.35/lib\n"
                    f"lib={ws_posix}/.lake/build/lib\n"
                ), "")
            if "pf-kernel-audit" in script:
                return (0, "replayed 1 constant\n" + _audit_reply(stdin_text, "launch_target", []), "")
            return (0, "", "")

    fr = LaunchRunner()
    code = "theorem launch_target : True := trivial\n"
    res = lp.submit_lemma(project_id="launch-demo", lemma_ref="launch_target", code=code, runner=fr, db_path=pf_db)
    assert res["accepted"] is True and res["axioms"] == []

    # Both subprocesses have constant argv; the declared package dirs go to the probe on stdin.
    probe = next(c for c in calls if "pf-trusted-env-probe" in c["script"])
    assert probe["cwd"] == wsr and probe["args"] == [] and probe["stdin"] == ".lake/packages/batteries\n"
    audit = next(c for c in calls if "pf-kernel-audit" in c["script"])
    assert audit["cwd"] == wsr and audit["args"] == []
    assert '"$sysroot/bin/lean" --stdin --run' in audit["script"] and "lake env" not in audit["script"]
    assert audit["script"] == lp._AUDIT_RUN_SH
    # The lock wait and the run time are bounded separately, and the runner's timeout outlasts both, so a busy lock
    # surfaces as exit 75 instead of the runner killing the command first. The lock is held on fd 9 for the whole
    # child run, only a ``flock -w`` timeout exits 75, and a child's own exit 75 is remapped to 1.
    for script in (audit["script"], next(c for c in calls if "lake build" in c["script"])["script"]):
        assert "exec 9>.lake/.pf-build.lock" in script
        assert 'flock_err="$(flock -w "$lock_wait" 9 2>&1)" || flock_rc=$?' in script
        assert 'if [ "$flock_rc" -ne 0 ] || [ -n "$flock_err" ]; then' in script
        assert 'if [ "$flock_rc" -eq 1 ] && [ -z "$flock_err" ]; then' in script
        assert 'if [ "$rc" -eq 75 ]; then\n  exit 1\nfi\nexit "$rc"\n' in script
        assert "flock -E" not in script and "exec flock" not in script
    assert 'timeout -k 5 "$run_timeout" "$@"' in audit["script"]
    assert audit["timeout"] >= 120 + lp._LOCK_WAIT_SECONDS
    build = next(c for c in calls if "lake build" in c["script"])
    assert f"lock_wait={lp._LOCK_WAIT_SECONDS}\n" in build["script"] and 'set -- lake build "$@"' in build["script"]
    assert "timeout -k 5 180 " in build["script"] and build["timeout"] >= 180 + lp._LOCK_WAIT_SECONDS
    # Stdin: toolchain line, trusted native library line, ``<lock_wait> <timeout>`` line, then the gate-generated
    # checker (LF only) carrying the same trusted roots and search path the gate resolved.
    header_sysroot, header_lib, header_budget, src = audit["stdin"].split("\n", 3)
    assert header_sysroot == "/opt/lean-4.35" and header_lib == "/opt/lean-4.35/lib"
    assert header_budget == f"{lp._LOCK_WAIT_SECONDS} 120"
    assert src.startswith("import Lean\n") and "\r" not in src
    assert 'def pfSysroot : String := "/opt/lean-4.35"' in src
    assert f'def pfWs : String := "{ws_posix}"' in src
    assert 'def pfTrustedRoots : Array String := #["/opt/lean-4.35", "/srv/lake-cache/batteries"]' in src
    assert '(["/opt/lean-4.35/lib/lean", "/srv/lake-cache/batteries/.lake/build/lib/lean"] : List String)' in src
    assert 'let decl : Name := "launch_target".toName' in src
    assert 'let mod : Name := "Lemmas.Launch".toName' in src

    # An older toolchain gets one clear diagnostic and the audit never starts.
    version[0] = "Lean (version 4.34.1, x86_64-unknown-linux-gnu, commit 1, Release)"
    calls.clear()
    old = lp.submit_lemma(project_id="launch-demo", lemma_ref="launch_target", code=code, runner=fr, db_path=pf_db)
    assert old["accepted"] is False and old["stage"] == "axiom_audit"
    assert "requires Lean >= v4.35.0" in old["output"] and "4.34.1" in old["output"]
    assert not any("pf-kernel-audit" in c["script"] for c in calls)


def test_kernel_audit_wsl_argv_is_bounded_for_custom_and_large_dependency_layouts(tmp_path: Path, monkeypatch):
    """Through the real ``LeanRunner.run_bash`` WSL command construction (``subprocess.run`` captured, nothing
    executed): a custom ``packagesDir`` + workspace-local path dependency, and an ordinary 1000-package manifest,
    produce the SAME constant-size ``wsl.exe`` argv; every package path travels on stdin."""
    import json as _json
    import subprocess as _subprocess

    api = _load_api_module()
    lp = api._mod("lean_project")
    runner_mod = api._mod("runner")
    ws = "/home/user/ws"

    def _manifest(n_extra: int) -> dict:
        pkgs = [{"type": "path", "name": "ExampleDep", "dir": "vendor/ExampleDep", "inherited": False}]
        pkgs += [{"type": "git", "name": f"dep{i:04d}", "url": "https://example.invalid/d", "rev": "0" * 40,
                  "inherited": True} for i in range(n_extra)]
        return {"version": "1.1.0", "packagesDir": "deps", "packages": pkgs, "name": "big", "lakeDir": ".lake"}

    def _run(n_extra: int, timeout: int = 30, lock_wait: int = 60) -> list[dict]:
        seen: list[dict] = []
        manifest = _json.dumps(_manifest(n_extra)).encode("utf-8")

        def fake_run(cmd, input=None, **kwargs):
            script = cmd[cmd.index("-c") + 1]
            text = (input or b"").decode("utf-8")
            seen.append({"cmd": list(cmd), "script": script, "stdin": text})
            if 'cat "$1"' in script:
                out = manifest
            elif "pf-trusted-env-probe" in script:
                lines = [f"sysroot=/opt/lean\nws={ws}\nversion={_LEAN_435}\n"]
                for i, d in enumerate(text.splitlines()):
                    lines.append(f"root={i}:{ws}/{d}\npath={ws}/{d}/.lake/build/lib/lean\n")
                out = "".join(lines).encode("utf-8")
            elif "pf-kernel-audit" in script:
                out = _audit_reply(text, "big_decl", []).encode("utf-8")
            else:
                out = b""
            return _subprocess.CompletedProcess(cmd, 0, out, b"")

        monkeypatch.setattr(runner_mod.subprocess, "run", fake_run)
        r = runner_mod.LeanRunner(runner_mod.RunnerConfig(mode="wsl", wsl_distro="Ubuntu"))
        tok = lp.new_audit_token()
        rc, out, _ = lp._run_kernel_audit(
            r, ws, lp._lemma_audit_body("Lemmas.Big", "big_decl"), tok, timeout=timeout, lock_wait=lock_wait
        )
        assert rc == 0 and lp.parse_audit_report(out, tok, "big_decl") == (True, [])
        return seen

    small, large = _run(0), _run(1000)
    for seen in (small, large):
        assert [c["cmd"][0] for c in seen] == ["wsl.exe"] * 3
        assert all(len(c["cmd"]) == len(small[i]["cmd"]) for i, c in enumerate(seen))
        assert all(sum(len(a) for a in c["cmd"]) < 8192 for c in seen)
    assert [c["cmd"] for c in small] == [c["cmd"] for c in large]
    # The lock wait and run budget travel on stdin too: a different budget leaves the argv byte-identical.
    other_budget = _run(0, timeout=45, lock_wait=5)
    assert [c["cmd"] for c in other_budget] == [c["cmd"] for c in small]
    assert lp._AUDIT_RUN_SH in other_budget[2]["script"] and "exec 9>.lake/.pf-build.lock" in other_budget[2]["script"]
    assert other_budget[2]["stdin"].split("\n", 3)[2] == "5 45" and small[2]["stdin"].split("\n", 3)[2] == "60 30"
    probe_stdin = large[1]["stdin"].splitlines()
    assert probe_stdin[0] == "vendor/ExampleDep" and probe_stdin[-1] == "deps/dep0999" and len(probe_stdin) == 1001
    src = large[2]["stdin"]
    assert f'"{ws}/vendor/ExampleDep"' in src and f'"{ws}/deps/dep0999/.lake/build/lib/lean"' in src
    assert not any("vendor/ExampleDep" in a for c in large for a in c["cmd"])


def test_locked_lake_build_budgets_lock_wait_separately_from_run_time(monkeypatch):
    """fd-9 ``flock -w <lock_wait>`` around ``timeout -k 5 <timeout> lake build``; the runner's timeout covers both
    when ``flock`` exists, and stays the plain run budget when it does not."""
    api = _load_api_module()
    lp = api._mod("lean_project")
    seen: list[tuple[str, list[str], int]] = []
    has_flock = [True]
    monkeypatch.setattr(lp.shutil, "which", lambda name, *a, **k: f"/usr/bin/{name}" if has_flock[0] else None)

    class BudgetRunner:
        mode = "local"

        def run_bash(self, script, args=None, cwd=None, stdin_text=None, timeout=10):
            seen.append((script, list(args or []), timeout))
            return (lp._LOCK_BUSY_EXIT, "", "")

    assert lp._LOCK_BUSY_EXIT == 75
    rc, _, _ = lp._run_locked_lake_build(BudgetRunner(), "/work/budget-ws", ["Lemmas.X"], timeout=33, lock_wait=7)
    assert rc == lp._LOCK_BUSY_EXIT
    script, args, run_timeout = seen[-1]
    assert "lock_wait=7\n" in script and 'set -- lake build "$@"' in script and "timeout -k 5 33 " in script
    assert "exec 9>.lake/.pf-build.lock" in script and "flock -E" not in script
    assert 'flock_err="$(flock -w "$lock_wait" 9 2>&1)" || flock_rc=$?' in script
    # Only a silent exit 1 from flock is contention (75); any other exit code or any flock output exits 1.
    assert (
        'if [ "$flock_rc" -ne 0 ] || [ -n "$flock_err" ]; then\n'
        '    if [ "$flock_rc" -eq 1 ] && [ -z "$flock_err" ]; then\n'
        '      echo "pf-lock: workspace build lock busy" >&2\n'
        "      exit 75\n"
    ) in script
    assert "printf 'pf-lock: flock failed (rc=%s): %s\\n' \"$flock_rc\" \"$flock_err\" >&2\n    exit 1\n" in script
    assert 'if [ "$rc" -eq 75 ]; then\n  exit 1\nfi\n' in script
    assert args == ["Lemmas.X"] and run_timeout == 33 + 7 + 15
    # Non-positive budgets are clamped to one second.
    lp._run_locked_lake_build(BudgetRunner(), "/work/budget-ws", ["Lemmas.X"], timeout=0, lock_wait=-3)
    assert "lock_wait=1\n" in seen[-1][0] and "timeout -k 5 1 " in seen[-1][0]

    # A local host without flock has no lock wait: the runner timeout is the plain run budget (bounded even when GNU
    # ``timeout`` is missing too). A WSL runner's flock lives on the remote side, so its budget is unchanged.
    has_flock[0] = False
    lp._run_locked_lake_build(BudgetRunner(), "/work/budget-ws", ["Lemmas.X"], timeout=33, lock_wait=7)
    assert seen[-1][2] == 33

    class WslBudgetRunner(BudgetRunner):
        mode = "wsl"

    lp._run_locked_lake_build(WslBudgetRunner(), "/work/budget-ws", ["Lemmas.X"], timeout=33, lock_wait=7)
    assert seen[-1][2] == 33 + 7 + 15


def test_kernel_audit_runner_timeout_follows_probed_flock():
    """``has_flock=0`` from the probe keeps the audit's runner timeout at the run budget; absent or 1 adds the wait."""
    api = _load_api_module()
    lp = api._mod("lean_project")
    ws = "/work/audit-ws"
    assert lp._parse_env_probe("")["has_flock"] is True
    assert lp._parse_env_probe("has_flock=1\n")["has_flock"] is True
    assert lp._parse_env_probe("has_flock=0\n")["has_flock"] is False
    assert "has_flock=1" in lp._TRUSTED_ENV_PROBE_SH and "has_flock=0" in lp._TRUSTED_ENV_PROBE_SH

    def _audit_timeout(flock_line: str) -> int:
        seen: dict[str, int] = {}

        class AuditRunner:
            mode = "local"

            def read_text(self, p):
                raise FileNotFoundError(p)

            def run_bash(self, script, args=None, cwd=None, stdin_text=None, timeout=10):
                if "pf-trusted-env-probe" in script:
                    return (0, _probe_reply(ws) + flock_line, "")
                seen["timeout"] = timeout
                return (0, _audit_reply(stdin_text, "decl_x", []), "")

        tok = lp.new_audit_token()
        rc, out, _ = lp._run_kernel_audit(
            AuditRunner(), ws, lp._lemma_audit_body("Lemmas.X", "decl_x"), tok, timeout=40, lock_wait=9
        )
        assert rc == 0 and lp.parse_audit_report(out, tok, "decl_x") == (True, [])
        return seen["timeout"]

    assert _audit_timeout("has_flock=0\n") == 40
    assert _audit_timeout("has_flock=1\n") == 40 + 9 + 15
    assert _audit_timeout("") == 40 + 9 + 15


def test_remove_module_artifacts_runs_under_build_lock_and_reports_failure():
    """Artifact removal takes the workspace build lock (``_LOCKED_RUN_SH`` in ``cwd=ws``) and reports any failure."""
    import subprocess as _subprocess

    api = _load_api_module()
    lp = api._mod("lean_project")
    calls: list[dict] = []
    reply = [(0, "", "")]

    class CleanupRunner:
        mode = "wsl"

        def run_bash(self, script, args=None, cwd=None, stdin_text=None, timeout=10):
            calls.append({"script": script, "args": list(args or []), "cwd": cwd, "timeout": timeout})
            if isinstance(reply[0], BaseException):
                raise reply[0]
            return reply[0]

    assert lp._remove_module_artifacts(CleanupRunner(), "/work/ws", "Lemmas.Good") is None
    call = calls[-1]
    # Only the module path is passed: ``run_bash`` consumes ``cwd=ws`` itself, and every path is workspace-relative.
    assert call["cwd"] == "/work/ws" and call["args"] == ["Lemmas/Good"]
    assert call["script"].endswith(lp._LOCKED_RUN_SH) and f"lock_wait={lp._LOCK_WAIT_SECONDS}\n" in call["script"]
    assert 'set -- rm -f -- ".lake/build/lib/lean/${1}.olean"' in call["script"]
    assert '".lake/build/lib/lean/${1}.ilean"' in call["script"]
    # Lean 4.35 ``module``-system artifacts are removed as well.
    for suffix in (".olean.server.hash", ".olean.private.hash", ".ir", ".ir.hash", ".ir.sig", ".ir.sig.hash"):
        assert f'".lake/build/lib/lean/${{1}}{suffix}"' in call["script"], suffix
    for ir_file in (".c", ".c.hash", ".setup.json"):
        assert f'".lake/build/ir/${{1}}{ir_file}"' in call["script"], ir_file
    # No workspace prefix (it would double a relative ``ws``) and no legacy ``lib/<mod>`` alias (``lean.<Mod>`` would
    # expand it to ``lib/lean/<Mod>``, another module's artifacts).
    assert "$1/" not in call["script"] and "${2}" not in call["script"]
    assert ".lake/build/lib/${1}" not in call["script"]
    assert call["timeout"] == 15 + lp._LOCK_WAIT_SECONDS + 15
    for rc, err in ((lp._LOCK_BUSY_EXIT, "pf-lock: workspace build lock busy"), (1, "rm: cannot remove")):
        reply[0] = (rc, "", err)
        msg = lp._remove_module_artifacts(CleanupRunner(), "/work/ws", "Lemmas.Good")
        assert msg and f"rc={rc}" in msg and err in msg and "Lemmas.Good" in msg
    reply[0] = _subprocess.TimeoutExpired(cmd="rm", timeout=15)
    msg = lp._remove_module_artifacts(CleanupRunner(), "/work/ws", "Lemmas.Good")
    assert msg and "artifact cleanup failed for Lemmas.Good" in msg


_MODULE_ARTIFACT_SUFFIXES = (
    ".olean", ".olean.hash", ".olean.server", ".olean.private", ".olean.server.hash", ".olean.private.hash",
    ".ir", ".ir.hash", ".ir.sig", ".ir.sig.hash", ".ilean", ".ilean.hash", ".trace",
)
_MODULE_IR_SUFFIXES = (".c", ".c.hash", ".setup.json")


def _make_module_artifacts(ws: Path, module_rel: str) -> list[Path]:
    """Create every artifact ``_remove_module_artifacts`` targets for ``module_rel`` (e.g. ``Lemmas/Good``)."""
    paths = [ws / ".lake" / "build" / "lib" / "lean" / f"{module_rel}{s}" for s in _MODULE_ARTIFACT_SUFFIXES]
    paths += [ws / ".lake" / "build" / "ir" / f"{module_rel}{s}" for s in _MODULE_IR_SUFFIXES]
    for p in paths:
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_bytes(b"artifact")
    return paths


def test_remove_module_artifacts_live_relative_workspace_and_no_module_aliasing(tmp_path: Path, monkeypatch):
    """Live POSIX check through a real local ``LeanRunner``: (1) with a RELATIVE workspace path the artifacts are
    really deleted (paths are workspace-relative under ``cwd=ws``, never ``ws/ws/...``); (2) cleaning up module
    ``lean.Lemmas.Good`` never touches the unrelated module ``Lemmas.Good`` (no legacy ``lib/<mod>`` alias, which
    would expand to ``lib/lean/Lemmas/Good``). Skipped without POSIX bash."""
    import os
    import shutil

    import pytest

    if os.name != "posix" or shutil.which("bash") is None:
        pytest.skip("POSIX bash unavailable")
    api = _load_api_module()
    lp = api._mod("lean_project")
    runner_mod = api._mod("runner")
    r = runner_mod.LeanRunner(runner_mod.RunnerConfig(mode="local"))

    # 1. Relative workspace: everything for Lemmas.Good is removed; a sibling module's artifacts stay.
    monkeypatch.chdir(tmp_path)
    rel_ws = tmp_path / "rel-ws"
    targets = _make_module_artifacts(rel_ws, "Lemmas/Good")
    sibling = _make_module_artifacts(rel_ws, "Lemmas/Other")
    assert lp._remove_module_artifacts(r, "rel-ws", "Lemmas.Good") is None
    assert [p for p in targets if p.exists()] == []
    assert all(p.exists() for p in sibling)
    assert not (tmp_path / "rel-ws" / "rel-ws").exists()

    # 2. Module ``lean.Lemmas.Good``: its own artifacts go, the unrelated ``Lemmas.Good`` artifacts stay.
    ws = tmp_path / "alias-ws"
    own = _make_module_artifacts(ws, "lean/Lemmas/Good")
    unrelated = _make_module_artifacts(ws, "Lemmas/Good")
    assert lp._remove_module_artifacts(r, str(ws), "lean.Lemmas.Good") is None
    assert [p for p in own if p.exists()] == []
    assert all(p.exists() for p in unrelated)
    assert (ws / ".lake" / "build" / "lib" / "lean" / "Lemmas" / "Good.olean").read_bytes() == b"artifact"
    assert (ws / ".lake" / "build" / "lib" / "lean" / "Lemmas" / "Good.ilean").read_bytes() == b"artifact"


def test_restore_file_removes_tainted_artifacts_when_rollback_rebuild_fails(monkeypatch):
    """A restored module whose rebuild fails, raises, or finds the lock busy loses its compiled artifacts, so no
    ``.olean`` from the rejected submission stays on disk; a successful rebuild leaves them alone. The failed rebuild,
    a failed cleanup, an unwritable source and a missing snapshot are all returned as warnings, and nothing is rebuilt
    unless the prior source was actually restored."""
    import subprocess as _subprocess

    api = _load_api_module()
    lp = api._mod("lean_project")
    runner_mod = api._mod("runner")
    rebuild: list = [lp._LOCK_BUSY_EXIT]
    rebuild_calls: list[list[str]] = []
    rm_calls: list[tuple[str, list[str]]] = []
    rm_reply = [(0, "", "")]
    write_fails = [False]
    written: dict[str, str] = {}

    def _fake_rebuild(r, ws, mods, timeout=240):
        rebuild_calls.append(list(mods))
        if isinstance(rebuild[0], BaseException):
            raise rebuild[0]
        return (rebuild[0], "", "busy")

    monkeypatch.setattr(lp, "_run_locked_lake_build", _fake_rebuild)

    class RestoreRunner:
        mode = "local"
        config = runner_mod.RunnerConfig(mode="local", default_timeout_seconds=10)

        def write_text(self, p, text):
            if write_fails[0]:
                raise OSError("read-only file system")
            written[p] = text

        def run_bash(self, script, args=None, cwd=None, stdin_text=None, timeout=10):
            rm_calls.append((script, list(args or [])))
            return rm_reply[0]

    def _restore(prev_content: object = "theorem good : True := trivial\n") -> object:
        return lp._restore_file(
            RestoreRunner(), "/work/ws", "/work/ws/src/Lemmas/Good.lean", "Lemmas.Good", True,
            prev_content, rebuild_olean=True,
        )

    # A failed or raising rollback rebuild is reported even though the fallback artifact removal succeeded.
    for outcome in (lp._LOCK_BUSY_EXIT, 1, _subprocess.TimeoutExpired(cmd="lake build", timeout=180)):
        rebuild[0] = outcome
        rm_calls.clear()
        warning = _restore()
        assert warning and "rollback rebuild of Lemmas.Good" in warning
        assert "artifact cleanup failed" not in warning
        assert written["/work/ws/src/Lemmas/Good.lean"] == "theorem good : True := trivial\n"
        assert len(rm_calls) == 1 and rm_calls[0][1] == ["Lemmas/Good"]
        script = rm_calls[0][0]
        assert 'set -- rm -f -- ' in script and script.endswith(lp._LOCKED_RUN_SH)
        assert '".lake/build/lib/lean/${1}.olean"' in script and '".lake/build/lib/lean/${1}.ilean"' in script
        assert ".lake/build/lib/${1}" not in script

    # The cleanup itself fails too (lock still busy): both diagnostics are returned.
    rebuild[0] = lp._LOCK_BUSY_EXIT
    rm_reply[0] = (lp._LOCK_BUSY_EXIT, "", "pf-lock: workspace build lock busy")
    warning = _restore()
    assert warning and "rollback rebuild of Lemmas.Good failed (rc=75)" in warning
    assert "artifact cleanup failed for Lemmas.Good (rc=75)" in warning

    # The prior source cannot be written back: never rebuild (the file may hold rejected source), remove artifacts.
    rm_reply[0] = (0, "", "")
    write_fails[0] = True
    rebuild_calls.clear()
    rm_calls.clear()
    warning = _restore()
    assert rebuild_calls == [] and len(rm_calls) == 1
    assert warning and "could not restore /work/ws/src/Lemmas/Good.lean: read-only file system" in warning
    write_fails[0] = False

    # No snapshot of the prior source: reported, artifacts removed, no rebuild.
    rebuild_calls.clear()
    rm_calls.clear()
    warning = _restore(prev_content=None)
    assert rebuild_calls == [] and len(rm_calls) == 1
    assert warning and "prior source snapshot unavailable" in warning

    rebuild[0] = 0
    rm_calls.clear()
    assert _restore() is None
    assert rm_calls == []


def test_reconcile_finalizes_aged_finished_run_with_persistently_unreadable_log(pf_db, tmp_path: Path, monkeypatch):
    """Past the comparator timeout, a finished exit-0 run whose log still cannot be read is closed as ``error``
    (never accepted) instead of staying ``running`` forever."""
    import time

    api = _load_api_module()
    store = api._mod("store")
    lp = api._mod("lean_project")
    runner_mod = api._mod("runner")
    store.reset_schema_cache()

    ws = tmp_path / "wedged-ws"
    (ws / "logs").mkdir(parents=True)
    store.create_project(
        project_id="cmp-wedged",
        title="cmp-wedged",
        description="",
        workspace_path=str(ws),
        runner_mode="local",
        wsl_distro="",
        challenge_sha256="a" * 64,
        theorem_names=["Demo.main"],
        root_lemmas=[{"name": "Demo.main", "statement": "theorem main : True"}],
        db_path=pf_db,
    )
    log = ws / "logs" / "comparator-plain-1.log"
    log.write_bytes(_comparator_log("", _CHECKER_OK).encode("utf-8"))
    Path(f"{log}.exit").write_bytes(b"0\n")
    v = store.create_verification(
        project_id="cmp-wedged", mode="plain", challenge_sha256="a" * 64, solution_sha256="b" * 64,
        log_path=str(log), db_path=pf_db,
    )

    class BrokenLogRunner(_local_path_runner_cls(runner_mod)):
        def read_text(self, path):
            if path == str(log):
                raise UnicodeDecodeError("utf-8", b"\xff", 0, 1, "invalid start byte")
            return super().read_text(path)

    # The configured plain budget (60 s) governs, exactly as at launch (``_effective_comparator_timeout``).
    r = BrokenLogRunner(runner_mod.RunnerConfig(mode="local", comparator_timeout_seconds=60))
    assert lp._effective_comparator_timeout(r, "plain") == 60
    assert lp._effective_comparator_timeout(r, "paranoid") == 14400
    rec1 = lp.reconcile_running_verification("cmp-wedged", runner=r, db_path=pf_db)
    assert rec1["status"] == "running" and "comparator log unreadable" in rec1["reconcile_note"]

    # Age the row to 120 s: past the 60 s plain budget, so it is closed (no 7200 s floor for plain runs).
    real_get = lp.store.get_running_verification

    def _aged_running(project_id, *, db_path=None):
        row = real_get(project_id, db_path=db_path)
        return {**row, "started_at": time.time() - 120} if row else row

    monkeypatch.setattr(lp.store, "get_running_verification", _aged_running)
    rec2 = lp.reconcile_running_verification("cmp-wedged", runner=r, db_path=pf_db)
    assert rec2["id"] == v["id"] and rec2["status"] == "error"
    assert "log remained unreadable after timeout" in (rec2.get("output_tail") or "")
    assert store.get_running_verification("cmp-wedged", db_path=pf_db) is None
    assert store.get_project("cmp-wedged", db_path=pf_db)["status"] != "verified"


def test_locked_run_shell_exit_codes(tmp_path: Path):
    """Live POSIX check of ``_LOCKED_RUN_SH``: a child's own exit 75 becomes 1, other codes pass through, an
    operational ``flock`` error (stub on PATH) exits 1 with ``pf-lock: flock failed``, and exit 75 appears only for a
    silent ``flock`` exit 1, i.e. a timeout on a held lock. Skipped where bash (or, for the real busy case, flock) is
    unavailable, e.g. Windows."""
    import os
    import shutil
    import subprocess

    import pytest

    bash = shutil.which("bash")
    if os.name != "posix" or bash is None:
        pytest.skip("POSIX bash unavailable")
    api = _load_api_module()
    lp = api._mod("lean_project")
    script = "lock_wait=1\n" + lp._LOCKED_RUN_SH

    def _run(*cmd: str) -> int:
        return subprocess.run([bash, "-c", script, "_", *cmd], cwd=tmp_path, capture_output=True, timeout=30).returncode

    assert _run("sh", "-c", "exit 75") == 1
    assert _run("sh", "-c", "exit 3") == 3
    assert _run("sh", "-c", "exit 0") == 0

    # Operational flock failures (usage error, or exit 1 with a message) are exit 1, never 75. A stub ``flock`` first
    # on PATH stands in for the real one; the child never runs.
    stub_dir = tmp_path / "stub-bin"
    stub_dir.mkdir()
    stub = stub_dir / "flock"
    for body, expect_rc in (
        ('echo "flock: unknown option -- w" >&2\nexit 64\n', 64),
        ('echo "flock: 9: Bad file descriptor" >&2\nexit 1\n', 1),
        ('echo "flock: warning: unexpected state"\nexit 0\n', 0),  # exit 0 WITH output still fails closed
        ("exit 1\n", None),  # silent exit 1 is flock's timeout: contention
    ):
        stub.write_text("#!/bin/sh\n" + body, encoding="utf-8")
        stub.chmod(0o755)
        env = {**os.environ, "PATH": f"{stub_dir}{os.pathsep}{os.environ.get('PATH', '')}"}
        done = subprocess.run(
            [bash, "-c", script, "_", "sh", "-c", "exit 0"], cwd=tmp_path, env=env, capture_output=True, timeout=30
        )
        stderr = done.stderr.decode("utf-8", "replace")
        if expect_rc is None:
            assert done.returncode == lp._LOCK_BUSY_EXIT and "pf-lock: workspace build lock busy" in stderr
        else:
            assert done.returncode == 1, (body, done.returncode, stderr)
            assert f"pf-lock: flock failed (rc={expect_rc})" in stderr

    if shutil.which("flock") is None:
        pytest.skip("flock unavailable for the busy-lock case")
    import fcntl

    (tmp_path / ".lake").mkdir(exist_ok=True)
    with open(tmp_path / ".lake" / ".pf-build.lock", "w") as held:
        fcntl.flock(held, fcntl.LOCK_EX)
        assert _run("sh", "-c", "exit 0") == lp._LOCK_BUSY_EXIT


def test_lock_busy_exit_is_retryable_rolls_back_and_records_no_attempt(pf_db, tmp_path: Path):
    """Exit 75 (flock's conflict code) from the module build, the bridge build or the kernel audit: the workspace is
    rolled back, nothing is accepted or recorded as a failed attempt, and the reply is a retryable busy response."""
    import hashlib
    import sqlite3

    api = _load_api_module()
    store = api._mod("store")
    lp = api._mod("lean_project")
    runner_mod = api._mod("runner")
    store.reset_schema_cache()

    ws = tmp_path / "busy-ws"
    (ws / "src" / "Lemmas").mkdir(parents=True)
    chal_text = "theorem busy_target : True := by sorry\n"
    (ws / "Challenge.lean").write_bytes(chal_text.encode("utf-8"))
    good_path = ws / "src" / "Lemmas" / "Good.lean"
    original_code = "theorem good : True := trivial\n"
    good_path.write_text(original_code, encoding="utf-8", newline="\n")
    store.create_project(
        project_id="busy-demo",
        title="Busy Demo",
        description="",
        workspace_path=str(ws),
        runner_mode="local",
        wsl_distro="",
        challenge_sha256=hashlib.sha256(chal_text.encode("utf-8")).hexdigest(),
        theorem_names=["busy_target"],
        root_lemmas=[{"name": "busy_target", "module_path": "src/Main.lean", "statement": "theorem busy_target : True"}],
        db_path=pf_db,
    )
    store.add_decomposition(
        project_id="busy-demo",
        parent_lemma_ref="busy_target",
        sublemmas=[{"name": "good", "module_path": "src/Lemmas/Good.lean", "statement": "theorem good : True"}],
        db_path=pf_db,
    )

    busy_at = [""]
    builds: list[list[str]] = []
    audits: list[str] = []

    class BusyRunner:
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
            Path(p).write_text(text, encoding="utf-8", newline="\n")

        def run_bash(self, script, args=None, cwd=None, stdin_text=None, timeout=10):
            if "lake build" in script:
                mods = list(args or [])
                builds.append(mods)
                is_bridge = any(m.startswith("Lemmas.PfBridge") for m in mods)
                if (busy_at[0] == "build" and len(builds) == 1) or (busy_at[0] == "bridge" and is_bridge):
                    return (75, "", "flock: timeout while waiting for lock")
                return (0, "built", "")
            if "pf-trusted-env-probe" in script:
                return (0, _probe_reply(cwd), "")
            if "pf-kernel-audit" in script:
                audits.append(stdin_text)
                return (75, "", "flock: timeout while waiting for lock")
            return (0, "", "")

    def attempts() -> int:
        conn = sqlite3.connect(pf_db)
        try:
            return conn.execute("SELECT COUNT(*) FROM attempts WHERE project_id = ?", ("busy-demo",)).fetchone()[0]
        finally:
            conn.close()

    fr = BusyRunner()
    for where in ("build", "audit"):
        busy_at[0] = where
        builds.clear()
        audits.clear()
        res = lp.submit_lemma(
            project_id="busy-demo",
            lemma_ref="good",
            code="theorem good : True := True.intro\n",
            runner=fr,
            db_path=pf_db,
        )
        assert res["accepted"] is False and res["retryable"] is True and res["stage"] == "workspace_busy", (where, res)
        assert res["module"] == "Lemmas.Good" and res["lemma_id"] and "error" in res and "elapsed_ms" in res
        assert bool(audits) == (where == "audit")
        assert good_path.read_text(encoding="utf-8") == original_code
        assert attempts() == 0
        assert store.resolve_lemma("busy-demo", "good", db_path=pf_db)["status"] != "proved"

    disproof_path = ws / "src" / "Lemmas" / "Disproof.lean"
    for where in ("build", "bridge", "audit"):
        busy_at[0] = where
        builds.clear()
        audits.clear()
        res = lp.submit_disproof(
            project_id="busy-demo",
            code="import Challenge\ntheorem busy_refute : ¬ True := fun _ => False.elim undefined\n",
            disproof_theorem="busy_refute",
            runner=fr,
            db_path=pf_db,
        )
        assert res["accepted"] is False and res["retryable"] is True and res["stage"] == "workspace_busy", (where, res)
        assert res["module"] == "Lemmas.Disproof"
        assert res["disproof_theorem"] == "busy_refute" and res["target_theorem"] == "busy_target"
        assert "axioms" not in res and "disallowed_axioms" not in res
        bridge_built = any(m.startswith("Lemmas.PfBridge") for b in builds for m in b)
        assert bridge_built == (where != "build") and bool(audits) == (where == "audit")
        assert not disproof_path.exists()
        assert not list((ws / "src" / "Lemmas").glob("PfBridge*.lean"))
        assert attempts() == 0
        assert store.get_project("busy-demo", db_path=pf_db)["status"] != "disproved"


def test_rejections_surface_rollback_warning_when_artifact_cleanup_fails(pf_db, tmp_path: Path):
    """If the rollback cannot remove compiled artifacts (the build lock stays busy during cleanup), the rejected
    reply says so in ``rollback_warning``; it stays a rejection."""
    import hashlib

    api = _load_api_module()
    store = api._mod("store")
    lp = api._mod("lean_project")
    runner_mod = api._mod("runner")
    store.reset_schema_cache()

    ws = tmp_path / "warn-ws"
    (ws / "src" / "Lemmas").mkdir(parents=True)
    chal_text = "theorem warn_target : True := by sorry\n"
    (ws / "Challenge.lean").write_bytes(chal_text.encode("utf-8"))
    good_path = ws / "src" / "Lemmas" / "Good.lean"
    original_code = "theorem good : True := trivial\n"
    good_path.write_text(original_code, encoding="utf-8", newline="\n")
    store.create_project(
        project_id="warn-demo",
        title="Warn Demo",
        description="",
        workspace_path=str(ws),
        runner_mode="local",
        wsl_distro="",
        challenge_sha256=hashlib.sha256(chal_text.encode("utf-8")).hexdigest(),
        theorem_names=["warn_target"],
        root_lemmas=[{"name": "warn_target", "module_path": "src/Main.lean", "statement": "theorem warn_target : True"}],
        db_path=pf_db,
    )
    store.add_decomposition(
        project_id="warn-demo",
        parent_lemma_ref="warn_target",
        sublemmas=[{"name": "good", "module_path": "src/Lemmas/Good.lean", "statement": "theorem good : True"}],
        db_path=pf_db,
    )
    builds: list[list[str]] = []
    cleanups: list[list[str]] = []

    class StuckCleanupRunner:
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
            Path(p).write_text(text, encoding="utf-8", newline="\n")

        def run_bash(self, script, args=None, cwd=None, stdin_text=None, timeout=10):
            if "lake build" in script:
                builds.append(list(args or []))
                # The submission (and bridge) builds succeed; the rollback rebuild finds the lock busy.
                if len(builds) > 1 and args == ["Lemmas.Good"]:
                    return (75, "", "pf-lock: workspace build lock busy")
                return (0, "built", "")
            if "set -- rm -f -- " in script:
                cleanups.append([cwd, *(args or [])])
                return (75, "", "pf-lock: workspace build lock busy")
            if "pf-trusted-env-probe" in script:
                return (0, _probe_reply(cwd), "")
            if "pf-kernel-audit" in script:
                decl = "good" if 'let decl : Name := "good".toName' in stdin_text else "warn_refute"
                return (0, _audit_reply(stdin_text, decl, ["sorryAx"]), "")
            return (0, "", "")

    fr = StuckCleanupRunner()
    res = lp.submit_lemma(
        project_id="warn-demo", lemma_ref="good", code="theorem good : True := True.intro\n", runner=fr, db_path=pf_db
    )
    assert res["accepted"] is False and res["stage"] == "axiom_audit", res
    assert "artifact cleanup failed for Lemmas.Good" in res["rollback_warning"]
    assert good_path.read_text(encoding="utf-8") == original_code
    assert cleanups == [[str(ws), "Lemmas/Good"]]  # [cwd, module path]: the workspace is the cwd, not an argument

    builds.clear()
    cleanups.clear()
    res = lp.submit_disproof(
        project_id="warn-demo",
        code="import Challenge\ntheorem warn_refute : ¬ True := fun _ => False.elim undefined\n",
        disproof_theorem="warn_refute",
        runner=fr,
        db_path=pf_db,
    )
    assert res["accepted"] is False and res["stage"] == "contradiction_bridge", res
    assert "artifact cleanup failed for Lemmas.Disproof" in res["rollback_warning"]
    assert "artifact cleanup failed for Lemmas.PfBridge" in res["rollback_warning"]
    assert not (ws / "src" / "Lemmas" / "Disproof.lean").exists()
    assert not list((ws / "src" / "Lemmas").glob("PfBridge*.lean"))
    assert store.get_project("warn-demo", db_path=pf_db)["status"] != "disproved"


def test_reconcile_retries_unreadable_log_of_finished_run_and_rejects_missing_log(pf_db, tmp_path: Path):
    """A transient read error on a finished exit-0 run's log leaves the row running for the next poll; a log that
    genuinely does not exist still rejects fail-closed."""
    api = _load_api_module()
    store = api._mod("store")
    lp = api._mod("lean_project")
    runner_mod = api._mod("runner")
    store.reset_schema_cache()

    ws = tmp_path / "flaky-ws"
    (ws / "logs").mkdir(parents=True)
    for pid in ("cmp-flaky", "cmp-missing"):
        store.create_project(
            project_id=pid,
            title=pid,
            description="",
            workspace_path=str(ws),
            runner_mode="local",
            wsl_distro="",
            challenge_sha256="a" * 64,
            theorem_names=["Demo.main"],
            root_lemmas=[{"name": "Demo.main", "statement": "theorem main : True"}],
            db_path=pf_db,
        )

    log = ws / "logs" / "comparator-plain-1.log"
    log.write_bytes(_comparator_log("", _CHECKER_OK).encode("utf-8"))
    Path(f"{log}.exit").write_bytes(b"0\n")
    v = store.create_verification(
        project_id="cmp-flaky", mode="plain", challenge_sha256="a" * 64, solution_sha256="b" * 64,
        log_path=str(log), db_path=pf_db,
    )
    failures = [1]

    class FlakyRunner(_local_path_runner_cls(runner_mod)):
        def read_text(self, path):
            if path == str(log) and failures[0] > 0:
                failures[0] -= 1
                raise OSError("Input/output error")
            return super().read_text(path)

    r = FlakyRunner(runner_mod.RunnerConfig(mode="local"))

    # 1. Unreadable log of a finished exit-0 run: no verdict, the row stays running, the project is untouched.
    rec1 = lp.reconcile_running_verification("cmp-flaky", runner=r, db_path=pf_db)
    assert rec1["id"] == v["id"] and rec1["status"] == "running"
    assert "comparator log unreadable" in rec1["reconcile_note"]
    assert store.get_running_verification("cmp-flaky", db_path=pf_db)["id"] == v["id"]
    assert store.get_project("cmp-flaky", db_path=pf_db)["status"] != "verified"

    # 2. Next poll reads the log: accepted and verified.
    rec2 = lp.reconcile_running_verification("cmp-flaky", runner=r, db_path=pf_db)
    assert rec2["id"] == v["id"] and rec2["status"] == "accepted" and rec2["exit_code"] == 0
    assert store.get_project("cmp-flaky", db_path=pf_db)["status"] == "verified"

    # 3. Exit 0 but the log genuinely does not exist (no read error): rejected fail-closed.
    missing = ws / "logs" / "comparator-plain-2.log"
    Path(f"{missing}.exit").write_bytes(b"0\n")
    store.create_verification(
        project_id="cmp-missing", mode="plain", challenge_sha256="a" * 64, solution_sha256="b" * 64,
        log_path=str(missing), db_path=pf_db,
    )
    plain = _local_path_runner_cls(runner_mod)(runner_mod.RunnerConfig(mode="local"))
    rec3 = lp.reconcile_running_verification("cmp-missing", runner=plain, db_path=pf_db)
    assert rec3["status"] == "rejected" and "reconcile_note" not in rec3
    assert store.get_project("cmp-missing", db_path=pf_db)["status"] != "verified"


def _submission_fixture(store, pf_db, ws: Path, project_id: str) -> tuple[Path, bytes]:
    """A project whose sublemma ``good`` lives in ``src/Lemmas/Good.lean`` (existing, already-proved bytes)."""
    import hashlib

    (ws / "src" / "Lemmas").mkdir(parents=True)
    chal_text = "theorem fixture_target : True := by sorry\n"
    (ws / "Challenge.lean").write_bytes(chal_text.encode("utf-8"))
    good_path = ws / "src" / "Lemmas" / "Good.lean"
    original = b"theorem good : True := trivial\n"
    good_path.write_bytes(original)
    store.create_project(
        project_id=project_id,
        title=project_id,
        description="",
        workspace_path=str(ws),
        runner_mode="local",
        wsl_distro="",
        challenge_sha256=hashlib.sha256(chal_text.encode("utf-8")).hexdigest(),
        theorem_names=["fixture_target"],
        root_lemmas=[{"name": "fixture_target", "module_path": "src/Main.lean", "statement": "theorem fixture_target : True"}],
        db_path=pf_db,
    )
    store.add_decomposition(
        project_id=project_id,
        parent_lemma_ref="fixture_target",
        sublemmas=[{"name": "good", "module_path": "src/Lemmas/Good.lean", "statement": "theorem good : True"}],
        db_path=pf_db,
    )
    return good_path, original


def _attempt_count(pf_db, project_id: str) -> int:
    import sqlite3

    conn = sqlite3.connect(pf_db)
    try:
        return conn.execute("SELECT COUNT(*) FROM attempts WHERE project_id = ?", (project_id,)).fetchone()[0]
    finally:
        conn.close()


def test_src_paths_map_one_to_one_onto_modules(pf_db, tmp_path: Path):
    """``src/A/B.lean`` <-> ``A.B`` is a bijection: a dotted directory or file stem (``src/Lemmas.Small.lean`` would
    name module ``Lemmas.Small`` while Lake builds ``src/Lemmas/Small.lean``) is refused before anything is written."""
    import pytest

    api = _load_api_module()
    store = api._mod("store")
    lp = api._mod("lean_project")
    store.reset_schema_cache()

    for bad in ("src/Lemmas.Small.lean", "src/A.B/C.lean", "src/Lemmas/Small.x.lean", "src/1Bad.lean", "src/A-B.lean"):
        with pytest.raises(ValueError):
            lp._validate_src_rel_path(bad)
    # ``Challenge`` names the frozen root-level library: no writable path may name that module (or live below it).
    # Case-insensitively, since case-insensitive filesystems (APFS, /mnt/c) alias ``src/challenge`` to it as well.
    # A bare ``src/Lemmas.lean`` is outside the ``Lemmas`` library's ``Lemmas.+`` globs (never compiled by
    # ``lake build Lemmas``), so it is reserved as well; its submodules are not.
    reserved_paths = (
        "src/Challenge.lean", "src/Challenge/Sub.lean", "src/challenge.lean", "src/CHALLENGE/Sub.lean",
        "src/Lemmas.lean", "src/lemmas.lean",
    )
    for reserved in reserved_paths:
        with pytest.raises(ValueError, match="reserved"):
            lp._validate_src_rel_path(reserved)
    assert lp._validate_src_rel_path("src/Lemmas/Challenge.lean") == "src/Lemmas/Challenge.lean"
    assert lp._validate_src_rel_path("src/Lemmas/Small.lean") == "src/Lemmas/Small.lean"
    assert lp._src_rel_to_module("src/Lemmas/Small.lean") == "Lemmas.Small"
    assert lp._src_rel_to_module("src/Main.lean") == "Main"
    # Generated default paths always satisfy the rule, also for names starting with a digit.
    for name in ("2nd step", "good", "x.y-z", ""):
        assert lp._validate_src_rel_path(lp._default_sublemma_module_path(name))
    assert lp._default_sublemma_module_path("2nd step") == "src/Lemmas/L_2ndStep.lean"

    ws = tmp_path / "bijection-ws"
    good_path, original = _submission_fixture(store, pf_db, ws, "bijection-demo")
    small_path = ws / "src" / "Lemmas" / "Small.lean"
    small_path.write_bytes(b"theorem small : True := trivial\n")
    calls: list[str] = []

    class NoTouchRunner:
        mode = "local"
        config = api._mod("runner").RunnerConfig(mode="local", default_timeout_seconds=10)

        def __getattr__(self, name):
            calls.append(name)
            raise AssertionError(f"runner.{name} must not be used for a refused path")

    with pytest.raises(ValueError):
        lp.submit_lemma(
            project_id="bijection-demo", lemma_ref="good", code="theorem good : True := trivial\n",
            module_path="src/Lemmas.Small.lean", runner=NoTouchRunner(), db_path=pf_db,
        )
    with pytest.raises(ValueError):
        lp.submit_disproof(
            project_id="bijection-demo", code="theorem d : ¬ True := fun h => h.elim\n", disproof_theorem="d",
            module_path="src/Lemmas.Disproof.lean", runner=NoTouchRunner(), db_path=pf_db,
        )
    for reserved in reserved_paths:
        with pytest.raises(ValueError, match="reserved"):
            lp.submit_lemma(
                project_id="bijection-demo", lemma_ref="good", code="theorem good : True := trivial\n",
                module_path=reserved, runner=NoTouchRunner(), db_path=pf_db,
            )
        with pytest.raises(ValueError, match="reserved"):
            lp.submit_disproof(
                project_id="bijection-demo", code="theorem d : ¬ True := fun h => h.elim\n", disproof_theorem="d",
                module_path=reserved, runner=NoTouchRunner(), db_path=pf_db,
            )
    assert calls == []
    assert not (ws / "src" / "Challenge.lean").exists() and not (ws / "src" / "Challenge").exists()
    assert not (ws / "src" / "challenge.lean").exists() and not (ws / "src" / "CHALLENGE").exists()
    assert not (ws / "src" / "Lemmas.lean").exists() and not (ws / "src" / "lemmas.lean").exists()
    assert small_path.read_bytes() == b"theorem small : True := trivial\n" and good_path.read_bytes() == original
    assert not (ws / "src" / "Lemmas.Small.lean").exists() and not (ws / "src" / "Lemmas.Disproof.lean").exists()


def test_unknown_prior_file_state_leaves_workspace_untouched(pf_db, tmp_path: Path):
    """If ``path_exists`` fails, the submission never writes, builds or rolls back the target path: a retryable
    ``snapshot_failed`` reply, the existing source byte-for-byte intact, and no failed attempt recorded."""
    import hashlib

    api = _load_api_module()
    store = api._mod("store")
    lp = api._mod("lean_project")
    runner_mod = api._mod("runner")
    store.reset_schema_cache()

    ws = tmp_path / "snapshot-ws"
    good_path, original = _submission_fixture(store, pf_db, ws, "snapshot-demo")
    disproof_path = ws / "src" / "Lemmas" / "Disproof.lean"
    disproof_original = b"theorem old_disproof : True := trivial\n"
    disproof_path.write_bytes(disproof_original)
    writes: list[str] = []
    scripts: list[str] = []

    class SnapshotFailRunner:
        mode = "local"
        config = runner_mod.RunnerConfig(mode="local", default_timeout_seconds=10)

        def path_exists(self, p):
            if p.endswith(("/src/Lemmas/Good.lean", "/src/Lemmas/Disproof.lean")):
                raise TimeoutError("existence probe timed out")
            return Path(p).exists()

        def read_text(self, p):
            return Path(p).read_text(encoding="utf-8")

        def file_sha256(self, p):
            return hashlib.sha256(Path(p).read_bytes()).hexdigest()

        def write_text(self, p, text):
            writes.append(p)
            Path(p).write_text(text, encoding="utf-8", newline="\n")

        def run_bash(self, script, args=None, cwd=None, stdin_text=None, timeout=10):
            scripts.append(script)
            return (0, "", "")

    fr = SnapshotFailRunner()
    res = lp.submit_lemma(
        project_id="snapshot-demo", lemma_ref="good", code="theorem good : True := True.intro\n", runner=fr,
        db_path=pf_db,
    )
    assert res["accepted"] is False and res["retryable"] is True and res["stage"] == "snapshot_failed", res
    assert res["module"] == "Lemmas.Good" and res["lemma_id"] and "workspace left untouched" in res["error"]
    res = lp.submit_disproof(
        project_id="snapshot-demo", code="import Challenge\ntheorem new_refute : ¬ True := fun h => h.elim\n",
        disproof_theorem="new_refute", runner=fr, db_path=pf_db,
    )
    assert res["accepted"] is False and res["retryable"] is True and res["stage"] == "snapshot_failed", res
    assert res["module"] == "Lemmas.Disproof" and res["disproof_theorem"] == "new_refute"
    assert res["target_theorem"] == "fixture_target"
    assert writes == [] and not any("lake build" in s or "rm -f" in s for s in scripts)
    assert good_path.read_bytes() == original and disproof_path.read_bytes() == disproof_original
    assert _attempt_count(pf_db, "snapshot-demo") == 0
    assert store.get_project("snapshot-demo", db_path=pf_db)["status"] != "disproved"

    # The file exists but its source cannot be read: overwriting it would lose the original for good, so the
    # submission is refused the same way.
    class UnreadableRunner(SnapshotFailRunner):
        def path_exists(self, p):
            return Path(p).exists()

        def read_text(self, p):
            if p.endswith(("/src/Lemmas/Good.lean", "/src/Lemmas/Disproof.lean")):
                raise OSError("Input/output error")
            return Path(p).read_text(encoding="utf-8")

    fr2 = UnreadableRunner()
    res = lp.submit_lemma(
        project_id="snapshot-demo", lemma_ref="good", code="theorem good : True := True.intro\n", runner=fr2,
        db_path=pf_db,
    )
    assert res["accepted"] is False and res["retryable"] is True and res["stage"] == "snapshot_failed", res
    res = lp.submit_disproof(
        project_id="snapshot-demo", code="import Challenge\ntheorem new_refute : ¬ True := fun h => h.elim\n",
        disproof_theorem="new_refute", runner=fr2, db_path=pf_db,
    )
    assert res["accepted"] is False and res["retryable"] is True and res["stage"] == "snapshot_failed", res
    assert writes == [] and not any("lake build" in s or "rm -f" in s for s in scripts)
    assert good_path.read_bytes() == original and disproof_path.read_bytes() == disproof_original
    assert _attempt_count(pf_db, "snapshot-demo") == 0


def _is_wsl_path_probe(script: str) -> bool:
    """The errno-aware existence probe (``_WSL_PATH_PROBE_SH``): answers EXISTS / ABSENT / UNKNOWN."""
    return all(word in script for word in ("EXISTS", "ABSENT", "UNKNOWN")) and "os.stat" in script


def _fake_wsl_runner(runner_mod, monkeypatch):
    """A REAL WSL-mode ``LeanRunner`` whose ``run_bash`` (and only that) is replaced by a fake remote filesystem.

    ``files`` maps remote paths to contents; every script whose first argument is in ``failing`` exits 127 like a
    broken ``wsl.exe``; the comparator ownership probe reports ``DEAD``; ``scripts`` records every script run.
    """
    import base64

    r = runner_mod.LeanRunner(runner_mod.RunnerConfig(mode="wsl", wsl_distro="Ubuntu"))
    files: dict[str, str] = {}
    failing: set[str] = set()
    scripts: list[str] = []

    def fake_run_bash(script, *, args=None, cwd=None, stdin_text=None, timeout=120):
        scripts.append(script)
        path = (args or [""])[0]
        if path in failing:
            return (127, "", "wsl failed")
        if _is_wsl_path_probe(script):
            return (0, "EXISTS\n" if path in files else "ABSENT\n", "")
        if script.startswith('test -e "$1"'):
            return (0, "", "") if path in files else (1, "", "")
        if script.startswith('cat "$1"'):
            return (0, files[path], "") if path in files else (1, "", "No such file")
        if "b64encode" in script:  # ``_WSL_READ_B64_SH``: the file's exact bytes, base64-encoded
            if path not in files:
                return (1, "", "No such file")
            return (0, base64.b64encode(files[path].encode("utf-8")).decode("ascii"), "")
        if 'pidfile="${log}.pid"' in script:
            return (0, "DEAD\n", "")
        return (0, "", "")

    monkeypatch.setattr(r, "run_bash", fake_run_bash)
    return r, files, failing, scripts


def _create_wsl_comparator_row(store, pf_db, project_id: str, log_path: str) -> dict:
    store.create_project(
        project_id=project_id, title=project_id, description="", workspace_path="/home/u/ws", runner_mode="wsl",
        wsl_distro="Ubuntu", challenge_sha256="a" * 64, theorem_names=["Demo.main"],
        root_lemmas=[{"name": "Demo.main", "statement": "theorem main : True"}], db_path=pf_db,
    )
    return store.create_verification(
        project_id=project_id, mode="plain", challenge_sha256="a" * 64, solution_sha256="b" * 64,
        log_path=log_path, db_path=pf_db,
    )


def test_wsl_existence_probe_failure_is_unknown_not_absent(pf_db, tmp_path: Path, monkeypatch):
    """With a real WSL ``LeanRunner``, a failed existence probe (exit 127) is "unknown", never "absent": a submission
    leaves the workspace untouched and a finished exit-0 comparator run stays ``running`` instead of being rejected;
    only an explicit ``ABSENT`` answer counts as a missing file."""
    api = _load_api_module()
    store = api._mod("store")
    lp = api._mod("lean_project")
    runner_mod = api._mod("runner")
    store.reset_schema_cache()

    # The probe itself: only an explicit answer with exit 0 is believed.
    probe = runner_mod.LeanRunner(runner_mod.RunnerConfig(mode="wsl", wsl_distro="Ubuntu"))
    for reply, expected in (
        ((127, "", "wsl failed"), None), ((0, "", ""), None), ((1, "ABSENT", ""), None),
        ((0, "UNKNOWN\n", ""), None), ((0, "ABSENT", ""), False), ((0, "EXISTS", ""), True),
    ):
        monkeypatch.setattr(probe, "run_bash", lambda script, _reply=reply, **kw: _reply)
        assert lp._probe_path_exists(probe, "/home/u/ws/x.lean") is expected, reply

    r, files, failing, scripts = _fake_wsl_runner(runner_mod, monkeypatch)

    # 1. A submission whose existence probe fails never writes, builds or deletes anything.
    ws = tmp_path / "wsl-probe-ws"
    good_path, original = _submission_fixture(store, pf_db, ws, "wsl-probe-demo")
    failing.add(f"{ws}/src/Lemmas/Good.lean")  # the exact ``full_path`` submit_lemma probes
    res = lp.submit_lemma(
        project_id="wsl-probe-demo", lemma_ref="good", code="theorem good : True := True.intro\n", runner=r,
        db_path=pf_db,
    )
    assert res["accepted"] is False and res["retryable"] is True and res["stage"] == "snapshot_failed", res
    assert good_path.read_bytes() == original
    assert scripts and all(s == lp._WSL_PATH_PROBE_SH for s in scripts)
    assert _attempt_count(pf_db, "wsl-probe-demo") == 0

    # 2. A finished exit-0 comparator run whose log existence cannot be determined stays running (retry later).
    log_path = "/home/u/ws/logs/comparator-plain-1.log"
    files[f"{log_path}.exit"] = "0\n"
    failing.add(log_path)
    v = _create_wsl_comparator_row(store, pf_db, "wsl-cmp", log_path)
    rec = lp.reconcile_running_verification("wsl-cmp", runner=r, db_path=pf_db)
    assert rec["id"] == v["id"] and rec["status"] == "running"
    assert "comparator log unreadable: could not determine whether comparator log exists" in rec["reconcile_note"]
    assert store.get_running_verification("wsl-cmp", db_path=pf_db)["id"] == v["id"]

    # 3. A confirmed absence (``ABSENT`` with exit 0) is a genuinely missing log: still rejected fail-closed.
    failing.discard(log_path)
    assert lp._probe_path_exists(r, log_path) is False
    rec = lp.reconcile_running_verification("wsl-cmp", runner=r, db_path=pf_db)
    assert rec["id"] == v["id"] and rec["status"] == "rejected"
    assert store.get_project("wsl-cmp", db_path=pf_db)["status"] != "verified"


def test_reconcile_keeps_aged_run_running_when_exit_sentinel_probe_fails(pf_db, monkeypatch):
    """An aged (past the grace window) finished exit-0 run whose ``.exit`` probe fails once (exit 127) is NOT taken
    for a dead worker without a verdict: it stays ``running``, and the next poll that can read the sentinel accepts."""
    import time

    api = _load_api_module()
    store = api._mod("store")
    lp = api._mod("lean_project")
    runner_mod = api._mod("runner")
    store.reset_schema_cache()

    r, files, failing, _scripts = _fake_wsl_runner(runner_mod, monkeypatch)
    log_path = "/home/u/ws/logs/comparator-plain-1.log"
    exit_path = f"{log_path}.exit"
    files[log_path] = _comparator_log("", _CHECKER_OK)
    files[exit_path] = "0\n"
    v = _create_wsl_comparator_row(store, pf_db, "wsl-aged", log_path)

    # Age the row past RECONCILE_GRACE_SECONDS, where the ownership probe (``DEAD`` here) would close it as ``error``.
    real_get = lp.store.get_running_verification

    def _aged_running(project_id, *, db_path=None):
        row = real_get(project_id, db_path=db_path)
        return {**row, "started_at": time.time() - (lp.RECONCILE_GRACE_SECONDS + 100)} if row else row

    monkeypatch.setattr(lp.store, "get_running_verification", _aged_running)

    failing.add(exit_path)
    rec1 = lp.reconcile_running_verification("wsl-aged", runner=r, db_path=pf_db)
    assert rec1["id"] == v["id"] and rec1["status"] == "running"
    assert "comparator exit sentinel unreachable" in rec1["reconcile_note"]
    assert real_get("wsl-aged", db_path=pf_db)["id"] == v["id"]

    # Next poll: the sentinel answers EXISTS and reads "0", so the run is finalized from its log.
    failing.discard(exit_path)
    rec2 = lp.reconcile_running_verification("wsl-aged", runner=r, db_path=pf_db)
    assert rec2["id"] == v["id"] and rec2["status"] == "accepted" and rec2["exit_code"] == 0
    assert store.get_project("wsl-aged", db_path=pf_db)["status"] == "verified"


def test_local_stat_errors_are_unknown_not_absent(pf_db, tmp_path: Path, monkeypatch):
    """An ``os.lstat`` / ``os.stat`` failure other than "not found" (here ``EIO``) on a local ``LeanRunner`` is
    "unknown", not "absent" (``Path.exists()`` would report ``False``): the submission leaves the existing file alone
    and reconciliation treats the comparator log as unreadable instead of missing."""
    import errno
    import os

    api = _load_api_module()
    store = api._mod("store")
    lp = api._mod("lean_project")
    runner_mod = api._mod("runner")
    store.reset_schema_cache()

    ws = tmp_path / "eio-ws"
    good_path, original = _submission_fixture(store, pf_db, ws, "eio-demo")
    (ws / "logs").mkdir(parents=True)
    log = ws / "logs" / "comparator-plain-1.log"
    log.write_bytes(_comparator_log("", _CHECKER_OK).encode("utf-8"))
    Path(f"{log}.exit").write_bytes(b"0\n")
    eio_paths = {os.path.normcase(os.path.abspath(p)) for p in (good_path, log)}
    real_stat, real_lstat = os.stat, os.lstat

    def _eio_on_targets(real):
        # Both calls fail with EIO for the target paths (``_local_stat_exists`` starts with ``os.lstat``).
        def fake(path, *args, **kwargs):
            if isinstance(path, (str, os.PathLike)):
                fs_path = os.fspath(path)
                if isinstance(fs_path, str) and os.path.normcase(os.path.abspath(fs_path)) in eio_paths:
                    raise OSError(errno.EIO, "I/O error")
            return real(path, *args, **kwargs)

        return fake

    r = runner_mod.LeanRunner(runner_mod.RunnerConfig(mode="local", default_timeout_seconds=10))
    calls: list[str] = []
    monkeypatch.setattr(r, "run_bash", lambda script, **kw: calls.append(script) or (0, "", ""))
    monkeypatch.setattr(r, "write_text", lambda *a, **kw: calls.append("write_text"))
    monkeypatch.setattr(lp.os, "stat", _eio_on_targets(real_stat))
    monkeypatch.setattr(lp.os, "lstat", _eio_on_targets(real_lstat))

    assert lp._probe_path_exists(r, str(good_path)) is None
    assert lp._probe_path_exists(r, str(log)) is None
    assert lp._probe_path_exists(r, str(ws / "src" / "Lemmas" / "Nope.lean")) is False
    assert lp._probe_path_exists(r, str(ws / "Challenge.lean" / "child")) is False  # under a regular file: absent
    assert lp._probe_path_exists(r, str(ws / "Challenge.lean")) is True

    res = lp.submit_lemma(
        project_id="eio-demo", lemma_ref="good", code="theorem good : True := True.intro\n", runner=r, db_path=pf_db,
    )
    assert res["accepted"] is False and res["retryable"] is True and res["stage"] == "snapshot_failed", res
    assert calls == []
    assert _attempt_count(pf_db, "eio-demo") == 0

    v = store.create_verification(
        project_id="eio-demo", mode="plain", challenge_sha256="a" * 64, solution_sha256="b" * 64,
        log_path=str(log), db_path=pf_db,
    )
    rec = lp.reconcile_running_verification("eio-demo", runner=r, db_path=pf_db)
    assert rec["id"] == v["id"] and rec["status"] == "running"
    assert "comparator log unreadable: could not determine whether comparator log exists" in rec["reconcile_note"]
    assert store.get_running_verification("eio-demo", db_path=pf_db)["id"] == v["id"]

    monkeypatch.setattr(lp.os, "stat", real_stat)
    monkeypatch.setattr(lp.os, "lstat", real_lstat)
    assert good_path.read_bytes() == original and log.exists()


def test_wsl_path_probe_script_reports_unknown_for_unsearchable_directory(tmp_path: Path, monkeypatch):
    """Live POSIX check of the exact ``_WSL_PATH_PROBE_SH`` (python3 branch where available, and the shell fallback):
    a path inside a ``chmod 000`` directory is UNKNOWN (``None``), never ABSENT; a missing path in a readable directory
    is ABSENT (``False``); an existing file is EXISTS (``True``). Skipped without POSIX bash, or as root."""
    import os
    import shutil
    import subprocess

    import pytest

    bash = shutil.which("bash")
    if os.name != "posix" or bash is None:
        pytest.skip("POSIX bash unavailable")
    if getattr(os, "geteuid", lambda: -1)() == 0:
        pytest.skip("root bypasses chmod 000 directory restrictions")
    api = _load_api_module()
    lp = api._mod("lean_project")
    runner_mod = api._mod("runner")

    present = tmp_path / "present.log"
    present.write_text("x", encoding="utf-8")
    missing = tmp_path / "missing.log"
    locked = tmp_path / "locked"
    locked.mkdir()
    hidden = locked / "inside.log"
    hidden.write_text("x", encoding="utf-8")

    envs = [("default PATH", dict(os.environ))]
    dirname_bin = shutil.which("dirname")
    if dirname_bin:
        # Fallback branch: a PATH holding only ``dirname``, so ``command -v python3`` fails.
        fallback_bin = tmp_path / "fallback-bin"
        fallback_bin.mkdir()
        os.symlink(dirname_bin, fallback_bin / "dirname")
        envs.append(("shell fallback", {**os.environ, "PATH": str(fallback_bin)}))

    def _wsl_runner(env):
        r = runner_mod.LeanRunner(runner_mod.RunnerConfig(mode="wsl", wsl_distro="Ubuntu"))

        def _real_bash(script, *, args=None, cwd=None, stdin_text=None, timeout=120):
            done = subprocess.run(
                [bash, "-c", script, "_", *(args or [])], capture_output=True, text=True, timeout=timeout, env=env
            )
            return done.returncode, done.stdout, done.stderr

        monkeypatch.setattr(r, "run_bash", _real_bash)
        return r

    locked.chmod(0o000)
    try:
        for label, env in envs:
            for path, word, expected in ((hidden, "UNKNOWN", None), (missing, "ABSENT", False), (present, "EXISTS", True)):
                done = subprocess.run(
                    [bash, "-c", lp._WSL_PATH_PROBE_SH, "_", str(path)], capture_output=True, text=True, timeout=30,
                    env=env,
                )
                assert (done.returncode, done.stdout.strip()) == (0, word), (label, path, done.stderr)
                assert lp._probe_path_exists(_wsl_runner(env), str(path)) is expected, (label, path)
    finally:
        locked.chmod(0o755)


def test_reconcile_rereads_exit_sentinel_written_just_before_liveness_probe(pf_db, monkeypatch):
    """Aged run: the sentinel is absent at the first look, then the comparator writes ``0`` + its log and exits right
    before the liveness probe (``DEAD``). The run is re-read and accepted, not discarded as an ``error`` orphan; a run
    whose sentinel is still absent after a DEAD answer is still closed as an orphan."""
    import time

    api = _load_api_module()
    store = api._mod("store")
    lp = api._mod("lean_project")
    runner_mod = api._mod("runner")
    store.reset_schema_cache()

    r, files, _failing, _scripts = _fake_wsl_runner(runner_mod, monkeypatch)
    log_path = "/home/u/ws/logs/comparator-plain-1.log"
    exit_path = f"{log_path}.exit"
    v = _create_wsl_comparator_row(store, pf_db, "wsl-race", log_path)

    real_get = lp.store.get_running_verification

    def _aged_running(project_id, *, db_path=None):
        row = real_get(project_id, db_path=db_path)
        return {**row, "started_at": time.time() - (lp.RECONCILE_GRACE_SECONDS + 100)} if row else row

    monkeypatch.setattr(lp.store, "get_running_verification", _aged_running)

    inner = r.run_bash
    alive_probes: list[str] = []

    def _racing_run_bash(script, **kw):
        if 'pidfile="${log}.pid"' in script:
            alive_probes.append((kw.get("args") or [""])[0])
            # The comparator finished between the sentinel probe and this liveness probe.
            files[log_path] = _comparator_log("", _CHECKER_OK)
            files[exit_path] = "0\n"
        return inner(script, **kw)

    monkeypatch.setattr(r, "run_bash", _racing_run_bash)
    rec = lp.reconcile_running_verification("wsl-race", runner=r, db_path=pf_db)
    assert rec["id"] == v["id"] and rec["status"] == "accepted" and rec["exit_code"] == 0, rec
    assert rec["kernels"] == ["nanoda", "lean-default"]
    assert alive_probes == [log_path]
    assert store.get_project("wsl-race", db_path=pf_db)["status"] == "verified"

    # No race: the sentinel is still absent after the DEAD answer, so the aged run is closed as an orphan.
    monkeypatch.setattr(r, "run_bash", inner)
    v2 = _create_wsl_comparator_row(store, pf_db, "wsl-dead", "/home/u/ws2/logs/comparator-plain-1.log")
    rec2 = lp.reconcile_running_verification("wsl-dead", runner=r, db_path=pf_db)
    assert rec2["id"] == v2["id"] and rec2["status"] == "error" and rec2["kernels"] == []
    assert "retry proof_verify" in (rec2.get("output_tail") or "")


def test_reconcile_bounds_permanently_unreadable_exit_sentinel(pf_db, tmp_path: Path, monkeypatch):
    """A ``.exit`` sentinel that exists but can never be read (``PermissionError``) leaves the row ``running`` only
    within the comparator timeout; past it, a still-live comparator is stopped and the row is closed as ``error`` with
    no kernel receipts, so the project is never wedged."""
    import time

    api = _load_api_module()
    store = api._mod("store")
    lp = api._mod("lean_project")
    runner_mod = api._mod("runner")
    store.reset_schema_cache()

    ws = tmp_path / "sentinel-ws"
    (ws / "logs").mkdir(parents=True)
    store.create_project(
        project_id="cmp-sentinel", title="cmp-sentinel", description="", workspace_path=str(ws), runner_mode="local",
        wsl_distro="", challenge_sha256="a" * 64, theorem_names=["Demo.main"],
        root_lemmas=[{"name": "Demo.main", "statement": "theorem main : True"}], db_path=pf_db,
    )
    log = ws / "logs" / "comparator-plain-1.log"
    log.write_bytes(_comparator_log("", _CHECKER_OK).encode("utf-8"))
    exit_file = Path(f"{log}.exit")
    exit_file.write_bytes(b"0\n")
    v = store.create_verification(
        project_id="cmp-sentinel", mode="plain", challenge_sha256="a" * 64, solution_sha256="b" * 64,
        log_path=str(log), db_path=pf_db,
    )

    class NoReadSentinelRunner(_local_path_runner_cls(runner_mod)):
        def read_text(self, path):
            if path == str(exit_file):
                raise PermissionError(13, "Permission denied", path)
            return super().read_text(path)

    r = NoReadSentinelRunner(runner_mod.RunnerConfig(mode="local", comparator_timeout_seconds=60))
    alive_calls: list[str] = []
    kill_calls: list[str] = []
    monkeypatch.setattr(lp, "_is_comparator_alive", lambda runner, p: alive_calls.append(p) or True)
    monkeypatch.setattr(lp, "_kill_comparator", lambda runner, p: kill_calls.append(p))

    rec1 = lp.reconcile_running_verification("cmp-sentinel", runner=r, db_path=pf_db)
    assert rec1["id"] == v["id"] and rec1["status"] == "running"
    assert "comparator exit sentinel unreadable" in rec1["reconcile_note"]
    assert alive_calls == [] and kill_calls == []

    # Aged 120 s: past the 60 s plain budget. The live comparator is stopped first, then the row is closed.
    real_get = lp.store.get_running_verification

    def _aged_running(project_id, *, db_path=None):
        row = real_get(project_id, db_path=db_path)
        return {**row, "started_at": time.time() - 120} if row else row

    monkeypatch.setattr(lp.store, "get_running_verification", _aged_running)
    rec2 = lp.reconcile_running_verification("cmp-sentinel", runner=r, db_path=pf_db)
    assert rec2["id"] == v["id"] and rec2["status"] == "error" and rec2["kernels"] == []
    assert "Comparator exit sentinel unreadable after timeout" in (rec2.get("output_tail") or "")
    assert alive_calls == [str(log)] and kill_calls == [str(log)]
    assert real_get("cmp-sentinel", db_path=pf_db) is None
    assert store.get_project("cmp-sentinel", db_path=pf_db)["status"] != "verified"


def test_reconcile_rejects_malformed_exit_sentinel_without_crashing(pf_db, tmp_path: Path):
    """A non-canonical ``.exit`` value never raises and never counts as exit 0: ``--1`` (passes
    ``lstrip("-").isdigit()`` but not ``int``), ``0_0`` / ``+0`` (``int()`` reads them as 0), ``00``, ``256`` and a
    value beyond SQLite's 64-bit integers are all rejected fail-closed with no exit code and no kernel receipts, even
    though each log carries a full accepting checker section. Only canonical ASCII ``0``..``255`` is an exit code."""
    api = _load_api_module()
    store = api._mod("store")
    lp = api._mod("lean_project")
    runner_mod = api._mod("runner")
    store.reset_schema_cache()

    ws = tmp_path / "malformed-ws"
    (ws / "logs").mkdir(parents=True)
    store.create_project(
        project_id="cmp-malformed", title="cmp-malformed", description="", workspace_path=str(ws),
        runner_mode="local", wsl_distro="", challenge_sha256="a" * 64, theorem_names=["Demo.main"],
        root_lemmas=[{"name": "Demo.main", "statement": "theorem main : True"}], db_path=pf_db,
    )
    log = ws / "logs" / "comparator-plain-1.log"
    log.write_bytes(_comparator_log("", _CHECKER_OK).encode("utf-8"))
    Path(f"{log}.exit").write_bytes(b"--1\n")
    v = store.create_verification(
        project_id="cmp-malformed", mode="plain", challenge_sha256="a" * 64, solution_sha256="b" * 64,
        log_path=str(log), db_path=pf_db,
    )
    r = _local_path_runner_cls(runner_mod)(runner_mod.RunnerConfig(mode="local"))
    rec = lp.reconcile_running_verification("cmp-malformed", runner=r, db_path=pf_db)
    assert rec["id"] == v["id"] and rec["status"] == "rejected"
    assert rec["exit_code"] is None and rec["kernels"] == []
    assert store.get_project("cmp-malformed", db_path=pf_db)["status"] != "verified"

    def _reconcile_with_sentinel(n: int, raw: bytes) -> tuple[dict, dict]:
        log_n = ws / "logs" / f"comparator-plain-{n}.log"
        log_n.write_bytes(_comparator_log("", _CHECKER_OK).encode("utf-8"))
        Path(f"{log_n}.exit").write_bytes(raw)
        v_n = store.create_verification(
            project_id="cmp-malformed", mode="plain", challenge_sha256="a" * 64, solution_sha256="b" * 64,
            log_path=str(log_n), db_path=pf_db,
        )
        # Never raises (no ValueError from ``int``, no OverflowError from SQLite).
        return v_n, lp.reconcile_running_verification("cmp-malformed", runner=r, db_path=pf_db)

    malformed = (
        b"0_0\n", b"+0\n", b"00\n", b"--1\n", b"256\n", b"9223372036854775808\n",
        # Raw bytes are validated as written, never stripped: whitespace around the code, a second newline or a NUL.
        b"\t0\n", b" 0\n", b"0 \n", b"0\n\n", b"0\x00\n",
    )
    for n, raw in enumerate(malformed, start=2):
        v_n, rec_n = _reconcile_with_sentinel(n, raw)
        assert rec_n["id"] == v_n["id"] and rec_n["status"] == "rejected", raw
        assert rec_n["exit_code"] is None and rec_n["kernels"] == [], raw
        assert store.get_running_verification("cmp-malformed", db_path=pf_db) is None, raw
        assert store.get_project("cmp-malformed", db_path=pf_db)["status"] != "verified", raw

    # Canonical codes are kept: 255 is a (nonzero) exit code, and the same log with exactly ``0`` is accepted.
    v_n, rec_n = _reconcile_with_sentinel(20, b"255\n")
    assert rec_n["id"] == v_n["id"] and rec_n["status"] == "rejected" and rec_n["exit_code"] == 255
    assert rec_n["kernels"] == []
    v_n, rec_n = _reconcile_with_sentinel(21, b"0\n")
    assert rec_n["id"] == v_n["id"] and rec_n["status"] == "accepted" and rec_n["exit_code"] == 0
    assert store.get_project("cmp-malformed", db_path=pf_db)["status"] == "verified"


def test_wsl_exit_sentinel_is_read_as_exact_bytes(pf_db, tmp_path: Path, monkeypatch):
    """Over WSL, ``LeanRunner.run_bash`` drops NUL bytes from stdout, so a ``cat`` of ``0\\x00\\n`` would read as
    ``0``. ``_read_exit_sentinel_bytes`` transfers the sentinel base64-encoded: the NUL survives and the run is
    rejected. A failed read raises instead of returning empty bytes. ``_WSL_READ_B64_SH`` itself is checked under
    real POSIX bash (python3 branch where available, and the ``base64`` fallback)."""
    import base64
    import os
    import shutil
    import subprocess

    import pytest

    api = _load_api_module()
    store = api._mod("store")
    lp = api._mod("lean_project")
    runner_mod = api._mod("runner")
    store.reset_schema_cache()

    # The helper on a real WSL runner: exact bytes back, nonzero exit or invalid base64 raises.
    wsl = runner_mod.LeanRunner(runner_mod.RunnerConfig(mode="wsl", wsl_distro="Ubuntu"))
    nul_b64 = base64.b64encode(b"0\x00\n").decode("ascii")
    for reply, expected in (((0, nul_b64 + "\n", ""), b"0\x00\n"), ((0, "", ""), b"")):
        monkeypatch.setattr(wsl, "run_bash", lambda script, _reply=reply, **kw: _reply)
        assert lp._read_exit_sentinel_bytes(wsl, "/home/u/ws/logs/x.log.exit") == expected
    for reply, exc_type in (
        ((1, "", "No such file"), OSError), ((127, nul_b64, "wsl failed"), OSError), ((0, "!!", ""), ValueError),
    ):
        monkeypatch.setattr(wsl, "run_bash", lambda script, _reply=reply, **kw: _reply)
        with pytest.raises(exc_type):
            lp._read_exit_sentinel_bytes(wsl, "/home/u/ws/logs/x.log.exit")

    # End to end: a fully accepting log with a ``0\x00\n`` sentinel is rejected, not accepted as exit 0.
    r, files, _failing, scripts = _fake_wsl_runner(runner_mod, monkeypatch)
    log_path = "/home/u/ws/logs/comparator-plain-1.log"
    files[log_path] = _comparator_log("", _CHECKER_OK)
    files[f"{log_path}.exit"] = "0\x00\n"
    v = _create_wsl_comparator_row(store, pf_db, "wsl-nul", log_path)
    rec = lp.reconcile_running_verification("wsl-nul", runner=r, db_path=pf_db)
    assert rec["id"] == v["id"] and rec["status"] == "rejected", rec
    assert rec["exit_code"] is None and rec["kernels"] == []
    assert store.get_project("wsl-nul", db_path=pf_db)["status"] != "verified"
    assert lp._WSL_READ_B64_SH in scripts

    # The script itself, under real bash, on a file holding ``0\x00\n``.
    bash = shutil.which("bash")
    if os.name != "posix" or bash is None:
        pytest.skip("POSIX bash unavailable")
    sentinel = tmp_path / "nul.log.exit"
    sentinel.write_bytes(b"0\x00\n")
    envs = [("default PATH", dict(os.environ))]
    base64_bin = shutil.which("base64")
    if base64_bin:
        # Fallback branch: a PATH holding only ``base64``, so ``command -v python3`` fails.
        fallback_bin = tmp_path / "fallback-bin"
        fallback_bin.mkdir()
        os.symlink(base64_bin, fallback_bin / "base64")
        envs.append(("base64 fallback", {**os.environ, "PATH": str(fallback_bin)}))
    for label, env in envs:
        done = subprocess.run(
            [bash, "-c", lp._WSL_READ_B64_SH, "_", str(sentinel)], capture_output=True, timeout=30, env=env
        )
        assert done.returncode == 0, (label, done.stderr)
        assert b"\x00" not in done.stdout, label
        assert base64.b64decode(b"".join(done.stdout.split()), validate=True) == b"0\x00\n", label
        missing = subprocess.run(
            [bash, "-c", lp._WSL_READ_B64_SH, "_", str(tmp_path / "absent.exit")], capture_output=True, timeout=30,
            env=env,
        )
        assert missing.returncode != 0, label


def test_same_second_comparator_launches_get_distinct_logs(pf_db, tmp_path: Path, monkeypatch):
    """Two launches within the same second (``time.time`` frozen) get distinct log paths, so the second verification
    never inherits the first run's log or ``.exit`` verdict."""
    import hashlib
    import threading
    import types

    api = _load_api_module()
    store = api._mod("store")
    lp = api._mod("lean_project")
    runner_mod = api._mod("runner")
    store.reset_schema_cache()

    ws = tmp_path / "launch-ws"
    (ws / "logs").mkdir(parents=True)
    (ws / "src").mkdir()
    chal = b"theorem main : True := by sorry\n"
    (ws / "Challenge.lean").write_bytes(chal)
    (ws / "src" / "Main.lean").write_bytes(b"theorem main : True := trivial\n")
    store.create_project(
        project_id="cmp-launch", title="cmp-launch", description="", workspace_path=str(ws), runner_mode="local",
        wsl_distro="", challenge_sha256=hashlib.sha256(chal).hexdigest(), theorem_names=["Demo.main"],
        root_lemmas=[{"name": "Demo.main", "statement": "theorem main : True"}], db_path=pf_db,
    )

    spawned: list[list[str]] = []

    class LaunchRunner(_local_path_runner_cls(runner_mod)):
        def spawn_detached_bash(self, script, args=None, cwd=None):
            spawned.append(list(args or []))  # no process: the test plays the comparator

        def run_bash(self, script, *, args=None, cwd=None, stdin_text=None, timeout=120):
            return (0, "DEAD\n", "")

    class _NoThread:
        """The poller is not started; the test reconciles explicitly (deterministic, no sleeping thread)."""

        def __init__(self, *a, **kw):
            pass

        def start(self):
            pass

    monkeypatch.setattr(
        lp, "threading",
        types.SimpleNamespace(Thread=_NoThread, Event=threading.Event, RLock=threading.RLock, Lock=threading.Lock),
    )
    frozen = 1_700_000_000.0
    monkeypatch.setattr(lp.time, "time", lambda: frozen)
    r = LaunchRunner(runner_mod.RunnerConfig(mode="local"))

    first = lp.start_comparator(project_id="cmp-launch", mode="plain", runner=r, db_path=pf_db)["verification"]
    log1 = first["log_path"]
    assert spawned[-1][0] == log1 and Path(log1).name.startswith(f"comparator-plain-{int(frozen)}-")
    Path(log1).write_bytes(_comparator_log("", _CHECKER_OK).encode("utf-8"))
    Path(f"{log1}.exit").write_bytes(b"0\n")
    rec1 = lp.reconcile_running_verification("cmp-launch", runner=r, db_path=pf_db)
    assert rec1["id"] == first["id"] and rec1["status"] == "accepted"

    second = lp.start_comparator(project_id="cmp-launch", mode="plain", runner=r, db_path=pf_db)["verification"]
    log2 = second["log_path"]
    assert second["id"] != first["id"] and spawned[-1][0] == log2
    assert log2 != log1 and Path(log2).name.startswith(f"comparator-plain-{int(frozen)}-")
    assert not Path(log2).exists() and not Path(f"{log2}.exit").exists()
    # The first run's accepting log and ``.exit`` are not the second run's: it stays running (no verdict yet).
    rec2 = lp.reconcile_running_verification("cmp-launch", runner=r, db_path=pf_db)
    assert rec2["id"] == second["id"] and rec2["status"] == "running"
    assert store.get_verification(second["id"], db_path=pf_db)["status"] == "running"


def test_dangling_or_looping_symlink_is_unknown_not_absent(pf_db, tmp_path: Path, monkeypatch):
    """A dangling symlink (``Foo.lean -> Bar.lean``) or a symlink loop is "unknown", never "absent": locally
    (``_local_stat_exists``) and from ``_WSL_PATH_PROBE_SH`` (python3 branch where available, and the shell
    fallback). A submission targeting the dangling link is refused before writing, so it never creates ``Bar.lean``
    through the link and the link stays intact. Skipped where POSIX bash or symlinks are unavailable."""
    import os
    import shutil
    import subprocess

    import pytest

    bash = shutil.which("bash")
    if os.name != "posix" or bash is None:
        pytest.skip("POSIX bash unavailable")
    api = _load_api_module()
    store = api._mod("store")
    lp = api._mod("lean_project")
    runner_mod = api._mod("runner")
    store.reset_schema_cache()

    ws = tmp_path / "symlink-ws"
    _good_path, _original = _submission_fixture(store, pf_db, ws, "symlink-demo")
    lemmas = ws / "src" / "Lemmas"
    foo = lemmas / "Foo.lean"
    bar = lemmas / "Bar.lean"
    loop_a = lemmas / "LoopA.lean"
    loop_b = lemmas / "LoopB.lean"
    try:
        os.symlink("Bar.lean", foo)  # relative target, which does not exist
        os.symlink("LoopB.lean", loop_a)
        os.symlink("LoopA.lean", loop_b)
    except (OSError, NotImplementedError) as exc:
        pytest.skip(f"symlinks unavailable: {exc}")
    assert foo.is_symlink() and not bar.exists()

    local = runner_mod.LeanRunner(runner_mod.RunnerConfig(mode="local", default_timeout_seconds=10))
    for link in (foo, loop_a, loop_b):
        assert lp._local_stat_exists(str(link)) is None, link
        assert lp._probe_path_exists(local, str(link)) is None, link

    envs = [("default PATH", dict(os.environ))]
    dirname_bin = shutil.which("dirname")
    if dirname_bin:
        # Fallback branch: a PATH holding only ``dirname``, so ``command -v python3`` fails.
        fallback_bin = tmp_path / "fallback-bin"
        fallback_bin.mkdir()
        os.symlink(dirname_bin, fallback_bin / "dirname")
        envs.append(("shell fallback", {**os.environ, "PATH": str(fallback_bin)}))
    for label, env in envs:
        for link in (foo, loop_a, loop_b):
            done = subprocess.run(
                [bash, "-c", lp._WSL_PATH_PROBE_SH, "_", str(link)], capture_output=True, text=True, timeout=30,
                env=env,
            )
            assert (done.returncode, done.stdout.strip()) == (0, "UNKNOWN"), (label, link, done.stderr)
        # A resolving symlink still EXISTS.
        good_link = lemmas / f"GoodLink-{len(label)}.lean"
        os.symlink("Good.lean", good_link)
        done = subprocess.run(
            [bash, "-c", lp._WSL_PATH_PROBE_SH, "_", str(good_link)], capture_output=True, text=True, timeout=30,
            env=env,
        )
        assert (done.returncode, done.stdout.strip()) == (0, "EXISTS"), (label, done.stderr)

    # The submission is refused at the snapshot: nothing is written, built or rolled back.
    calls: list[str] = []
    monkeypatch.setattr(local, "run_bash", lambda script, **kw: calls.append(script) or (0, "", ""))
    monkeypatch.setattr(local, "write_text", lambda *a, **kw: calls.append("write_text"))
    res = lp.submit_lemma(
        project_id="symlink-demo", lemma_ref="good", code="theorem good : True := True.intro\n",
        module_path="src/Lemmas/Foo.lean", runner=local, db_path=pf_db,
    )
    assert res["accepted"] is False and res["retryable"] is True and res["stage"] == "snapshot_failed", res
    assert calls == []
    assert not bar.exists() and foo.is_symlink() and os.readlink(foo) == "Bar.lean"
    assert _attempt_count(pf_db, "symlink-demo") == 0


def test_restore_file_with_unknown_prior_state_keeps_source_and_removes_artifacts(tmp_path: Path, monkeypatch):
    """``prev_existed=None``: the source is neither deleted nor rebuilt, compiled artifacts are removed, and the
    warning says existence could not be determined."""
    api = _load_api_module()
    lp = api._mod("lean_project")
    runner_mod = api._mod("runner")
    src = tmp_path / "ws" / "src" / "Lemmas" / "Good.lean"
    src.parent.mkdir(parents=True)
    src.write_bytes(b"theorem good : True := trivial\n")
    rebuilds: list[list[str]] = []
    rm_calls: list[list[str]] = []
    monkeypatch.setattr(
        lp, "_run_locked_lake_build", lambda r, ws, mods, timeout=240: rebuilds.append(list(mods)) or (0, "", "")
    )

    class RestoreRunner:
        mode = "local"
        config = runner_mod.RunnerConfig(mode="local", default_timeout_seconds=10)

        def write_text(self, p, text):
            raise AssertionError("must not write")

        def run_bash(self, script, args=None, cwd=None, stdin_text=None, timeout=10):
            assert "set -- rm -f -- " in script
            rm_calls.append([cwd, *(args or [])])  # [cwd, module path]
            return (0, "", "")

    ws = str(tmp_path / "ws")
    warning = lp._restore_file(RestoreRunner(), ws, str(src), "Lemmas.Good", None, None, rebuild_olean=True)
    assert src.read_bytes() == b"theorem good : True := trivial\n"
    assert rebuilds == [] and rm_calls == [[ws, "Lemmas/Good"]]
    assert warning and "could not determine whether" in warning and "source left untouched" in warning
