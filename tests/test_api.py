"""FastAPI route tests for dashboard/plugin_api.py."""

from __future__ import annotations

import importlib.util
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

        def run_bash(self, script, args=None, cwd=None, timeout=30):
            if "lake build" in script:
                return (0, "Build completed successfully", "")
            if "lake env lean --stdin" in script and args:
                bridge_calls.append(args[0])
                return (0, next_axioms[0], "")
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
    assert any("example : False := (_root_.Demo.disproof_main) (_root_.Demo.main_theorem)" in b for b in bridge_calls)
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

        def write_text(self, p: str, text: str) -> None:
            path = Path(p)
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(text.encode("utf-8"))

        def run_bash(self, script, args=None, cwd=None, timeout=30):
            if "lake build" in script:
                return (0, "Build completed successfully", "")
            if "lake env lean --stdin" in script:
                return (0, "'D.refute' depends on axioms: [propext, Classical.choice, Quot.sound]", "")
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
    log2.write_text("nanoda kernel accepts the solution\nLean default kernel accepts the solution\nYour solution is okay!\n", encoding="utf-8")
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


def _reconcile_finished_comparator(api, pf_db, tmp_path: Path, name: str, exit_text: str, log_text: str):
    """Reconcile a comparator run that already wrote ``.exit``; return its row and why the campaign would pause."""
    store = api._mod("store")
    runner_mod = api._mod("runner")
    store.reset_schema_cache()

    log = tmp_path / name / "logs" / "comparator-paranoid-1.log"
    log.parent.mkdir(parents=True)
    log.write_text(log_text, encoding="utf-8")
    Path(f"{log}.exit").write_text(exit_text, encoding="utf-8")
    store.create_project(
        project_id=name,
        title=name,
        description="",
        workspace_path=str(tmp_path / name),
        runner_mode="local",
        wsl_distro="",
        challenge_sha256="a" * 64,
        theorem_names=[],
        root_lemmas=[],
        db_path=pf_db,
    )
    store.create_verification(
        project_id=name,
        mode="paranoid",
        challenge_sha256="a" * 64,
        solution_sha256="b" * 64,
        log_path=str(log),
        db_path=pf_db,
    )
    r = runner_mod.LeanRunner(runner_mod.RunnerConfig(mode="local"))
    row = api._mod("lean_project").reconcile_running_verification(name, runner=r, db_path=pf_db)
    detail = store.get_project_detail(name, db_path=pf_db)
    return row, api._mod("campaigns").comparator_retry_stop_reason(detail)


def test_reconcile_marks_comparator_run_without_verdict_as_error(pf_db, tmp_path: Path):
    """A run that crashed, or that never started, is an error to retry and not a rejection."""
    api = _load_api_module()
    runs = {
        # Every failed kernel prints "rejected", Lean's own included; only the first one's code is logged.
        "killed": (
            "1\n",
            "nanoda kernel accepts the solution\n"
            "con-leche kernel rejected the solution\n"
            "con-ron kernel rejected the solution\n"
            "Running Lean default kernel on solution\n"
            "error: con-leche exited with 137\n"
            "Lean default kernel rejected the solution\n",
            "con-leche exited with 137 (SIGKILL",
        ),
        "stack-overflow": (
            "1\n",
            "nanoda kernel rejected the solution\n"
            "Running Lean default kernel on solution\n"
            "error: nanoda exited with 134\n"
            "Lean default kernel accepts the solution\n",
            "nanoda exited with 134 (SIGABRT",
        ),
        "failed-allocation": (
            "1\n",
            "con-ron kernel rejected the solution\n"
            "Running Lean default kernel on solution\n"
            "error: con-ron exited with 134\n"
            "Lean default kernel accepts the solution\n",
            "con-ron exited with 134 (SIGABRT",
        ),
        "export": (
            "1\n",
            "Building Main\nerror: Child exited with 139\nExporting #[...] from Main\n",
            "Child exited with 139 (SIGSEGV",
        ),
        "comparator": ("143\n", "", "lake comparator exited with 143 (SIGTERM"),
        "no-bwrap": (
            "2\n",
            "error: `lake comparator` needs `bwrap` to sandbox the code it checks, and it was not found.\n",
            "lake comparator exited with 2.",
        ),
    }
    for name, (exit_text, log_text, cause) in runs.items():
        row, pause = _reconcile_finished_comparator(api, pf_db, tmp_path, name, exit_text, log_text)
        assert row["status"] == "error", name
        assert row["exit_code"] == int(exit_text), name
        assert row["output_tail"].startswith(log_text or "[No verdict") and cause in row["output_tail"], name
        assert ("other steps" in row["output_tail"]) == (name == "killed"), name
        assert pause is None, name


def test_reconcile_keeps_other_comparator_failures_rejected(pf_db, tmp_path: Path):
    """Any other failed step stays rejected, whatever the solution printed before the comparator's own error."""
    api = _load_api_module()
    runs = {
        "kernels": (
            "nanoda kernel rejected the solution\n"
            "con-leche kernel rejected the solution\n"
            "Running Lean default kernel on solution\n"
            "error: nanoda exited with 101\n"
            "Lean default kernel rejected the solution\n"
        ),
        "declined": (
            "con-ron kernel rejected the solution\n"
            "Running Lean default kernel on solution\n"
            "error: con-ron exited with 2\n"
            "Lean default kernel accepts the solution\n"
        ),
        # With LEAN_ABORT_ON_PANIC=1, lean4lean panics and aborts on some proofs it rejects.
        "lean4lean": (
            "lean4lean kernel rejected the solution\n"
            "con-ron kernel rejected the solution\n"
            "Running Lean default kernel on solution\n"
            "error: lean4lean exited with 134\n"
            "Lean default kernel rejected the solution\n"
        ),
        # A solution can fake that line while it builds, or in the name of an axiom, but not at the end.
        "axiom": (
            "Building Main\n"
            "info: src/Main.lean:1:0: printed by #eval\n"
            "error: fake exited with 137\n"
            "Build completed successfully (3 jobs).\n"
            "error: Illegal axiom detected: '\u00aba\n"
            "error: con-leche exited with 137\n"
            "b\u00bb'\n"
            "Exporting #[...] from Main\n"
        ),
        "empty-log": "",
    }
    for name, log_text in runs.items():
        row, pause = _reconcile_finished_comparator(api, pf_db, tmp_path, name, "1\n", log_text)
        assert row["status"] == "rejected", name
        assert row["output_tail"] == log_text, name
        assert pause is not None and "rejected" in pause, name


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
            if "lake env lean --stdin" in script:
                if stdin_text is not None:
                    audit_inputs.append(stdin_text)
                    return (0, "'good' depends on axioms: [sorryAx]\n", "")
                return (0, "'disproof_main' depends on axioms: [sorryAx]\n", "")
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
    assert any("#print axioms _root_.good" in src for src in audit_inputs)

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
