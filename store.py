"""Durable SQLite ledger for proof projects, lemma DAGs, attempts, and comparator verdicts.

All state lives under ``<hermes home>/plugin-data/proof-finder/data.db`` via Hermes's
public ``plugins.plugin_storage`` API so it follows the active profile and survives
plugin updates. Never cache a single DB connection across profile switches.
"""

from __future__ import annotations

import json
import os
import re
import sqlite3
import threading
import time
from contextlib import contextmanager
from pathlib import Path
from typing import Any, Iterator, Optional

PLUGIN_ID = "proof-finder"

STANDARD_AXIOMS = frozenset({"propext", "Quot.sound", "Classical.choice"})

VALID_PROJECT_STATUSES = frozenset({"open", "working", "proved", "verified", "disproved", "failed"})
VALID_LEMMA_STATUSES = frozenset({"open", "working", "proved", "disproved", "verified", "blocked"})
VALID_ATTEMPT_OUTCOMES = frozenset(
    {"failed", "stalled", "partial", "proved", "disproved", "strategy_refuted", "error"}
)
VALID_VERIFICATION_MODES = frozenset({"plain", "paranoid", "disproof"})
VALID_VERIFICATION_STATUSES = frozenset({"running", "accepted", "rejected", "error"})
VALID_DRAFT_STATUSES = frozenset({"proposed", "locked", "dismissed"})
VALID_CAMPAIGN_STATUSES = frozenset({"running", "paused", "exhausted", "verified", "disproved", "error"})
VALID_ROUND_STATUSES = frozenset({"queued", "running", "completed", "blocked", "cancelled", "error"})
VALID_CAMPAIGN_PHASES = frozenset({"research", "formalize", "direct"})
VALID_MANUSCRIPT_STATUSES = frozenset({"drafting", "under_review", "needs_revision", "approved", "refuted", "superseded"})
WRITABLE_MANUSCRIPT_STATUSES = frozenset({"drafting", "under_review", "superseded"})
MAX_ACTIVE_DRAFT_MANUSCRIPTS = 2
VALID_PAPER_STATUSES = frozenset({"authoring", "refereeing", "revising", "approved", "needs_review", "paused", "error"})

_SLUG_RE = re.compile(r"^[a-z0-9][a-z0-9_-]{0,63}$")
_SCHEMA_LOCK = threading.Lock()
_INITIALIZED_PATHS: set[str] = set()

_SCHEMA_SQL = """
CREATE TABLE IF NOT EXISTS projects (
    id TEXT PRIMARY KEY,
    title TEXT NOT NULL,
    description TEXT NOT NULL DEFAULT '',
    workspace_path TEXT NOT NULL,
    runner_mode TEXT NOT NULL,
    wsl_distro TEXT NOT NULL DEFAULT 'Ubuntu',
    challenge_sha256 TEXT NOT NULL,
    theorem_names_json TEXT NOT NULL,
    status TEXT NOT NULL DEFAULT 'open',
    created_at REAL NOT NULL,
    updated_at REAL NOT NULL
);

CREATE TABLE IF NOT EXISTS lemmas (
    id TEXT PRIMARY KEY,
    project_id TEXT NOT NULL REFERENCES projects(id) ON DELETE CASCADE,
    name TEXT NOT NULL,
    module_path TEXT NOT NULL,
    statement TEXT NOT NULL,
    is_root INTEGER NOT NULL DEFAULT 0,
    status TEXT NOT NULL DEFAULT 'open',
    assigned_worker TEXT NOT NULL DEFAULT '',
    axioms_json TEXT NOT NULL DEFAULT '[]',
    last_error TEXT NOT NULL DEFAULT '',
    code TEXT NOT NULL DEFAULT '',
    attempts_count INTEGER NOT NULL DEFAULT 0,
    created_at REAL NOT NULL,
    updated_at REAL NOT NULL,
    UNIQUE(project_id, name)
);

CREATE TABLE IF NOT EXISTS lemma_deps (
    parent_lemma_id TEXT NOT NULL REFERENCES lemmas(id) ON DELETE CASCADE,
    child_lemma_id TEXT NOT NULL REFERENCES lemmas(id) ON DELETE CASCADE,
    PRIMARY KEY (parent_lemma_id, child_lemma_id)
);

CREATE TABLE IF NOT EXISTS attempts (
    id INTEGER PRIMARY KEY AUTOINCREMENT,
    project_id TEXT NOT NULL REFERENCES projects(id) ON DELETE CASCADE,
    lemma_id TEXT NOT NULL REFERENCES lemmas(id) ON DELETE CASCADE,
    worker_id TEXT NOT NULL DEFAULT '',
    model TEXT NOT NULL DEFAULT '',
    strategy TEXT NOT NULL,
    outcome TEXT NOT NULL,
    sorry_count INTEGER NOT NULL DEFAULT 0,
    error_count INTEGER NOT NULL DEFAULT 0,
    diagnostics_json TEXT NOT NULL DEFAULT '[]',
    lesson TEXT NOT NULL DEFAULT '',
    duration_ms INTEGER NOT NULL DEFAULT 0,
    created_at REAL NOT NULL
);

CREATE TABLE IF NOT EXISTS verifications (
    id INTEGER PRIMARY KEY AUTOINCREMENT,
    project_id TEXT NOT NULL REFERENCES projects(id) ON DELETE CASCADE,
    mode TEXT NOT NULL,
    status TEXT NOT NULL,
    exit_code INTEGER,
    challenge_sha256 TEXT NOT NULL,
    solution_sha256 TEXT NOT NULL DEFAULT '',
    kernels_json TEXT NOT NULL DEFAULT '[]',
    output_tail TEXT NOT NULL DEFAULT '',
    log_path TEXT NOT NULL DEFAULT '',
    started_at REAL NOT NULL,
    finished_at REAL
);

CREATE TABLE IF NOT EXISTS challenge_drafts (
    id TEXT PRIMARY KEY,
    slug TEXT NOT NULL,
    title TEXT NOT NULL,
    description TEXT NOT NULL DEFAULT '',
    plain_english TEXT NOT NULL DEFAULT '',
    checks_summary TEXT NOT NULL DEFAULT '',
    challenge_code TEXT NOT NULL,
    theorem_names_json TEXT NOT NULL DEFAULT '[]',
    blind INTEGER NOT NULL DEFAULT 0,
    compiles INTEGER NOT NULL DEFAULT 0,
    sorry_count INTEGER NOT NULL DEFAULT 0,
    status TEXT NOT NULL DEFAULT 'proposed',
    locked_project_id TEXT NOT NULL DEFAULT '',
    created_at REAL NOT NULL,
    updated_at REAL NOT NULL
);

CREATE TABLE IF NOT EXISTS campaigns (
    id INTEGER PRIMARY KEY AUTOINCREMENT,
    project_id TEXT NOT NULL REFERENCES projects(id) ON DELETE CASCADE,
    status TEXT NOT NULL DEFAULT 'running',
    board TEXT NOT NULL DEFAULT 'proof-finder',
    assignee TEXT NOT NULL DEFAULT 'default',
    model_override TEXT NOT NULL DEFAULT '',
    provider_override TEXT NOT NULL DEFAULT '',
    reasoning_effort TEXT NOT NULL DEFAULT '',
    phase TEXT NOT NULL DEFAULT 'direct',
    referee_model TEXT NOT NULL DEFAULT '',
    referee_provider TEXT NOT NULL DEFAULT '',
    referee_effort TEXT NOT NULL DEFAULT '',
    blind INTEGER NOT NULL DEFAULT 0,
    falsification_track INTEGER NOT NULL DEFAULT 1,
    max_rounds INTEGER NOT NULL DEFAULT 5,
    workers_per_round INTEGER NOT NULL DEFAULT 3,
    max_cost_usd REAL NOT NULL DEFAULT 0.0,
    plateau_rounds INTEGER NOT NULL DEFAULT 2,
    current_round INTEGER NOT NULL DEFAULT 0,
    user_hints_json TEXT NOT NULL DEFAULT '[]',
    last_error TEXT NOT NULL DEFAULT '',
    created_at REAL NOT NULL,
    updated_at REAL NOT NULL,
    finished_at REAL
);

CREATE TABLE IF NOT EXISTS campaign_rounds (
    id INTEGER PRIMARY KEY AUTOINCREMENT,
    campaign_id INTEGER NOT NULL REFERENCES campaigns(id) ON DELETE CASCADE,
    project_id TEXT NOT NULL REFERENCES projects(id) ON DELETE CASCADE,
    round_num INTEGER NOT NULL,
    kanban_task_id TEXT NOT NULL DEFAULT '',
    status TEXT NOT NULL DEFAULT 'queued',
    summary TEXT NOT NULL DEFAULT '',
    lemmas_closed_before INTEGER NOT NULL DEFAULT 0,
    lemmas_closed_after INTEGER NOT NULL DEFAULT 0,
    frontier_before TEXT NOT NULL DEFAULT '',
    frontier_after TEXT NOT NULL DEFAULT '',
    started_at REAL NOT NULL,
    finished_at REAL,
    UNIQUE(campaign_id, round_num)
);

CREATE TABLE IF NOT EXISTS manuscripts (
    id INTEGER PRIMARY KEY AUTOINCREMENT,
    project_id TEXT NOT NULL REFERENCES projects(id) ON DELETE CASCADE,
    title TEXT NOT NULL,
    architecture TEXT NOT NULL DEFAULT '',
    critical_bridge TEXT NOT NULL DEFAULT '',
    body_markdown TEXT NOT NULL DEFAULT '',
    status TEXT NOT NULL DEFAULT 'under_review',
    version INTEGER NOT NULL DEFAULT 1,
    author_model TEXT NOT NULL DEFAULT '',
    referee_model TEXT NOT NULL DEFAULT '',
    referee_report TEXT NOT NULL DEFAULT '',
    created_at REAL NOT NULL,
    updated_at REAL NOT NULL
);

CREATE TABLE IF NOT EXISTS paper_runs (
    id INTEGER PRIMARY KEY AUTOINCREMENT,
    project_id TEXT NOT NULL REFERENCES projects(id) ON DELETE CASCADE,
    status TEXT NOT NULL DEFAULT 'authoring',
    revision_round INTEGER NOT NULL DEFAULT 0,
    max_revisions INTEGER NOT NULL DEFAULT 2,
    author_model TEXT NOT NULL DEFAULT '',
    author_provider TEXT NOT NULL DEFAULT '',
    author_effort TEXT NOT NULL DEFAULT '',
    referee_model TEXT NOT NULL DEFAULT '',
    referee_provider TEXT NOT NULL DEFAULT '',
    referee_effort TEXT NOT NULL DEFAULT '',
    board TEXT NOT NULL DEFAULT 'proof-finder',
    assignee TEXT NOT NULL DEFAULT 'default',
    kanban_task_id TEXT NOT NULL DEFAULT '',
    paper_dir TEXT NOT NULL DEFAULT '',
    notes TEXT NOT NULL DEFAULT '',
    companion_project_ids_json TEXT NOT NULL DEFAULT '[]',
    verdict TEXT NOT NULL DEFAULT '',
    summary TEXT NOT NULL DEFAULT '',
    last_error TEXT NOT NULL DEFAULT '',
    created_at REAL NOT NULL,
    updated_at REAL NOT NULL,
    finished_at REAL
);

CREATE INDEX IF NOT EXISTS idx_lemmas_project ON lemmas(project_id);
CREATE INDEX IF NOT EXISTS idx_attempts_lemma ON attempts(lemma_id, id DESC);
CREATE INDEX IF NOT EXISTS idx_attempts_project ON attempts(project_id, id DESC);
CREATE INDEX IF NOT EXISTS idx_verifications_project ON verifications(project_id, id DESC);
CREATE INDEX IF NOT EXISTS idx_challenge_drafts_status ON challenge_drafts(status, updated_at DESC);
CREATE INDEX IF NOT EXISTS idx_campaigns_project ON campaigns(project_id, id DESC);
CREATE INDEX IF NOT EXISTS idx_campaign_rounds_campaign ON campaign_rounds(campaign_id, round_num DESC);
CREATE INDEX IF NOT EXISTS idx_campaign_rounds_task ON campaign_rounds(kanban_task_id);
CREATE INDEX IF NOT EXISTS idx_manuscripts_project ON manuscripts(project_id, updated_at DESC);
CREATE INDEX IF NOT EXISTS idx_paper_runs_project ON paper_runs(project_id, id DESC);
CREATE INDEX IF NOT EXISTS idx_paper_runs_task ON paper_runs(kanban_task_id);
"""


def validate_slug(slug: str) -> str:
    s = (slug or "").strip().lower()
    if not _SLUG_RE.fullmatch(s):
        raise ValueError(
            f"Invalid project id {slug!r}: use 1-64 lowercase letters, digits, hyphens, or underscores."
        )
    return s


def make_lemma_id(project_id: str, name: str) -> str:
    clean = re.sub(r"[^A-Za-z0-9_.-]+", "_", name.strip())
    if not clean:
        raise ValueError(f"Invalid lemma name: {name!r}")
    return f"{project_id}:{clean}"


def _open_connection(db_path: Optional[Path] = None) -> tuple[sqlite3.Connection, str]:
    override = os.environ.get("PROOF_FINDER_DB_PATH")
    if db_path is not None:
        target = Path(db_path)
        target.parent.mkdir(parents=True, exist_ok=True)
        conn = sqlite3.connect(str(target), check_same_thread=False, timeout=30.0)
        conn.execute("PRAGMA foreign_keys = ON")
        conn.execute("PRAGMA journal_mode = WAL")
        key = str(target.resolve())
    elif override:
        target = Path(override)
        target.parent.mkdir(parents=True, exist_ok=True)
        conn = sqlite3.connect(str(target), check_same_thread=False, timeout=30.0)
        conn.execute("PRAGMA foreign_keys = ON")
        conn.execute("PRAGMA journal_mode = WAL")
        key = str(target.resolve())
    else:
        from plugins.plugin_storage import plugin_data_dir, plugin_db

        data_dir = plugin_data_dir(PLUGIN_ID)
        conn = plugin_db(PLUGIN_ID, "data.db")
        key = str((data_dir / "data.db").resolve())

    conn.row_factory = sqlite3.Row
    with _SCHEMA_LOCK:
        if key not in _INITIALIZED_PATHS:
            conn.executescript(_SCHEMA_SQL)
            camp_cols = {r[1] for r in conn.execute("PRAGMA table_info(campaigns)").fetchall()}
            if "max_cost_usd" not in camp_cols:
                conn.execute("ALTER TABLE campaigns ADD COLUMN max_cost_usd REAL NOT NULL DEFAULT 0.0")
            if "plateau_rounds" not in camp_cols:
                conn.execute("ALTER TABLE campaigns ADD COLUMN plateau_rounds INTEGER NOT NULL DEFAULT 2")
            if "phase" not in camp_cols:
                conn.execute("ALTER TABLE campaigns ADD COLUMN phase TEXT NOT NULL DEFAULT 'direct'")
            if "referee_model" not in camp_cols:
                conn.execute("ALTER TABLE campaigns ADD COLUMN referee_model TEXT NOT NULL DEFAULT ''")
            if "referee_provider" not in camp_cols:
                conn.execute("ALTER TABLE campaigns ADD COLUMN referee_provider TEXT NOT NULL DEFAULT ''")
            if "referee_effort" not in camp_cols:
                conn.execute("ALTER TABLE campaigns ADD COLUMN referee_effort TEXT NOT NULL DEFAULT ''")
            if "falsification_track" not in camp_cols:
                conn.execute("ALTER TABLE campaigns ADD COLUMN falsification_track INTEGER NOT NULL DEFAULT 1")
            rnd_cols = {r[1] for r in conn.execute("PRAGMA table_info(campaign_rounds)").fetchall()}
            if "frontier_before" not in rnd_cols:
                conn.execute("ALTER TABLE campaign_rounds ADD COLUMN frontier_before TEXT NOT NULL DEFAULT ''")
            if "frontier_after" not in rnd_cols:
                conn.execute("ALTER TABLE campaign_rounds ADD COLUMN frontier_after TEXT NOT NULL DEFAULT ''")
            pr_cols = {r[1] for r in conn.execute("PRAGMA table_info(paper_runs)").fetchall()}
            if "companion_project_ids_json" not in pr_cols:
                conn.execute("ALTER TABLE paper_runs ADD COLUMN companion_project_ids_json TEXT NOT NULL DEFAULT '[]'")
            conn.commit()
            _INITIALIZED_PATHS.add(key)
    return conn, key


def reset_schema_cache() -> None:
    """Clear the initialized-path cache (used by tests creating fresh temporary DBs)."""
    with _SCHEMA_LOCK:
        _INITIALIZED_PATHS.clear()


@contextmanager
def connect(db_path: Optional[Path] = None) -> Iterator[sqlite3.Connection]:
    conn, _ = _open_connection(db_path)
    try:
        yield conn
        conn.commit()
    except Exception:
        conn.rollback()
        raise
    finally:
        conn.close()


def _parse_json_list(raw: Any) -> list[Any]:
    if not raw:
        return []
    try:
        val = json.loads(raw)
        return val if isinstance(val, list) else []
    except Exception:
        return []


def _row_to_project(row: sqlite3.Row) -> dict[str, Any]:
    return {
        "id": row["id"],
        "title": row["title"],
        "description": row["description"],
        "workspace_path": row["workspace_path"],
        "runner_mode": row["runner_mode"],
        "wsl_distro": row["wsl_distro"],
        "challenge_sha256": row["challenge_sha256"],
        "theorem_names": _parse_json_list(row["theorem_names_json"]),
        "status": row["status"],
        "created_at": row["created_at"],
        "updated_at": row["updated_at"],
    }


def _row_to_lemma(row: sqlite3.Row) -> dict[str, Any]:
    return {
        "id": row["id"],
        "project_id": row["project_id"],
        "name": row["name"],
        "module_path": row["module_path"],
        "statement": row["statement"],
        "is_root": bool(row["is_root"]),
        "status": row["status"],
        "assigned_worker": row["assigned_worker"],
        "axioms": _parse_json_list(row["axioms_json"]),
        "last_error": row["last_error"],
        "code": row["code"],
        "attempts_count": row["attempts_count"],
        "created_at": row["created_at"],
        "updated_at": row["updated_at"],
    }


def _row_to_attempt(row: sqlite3.Row) -> dict[str, Any]:
    return {
        "id": row["id"],
        "project_id": row["project_id"],
        "lemma_id": row["lemma_id"],
        "worker_id": row["worker_id"],
        "model": row["model"],
        "strategy": row["strategy"],
        "outcome": row["outcome"],
        "sorry_count": row["sorry_count"],
        "error_count": row["error_count"],
        "diagnostics": _parse_json_list(row["diagnostics_json"]),
        "lesson": row["lesson"],
        "duration_ms": row["duration_ms"],
        "created_at": row["created_at"],
    }


def _row_to_verification(row: sqlite3.Row) -> dict[str, Any]:
    return {
        "id": row["id"],
        "project_id": row["project_id"],
        "mode": row["mode"],
        "status": row["status"],
        "exit_code": row["exit_code"],
        "challenge_sha256": row["challenge_sha256"],
        "solution_sha256": row["solution_sha256"],
        "kernels": _parse_json_list(row["kernels_json"]),
        "output_tail": row["output_tail"],
        "log_path": row["log_path"],
        "started_at": row["started_at"],
        "finished_at": row["finished_at"],
    }


def create_project(
    *,
    project_id: str,
    title: str,
    description: str,
    workspace_path: str,
    runner_mode: str,
    wsl_distro: str,
    challenge_sha256: str,
    theorem_names: list[str],
    root_lemmas: list[dict[str, str]],
    db_path: Optional[Path] = None,
) -> dict[str, Any]:
    pid = validate_slug(project_id)
    now = time.time()
    with connect(db_path) as conn:
        existing = conn.execute("SELECT id FROM projects WHERE id = ?", (pid,)).fetchone()
        if existing:
            raise ValueError(f"Project {pid!r} already exists.")
        conn.execute(
            """
            INSERT INTO projects (
                id, title, description, workspace_path, runner_mode, wsl_distro,
                challenge_sha256, theorem_names_json, status, created_at, updated_at
            ) VALUES (?, ?, ?, ?, ?, ?, ?, ?, 'open', ?, ?)
            """,
            (
                pid,
                title.strip() or pid,
                description.strip(),
                workspace_path,
                runner_mode,
                wsl_distro,
                challenge_sha256,
                json.dumps(theorem_names),
                now,
                now,
            ),
        )
        for item in root_lemmas:
            lid = make_lemma_id(pid, item["name"])
            conn.execute(
                """
                INSERT INTO lemmas (
                    id, project_id, name, module_path, statement, is_root,
                    status, code, created_at, updated_at
                ) VALUES (?, ?, ?, ?, ?, 1, 'open', ?, ?, ?)
                """,
                (
                    lid,
                    pid,
                    item["name"],
                    item.get("module_path", "src/Main.lean"),
                    item["statement"],
                    item.get("code", ""),
                    now,
                    now,
                ),
            )
    return get_project_detail(pid, db_path=db_path)


def list_projects(db_path: Optional[Path] = None) -> list[dict[str, Any]]:
    with connect(db_path) as conn:
        rows = conn.execute("SELECT * FROM projects ORDER BY updated_at DESC").fetchall()
        result: list[dict[str, Any]] = []
        for row in rows:
            proj = _row_to_project(row)
            pid = proj["id"]
            counts = conn.execute(
                "SELECT status, COUNT(*) AS n FROM lemmas WHERE project_id = ? GROUP BY status",
                (pid,),
            ).fetchall()
            status_counts = {r["status"]: r["n"] for r in counts}
            total_lemmas = sum(status_counts.values())
            closed_lemmas = status_counts.get("proved", 0) + status_counts.get("verified", 0)
            attempts_total = conn.execute(
                "SELECT COUNT(*) AS n FROM attempts WHERE project_id = ?", (pid,)
            ).fetchone()["n"]
            latest_v = conn.execute(
                "SELECT * FROM verifications WHERE project_id = ? ORDER BY id DESC LIMIT 1",
                (pid,),
            ).fetchone()
            proj["lemma_counts"] = {
                "total": total_lemmas,
                "closed": closed_lemmas,
                "open": status_counts.get("open", 0),
                "working": status_counts.get("working", 0),
                "proved": status_counts.get("proved", 0),
                "verified": status_counts.get("verified", 0),
                "disproved": status_counts.get("disproved", 0),
                "blocked": status_counts.get("blocked", 0),
            }
            proj["attempts_count"] = attempts_total
            proj["latest_verification"] = _row_to_verification(latest_v) if latest_v else None
            result.append(proj)
        return result


def get_status_summary(db_path: Optional[Path] = None) -> dict[str, int]:
    """Return aggregate project, lemma, draft, and active-work counts in a few lightweight SQL queries."""
    with connect(db_path) as conn:
        projects_count = int(conn.execute("SELECT COUNT(*) AS n FROM projects").fetchone()["n"])
        lemma_row = conn.execute(
            """
            SELECT
                COUNT(*) AS total,
                COALESCE(SUM(CASE WHEN status IN ('proved', 'verified') THEN 1 ELSE 0 END), 0) AS closed
            FROM lemmas
            """
        ).fetchone()
        running_verifications = int(
            conn.execute(
                """
                SELECT COUNT(*) AS n
                FROM verifications v
                JOIN (
                    SELECT project_id, MAX(id) AS max_id
                    FROM verifications
                    GROUP BY project_id
                ) latest ON v.id = latest.max_id
                JOIN projects p ON p.id = v.project_id
                WHERE v.status = 'running'
                """
            ).fetchone()["n"]
        )
        running_campaigns = int(
            conn.execute(
                """
                SELECT COUNT(*) AS n
                FROM campaigns c
                JOIN (
                    SELECT project_id, MAX(id) AS max_id
                    FROM campaigns
                    GROUP BY project_id
                ) latest ON c.id = latest.max_id
                JOIN projects p ON p.id = c.project_id
                WHERE c.status = 'running'
                """
            ).fetchone()["n"]
        )
        running_paper_runs = int(
            conn.execute(
                """
                SELECT COUNT(*) AS n
                FROM paper_runs pr
                JOIN (
                    SELECT project_id, MAX(id) AS max_id
                    FROM paper_runs
                    GROUP BY project_id
                ) latest ON pr.id = latest.max_id
                JOIN projects p ON p.id = pr.project_id
                WHERE pr.status IN ('authoring', 'refereeing', 'revising')
                """
            ).fetchone()["n"]
        )
        pending_drafts = int(
            conn.execute("SELECT COUNT(*) AS n FROM challenge_drafts WHERE status = 'proposed'").fetchone()["n"]
        )
        return {
            "projects_count": projects_count,
            "total_lemmas": int(lemma_row["total"] or 0),
            "closed_lemmas": int(lemma_row["closed"] or 0),
            "running_verifications": running_verifications,
            "running_campaigns": running_campaigns,
            "running_paper_runs": running_paper_runs,
            "pending_drafts": pending_drafts,
        }


def get_project(project_id: str, db_path: Optional[Path] = None) -> Optional[dict[str, Any]]:
    with connect(db_path) as conn:
        row = conn.execute("SELECT * FROM projects WHERE id = ?", (project_id,)).fetchone()
        return _row_to_project(row) if row else None


def get_project_detail(
    project_id: str, *, attempts_limit: int = 40, db_path: Optional[Path] = None
) -> dict[str, Any]:
    with connect(db_path) as conn:
        row = conn.execute("SELECT * FROM projects WHERE id = ?", (project_id,)).fetchone()
        if not row:
            raise KeyError(f"Project {project_id!r} not found.")
        proj = _row_to_project(row)
        lemma_rows = conn.execute(
            "SELECT * FROM lemmas WHERE project_id = ? ORDER BY is_root DESC, created_at ASC",
            (project_id,),
        ).fetchall()
        lemmas = [_row_to_lemma(r) for r in lemma_rows]
        dep_rows = conn.execute(
            """
            SELECT d.parent_lemma_id, d.child_lemma_id
            FROM lemma_deps d
            JOIN lemmas l ON l.id = d.parent_lemma_id
            WHERE l.project_id = ?
            """,
            (project_id,),
        ).fetchall()
        deps = [{"parent": r["parent_lemma_id"], "child": r["child_lemma_id"]} for r in dep_rows]
        attempt_rows = conn.execute(
            "SELECT * FROM attempts WHERE project_id = ? ORDER BY id DESC LIMIT ?",
            (project_id, attempts_limit),
        ).fetchall()
        verif_rows = conn.execute(
            "SELECT * FROM verifications WHERE project_id = ? ORDER BY id DESC LIMIT 20",
            (project_id,),
        ).fetchall()
        ms_rows = conn.execute(
            "SELECT * FROM manuscripts WHERE project_id = ? ORDER BY updated_at DESC, id DESC LIMIT 30",
            (project_id,),
        ).fetchall()
        status_counts: dict[str, int] = {}
        for lemma in lemmas:
            status_counts[lemma["status"]] = status_counts.get(lemma["status"], 0) + 1
        total_lemmas = len(lemmas)
        closed_lemmas = status_counts.get("proved", 0) + status_counts.get("verified", 0)
        proj["lemma_counts"] = {
            "total": total_lemmas,
            "closed": closed_lemmas,
            "open": status_counts.get("open", 0),
            "working": status_counts.get("working", 0),
            "proved": status_counts.get("proved", 0),
            "verified": status_counts.get("verified", 0),
            "disproved": status_counts.get("disproved", 0),
            "blocked": status_counts.get("blocked", 0),
        }
        proj["lemmas"] = lemmas
        proj["deps"] = deps
        proj["attempts"] = [_row_to_attempt(r) for r in attempt_rows]
        proj["verifications"] = [_row_to_verification(r) for r in verif_rows]
        proj["latest_verification"] = proj["verifications"][0] if proj["verifications"] else None
        proj["manuscripts"] = [_row_to_manuscript(r) for r in ms_rows]
        return proj


def delete_project(project_id: str, db_path: Optional[Path] = None) -> bool:
    with connect(db_path) as conn:
        cur = conn.execute("DELETE FROM projects WHERE id = ?", (project_id,))
        return cur.rowcount > 0


def get_lemma(lemma_id: str, db_path: Optional[Path] = None) -> Optional[dict[str, Any]]:
    with connect(db_path) as conn:
        row = conn.execute("SELECT * FROM lemmas WHERE id = ?", (lemma_id,)).fetchone()
        return _row_to_lemma(row) if row else None


def resolve_lemma(project_id: str, lemma_ref: str, db_path: Optional[Path] = None) -> dict[str, Any]:
    """Find a lemma by either full id (`proj:name`) or bare declaration name inside `project_id`."""
    with connect(db_path) as conn:
        row = conn.execute(
            "SELECT * FROM lemmas WHERE project_id = ? AND (id = ? OR name = ?)",
            (project_id, lemma_ref, lemma_ref),
        ).fetchone()
        if not row:
            raise KeyError(f"Lemma {lemma_ref!r} not found in project {project_id!r}.")
        return _row_to_lemma(row)


def get_lemma_detail(lemma_id: str, *, attempts_limit: int = 50, db_path: Optional[Path] = None) -> dict[str, Any]:
    with connect(db_path) as conn:
        row = conn.execute("SELECT * FROM lemmas WHERE id = ?", (lemma_id,)).fetchone()
        if not row:
            raise KeyError(f"Lemma {lemma_id!r} not found.")
        lemma = _row_to_lemma(row)
        parents = conn.execute(
            "SELECT parent_lemma_id FROM lemma_deps WHERE child_lemma_id = ?", (lemma_id,)
        ).fetchall()
        children = conn.execute(
            "SELECT child_lemma_id FROM lemma_deps WHERE parent_lemma_id = ?", (lemma_id,)
        ).fetchall()
        attempts = conn.execute(
            "SELECT * FROM attempts WHERE lemma_id = ? ORDER BY id DESC LIMIT ?",
            (lemma_id, attempts_limit),
        ).fetchall()
        lemma["parent_ids"] = [r["parent_lemma_id"] for r in parents]
        lemma["child_ids"] = [r["child_lemma_id"] for r in children]
        lemma["attempts"] = [_row_to_attempt(r) for r in attempts]
        return lemma


def _would_create_cycle(conn: sqlite3.Connection, parent_id: str, child_id: str) -> bool:
    if parent_id == child_id:
        return True
    # Adding edge parent -> child creates a cycle iff parent is reachable from child.
    seen: set[str] = set()
    stack = [child_id]
    while stack:
        cur = stack.pop()
        if cur == parent_id:
            return True
        if cur in seen:
            continue
        seen.add(cur)
        rows = conn.execute(
            "SELECT child_lemma_id FROM lemma_deps WHERE parent_lemma_id = ?", (cur,)
        ).fetchall()
        for r in rows:
            stack.append(r["child_lemma_id"])
    return False


def add_decomposition(
    *,
    project_id: str,
    parent_lemma_ref: str,
    sublemmas: list[dict[str, str]],
    parent_code: Optional[str] = None,
    db_path: Optional[Path] = None,
) -> list[dict[str, Any]]:
    now = time.time()
    created: list[dict[str, Any]] = []
    with connect(db_path) as conn:
        parent = conn.execute(
            "SELECT * FROM lemmas WHERE project_id = ? AND (id = ? OR name = ?)",
            (project_id, parent_lemma_ref, parent_lemma_ref),
        ).fetchone()
        if not parent:
            raise KeyError(f"Parent lemma {parent_lemma_ref!r} not found in project {project_id!r}.")
        parent_id = parent["id"]
        for item in sublemmas:
            name = item["name"].strip()
            statement = item["statement"].strip()
            if not name or not statement:
                raise ValueError("Each sub-lemma must provide a non-empty name and statement.")
            child_id = make_lemma_id(project_id, name)
            existing = conn.execute("SELECT * FROM lemmas WHERE id = ?", (child_id,)).fetchone()
            if existing:
                if _would_create_cycle(conn, parent_id, child_id):
                    raise ValueError(f"Adding dependency {parent_id} -> {child_id} would create a cycle.")
            else:
                mod = item.get("module_path") or f"src/Lemmas/{re.sub(r'[^A-Za-z0-9_]', '_', name)}.lean"
                conn.execute(
                    """
                    INSERT INTO lemmas (
                        id, project_id, name, module_path, statement, is_root,
                        status, code, created_at, updated_at
                    ) VALUES (?, ?, ?, ?, ?, 0, 'open', ?, ?, ?)
                    """,
                    (child_id, project_id, name, mod, statement, item.get("code", ""), now, now),
                )
            conn.execute(
                "INSERT OR IGNORE INTO lemma_deps (parent_lemma_id, child_lemma_id) VALUES (?, ?)",
                (parent_id, child_id),
            )
            row = conn.execute("SELECT * FROM lemmas WHERE id = ?", (child_id,)).fetchone()
            created.append(_row_to_lemma(row))

        if parent_code is not None:
            conn.execute(
                "UPDATE lemmas SET code = ?, status = CASE WHEN status = 'open' THEN 'working' ELSE status END, updated_at = ? WHERE id = ?",
                (parent_code, now, parent_id),
            )
        conn.execute(
            "UPDATE projects SET status = CASE WHEN status = 'open' THEN 'working' ELSE status END, updated_at = ? WHERE id = ?",
            (now, project_id),
        )
    return created


def record_attempt(
    *,
    project_id: str,
    lemma_ref: str,
    strategy: str,
    outcome: str,
    lesson: str = "",
    worker_id: str = "",
    model: str = "",
    sorry_count: int = 0,
    error_count: int = 0,
    diagnostics: Optional[list[dict[str, Any]]] = None,
    duration_ms: int = 0,
    code: Optional[str] = None,
    db_path: Optional[Path] = None,
) -> dict[str, Any]:
    if outcome not in VALID_ATTEMPT_OUTCOMES:
        raise ValueError(f"Invalid attempt outcome {outcome!r}; expected one of {sorted(VALID_ATTEMPT_OUTCOMES)}.")
    now = time.time()
    with connect(db_path) as conn:
        lemma = conn.execute(
            "SELECT * FROM lemmas WHERE project_id = ? AND (id = ? OR name = ?)",
            (project_id, lemma_ref, lemma_ref),
        ).fetchone()
        if not lemma:
            raise KeyError(f"Lemma {lemma_ref!r} not found in project {project_id!r}.")
        lemma_id = lemma["id"]
        diags = diagnostics or []
        cur = conn.execute(
            """
            INSERT INTO attempts (
                project_id, lemma_id, worker_id, model, strategy, outcome,
                sorry_count, error_count, diagnostics_json, lesson, duration_ms, created_at
            ) VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?)
            """,
            (
                project_id,
                lemma_id,
                worker_id,
                model,
                strategy.strip(),
                outcome,
                int(sorry_count),
                int(error_count),
                json.dumps(diags),
                lesson.strip(),
                int(duration_ms),
                now,
            ),
        )
        attempt_id = cur.lastrowid

        # Never let record_attempt self-promote a lemma to proved/verified, AND never let
        # an informal/strategy refutation mark a locked root Challenge.lean theorem as disproved!
        new_status = lemma["status"]
        if outcome == "disproved" and not lemma["is_root"] and new_status not in ("proved", "verified"):
            new_status = "disproved"
        elif new_status == "open":
            new_status = "working"

        last_err = ""
        for d in diags:
            if d.get("severity") == 1 and d.get("message"):
                last_err = str(d["message"])[:500]
                break
        if not last_err and outcome in ("failed", "error") and lesson:
            last_err = lesson.strip()[:500]

        conn.execute(
            """
            UPDATE lemmas
            SET attempts_count = attempts_count + 1,
                status = ?,
                assigned_worker = CASE WHEN ? != '' THEN ? ELSE assigned_worker END,
                last_error = CASE WHEN status IN ('proved', 'verified', 'disproved') THEN last_error ELSE ? END,
                code = CASE WHEN status IN ('proved', 'verified', 'disproved') THEN code ELSE COALESCE(?, code) END,
                updated_at = ?
            WHERE id = ?
            """,
            (new_status, worker_id, worker_id, last_err, code, now, lemma_id),
        )
        conn.execute(
            "UPDATE projects SET status = CASE WHEN status = 'open' THEN 'working' ELSE status END, updated_at = ? WHERE id = ?",
            (now, project_id),
        )
        row = conn.execute("SELECT * FROM attempts WHERE id = ?", (attempt_id,)).fetchone()
        return _row_to_attempt(row)


def mark_lemma_proved(
    *,
    project_id: str,
    lemma_ref: str,
    code: str,
    axioms: list[str],
    worker_id: str = "",
    db_path: Optional[Path] = None,
) -> dict[str, Any]:
    bad = [a for a in axioms if a not in STANDARD_AXIOMS]
    if bad:
        raise ValueError(f"Refusing to mark lemma proved with non-standard axioms: {bad}")
    now = time.time()
    with connect(db_path) as conn:
        lemma = conn.execute(
            "SELECT * FROM lemmas WHERE project_id = ? AND (id = ? OR name = ?)",
            (project_id, lemma_ref, lemma_ref),
        ).fetchone()
        if not lemma:
            raise KeyError(f"Lemma {lemma_ref!r} not found in project {project_id!r}.")
        lemma_id = lemma["id"]
        conn.execute(
            """
            UPDATE lemmas
            SET status = 'proved',
                code = ?,
                axioms_json = ?,
                last_error = '',
                assigned_worker = CASE WHEN ? != '' THEN ? ELSE assigned_worker END,
                updated_at = ?
            WHERE id = ?
            """,
            (code, json.dumps(axioms), worker_id, worker_id, now, lemma_id),
        )
        # If every root lemma is proved (or already verified), mark project proved (not verified!).
        roots = conn.execute(
            "SELECT status FROM lemmas WHERE project_id = ? AND is_root = 1", (project_id,)
        ).fetchall()
        if roots and all(r["status"] in ("proved", "verified") for r in roots):
            conn.execute(
                "UPDATE projects SET status = CASE WHEN status = 'verified' THEN 'verified' ELSE 'proved' END, updated_at = ? WHERE id = ?",
                (now, project_id),
            )
        else:
            conn.execute("UPDATE projects SET updated_at = ? WHERE id = ?", (now, project_id))
        row = conn.execute("SELECT * FROM lemmas WHERE id = ?", (lemma_id,)).fetchone()
        return _row_to_lemma(row)


def create_verification(
    *,
    project_id: str,
    mode: str,
    challenge_sha256: str,
    solution_sha256: str,
    log_path: str,
    db_path: Optional[Path] = None,
) -> dict[str, Any]:
    if mode not in VALID_VERIFICATION_MODES:
        raise ValueError(f"Invalid verification mode: {mode!r}")
    now = time.time()
    with connect(db_path) as conn:
        cur = conn.execute(
            """
            INSERT INTO verifications (
                project_id, mode, status, challenge_sha256, solution_sha256,
                log_path, started_at
            ) VALUES (?, ?, 'running', ?, ?, ?, ?)
            """,
            (project_id, mode, challenge_sha256, solution_sha256, log_path, now),
        )
        vid = cur.lastrowid
        row = conn.execute("SELECT * FROM verifications WHERE id = ?", (vid,)).fetchone()
        return _row_to_verification(row)


def finish_verification(
    *,
    verification_id: int,
    status: str,
    exit_code: Optional[int],
    kernels: list[str],
    output_tail: str,
    db_path: Optional[Path] = None,
) -> dict[str, Any]:
    if status not in VALID_VERIFICATION_STATUSES:
        raise ValueError(f"Invalid verification status: {status!r}")
    now = time.time()
    with connect(db_path) as conn:
        existing = conn.execute("SELECT * FROM verifications WHERE id = ?", (verification_id,)).fetchone()
        if not existing:
            raise KeyError(f"Verification {verification_id} not found.")
        conn.execute(
            """
            UPDATE verifications
            SET status = ?, exit_code = ?, kernels_json = ?, output_tail = ?, finished_at = ?
            WHERE id = ?
            """,
            (status, exit_code, json.dumps(kernels), output_tail, now, verification_id),
        )
        if status == "accepted" and exit_code == 0 and existing["mode"] != "disproof":
            pid = existing["project_id"]
            conn.execute(
                "UPDATE projects SET status = 'verified', updated_at = ? WHERE id = ?",
                (now, pid),
            )
            conn.execute(
                "UPDATE lemmas SET status = 'verified', updated_at = ? WHERE project_id = ? AND is_root = 1",
                (now, pid),
            )
        row = conn.execute("SELECT * FROM verifications WHERE id = ?", (verification_id,)).fetchone()
        return _row_to_verification(row)


def get_verification(verification_id: int, db_path: Optional[Path] = None) -> Optional[dict[str, Any]]:
    with connect(db_path) as conn:
        row = conn.execute("SELECT * FROM verifications WHERE id = ?", (verification_id,)).fetchone()
        return _row_to_verification(row) if row else None


def get_running_verification(project_id: str, db_path: Optional[Path] = None) -> Optional[dict[str, Any]]:
    with connect(db_path) as conn:
        row = conn.execute(
            "SELECT * FROM verifications WHERE project_id = ? AND status = 'running' ORDER BY id DESC LIMIT 1",
            (project_id,),
        ).fetchone()
        return _row_to_verification(row) if row else None


def _row_to_draft(row: sqlite3.Row) -> dict[str, Any]:
    return {
        "id": row["id"],
        "slug": row["slug"],
        "title": row["title"],
        "description": row["description"],
        "plain_english": row["plain_english"],
        "checks_summary": row["checks_summary"],
        "challenge_code": row["challenge_code"],
        "theorem_names": json.loads(row["theorem_names_json"] or "[]"),
        "blind": bool(row["blind"]),
        "compiles": bool(row["compiles"]),
        "sorry_count": int(row["sorry_count"]),
        "status": row["status"],
        "locked_project_id": row["locked_project_id"],
        "created_at": row["created_at"],
        "updated_at": row["updated_at"],
    }


def create_challenge_draft(
    *,
    slug: str,
    title: str,
    challenge_code: str,
    theorem_names: list[str],
    plain_english: str = "",
    checks_summary: str = "",
    description: str = "",
    blind: bool = False,
    compiles: bool = True,
    sorry_count: int = 1,
    draft_id: Optional[str] = None,
    db_path: Optional[Path] = None,
) -> dict[str, Any]:
    import secrets

    clean_slug = validate_slug(slug)
    did = (draft_id or "").strip() or f"d-{secrets.token_hex(4)}"
    now = time.time()
    with connect(db_path) as conn:
        conn.execute(
            """
            INSERT INTO challenge_drafts (
                id, slug, title, description, plain_english, checks_summary,
                challenge_code, theorem_names_json, blind, compiles, sorry_count,
                status, locked_project_id, created_at, updated_at
            ) VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, 'proposed', '', ?, ?)
            """,
            (
                did,
                clean_slug,
                (title or clean_slug).strip(),
                (description or "").strip(),
                (plain_english or "").strip(),
                (checks_summary or "").strip(),
                challenge_code.rstrip() + "\n",
                json.dumps(list(theorem_names)),
                1 if blind else 0,
                1 if compiles else 0,
                int(sorry_count),
                now,
                now,
            ),
        )
        row = conn.execute("SELECT * FROM challenge_drafts WHERE id = ?", (did,)).fetchone()
        return _row_to_draft(row)


def get_challenge_draft(draft_id: str, db_path: Optional[Path] = None) -> Optional[dict[str, Any]]:
    with connect(db_path) as conn:
        row = conn.execute("SELECT * FROM challenge_drafts WHERE id = ?", (draft_id,)).fetchone()
        return _row_to_draft(row) if row else None


def list_challenge_drafts(
    status: Optional[str] = None,
    limit: int = 30,
    db_path: Optional[Path] = None,
) -> list[dict[str, Any]]:
    with connect(db_path) as conn:
        if status:
            if status not in VALID_DRAFT_STATUSES:
                raise ValueError(f"Invalid draft status: {status!r}")
            rows = conn.execute(
                "SELECT * FROM challenge_drafts WHERE status = ? ORDER BY updated_at DESC LIMIT ?",
                (status, max(1, min(int(limit), 100))),
            ).fetchall()
        else:
            rows = conn.execute(
                "SELECT * FROM challenge_drafts ORDER BY updated_at DESC LIMIT ?",
                (max(1, min(int(limit), 100)),),
            ).fetchall()
        return [_row_to_draft(r) for r in rows]


def update_challenge_draft(
    draft_id: str,
    *,
    slug: Optional[str] = None,
    title: Optional[str] = None,
    description: Optional[str] = None,
    challenge_code: Optional[str] = None,
    theorem_names: Optional[list[str]] = None,
    blind: Optional[bool] = None,
    status: Optional[str] = None,
    locked_project_id: Optional[str] = None,
    db_path: Optional[Path] = None,
) -> dict[str, Any]:
    now = time.time()
    with connect(db_path) as conn:
        existing = conn.execute("SELECT * FROM challenge_drafts WHERE id = ?", (draft_id,)).fetchone()
        if not existing:
            raise KeyError(f"Draft {draft_id!r} not found.")
        next_slug = validate_slug(slug) if slug is not None else existing["slug"]
        next_title = title.strip() if title is not None and title.strip() else existing["title"]
        next_desc = description.strip() if description is not None else existing["description"]
        next_code = challenge_code.rstrip() + "\n" if challenge_code is not None else existing["challenge_code"]
        next_theorems = json.dumps(list(theorem_names)) if theorem_names is not None else existing["theorem_names_json"]
        next_blind = (1 if blind else 0) if blind is not None else existing["blind"]
        next_status = status if status is not None else existing["status"]
        if next_status not in VALID_DRAFT_STATUSES:
            raise ValueError(f"Invalid draft status: {next_status!r}")
        next_pid = locked_project_id if locked_project_id is not None else existing["locked_project_id"]
        conn.execute(
            """
            UPDATE challenge_drafts
            SET slug = ?, title = ?, description = ?, challenge_code = ?, theorem_names_json = ?,
                blind = ?, status = ?, locked_project_id = ?, updated_at = ?
            WHERE id = ?
            """,
            (next_slug, next_title, next_desc, next_code, next_theorems, next_blind, next_status, next_pid, now, draft_id),
        )
        row = conn.execute("SELECT * FROM challenge_drafts WHERE id = ?", (draft_id,)).fetchone()
        return _row_to_draft(row)


def _row_to_campaign(row: sqlite3.Row) -> dict[str, Any]:
    return {
        "id": int(row["id"]),
        "project_id": row["project_id"],
        "status": row["status"],
        "board": row["board"],
        "assignee": row["assignee"],
        "model_override": row["model_override"],
        "provider_override": row["provider_override"],
        "reasoning_effort": row["reasoning_effort"],
        "phase": row["phase"] if "phase" in row.keys() and row["phase"] else "direct",
        "referee_model": row["referee_model"] if "referee_model" in row.keys() else "",
        "referee_provider": row["referee_provider"] if "referee_provider" in row.keys() else "",
        "referee_effort": row["referee_effort"] if "referee_effort" in row.keys() else "",
        "blind": bool(row["blind"]),
        "falsification_track": bool(row["falsification_track"]) if "falsification_track" in row.keys() and row["falsification_track"] is not None else True,
        "max_rounds": int(row["max_rounds"]),
        "workers_per_round": int(row["workers_per_round"]),
        "max_cost_usd": float(row["max_cost_usd"] or 0.0),
        "plateau_rounds": int(row["plateau_rounds"] if row["plateau_rounds"] is not None else 2),
        "current_round": int(row["current_round"]),
        "user_hints": json.loads(row["user_hints_json"] or "[]"),
        "last_error": row["last_error"],
        "created_at": row["created_at"],
        "updated_at": row["updated_at"],
        "finished_at": row["finished_at"],
    }


def _row_to_round(row: sqlite3.Row) -> dict[str, Any]:
    return {
        "id": int(row["id"]),
        "campaign_id": int(row["campaign_id"]),
        "project_id": row["project_id"],
        "round_num": int(row["round_num"]),
        "kanban_task_id": row["kanban_task_id"],
        "status": row["status"],
        "summary": row["summary"],
        "lemmas_closed_before": int(row["lemmas_closed_before"]),
        "lemmas_closed_after": int(row["lemmas_closed_after"]),
        "frontier_before": row["frontier_before"] if "frontier_before" in row.keys() else "",
        "frontier_after": row["frontier_after"] if "frontier_after" in row.keys() else "",
        "started_at": row["started_at"],
        "finished_at": row["finished_at"],
    }


def create_campaign(
    *,
    project_id: str,
    board: str = "proof-finder",
    assignee: str = "default",
    model_override: str = "",
    provider_override: str = "",
    reasoning_effort: str = "",
    phase: str = "direct",
    referee_model: str = "",
    referee_provider: str = "",
    referee_effort: str = "",
    blind: bool = False,
    falsification_track: bool = True,
    max_rounds: int = 5,
    workers_per_round: int = 3,
    max_cost_usd: float = 0.0,
    plateau_rounds: int = 2,
    initial_hint: str = "",
    db_path: Optional[Path] = None,
) -> dict[str, Any]:
    clean_phase = (phase or "direct").strip().lower()
    if clean_phase not in VALID_CAMPAIGN_PHASES:
        raise ValueError(f"Invalid campaign phase: {phase!r}")
    now = time.time()
    hints = [{"text": initial_hint.strip(), "created_at": now}] if (initial_hint or "").strip() else []
    with connect(db_path) as conn:
        proj = conn.execute("SELECT id FROM projects WHERE id = ?", (project_id,)).fetchone()
        if not proj:
            raise KeyError(f"Project {project_id!r} not found.")
        conn.execute(
            "UPDATE campaigns SET status = 'paused', updated_at = ? WHERE project_id = ? AND status = 'running'",
            (now, project_id),
        )
        cur = conn.execute(
            """
            INSERT INTO campaigns (
                project_id, status, board, assignee, model_override, provider_override,
                reasoning_effort, phase, referee_model, referee_provider, referee_effort,
                blind, falsification_track, max_rounds, workers_per_round, max_cost_usd,
                plateau_rounds, current_round, user_hints_json, last_error, created_at, updated_at
            ) VALUES (?, 'running', ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, 0, ?, '', ?, ?)
            """,
            (
                project_id,
                board.strip() or "proof-finder",
                assignee.strip() or "default",
                (model_override or "").strip(),
                (provider_override or "").strip(),
                (reasoning_effort or "").strip(),
                clean_phase,
                (referee_model or "").strip(),
                (referee_provider or "").strip(),
                (referee_effort or "").strip(),
                1 if blind else 0,
                1 if falsification_track else 0,
                max(1, min(int(max_rounds), 200)),
                max(1, min(int(workers_per_round), 10)),
                max(0.0, float(max_cost_usd or 0.0)),
                max(0, min(int(plateau_rounds), 10)),
                json.dumps(hints),
                now,
                now,
            ),
        )
        cid = int(cur.lastrowid)
        row = conn.execute("SELECT * FROM campaigns WHERE id = ?", (cid,)).fetchone()
        return _row_to_campaign(row)


def get_campaign(campaign_id: int, db_path: Optional[Path] = None) -> Optional[dict[str, Any]]:
    with connect(db_path) as conn:
        row = conn.execute("SELECT * FROM campaigns WHERE id = ?", (campaign_id,)).fetchone()
        return _row_to_campaign(row) if row else None


def get_latest_campaign(project_id: str, db_path: Optional[Path] = None) -> Optional[dict[str, Any]]:
    with connect(db_path) as conn:
        row = conn.execute(
            "SELECT * FROM campaigns WHERE project_id = ? ORDER BY id DESC LIMIT 1",
            (project_id,),
        ).fetchone()
        if not row:
            return None
        camp = _row_to_campaign(row)
        rounds = [
            _row_to_round(r)
            for r in conn.execute(
                "SELECT * FROM campaign_rounds WHERE campaign_id = ? ORDER BY round_num ASC",
                (camp["id"],),
            ).fetchall()
        ]
        camp["rounds"] = rounds
        return camp


def find_campaign_by_kanban_task(task_id: str, db_path: Optional[Path] = None) -> Optional[tuple[dict[str, Any], dict[str, Any]]]:
    if not (task_id or "").strip():
        return None
    with connect(db_path) as conn:
        r_row = conn.execute(
            "SELECT * FROM campaign_rounds WHERE kanban_task_id = ? ORDER BY id DESC LIMIT 1",
            (task_id.strip(),),
        ).fetchone()
        if not r_row:
            return None
        c_row = conn.execute("SELECT * FROM campaigns WHERE id = ?", (r_row["campaign_id"],)).fetchone()
        if not c_row:
            return None
        return _row_to_campaign(c_row), _row_to_round(r_row)


def update_campaign(
    campaign_id: int,
    *,
    status: Optional[str] = None,
    current_round: Optional[int] = None,
    max_rounds: Optional[int] = None,
    workers_per_round: Optional[int] = None,
    max_cost_usd: Optional[float] = None,
    plateau_rounds: Optional[int] = None,
    blind: Optional[bool] = None,
    falsification_track: Optional[bool] = None,
    phase: Optional[str] = None,
    referee_model: Optional[str] = None,
    referee_provider: Optional[str] = None,
    referee_effort: Optional[str] = None,
    model_override: Optional[str] = None,
    provider_override: Optional[str] = None,
    reasoning_effort: Optional[str] = None,
    add_hint: Optional[str] = None,
    remove_hint_index: Optional[int] = None,
    clear_hints: bool = False,
    last_error: Optional[str] = None,
    finished: bool = False,
    db_path: Optional[Path] = None,
) -> dict[str, Any]:
    now = time.time()
    with connect(db_path) as conn:
        row = conn.execute("SELECT * FROM campaigns WHERE id = ?", (campaign_id,)).fetchone()
        if not row:
            raise KeyError(f"Campaign {campaign_id} not found.")
        next_status = status if status is not None else row["status"]
        if next_status not in VALID_CAMPAIGN_STATUSES:
            raise ValueError(f"Invalid campaign status: {next_status!r}")
        next_phase = (phase.strip().lower() if phase is not None else (row["phase"] or "direct"))
        if next_phase not in VALID_CAMPAIGN_PHASES:
            raise ValueError(f"Invalid campaign phase: {phase!r}")
        hints = json.loads(row["user_hints_json"] or "[]")
        if clear_hints:
            hints = []
        elif remove_hint_index is not None:
            idx = int(remove_hint_index)
            if idx < 0 or idx >= len(hints):
                raise ValueError(f"Hint index {idx} out of range (0..{len(hints) - 1}).")
            hints.pop(idx)
        if add_hint and add_hint.strip():
            hints.append({"text": add_hint.strip(), "created_at": now})
        next_finished = now if finished else (None if next_status == "running" else row["finished_at"])
        conn.execute(
            """
            UPDATE campaigns
            SET status = ?, current_round = ?, max_rounds = ?, workers_per_round = ?,
                max_cost_usd = ?, plateau_rounds = ?, blind = ?, falsification_track = ?, phase = ?,
                referee_model = ?, referee_provider = ?, referee_effort = ?,
                model_override = ?, provider_override = ?, reasoning_effort = ?,
                user_hints_json = ?, last_error = ?, updated_at = ?, finished_at = ?
            WHERE id = ?
            """,
            (
                next_status,
                int(current_round) if current_round is not None else int(row["current_round"]),
                max(1, min(int(max_rounds), 200)) if max_rounds is not None else int(row["max_rounds"]),
                max(1, min(int(workers_per_round), 10)) if workers_per_round is not None else int(row["workers_per_round"]),
                max(0.0, float(max_cost_usd)) if max_cost_usd is not None else float(row["max_cost_usd"] or 0.0),
                max(0, min(int(plateau_rounds), 10))
                if plateau_rounds is not None
                else int(row["plateau_rounds"] if row["plateau_rounds"] is not None else 2),
                int(bool(blind)) if blind is not None else int(row["blind"] or 0),
                int(bool(falsification_track))
                if falsification_track is not None
                else (int(row["falsification_track"]) if "falsification_track" in row.keys() and row["falsification_track"] is not None else 1),
                next_phase,
                referee_model.strip() if referee_model is not None else (row["referee_model"] or ""),
                referee_provider.strip() if referee_provider is not None else (row["referee_provider"] or ""),
                referee_effort.strip() if referee_effort is not None else (row["referee_effort"] or ""),
                model_override.strip() if model_override is not None else row["model_override"],
                provider_override.strip() if provider_override is not None else row["provider_override"],
                reasoning_effort.strip() if reasoning_effort is not None else row["reasoning_effort"],
                json.dumps(hints),
                last_error if last_error is not None else row["last_error"],
                now,
                next_finished,
                campaign_id,
            ),
        )
        updated = conn.execute("SELECT * FROM campaigns WHERE id = ?", (campaign_id,)).fetchone()
        return _row_to_campaign(updated)


def record_campaign_round(
    *,
    campaign_id: int,
    project_id: str,
    round_num: int,
    kanban_task_id: str,
    lemmas_closed_before: int = 0,
    frontier_before: str = "",
    status: str = "queued",
    db_path: Optional[Path] = None,
) -> dict[str, Any]:
    if status not in VALID_ROUND_STATUSES:
        raise ValueError(f"Invalid round status: {status!r}")
    now = time.time()
    with connect(db_path) as conn:
        existing = conn.execute(
            "SELECT * FROM campaign_rounds WHERE campaign_id = ? AND round_num = ?",
            (campaign_id, round_num),
        ).fetchone()
        if existing:
            return _row_to_round(existing)
        cur = conn.execute(
            """
            INSERT INTO campaign_rounds (
                campaign_id, project_id, round_num, kanban_task_id, status,
                summary, lemmas_closed_before, lemmas_closed_after,
                frontier_before, frontier_after, started_at
            ) VALUES (?, ?, ?, ?, ?, '', ?, ?, ?, ?, ?)
            """,
            (
                campaign_id,
                project_id,
                round_num,
                kanban_task_id,
                status,
                lemmas_closed_before,
                lemmas_closed_before,
                frontier_before,
                frontier_before,
                now,
            ),
        )
        conn.execute(
            "UPDATE campaigns SET current_round = ?, updated_at = ? WHERE id = ?",
            (round_num, now, campaign_id),
        )
        row = conn.execute("SELECT * FROM campaign_rounds WHERE id = ?", (cur.lastrowid,)).fetchone()
        return _row_to_round(row)


def update_campaign_round(
    round_id: int,
    *,
    status: Optional[str] = None,
    summary: Optional[str] = None,
    lemmas_closed_after: Optional[int] = None,
    frontier_after: Optional[str] = None,
    finished: bool = False,
    db_path: Optional[Path] = None,
) -> dict[str, Any]:
    now = time.time()
    with connect(db_path) as conn:
        row = conn.execute("SELECT * FROM campaign_rounds WHERE id = ?", (round_id,)).fetchone()
        if not row:
            raise KeyError(f"Campaign round {round_id} not found.")
        next_status = status if status is not None else row["status"]
        if next_status not in VALID_ROUND_STATUSES:
            raise ValueError(f"Invalid round status: {next_status!r}")
        conn.execute(
            """
            UPDATE campaign_rounds
            SET status = ?, summary = ?, lemmas_closed_after = ?, frontier_after = ?, finished_at = ?
            WHERE id = ?
            """,
            (
                next_status,
                summary if summary is not None else row["summary"],
                int(lemmas_closed_after) if lemmas_closed_after is not None else int(row["lemmas_closed_after"]),
                frontier_after if frontier_after is not None else (row["frontier_after"] or ""),
                now if finished else row["finished_at"],
                round_id,
            ),
        )
        updated = conn.execute("SELECT * FROM campaign_rounds WHERE id = ?", (round_id,)).fetchone()
        return _row_to_round(updated)


def _row_to_manuscript(row: sqlite3.Row) -> dict[str, Any]:
    return {
        "id": int(row["id"]),
        "project_id": row["project_id"],
        "title": row["title"],
        "architecture": row["architecture"],
        "critical_bridge": row["critical_bridge"],
        "body_markdown": row["body_markdown"],
        "status": row["status"],
        "version": int(row["version"]),
        "author_model": row["author_model"],
        "referee_model": row["referee_model"],
        "referee_report": row["referee_report"],
        "created_at": row["created_at"],
        "updated_at": row["updated_at"],
    }


def list_manuscripts(project_id: str, *, limit: int = 30, db_path: Optional[Path] = None) -> list[dict[str, Any]]:
    with connect(db_path) as conn:
        rows = conn.execute(
            "SELECT * FROM manuscripts WHERE project_id = ? ORDER BY updated_at DESC, id DESC LIMIT ?",
            (project_id, max(1, min(int(limit), 100))),
        ).fetchall()
        return [_row_to_manuscript(r) for r in rows]


def get_manuscript(manuscript_id: int, *, db_path: Optional[Path] = None) -> Optional[dict[str, Any]]:
    with connect(db_path) as conn:
        row = conn.execute("SELECT * FROM manuscripts WHERE id = ?", (int(manuscript_id),)).fetchone()
        return _row_to_manuscript(row) if row else None


def _ensure_active_draft_capacity(
    conn: sqlite3.Connection,
    project_id: str,
    *,
    exclude_manuscript_id: Optional[int] = None,
) -> None:
    if exclude_manuscript_id is None:
        active_drafts = conn.execute(
            "SELECT id, title FROM manuscripts WHERE project_id = ? AND status = 'drafting' ORDER BY id ASC",
            (project_id,),
        ).fetchall()
    else:
        active_drafts = conn.execute(
            "SELECT id, title FROM manuscripts WHERE project_id = ? AND status = 'drafting' AND id != ? ORDER BY id ASC",
            (project_id, int(exclude_manuscript_id)),
        ).fetchall()
    if len(active_drafts) >= MAX_ACTIVE_DRAFT_MANUSCRIPTS:
        ids_txt = ", ".join(f"#{r['id']} ({r['title'][:40]})" for r in active_drafts)
        raise ValueError(
            f"Active drafting manuscript cap ({MAX_ACTIVE_DRAFT_MANUSCRIPTS}) reached for {project_id!r}: "
            f"[{ids_txt}]. Revise an existing manuscript via manuscript_id=..., retire a stalled draft via "
            f"supersede_manuscript_id=<id> (or status='superseded'), or submit a complete proof with status='under_review'."
        )


def create_or_update_manuscript(
    *,
    project_id: str,
    title: str,
    body_markdown: str,
    architecture: str = "",
    critical_bridge: str = "",
    status: str = "under_review",
    author_model: str = "",
    manuscript_id: Optional[int] = None,
    supersede_manuscript_id: Optional[int] = None,
    db_path: Optional[Path] = None,
) -> dict[str, Any]:
    clean_status = (status or "under_review").strip().lower()
    if clean_status not in WRITABLE_MANUSCRIPT_STATUSES:
        raise ValueError(
            f"Invalid author manuscript status: {status!r}; expected one of {sorted(WRITABLE_MANUSCRIPT_STATUSES)} "
            f"(use review_manuscript for referee verdicts)."
        )
    clean_title = (title or "").strip()
    if not clean_title:
        raise ValueError("Manuscript title is required.")
    clean_body = (body_markdown or "").strip()
    if not clean_body:
        raise ValueError("Manuscript body_markdown is required.")
    now = time.time()
    with connect(db_path) as conn:
        proj = conn.execute("SELECT id FROM projects WHERE id = ?", (project_id,)).fetchone()
        if not proj:
            raise KeyError(f"Project {project_id!r} not found.")
        if supersede_manuscript_id is not None:
            sup_row = conn.execute(
                "SELECT id FROM manuscripts WHERE id = ? AND project_id = ?",
                (int(supersede_manuscript_id), project_id),
            ).fetchone()
            if not sup_row:
                raise KeyError(f"Manuscript {supersede_manuscript_id} not found in project {project_id!r}.")
            conn.execute(
                "UPDATE manuscripts SET status = 'superseded', updated_at = ? WHERE id = ?",
                (now, int(supersede_manuscript_id)),
            )
        if manuscript_id is not None:
            row = conn.execute(
                "SELECT * FROM manuscripts WHERE id = ? AND project_id = ?",
                (int(manuscript_id), project_id),
            ).fetchone()
            if not row:
                raise KeyError(f"Manuscript {manuscript_id} not found in project {project_id!r}.")
            if clean_status == "drafting" and row["status"] != "drafting":
                _ensure_active_draft_capacity(conn, project_id, exclude_manuscript_id=int(manuscript_id))
            next_ver = int(row["version"]) + 1
            conn.execute(
                """
                UPDATE manuscripts
                SET title = ?, architecture = ?, critical_bridge = ?, body_markdown = ?,
                    status = ?, version = ?, author_model = ?, updated_at = ?
                WHERE id = ?
                """,
                (
                    clean_title,
                    (architecture or row["architecture"] or "").strip(),
                    (critical_bridge or row["critical_bridge"] or "").strip(),
                    clean_body,
                    clean_status,
                    next_ver,
                    (author_model or row["author_model"] or "").strip(),
                    now,
                    int(manuscript_id),
                ),
            )
            out = conn.execute("SELECT * FROM manuscripts WHERE id = ?", (int(manuscript_id),)).fetchone()
            return _row_to_manuscript(out)

        if clean_status == "drafting":
            _ensure_active_draft_capacity(conn, project_id)

        cur = conn.execute(
            """
            INSERT INTO manuscripts (
                project_id, title, architecture, critical_bridge, body_markdown,
                status, version, author_model, referee_model, referee_report,
                created_at, updated_at
            ) VALUES (?, ?, ?, ?, ?, ?, 1, ?, '', '', ?, ?)
            """,
            (
                project_id,
                clean_title,
                (architecture or "").strip(),
                (critical_bridge or "").strip(),
                clean_body,
                clean_status,
                (author_model or "").strip(),
                now,
                now,
            ),
        )
        out = conn.execute("SELECT * FROM manuscripts WHERE id = ?", (cur.lastrowid,)).fetchone()
        return _row_to_manuscript(out)


def review_manuscript(
    *,
    project_id: str,
    manuscript_id: int,
    verdict: str,
    referee_report: str,
    referee_model: str = "",
    db_path: Optional[Path] = None,
) -> dict[str, Any]:
    clean_verdict = (verdict or "").strip().lower()
    if clean_verdict not in ("approved", "needs_revision", "refuted"):
        raise ValueError(f"Invalid referee verdict {verdict!r}; must be 'approved', 'needs_revision', or 'refuted'.")
    clean_report = (referee_report or "").strip()
    if not clean_report:
        raise ValueError("referee_report is required.")
    now = time.time()
    with connect(db_path) as conn:
        row = conn.execute(
            "SELECT * FROM manuscripts WHERE id = ? AND project_id = ?",
            (int(manuscript_id), project_id),
        ).fetchone()
        if not row:
            raise KeyError(f"Manuscript {manuscript_id} not found in project {project_id!r}.")
        conn.execute(
            """
            UPDATE manuscripts
            SET status = ?, referee_report = ?, referee_model = ?, updated_at = ?
            WHERE id = ?
            """,
            (clean_verdict, clean_report, (referee_model or "").strip(), now, int(manuscript_id)),
        )
        # If approved, automatically advance an active research-phase campaign into formalize phase!
        if clean_verdict == "approved":
            conn.execute(
                """
                UPDATE campaigns
                SET phase = 'formalize', updated_at = ?
                WHERE project_id = ? AND status = 'running' AND phase = 'research'
                """,
                (now, project_id),
            )
        out = conn.execute("SELECT * FROM manuscripts WHERE id = ?", (int(manuscript_id),)).fetchone()
        return _row_to_manuscript(out)


def bulk_register_blueprint(
    *,
    project_id: str,
    modules: list[dict[str, Any]],
    main_code: Optional[str] = None,
    db_path: Optional[Path] = None,
) -> dict[str, Any]:
    """Register an entire multi-layer blueprint DAG (10-100+ modules + edges) atomically."""
    now = time.time()
    created: list[dict[str, Any]] = []
    edges_added = 0
    with connect(db_path) as conn:
        proj = conn.execute("SELECT id FROM projects WHERE id = ?", (project_id,)).fetchone()
        if not proj:
            raise KeyError(f"Project {project_id!r} not found.")
        root_row = conn.execute(
            "SELECT id, name FROM lemmas WHERE project_id = ? AND is_root = 1 ORDER BY created_at ASC LIMIT 1",
            (project_id,),
        ).fetchone()
        root_id = root_row["id"] if root_row else ""
        if main_code is not None and root_id:
            conn.execute(
                "UPDATE lemmas SET code = ?, updated_at = ? WHERE id = ?",
                (main_code, now, root_id),
            )

        # Pass 1: upsert every module node first so edges can link any parent -> child cleanly.
        name_to_id: dict[str, str] = {}
        for row in conn.execute("SELECT id, name FROM lemmas WHERE project_id = ?", (project_id,)).fetchall():
            name_to_id[row["name"]] = row["id"]
            name_to_id[row["id"]] = row["id"]

        for mod in modules:
            name = str(mod.get("name") or "").strip()
            if not name:
                continue
            lid = make_lemma_id(project_id, name)
            rel_path = str(mod.get("module_path") or "").strip()
            stmt = str(mod.get("statement") or "").strip()
            code = str(mod.get("code") or "")
            existing = conn.execute("SELECT id, status FROM lemmas WHERE id = ?", (lid,)).fetchone()
            if not existing:
                conn.execute(
                    """
                    INSERT INTO lemmas (
                        id, project_id, name, module_path, statement, status, is_root,
                        assigned_worker, code, axioms_json, attempts_count, created_at, updated_at
                    ) VALUES (?, ?, ?, ?, ?, 'open', 0, '', ?, '[]', 0, ?, ?)
                    """,
                    (lid, project_id, name, rel_path, stmt, code, now, now),
                )
            elif existing["status"] not in ("proved", "verified"):
                conn.execute(
                    "UPDATE lemmas SET module_path = ?, statement = ?, code = ?, updated_at = ? WHERE id = ?",
                    (rel_path or "", stmt, code, now, lid),
                )
            name_to_id[name] = lid
            name_to_id[lid] = lid
            out_row = conn.execute("SELECT * FROM lemmas WHERE id = ?", (lid,)).fetchone()
            created.append(_row_to_lemma(out_row))

        # Pass 2a: wire all explicit parent -> child and depends_on edges before attaching orphans.
        registered_ids: list[str] = []
        seen_registered: set[str] = set()
        for mod in modules:
            name = str(mod.get("name") or "").strip()
            if not name or name not in name_to_id:
                continue
            child_id = name_to_id[name]
            if child_id not in seen_registered:
                seen_registered.add(child_id)
                registered_ids.append(child_id)
            parent_refs = mod.get("parents") or []
            if isinstance(parent_refs, str):
                parent_refs = [parent_refs]
            single_parent = str(mod.get("parent_lemma") or "").strip()
            if single_parent:
                parent_refs = list(parent_refs) + [single_parent]
            # Also support `depends_on` (reverse direction: this node is parent of each dependency).
            dep_refs = mod.get("depends_on") or []
            if isinstance(dep_refs, str):
                dep_refs = [dep_refs]
            for dep in dep_refs:
                dep_id = name_to_id.get(str(dep).strip())
                if dep_id and dep_id != child_id and not _would_create_cycle(conn, child_id, dep_id):
                    cur = conn.execute(
                        "INSERT OR IGNORE INTO lemma_deps (parent_lemma_id, child_lemma_id) VALUES (?, ?)",
                        (child_id, dep_id),
                    )
                    edges_added += cur.rowcount

            for pref in parent_refs:
                pid = name_to_id.get(str(pref).strip())
                if pid and pid != child_id and not _would_create_cycle(conn, pid, child_id):
                    cur = conn.execute(
                        "INSERT OR IGNORE INTO lemma_deps (parent_lemma_id, child_lemma_id) VALUES (?, ?)",
                        (pid, child_id),
                    )
                    edges_added += cur.rowcount

        # Pass 2b: attach orphan top-level nodes directly under root only if nothing depends on them.
        if root_id:
            for child_id in registered_ids:
                if child_id == root_id:
                    continue
                has_parent = conn.execute(
                    "SELECT 1 FROM lemma_deps WHERE child_lemma_id = ? LIMIT 1",
                    (child_id,),
                ).fetchone()
                if not has_parent and not _would_create_cycle(conn, root_id, child_id):
                    cur = conn.execute(
                        "INSERT OR IGNORE INTO lemma_deps (parent_lemma_id, child_lemma_id) VALUES (?, ?)",
                        (root_id, child_id),
                    )
                    edges_added += cur.rowcount

        conn.execute("UPDATE projects SET updated_at = ? WHERE id = ?", (now, project_id))
    return {"modules_registered": len(created), "edges_added": edges_added, "lemmas": created}


# ---------------------------------------------------------------------------
# Phase C paper runs
# ---------------------------------------------------------------------------


def _row_to_paper_run(row: sqlite3.Row) -> dict[str, Any]:
    return {
        "id": row["id"],
        "project_id": row["project_id"],
        "status": row["status"],
        "revision_round": int(row["revision_round"] or 0),
        "max_revisions": int(row["max_revisions"] or 2),
        "author_model": row["author_model"] or "",
        "author_provider": row["author_provider"] or "",
        "author_effort": row["author_effort"] or "",
        "referee_model": row["referee_model"] or "",
        "referee_provider": row["referee_provider"] or "",
        "referee_effort": row["referee_effort"] or "",
        "board": row["board"] or "proof-finder",
        "assignee": row["assignee"] or "default",
        "kanban_task_id": row["kanban_task_id"] or "",
        "paper_dir": row["paper_dir"] or "",
        "notes": row["notes"] or "",
        "companion_project_ids": _parse_json_list(
            row["companion_project_ids_json"] if "companion_project_ids_json" in row.keys() else "[]"
        ),
        "verdict": row["verdict"] or "",
        "summary": row["summary"] or "",
        "last_error": row["last_error"] or "",
        "created_at": row["created_at"],
        "updated_at": row["updated_at"],
        "finished_at": row["finished_at"],
    }


def create_paper_run(
    *,
    project_id: str,
    status: str = "authoring",
    max_revisions: int = 2,
    author_model: str = "",
    author_provider: str = "",
    author_effort: str = "",
    referee_model: str = "",
    referee_provider: str = "",
    referee_effort: str = "",
    board: str = "proof-finder",
    assignee: str = "default",
    kanban_task_id: str = "",
    paper_dir: str = "",
    notes: str = "",
    companion_project_ids: Optional[list[str]] = None,
    db_path: Optional[Path] = None,
) -> dict[str, Any]:
    if status not in VALID_PAPER_STATUSES:
        raise ValueError(f"Invalid paper run status: {status!r}")
    companions = [str(c).strip() for c in (companion_project_ids or []) if str(c).strip() and str(c).strip() != project_id]
    # Preserve order while deduplicating
    companions = list(dict.fromkeys(companions))
    now = time.time()
    with connect(db_path) as conn:
        cur = conn.execute(
            """
            INSERT INTO paper_runs (
                project_id, status, revision_round, max_revisions,
                author_model, author_provider, author_effort,
                referee_model, referee_provider, referee_effort,
                board, assignee, kanban_task_id, paper_dir, notes,
                companion_project_ids_json,
                verdict, summary, last_error, created_at, updated_at
            ) VALUES (?, ?, 0, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, '', '', '', ?, ?)
            """,
            (
                project_id,
                status,
                max(0, min(int(max_revisions), 5)),
                author_model.strip(),
                author_provider.strip(),
                author_effort.strip(),
                referee_model.strip(),
                referee_provider.strip(),
                referee_effort.strip(),
                board.strip() or "proof-finder",
                assignee.strip() or "default",
                kanban_task_id.strip(),
                paper_dir.strip(),
                notes.strip(),
                json.dumps(companions),
                now,
                now,
            ),
        )
        rid = int(cur.lastrowid)
        row = conn.execute("SELECT * FROM paper_runs WHERE id = ?", (rid,)).fetchone()
    return _row_to_paper_run(row)


def get_paper_run(paper_run_id: int, db_path: Optional[Path] = None) -> Optional[dict[str, Any]]:
    with connect(db_path) as conn:
        row = conn.execute("SELECT * FROM paper_runs WHERE id = ?", (paper_run_id,)).fetchone()
    return _row_to_paper_run(row) if row else None


def get_latest_paper_run(project_id: str, db_path: Optional[Path] = None) -> Optional[dict[str, Any]]:
    with connect(db_path) as conn:
        row = conn.execute(
            "SELECT * FROM paper_runs WHERE project_id = ? ORDER BY id DESC LIMIT 1",
            (project_id,),
        ).fetchone()
    return _row_to_paper_run(row) if row else None


def find_paper_run_by_kanban_task(kanban_task_id: str, db_path: Optional[Path] = None) -> Optional[dict[str, Any]]:
    tid = (kanban_task_id or "").strip()
    if not tid:
        return None
    with connect(db_path) as conn:
        row = conn.execute(
            "SELECT * FROM paper_runs WHERE kanban_task_id = ? ORDER BY id DESC LIMIT 1",
            (tid,),
        ).fetchone()
    return _row_to_paper_run(row) if row else None


def update_paper_run(
    paper_run_id: int,
    *,
    status: Optional[str] = None,
    revision_round: Optional[int] = None,
    max_revisions: Optional[int] = None,
    author_effort: Optional[str] = None,
    referee_effort: Optional[str] = None,
    kanban_task_id: Optional[str] = None,
    notes: Optional[str] = None,
    verdict: Optional[str] = None,
    summary: Optional[str] = None,
    last_error: Optional[str] = None,
    finished: bool = False,
    db_path: Optional[Path] = None,
) -> dict[str, Any]:
    now = time.time()
    with connect(db_path) as conn:
        row = conn.execute("SELECT * FROM paper_runs WHERE id = ?", (paper_run_id,)).fetchone()
        if not row:
            raise KeyError(f"Paper run {paper_run_id} not found.")
        next_status = status if status is not None else row["status"]
        if next_status not in VALID_PAPER_STATUSES:
            raise ValueError(f"Invalid paper run status: {next_status!r}")
        next_finished = now if finished else (None if next_status in ("authoring", "refereeing", "revising") else row["finished_at"])
        conn.execute(
            """
            UPDATE paper_runs
            SET status = ?, revision_round = ?, max_revisions = ?,
                author_effort = ?, referee_effort = ?,
                kanban_task_id = ?, notes = ?, verdict = ?,
                summary = ?, last_error = ?, updated_at = ?, finished_at = ?
            WHERE id = ?
            """,
            (
                next_status,
                int(revision_round) if revision_round is not None else int(row["revision_round"] or 0),
                max(0, min(int(max_revisions), 8)) if max_revisions is not None else int(row["max_revisions"] or 2),
                author_effort.strip() if author_effort is not None else (row["author_effort"] or ""),
                referee_effort.strip() if referee_effort is not None else (row["referee_effort"] or ""),
                kanban_task_id.strip() if kanban_task_id is not None else (row["kanban_task_id"] or ""),
                notes.strip() if notes is not None else (row["notes"] or ""),
                verdict.strip() if verdict is not None else (row["verdict"] or ""),
                summary.strip() if summary is not None else (row["summary"] or ""),
                last_error if last_error is not None else (row["last_error"] or ""),
                now,
                next_finished,
                paper_run_id,
            ),
        )
        updated = conn.execute("SELECT * FROM paper_runs WHERE id = ?", (paper_run_id,)).fetchone()
    return _row_to_paper_run(updated)


def mark_project_disproved(
    *,
    project_id: str,
    disproof_theorem: str,
    target_theorem: str,
    module_path: str,
    witness_summary: str,
    axioms: list[str],
    code: str,
    worker_id: str = "",
    db_path: Optional[Path] = None,
) -> dict[str, Any]:
    """Mark a project and its target root lemma as formally disproved in Lean 4 and stop active campaigns."""
    now = time.time()
    with connect(db_path) as conn:
        proj = conn.execute("SELECT * FROM projects WHERE id = ?", (project_id,)).fetchone()
        if not proj:
            raise KeyError(f"Project {project_id!r} not found.")
        root_row = conn.execute(
            "SELECT * FROM lemmas WHERE project_id = ? AND name = ? LIMIT 1",
            (project_id, target_theorem),
        ).fetchone()
        if not root_row:
            root_row = conn.execute(
                "SELECT * FROM lemmas WHERE project_id = ? AND is_root = 1 ORDER BY id ASC LIMIT 1",
                (project_id,),
            ).fetchone()
        if root_row:
            conn.execute(
                """
                UPDATE lemmas
                SET status = 'disproved', code = ?, axioms_json = ?, assigned_worker = ?,
                    attempts_count = attempts_count + 1, updated_at = ?
                WHERE id = ?
                """,
                (code, json.dumps(axioms), worker_id, now, root_row["id"]),
            )
            conn.execute(
                """
                INSERT INTO attempts (
                    project_id, lemma_id, worker_id, strategy, outcome,
                    sorry_count, error_count, lesson, duration_ms, created_at
                ) VALUES (?, ?, ?, ?, 'disproved', 0, 0, ?, 0, ?)
                """,
                (
                    project_id,
                    root_row["id"],
                    worker_id,
                    f"submit_disproof ({disproof_theorem} refutes {target_theorem} in {module_path})",
                    (witness_summary or f"Lean 4 kernel disproof verified with axioms {axioms}.").strip(),
                    now,
                ),
            )
        conn.execute(
            "UPDATE projects SET status = 'disproved', updated_at = ? WHERE id = ?",
            (now, project_id),
        )
        conn.execute(
            """
            UPDATE campaigns
            SET status = 'disproved', last_error = '', updated_at = ?, finished_at = ?
            WHERE project_id = ? AND status = 'running'
            """,
            (now, now, project_id),
        )
    return get_project_detail(project_id, db_path=db_path)
