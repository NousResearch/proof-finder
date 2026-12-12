"""A crashed comparator must not brick a project's ``proof_verify``.

The detached launcher writes ``<log>.pid`` as its first action, so that pid file is the only
truthful ownership marker. The liveness probe used to fall back to ``pgrep -f "$log_path"``,
which matches the probe's *own* shell (its argv carries the log path): a run that never
existed was reported alive, so ``reconcile_running_verification`` never closed the row and
``start_comparator`` answered ``already_running`` forever. ``_kill_comparator`` had the mirror
image problem - it signalled anything whose argv mentioned the log, caller included.
"""

from __future__ import annotations

import importlib
import subprocess
import sys
import time
from pathlib import Path

CHALLENGE_SHA = "a" * 64


def _modules(pf_pkg):
    return (
        importlib.import_module(f"{pf_pkg}.store"),
        importlib.import_module(f"{pf_pkg}.lean_project"),
        importlib.import_module(f"{pf_pkg}.runner"),
    )


def _runner(runner_mod, root: Path):
    return runner_mod.LeanRunner(runner_mod.RunnerConfig(workspaces_root=str(root)))


def _project(store, db, workspace: Path) -> None:
    store.create_project(
        project_id="p1",
        title="P",
        description="",
        workspace_path=str(workspace),
        runner_mode="local",
        wsl_distro="",
        challenge_sha256=CHALLENGE_SHA,
        theorem_names=[],
        root_lemmas=[],
        db_path=db,
    )


def _aged_running_row(store, db, log_path: str, age_s: float) -> dict:
    verif = store.create_verification(
        project_id="p1",
        mode="plain",
        challenge_sha256=CHALLENGE_SHA,
        solution_sha256="",
        log_path=log_path,
        db_path=db,
    )
    with store.connect(db) as conn:
        conn.execute(
            "UPDATE verifications SET started_at = ? WHERE id = ?",
            (time.time() - age_s, verif["id"]),
        )
    return verif


def _sleeper_with_log_in_argv(log_path: Path) -> subprocess.Popen:
    """A live process whose argv mentions ``log_path`` but which owns no pid file."""
    return subprocess.Popen(
        [sys.executable, "-c", "import time; time.sleep(60)", "--", str(log_path)],
        stdout=subprocess.DEVNULL,
        stderr=subprocess.DEVNULL,
    )


def test_probe_does_not_call_an_absent_run_alive(pf_pkg, tmp_path):
    _, lean_project, runner_mod = _modules(pf_pkg)
    logs = tmp_path / "logs"
    logs.mkdir()
    log_path = logs / "comparator-plain-1.log"

    assert lean_project._is_comparator_alive(_runner(runner_mod, tmp_path), str(log_path)) is False


def test_live_pidfile_is_reported_alive(pf_pkg, tmp_path):
    _, lean_project, runner_mod = _modules(pf_pkg)
    logs = tmp_path / "logs"
    logs.mkdir()
    log_path = logs / "comparator-plain-live.log"
    log_path.write_text("", encoding="utf-8")

    proc = _sleeper_with_log_in_argv(log_path)
    try:
        Path(f"{log_path}.pid").write_text(str(proc.pid), encoding="utf-8")
        assert lean_project._is_comparator_alive(_runner(runner_mod, tmp_path), str(log_path)) is True
    finally:
        proc.kill()
        proc.wait(timeout=10)


def test_unreachable_log_directory_is_unknown(pf_pkg, tmp_path):
    _, lean_project, runner_mod = _modules(pf_pkg)
    missing = tmp_path / "no-such-workspace" / "comparator-plain-1.log"

    assert lean_project._is_comparator_alive(_runner(runner_mod, tmp_path), str(missing)) is None


def test_stale_running_verification_is_reclaimed(pf_db, pf_pkg, tmp_path):
    store, lean_project, runner_mod = _modules(pf_pkg)
    workspace = tmp_path / "ws"
    (workspace / "logs").mkdir(parents=True)
    _project(store, pf_db, workspace)
    log_path = workspace / "logs" / "comparator-plain-stale.log"  # never created: worker died early
    verif = _aged_running_row(store, pf_db, str(log_path), age_s=600)

    out = lean_project.reconcile_running_verification(
        "p1", runner=_runner(runner_mod, workspace), db_path=pf_db
    )

    assert out is not None
    assert out["status"] == "error", out
    assert "retry proof_verify" in (out.get("output_tail") or "")
    assert store.get_running_verification("p1", db_path=pf_db) is None
    assert store.get_verification(verif["id"], db_path=pf_db)["status"] == "error"


def test_dead_pidfile_is_reclaimed(pf_db, pf_pkg, tmp_path):
    store, lean_project, runner_mod = _modules(pf_pkg)
    workspace = tmp_path / "ws"
    (workspace / "logs").mkdir(parents=True)
    _project(store, pf_db, workspace)
    log_path = workspace / "logs" / "comparator-plain-dead.log"
    log_path.write_text("Compiling...\n", encoding="utf-8")
    Path(f"{log_path}.pid").write_text("999999", encoding="utf-8")
    _aged_running_row(store, pf_db, str(log_path), age_s=600)

    out = lean_project.reconcile_running_verification(
        "p1", runner=_runner(runner_mod, workspace), db_path=pf_db
    )

    assert out is not None
    assert out["status"] == "error", out


def test_live_comparator_is_not_reclaimed(pf_db, pf_pkg, tmp_path):
    store, lean_project, runner_mod = _modules(pf_pkg)
    workspace = tmp_path / "ws"
    (workspace / "logs").mkdir(parents=True)
    _project(store, pf_db, workspace)
    log_path = workspace / "logs" / "comparator-paranoid-live.log"
    log_path.write_text("Compiling...\n", encoding="utf-8")
    proc = _sleeper_with_log_in_argv(log_path)
    try:
        Path(f"{log_path}.pid").write_text(str(proc.pid), encoding="utf-8")
        _aged_running_row(store, pf_db, str(log_path), age_s=600)

        out = lean_project.reconcile_running_verification(
            "p1", runner=_runner(runner_mod, workspace), db_path=pf_db
        )

        assert out is not None
        assert out["status"] == "running", out
    finally:
        proc.kill()
        proc.wait(timeout=10)


def test_young_run_without_pidfile_is_left_alone(pf_db, pf_pkg, tmp_path):
    store, lean_project, runner_mod = _modules(pf_pkg)
    workspace = tmp_path / "ws"
    (workspace / "logs").mkdir(parents=True)
    _project(store, pf_db, workspace)
    log_path = workspace / "logs" / "comparator-plain-young.log"
    _aged_running_row(store, pf_db, str(log_path), age_s=30)

    out = lean_project.reconcile_running_verification(
        "p1", runner=_runner(runner_mod, workspace), db_path=pf_db
    )

    assert out is not None
    assert out["status"] == "running", out


def test_row_without_log_path_is_reclaimed(pf_db, pf_pkg, tmp_path):
    store, lean_project, runner_mod = _modules(pf_pkg)
    workspace = tmp_path / "ws"
    workspace.mkdir()
    _project(store, pf_db, workspace)
    _aged_running_row(store, pf_db, "", age_s=10)

    out = lean_project.reconcile_running_verification(
        "p1", runner=_runner(runner_mod, workspace), db_path=pf_db
    )

    assert out is not None
    assert out["status"] == "error", out
    assert store.get_running_verification("p1", db_path=pf_db) is None


def test_kill_comparator_does_not_signal_unrelated_processes(pf_pkg, tmp_path):
    """No pid file means no owned process - the caller's own argv must not be a target."""
    _, lean_project, runner_mod = _modules(pf_pkg)
    logs = tmp_path / "logs"
    logs.mkdir()
    log_path = logs / "comparator-plain-foreign.log"
    log_path.write_text("", encoding="utf-8")
    proc = _sleeper_with_log_in_argv(log_path)
    try:
        lean_project._kill_comparator(_runner(runner_mod, tmp_path), str(log_path))
        assert proc.poll() is None, "an unrelated process was signalled"
    finally:
        proc.kill()
        proc.wait(timeout=10)
