"""Unit tests for the SQLite proof DAG ledger and strict gating invariants."""

from __future__ import annotations

import importlib
import pytest


def test_project_dag_attempts_and_verification_gates(pf_db, pf_pkg):
    store = importlib.import_module(f"{pf_pkg}.store")

    detail = store.create_project(
        project_id="inf-primes",
        title="Infinitely many primes",
        description="Classic Euclid theorem",
        workspace_path="/tmp/ws/inf-primes",
        runner_mode="wsl",
        wsl_distro="Ubuntu",
        challenge_sha256="a" * 64,
        theorem_names=["inf_primes"],
        root_lemmas=[
            {
                "name": "inf_primes",
                "module_path": "src/Main.lean",
                "statement": "theorem inf_primes : ∀ n, ∃ p, n ≤ p ∧ Nat.Prime p",
            }
        ],
    )
    assert detail["id"] == "inf-primes"
    assert detail["status"] == "open"
    assert len(detail["lemmas"]) == 1
    root_id = detail["lemmas"][0]["id"]

    # Decompose into two helper lemmas.
    subs = store.add_decomposition(
        project_id="inf-primes",
        parent_lemma_ref="inf_primes",
        sublemmas=[
            {"name": "fact_pos", "statement": "lemma fact_pos (n : ℕ) : 0 < n.factorial"},
            {"name": "min_fac_prime", "statement": "lemma min_fac_prime (k : ℕ) (h : 1 < k) : Nat.Prime k.minFac"},
        ],
        parent_code="import Mathlib\n-- skeleton\n",
    )
    assert len(subs) == 2

    # Cycle detection: a child cannot depend on its own parent.
    with pytest.raises(ValueError, match="cycle"):
        store.add_decomposition(
            project_id="inf-primes",
            parent_lemma_ref="fact_pos",
            sublemmas=[{"name": "inf_primes", "statement": "theorem inf_primes : True"}],
        )

    # Recording a failed attempt logs the lesson and never promotes the lemma to proved.
    att = store.record_attempt(
        project_id="inf-primes",
        lemma_ref="fact_pos",
        strategy="omega direct",
        outcome="failed",
        lesson="omega does not unfold Nat.factorial",
        error_count=1,
        sorry_count=1,
        duration_ms=420,
    )
    assert att["lesson"] == "omega does not unfold Nat.factorial"
    ld = store.get_lemma_detail(subs[0]["id"])
    assert ld["status"] == "working"
    assert ld["attempts_count"] == 1
    assert len(ld["attempts"]) == 1

    # Non-standard axioms (including sorryAx) are strictly refused by mark_lemma_proved.
    with pytest.raises(ValueError, match="non-standard axioms"):
        store.mark_lemma_proved(
            project_id="inf-primes",
            lemma_ref="inf_primes",
            code="theorem inf_primes := by sorry",
            axioms=["propext", "sorryAx"],
        )

    # Clean axioms promote the lemma to proved (project becomes proved, NOT verified yet).
    proved_root = store.mark_lemma_proved(
        project_id="inf-primes",
        lemma_ref="inf_primes",
        code="theorem inf_primes := Nat.exists_infinite_primes",
        axioms=["propext", "Quot.sound", "Classical.choice"],
    )
    assert proved_root["status"] == "proved"
    proj = store.get_project("inf-primes")
    assert proj["status"] == "proved"

    # Rejected comparator leaves project unverified.
    v1 = store.create_verification(
        project_id="inf-primes",
        mode="plain",
        challenge_sha256="a" * 64,
        solution_sha256="b" * 64,
        log_path="/tmp/v1.log",
    )
    v1_done = store.finish_verification(
        verification_id=v1["id"],
        status="rejected",
        exit_code=1,
        kernels=[],
        output_tail="mismatch",
    )
    assert v1_done["status"] == "rejected"
    assert store.get_project("inf-primes")["status"] == "proved"

    # Accepted comparator (rc=0) promotes root lemma and project to verified.
    v2 = store.create_verification(
        project_id="inf-primes",
        mode="plain",
        challenge_sha256="a" * 64,
        solution_sha256="b" * 64,
        log_path="/tmp/v2.log",
    )
    v2_done = store.finish_verification(
        verification_id=v2["id"],
        status="accepted",
        exit_code=0,
        kernels=["nanoda", "lean-default"],
        output_tail="Your solution is okay!",
    )
    assert v2_done["status"] == "accepted"
    assert store.get_project("inf-primes")["status"] == "verified"
    assert store.get_lemma(root_id)["status"] == "verified"


def test_paper_run_preserves_zero_max_revisions(pf_db, pf_pkg, tmp_path):
    store = importlib.import_module(f"{pf_pkg}.store")
    store.create_project(
        project_id="audit-only",
        title="Audit Only",
        description="Audit run",
        workspace_path=str(tmp_path / "ws"),
        runner_mode="local",
        wsl_distro="",
        challenge_sha256="a" * 64,
        theorem_names=["t"],
        root_lemmas=[{"name": "t", "module_path": "src/Main.lean", "statement": "theorem t : True"}],
    )
    run = store.create_paper_run(project_id="audit-only", max_revisions=0)
    assert run["max_revisions"] == 0
    fetched = store.get_latest_paper_run("audit-only")
    assert fetched is not None and fetched["max_revisions"] == 0
    updated = store.update_paper_run(run["id"], status="refereeing")
    assert updated["max_revisions"] == 0
