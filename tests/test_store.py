"""Unit tests for the SQLite proof DAG ledger and strict gating invariants."""

from __future__ import annotations

import importlib
import pytest


def _make_simple_project(store, project_id: str = "p-invariants"):
    return store.create_project(
        project_id=project_id,
        title="Store invariants test",
        description="Test project",
        workspace_path=f"/tmp/ws/{project_id}",
        runner_mode="local",
        wsl_distro="",
        challenge_sha256="a" * 64,
        theorem_names=["main_thm"],
        root_lemmas=[
            {"name": "main_thm", "module_path": "src/Main.lean", "statement": "theorem main_thm : True"}
        ],
    )


def test_record_attempt_preserves_accepted_lemma_code_and_error(pf_db, pf_pkg):
    store = importlib.import_module(f"{pf_pkg}.store")
    detail = _make_simple_project(store, "preserve-code")
    root_id = detail["lemmas"][0]["id"]
    subs = store.add_decomposition(
        project_id="preserve-code",
        parent_lemma_ref="main_thm",
        sublemmas=[{"name": "helper_bad", "statement": "lemma helper_bad : False"}],
    )
    helper_id = subs[0]["id"]

    accepted_code = "theorem main_thm : True := trivial\n"
    store.mark_lemma_proved(
        project_id="preserve-code",
        lemma_ref="main_thm",
        code=accepted_code,
        axioms=["propext"],
    )
    # A rejected retry must log the attempt without overwriting accepted code or last_error.
    store.record_attempt(
        project_id="preserve-code",
        lemma_ref="main_thm",
        strategy="submit_lemma (lake build failed)",
        outcome="failed",
        lesson="type mismatch",
        error_count=1,
        code="theorem main_thm : True := by sorry\n",
    )
    ld = store.get_lemma_detail(root_id)
    assert ld["status"] == "proved"
    assert ld["attempts_count"] == 1
    assert ld["code"] == accepted_code
    assert ld["last_error"] == ""

    # A new accepted proof via mark_lemma_proved still updates the stored code cleanly.
    better_code = "theorem main_thm : True := by exact trivial\n"
    store.mark_lemma_proved(
        project_id="preserve-code",
        lemma_ref="main_thm",
        code=better_code,
        axioms=["propext"],
    )
    assert store.get_lemma(root_id)["code"] == better_code

    # Transitioning an open non-root helper to disproved records its counterexample code,
    # while a subsequent failed retry leaves that disproved code intact.
    counterexample_code = "-- counterexample sketch\n"
    store.record_attempt(
        project_id="preserve-code",
        lemma_ref="helper_bad",
        strategy="counterexample",
        outcome="disproved",
        lesson="falsified at n = 0",
        code=counterexample_code,
    )
    assert store.get_lemma(helper_id)["status"] == "disproved"
    assert store.get_lemma(helper_id)["code"] == counterexample_code

    store.record_attempt(
        project_id="preserve-code",
        lemma_ref="helper_bad",
        strategy="stale retry",
        outcome="failed",
        lesson="stale failure",
        code="broken retry\n",
    )
    helper = store.get_lemma(helper_id)
    assert helper["status"] == "disproved"
    assert helper["code"] == counterexample_code
    assert helper["attempts_count"] == 2


def test_manuscript_writer_forbids_referee_verdicts_and_enforces_draft_cap_on_update(pf_db, pf_pkg):
    store = importlib.import_module(f"{pf_pkg}.store")
    _make_simple_project(store, "ms-guards")

    for forbidden in ("approved", "refuted", "needs_revision"):
        with pytest.raises(ValueError, match="author manuscript status"):
            store.create_or_update_manuscript(
                project_id="ms-guards",
                title="Self verdict",
                body_markdown="Claimed proof.",
                status=forbidden,
            )

    d1 = store.create_or_update_manuscript(
        project_id="ms-guards", title="Draft 1", body_markdown="v1", status="drafting"
    )
    store.create_or_update_manuscript(
        project_id="ms-guards", title="Draft 2", body_markdown="v1", status="drafting"
    )
    m3 = store.create_or_update_manuscript(
        project_id="ms-guards", title="Submitted 3", body_markdown="full", status="under_review"
    )

    # Revising an already-drafting manuscript in place remains allowed at the cap.
    d1_v2 = store.create_or_update_manuscript(
        project_id="ms-guards",
        manuscript_id=d1["id"],
        title="Draft 1",
        body_markdown="v2",
        status="drafting",
    )
    assert d1_v2["version"] == 2

    # Transitioning a non-drafting manuscript back into drafting must respect MAX_ACTIVE_DRAFT_MANUSCRIPTS,
    # and a failed cap check must roll back any supersede_manuscript_id update in the same call.
    m4 = store.create_or_update_manuscript(
        project_id="ms-guards", title="Submitted 4", body_markdown="other", status="under_review"
    )
    with pytest.raises(ValueError, match="Active drafting manuscript cap"):
        store.create_or_update_manuscript(
            project_id="ms-guards",
            manuscript_id=m3["id"],
            supersede_manuscript_id=m4["id"],
            title="Submitted 3",
            body_markdown="revived",
            status="drafting",
        )
    assert store.get_manuscript(m4["id"])["status"] == "under_review"

    # Retiring an existing active draft via supersede_manuscript_id frees a slot atomically.
    m3_revived = store.create_or_update_manuscript(
        project_id="ms-guards",
        manuscript_id=m3["id"],
        supersede_manuscript_id=d1["id"],
        title="Submitted 3",
        body_markdown="revived",
        status="drafting",
    )
    assert m3_revived["status"] == "drafting"
    assert store.get_manuscript(d1["id"])["status"] == "superseded"


def test_bulk_register_blueprint_preserves_depends_on_chain(pf_db, pf_pkg):
    store = importlib.import_module(f"{pf_pkg}.store")
    detail = _make_simple_project(store, "bp-dag")
    root_id = detail["lemmas"][0]["id"]

    reg = store.bulk_register_blueprint(
        project_id="bp-dag",
        modules=[
            {"name": "base", "statement": "lemma base : True"},
            {"name": "mid", "statement": "lemma mid : True", "depends_on": ["base"]},
            {"name": "top", "statement": "lemma top : True", "depends_on": ["mid"]},
            {"name": "orphan_helper", "statement": "lemma orphan_helper : True"},
        ],
    )
    assert reg["modules_registered"] == 4
    assert reg["edges_added"] == 4

    proj = store.get_project_detail("bp-dag")
    by_name = {lem["name"]: lem["id"] for lem in proj["lemmas"]}
    edges = {(d["parent"], d["child"]) for d in proj["deps"]}
    assert edges == {
        (root_id, by_name["top"]),
        (by_name["top"], by_name["mid"]),
        (by_name["mid"], by_name["base"]),
        (root_id, by_name["orphan_helper"]),
    }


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


def test_get_status_summary_tracks_latest_active_work_per_project(pf_db, pf_pkg):
    store = importlib.import_module(f"{pf_pkg}.store")

    empty = store.get_status_summary()
    assert empty == {
        "projects_count": 0,
        "total_lemmas": 0,
        "closed_lemmas": 0,
        "running_verifications": 0,
        "running_campaigns": 0,
        "running_paper_runs": 0,
        "pending_drafts": 0,
    }

    store.create_project(
        project_id="sum-demo",
        title="Summary Demo",
        description="Status summary test",
        workspace_path="/tmp/ws/sum-demo",
        runner_mode="local",
        wsl_distro="",
        challenge_sha256="e" * 64,
        theorem_names=["thm_a"],
        root_lemmas=[{"name": "thm_a", "module_path": "src/Main.lean", "statement": "theorem thm_a : True"}],
    )
    store.add_decomposition(
        project_id="sum-demo",
        parent_lemma_ref="thm_a",
        sublemmas=[{"name": "helper_1", "statement": "lemma helper_1 : True"}],
        parent_code="import Mathlib\n",
    )
    store.mark_lemma_proved(
        project_id="sum-demo",
        lemma_ref="helper_1",
        code="lemma helper_1 : True := trivial\n",
        axioms=["propext"],
    )
    draft = store.create_challenge_draft(
        slug="draft-1",
        title="Draft 1",
        challenge_code="theorem d : True := by sorry\n",
        theorem_names=["d"],
    )

    # An older running verification superseded by a newer accepted one must NOT count as running.
    store.create_verification(
        project_id="sum-demo",
        mode="plain",
        challenge_sha256="e" * 64,
        solution_sha256="f" * 64,
        log_path="/tmp/v-old.log",
    )
    v_new = store.create_verification(
        project_id="sum-demo",
        mode="plain",
        challenge_sha256="e" * 64,
        solution_sha256="f" * 64,
        log_path="/tmp/v-new.log",
    )
    store.finish_verification(
        verification_id=v_new["id"],
        status="accepted",
        exit_code=0,
        kernels=["lean-default"],
        output_tail="Your solution is okay!",
    )

    camp = store.create_campaign(project_id="sum-demo", max_rounds=3, workers_per_round=2)
    paper = store.create_paper_run(project_id="sum-demo", paper_dir="/tmp/ws/sum-demo/paper")

    busy = store.get_status_summary()
    assert busy["projects_count"] == 1
    assert busy["total_lemmas"] == 2
    assert busy["closed_lemmas"] == 2
    assert busy["running_verifications"] == 0
    assert busy["running_campaigns"] == 1
    assert busy["running_paper_runs"] == 1
    assert busy["pending_drafts"] == 1

    store.update_campaign(camp["id"], status="paused")
    store.update_paper_run(paper["id"], status="approved", finished=True)
    store.update_challenge_draft(draft["id"], status="dismissed")
    store.create_verification(
        project_id="sum-demo",
        mode="paranoid",
        challenge_sha256="e" * 64,
        solution_sha256="f" * 64,
        log_path="/tmp/v-live.log",
    )

    verifying = store.get_status_summary()
    assert verifying["running_verifications"] == 1
    assert verifying["running_campaigns"] == 0
    assert verifying["running_paper_runs"] == 0
    assert verifying["pending_drafts"] == 0
