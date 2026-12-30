"""End-to-end integration test against the real Lean 4 + Mathlib + lake comparator environment."""

from __future__ import annotations

import importlib
import time
import pytest


def test_scratch_mode_search_check_and_sanitized_status(pf_db, pf_pkg):
    """Phase 0 drafting works without project_id and without exposing host paths in proof_status."""
    import json

    runner_mod = importlib.import_module(f"{pf_pkg}.runner")
    tools_mod = importlib.import_module(f"{pf_pkg}.pf_tools")
    lsp_mod = importlib.import_module(f"{pf_pkg}.lean_lsp")

    runner = runner_mod.LeanRunner(runner_mod.load_runner_config())
    env = runner.probe_environment()
    if not env.get("ready") or not env.get("template_ready"):
        pytest.skip(f"Lean/Mathlib base template unavailable: {env}")

    # 1. proof_status(include_environment=True) must NOT leak raw host paths.
    status_raw = tools_mod._handle_status({"include_environment": True})
    status = json.loads(status_raw)
    assert status["environment"]["ready"] is True
    assert status["environment"]["template_ready"] is True
    assert "mathlib_template" not in status["environment"]
    assert "workspaces_root" not in status["environment"]

    # 2. Project-less lean_search finds Mathlib declarations directly.
    sr = json.loads(tools_mod._handle_lean_search({"query": "exists_infinite_primes", "limit": 10}))
    assert sr["scratch"] is True
    assert sr["count"] >= 1
    assert any("Mathlib.Data.Nat.Prime.Infinite" in m["module"] for m in sr["matches"])

    # 3. Project-less lean_check elaborates draft + #check + example in warm scratch LSP.
    draft = """import Mathlib.Data.Nat.Prime.Infinite

theorem scratch_draft : ∀ n : ℕ, ∃ p : ℕ, n ≤ p ∧ Nat.Prime p := by sorry

#check @Nat.exists_infinite_primes
example : ∃ p : ℕ, 10 ≤ p ∧ Nat.Prime p := Nat.exists_infinite_primes 10
"""
    chk = json.loads(tools_mod._handle_lean_check({"code": draft, "timeout_seconds": 90}))
    assert chk["scratch"] is True
    assert chk["compiles"] is True
    assert chk["error_count"] == 0
    assert chk["sorry_count"] == 1
    assert any("exists_infinite_primes" in d["message"] for d in chk["diagnostics"])

    # 4. Scratch mode must refuse save=True.
    bad_save = json.loads(tools_mod._handle_lean_check({"code": draft, "save": True}))
    assert "error" in bad_save
    tpl = runner.detect_mathlib_template()
    if tpl:
        lsp_mod.get_lsp_pool().reset_workspace(tpl)


def test_real_lean_lsp_decomposition_axioms_and_comparator(pf_db, pf_pkg):
    runner_mod = importlib.import_module(f"{pf_pkg}.runner")
    proj_mod = importlib.import_module(f"{pf_pkg}.lean_project")
    lsp_mod = importlib.import_module(f"{pf_pkg}.lean_lsp")
    search_mod = importlib.import_module(f"{pf_pkg}.search")
    store = importlib.import_module(f"{pf_pkg}.store")

    runner = runner_mod.LeanRunner(runner_mod.load_runner_config())
    env = runner.probe_environment()
    if not env.get("ready") or not env.get("template_ready"):
        pytest.skip(f"Lean/Mathlib runner unavailable: {env}")

    pid = f"smoke-e2e-{int(time.time()) % 100000}"
    challenge = """import Mathlib

theorem smoke_prime_ge : ∀ n : ℕ, ∃ p : ℕ, n ≤ p ∧ Nat.Prime p := by
  sorry
"""
    detail = proj_mod.init_project(
        project_id=pid,
        title="Smoke E2E Infinite Primes",
        challenge_code=challenge,
        runner=runner,
    )
    ws = detail["workspace_path"]

    try:
        # 1. Search Mathlib for Nat.exists_infinite_primes.
        sr = search_mod.search_declarations(ws, "exists_infinite_primes", scope="mathlib", limit=10, runner=runner)
        assert sr["count"] >= 1
        assert any("Mathlib.Data.Nat.Prime.Infinite" in m["module"] for m in sr["matches"])

        # 2. Warm LSP check on a sorry proof reports compiles=True, ok=False, sorry_count=1.
        sess = lsp_mod.get_lsp_pool().get(ws, runner=runner)
        draft_sorry = """import Mathlib.Data.Nat.Prime.Infinite

theorem smoke_prime_ge : ∀ n : ℕ, ∃ p : ℕ, n ≤ p ∧ Nat.Prime p := by
  intro n
  sorry
"""
        c1 = sess.check_code("src/Main.lean", draft_sorry, timeout=90.0)
        assert c1["compiles"] is True
        assert c1["ok"] is False
        assert c1["sorry_count"] >= 1

        # 3. Goal inspection at the sorry line.
        g = sess.get_goal("src/Main.lean", line=5, character=3, include_hover=False, timeout=30.0)
        assert any("Nat.Prime" in goal for goal in g["goals"])

        # 4. Warm incremental didChange on complete proof should be fast and clean.
        draft_clean = """import Mathlib.Data.Nat.Prime.Infinite

theorem smoke_prime_ge : ∀ n : ℕ, ∃ p : ℕ, n ≤ p ∧ Nat.Prime p := by
  intro n
  exact Nat.exists_infinite_primes n
"""
        c2 = sess.check_code("src/Main.lean", draft_clean, timeout=90.0)
        assert c2["ok"] is True
        assert c2["error_count"] == 0
        assert c2["sorry_count"] == 0
        assert c2["elapsed_ms"] < 10_000

        # 5. Negative test: submitting a sorry proof is rejected by #print axioms (sorryAx).
        bad_sub = proj_mod.submit_lemma(
            project_id=pid,
            lemma_ref="smoke_prime_ge",
            code=draft_sorry,
            runner=runner,
        )
        assert bad_sub["accepted"] is False
        assert bad_sub["stage"] == "axiom_audit"
        assert "sorryAx" in bad_sub["disallowed_axioms"]
        assert store.resolve_lemma(pid, "smoke_prime_ge")["status"] != "proved"

        # 6. Atomic proof_decompose: creates src/Lemmas/PrimeStep.lean stub, runs lake build,
        # resets LSP, and checks parent Main.lean skeleton importing Lemmas.PrimeStep in ONE call!
        tools_mod = importlib.import_module(f"{pf_pkg}.pf_tools")
        import json as _json

        main_code = """import Mathlib
import Lemmas.PrimeStep

theorem smoke_prime_ge : ∀ n : ℕ, ∃ p : ℕ, n ≤ p ∧ Nat.Prime p := by
  intro n
  exact prime_ge_helper n
"""
        dec_res = _json.loads(
            tools_mod._handle_decompose(
                {
                    "project_id": pid,
                    "parent_lemma": "smoke_prime_ge",
                    "parent_code": main_code,
                    "sublemmas": [
                        {
                            "name": "prime_ge_helper",
                            "module_path": "src/Lemmas/PrimeStep.lean",
                            "statement": "lemma prime_ge_helper (n : ℕ) : ∃ p : ℕ, n ≤ p ∧ Nat.Prime p",
                        }
                    ],
                }
            )
        )
        assert dec_res.get("decomposed") is True, dec_res
        assert "src/Lemmas/PrimeStep.lean" in dec_res["stubs"]["created_files"]
        assert dec_res["skeleton_check"]["compiles"] is True

        helper_code = """import Mathlib.Data.Nat.Prime.Infinite

lemma prime_ge_helper (n : ℕ) : ∃ p : ℕ, n ≤ p ∧ Nat.Prime p :=
  Nat.exists_infinite_primes n
"""
        sub_helper = proj_mod.submit_lemma(
            project_id=pid,
            lemma_ref="prime_ge_helper",
            code=helper_code,
            runner=runner,
        )
        assert sub_helper["accepted"] is True
        assert sub_helper["lemma"]["status"] == "proved"

        sub_main = proj_mod.submit_lemma(
            project_id=pid,
            lemma_ref="smoke_prime_ge",
            code=main_code,
            runner=runner,
        )
        assert sub_main["accepted"] is True
        assert sub_main["lemma"]["status"] == "proved"

        # 7. Real lake comparator gate (plain: nanoda + Lean default kernel inside bwrap).
        ver = proj_mod.start_comparator(project_id=pid, mode="plain", wait_seconds=45, runner=runner)
        vid = ver["verification"]["id"]
        deadline = time.monotonic() + 180
        v_now = ver["verification"]
        while v_now["status"] == "running" and time.monotonic() < deadline:
            time.sleep(2)
            v_now = store.get_verification(vid)
        assert v_now["status"] == "accepted", v_now["output_tail"]
        assert v_now["exit_code"] == 0
        assert "nanoda" in v_now["kernels"]
        assert "lean-default" in v_now["kernels"]
        assert store.get_project(pid)["status"] == "verified"

        # 8. Tamper check: modifying Challenge.lean causes start_comparator to refuse.
        runner.write_text(f"{ws}/Challenge.lean", "import Mathlib\ntheorem smoke_prime_ge : True := by sorry\n")
        assert proj_mod.check_challenge_integrity(store.get_project(pid), runner=runner)["intact"] is False
        with pytest.raises(ValueError, match="hash mismatch"):
            proj_mod.start_comparator(project_id=pid, mode="plain", wait_seconds=0, runner=runner)
    finally:
        lsp_mod.get_lsp_pool().reset_workspace(ws)
        # Clean up temporary workspace under workspaces_root only.
        if "/proof-finder-workspaces/" in ws and pid in ws:
            runner.run_bash('rm -rf "$1"', args=[ws], timeout=30)


def test_math_python_sandbox_and_math_stack(pf_pkg):
    """Verify math_python runs inside read-only networkless bwrap with sympy/numpy/mpmath/z3."""
    import json as _json

    runner_mod = importlib.import_module(f"{pf_pkg}.runner")
    tools_mod = importlib.import_module(f"{pf_pkg}.pf_tools")

    runner = runner_mod.LeanRunner(runner_mod.load_runner_config())
    env = runner.probe_environment()
    if not env.get("ready"):
        pytest.skip(f"Lean runner not ready: {env.get('error')}")

    # 1. Verify sympy, numpy, mpmath, and z3 work cleanly inside bwrap.
    res = _json.loads(
        tools_mod._handle_math_python(
            {
                "code": (
                    "import sympy, numpy, mpmath, z3\n"
                    "x = sympy.Symbol('x')\n"
                    "print('factor:', sympy.factor(x**4 - 1))\n"
                    "s = z3.Solver(); a = z3.Int('a'); s.add(a * a == 49, a > 0)\n"
                    "assert s.check() == z3.sat\n"
                    "print('z3:', s.model()[a])\n"
                )
            }
        )
    )
    assert res["ok"] is True, res
    assert res["sandbox"] == "bwrap"
    assert "factor: (x - 1)*(x + 1)*(x**2 + 1)" in res["stdout"]
    assert "z3: 7" in res["stdout"]

    # 2. Verify read-only filesystem inside bwrap (cannot write outside /tmp).
    ro_res = _json.loads(
        tools_mod._handle_math_python(
            {
                "code": (
                    "try:\n"
                    "    open('/etc/pf_ro_test', 'w').write('x')\n"
                    "    print('WRITABLE')\n"
                    "except OSError as e:\n"
                    "    print('READONLY_OK', type(e).__name__)\n"
                )
            }
        )
    )
    assert ro_res["ok"] is True, ro_res
    assert "READONLY_OK" in ro_res["stdout"]

    # 3. Verify timeout guard works cleanly.
    to_res = _json.loads(
        tools_mod._handle_math_python({"code": "import time; time.sleep(5)", "timeout_seconds": 1})
    )
    assert to_res["ok"] is False
    assert to_res["timed_out"] is True


# --- Kernel-replay audit on core-only workspaces (real toolchain; no Mathlib, no network) ----------------------------

_CORE_LAKEFILE = (
    'name = "pfcore"\n'
    'defaultTargets = ["Lemmas"]\n'
    "\n"
    "[[lean_lib]]\n"
    'name = "Lemmas"\n'
    'srcDir = "src"\n'
    'globs = ["Lemmas.+"]\n'
    "\n"
    "[[lean_lib]]\n"
    'name = "Challenge"\n'
)


def _core_workspace(tmp_path, pf_pkg, pf_db, *, project_id, challenge, lemmas, files=None):
    """A core-only Lake workspace registered as a project. Fixtures are written as exact UTF-8 / LF bytes."""
    import hashlib
    import os

    if os.name != "posix":
        pytest.skip("core-only local workspace tests require a POSIX host")
    runner_mod = importlib.import_module(f"{pf_pkg}.runner")
    lp = importlib.import_module(f"{pf_pkg}.lean_project")
    store = importlib.import_module(f"{pf_pkg}.store")
    runner = runner_mod.LeanRunner(runner_mod.RunnerConfig(mode="local", default_timeout_seconds=25))
    rc, out, _ = runner.run_bash("lean --version", timeout=20)
    if rc != 0:
        pytest.skip("Lean toolchain unavailable")
    problem = lp._lean_version_problem(out)
    if problem:
        pytest.skip(problem)
    ws = tmp_path.resolve() / project_id
    (ws / "src" / "Lemmas").mkdir(parents=True)
    (ws / "lakefile.toml").write_bytes(_CORE_LAKEFILE.encode("utf-8"))
    ch_bytes = challenge.encode("utf-8")
    (ws / "Challenge.lean").write_bytes(ch_bytes)
    for rel, text in (files or {}).items():
        (ws / rel).write_bytes(text.encode("utf-8"))
    store.create_project(
        project_id=project_id,
        title=project_id,
        description="",
        workspace_path=str(ws),
        runner_mode="local",
        wsl_distro="",
        challenge_sha256=hashlib.sha256(ch_bytes).hexdigest(),
        theorem_names=[lem["name"] for lem in lemmas],
        root_lemmas=lemmas,
        db_path=pf_db,
    )
    return runner, lp, store, ws


def test_core_kernel_replay_accepts_benign_lemma(pf_db, pf_pkg, tmp_path):
    runner, lp, store, _ = _core_workspace(
        tmp_path, pf_pkg, pf_db,
        project_id="core-accept",
        challenge="theorem pf_small_comm : (2 : Nat) + 3 = 3 + 2 := by sorry\n",
        lemmas=[{"name": "pf_small_comm", "module_path": "src/Lemmas/Small.lean",
                 "statement": "theorem pf_small_comm : (2 : Nat) + 3 = 3 + 2"}],
    )
    res = lp.submit_lemma(
        project_id="core-accept",
        lemma_ref="pf_small_comm",
        code="theorem pf_small_comm : (2 : Nat) + 3 = 3 + 2 := Nat.add_comm 2 3\n",
        runner=runner,
        db_path=pf_db,
    )
    assert res["accepted"] is True, res
    assert set(res["axioms"]) <= set(store.STANDARD_AXIOMS)
    assert store.resolve_lemma("core-accept", "pf_small_comm", db_path=pf_db)["status"] == "proved"


def test_core_kernel_replay_rejects_class_declaration_as_lemma(pf_db, pf_pkg, tmp_path):
    """A ``class`` compiled under the registered lemma name is not a theorem or definition: rejected at the audit."""
    runner, lp, store, ws = _core_workspace(
        tmp_path, pf_pkg, pf_db,
        project_id="core-class",
        challenge="theorem pf_not_a_class : True := by sorry\n",
        lemmas=[{"name": "pf_not_a_class", "module_path": "src/Lemmas/NotAClass.lean",
                 "statement": "theorem pf_not_a_class : True"}],
    )
    res = lp.submit_lemma(
        project_id="core-class",
        lemma_ref="pf_not_a_class",
        code="class pf_not_a_class where\n  x : Nat\n",
        runner=runner,
        db_path=pf_db,
    )
    assert res["accepted"] is False and res["stage"] == "axiom_audit", res
    assert "not a theorem or definition" in res["output"]
    assert store.resolve_lemma("core-class", "pf_not_a_class", db_path=pf_db)["status"] != "proved"
    assert not (ws / "src" / "Lemmas" / "NotAClass.lean").exists()


def test_core_module_rollback_removes_all_lean_artifacts(pf_db, pf_pkg, tmp_path):
    """A ``module``-system lemma that compiles but declares its own axiom is rejected at the audit with no prior
    source: the source and EVERY compiled artifact of the module (incl. ``.olean.server.hash`` / ``.ir*``) are gone."""
    runner, lp, store, ws = _core_workspace(
        tmp_path, pf_pkg, pf_db,
        project_id="core-mod-rollback",
        challenge="theorem mod_lem : True := by sorry\n",
        lemmas=[{"name": "mod_lem", "module_path": "src/Lemmas/ModLem.lean", "statement": "theorem mod_lem : True"}],
    )
    res = lp.submit_lemma(
        project_id="core-mod-rollback",
        lemma_ref="mod_lem",
        code="module\npublic axiom bad_mod_ax : True\npublic theorem mod_lem : True := bad_mod_ax\n",
        runner=runner,
        db_path=pf_db,
    )
    assert res["accepted"] is False and res["stage"] == "axiom_audit", res
    assert not (ws / "src" / "Lemmas" / "ModLem.lean").exists()
    leftovers = sorted(str(p.relative_to(ws)) for p in (ws / ".lake" / "build").rglob("ModLem.*"))
    assert leftovers == [], leftovers


def test_core_typing_failure_is_rejected_at_build(pf_db, pf_pkg, tmp_path):
    runner, lp, store, ws = _core_workspace(
        tmp_path, pf_pkg, pf_db,
        project_id="core-typing",
        challenge="theorem pf_one_eq : (1 : Nat) = 1 := by sorry\n",
        lemmas=[{"name": "pf_one_eq", "module_path": "src/Lemmas/One.lean", "statement": "theorem pf_one_eq : (1 : Nat) = 1"}],
    )
    res = lp.submit_lemma(
        project_id="core-typing",
        lemma_ref="pf_one_eq",
        code="theorem pf_one_eq : (1 : Nat) = 1 := (rfl : (1 : Nat) = 2)\n",
        runner=runner,
        db_path=pf_db,
    )
    assert res["accepted"] is False and res["stage"] == "lake_build"
    assert "error" in res["output"]
    assert not (ws / "src" / "Lemmas" / "One.lean").exists()
    assert store.resolve_lemma("core-typing", "pf_one_eq", db_path=pf_db)["status"] != "proved"


def test_core_kernel_replay_import_visibility_and_mixed_import_all(pf_db, pf_pkg, tmp_path):
    """A workspace import closure that imports one trusted module both publicly and with ``import all``."""
    imp_a = (
        "module\n"
        "\n"
        "public import Init.Data.Nat.Basic\n"
        "\n"
        "public section\n"
        "\n"
        "theorem pfImpA : (2 : Nat) + 2 = 4 := rfl\n"
        "\n"
        "end\n"
    )
    runner, lp, store, _ = _core_workspace(
        tmp_path, pf_pkg, pf_db,
        project_id="core-imports",
        challenge="theorem pfImpB : (2 : Nat) + 2 = 4 := by sorry\n",
        lemmas=[{"name": "pfImpB", "module_path": "src/Lemmas/ImpB.lean", "statement": "theorem pfImpB : (2 : Nat) + 2 = 4"}],
        files={"src/Lemmas/ImpA.lean": imp_a},
    )
    imp_b = (
        "module\n"
        "\n"
        "import all Init.Data.Nat.Basic\n"
        "public import Lemmas.ImpA\n"
        "\n"
        "public section\n"
        "\n"
        "theorem pfImpB : (2 : Nat) + 2 = 4 := pfImpA\n"
        "\n"
        "end\n"
    )
    res = lp.submit_lemma(project_id="core-imports", lemma_ref="pfImpB", code=imp_b, runner=runner, db_path=pf_db)
    assert res["accepted"] is True, res
    assert set(res["axioms"]) <= set(store.STANDARD_AXIOMS)


def test_core_disproof_bridge_respects_instance_priorities(pf_db, pf_pkg, tmp_path):
    """The bridge's instance argument is resolved by ordinary Lean elaboration with the real instance priorities:
    only the high-priority instance (declared FIRST, so declaration order alone would pick the other) admits the
    workspace ``PfIsZero`` instance the disproof needs. The proposed term is then kernel-replayed."""
    challenge = (
        "class PfVal where\n"
        "  val : Nat\n"
        "\n"
        "instance (priority := high) pfValHigh : PfVal := ⟨0⟩\n"
        "instance (priority := low) pfValLow : PfVal := ⟨1⟩\n"
        "\n"
        "theorem pf_all_one : ∀ n : Nat, n = 1 := by sorry\n"
    )
    runner, lp, store, _ = _core_workspace(
        tmp_path, pf_pkg, pf_db,
        project_id="core-disproof",
        challenge=challenge,
        lemmas=[{"name": "pf_all_one", "module_path": "src/Main.lean", "statement": "theorem pf_all_one : ∀ n : Nat, n = 1"}],
    )
    disproof = (
        "import Challenge\n"
        "\n"
        "class PfIsZero (p : PfVal) : Prop where\n"
        "  zero : p.val = 0\n"
        "\n"
        "instance : PfIsZero pfValHigh := ⟨rfl⟩\n"
        "\n"
        "theorem pf_refute [p : PfVal] [PfIsZero p] (h : ∀ n : Nat, n = 1) : False :=\n"
        "  absurd (h 0) (by decide)\n"
    )
    res = lp.submit_disproof(
        project_id="core-disproof",
        code=disproof,
        disproof_theorem="pf_refute",
        target_theorem="pf_all_one",
        runner=runner,
        db_path=pf_db,
    )
    assert res["accepted"] is True, res
    assert set(res["axioms"]) <= set(store.STANDARD_AXIOMS)
    assert store.get_project("core-disproof", db_path=pf_db)["status"] == "disproved"


def test_core_disproof_bridge_fills_trailing_default_argument(pf_db, pf_pkg, tmp_path):
    """A disproof with an ordinary trailing default argument ``(k : Nat := 0)``: Lean's elaborator fills it in the
    bridge module, and the resulting term is accepted only after kernel replay."""
    runner, lp, store, ws = _core_workspace(
        tmp_path, pf_pkg, pf_db,
        project_id="core-default",
        challenge="theorem pf_all_one_d : ∀ n : Nat, n = 1 := by sorry\n",
        lemmas=[{"name": "pf_all_one_d", "module_path": "src/Main.lean",
                 "statement": "theorem pf_all_one_d : ∀ n : Nat, n = 1"}],
    )
    disproof = (
        "import Challenge\n"
        "\n"
        "theorem pf_refute_d (h : ∀ n : Nat, n = 1) (k : Nat := 0) : False := by\n"
        "  have h1 := h k\n"
        "  have h2 := h (k + 1)\n"
        "  omega\n"
    )
    res = lp.submit_disproof(
        project_id="core-default",
        code=disproof,
        disproof_theorem="pf_refute_d",
        target_theorem="pf_all_one_d",
        runner=runner,
        db_path=pf_db,
    )
    assert res["accepted"] is True, res
    assert set(res["axioms"]) <= set(store.STANDARD_AXIOMS)
    assert not list((ws / "src" / "Lemmas").glob("PfBridge*.lean"))


@pytest.mark.parametrize(
    ("target", "statement", "disproof"),
    [
        # A quantified arithmetic claim refuted by the specific counterexample n = 2.
        (
            "pf_succ_ne_three",
            "∀ n : Nat, n + 1 ≠ 3",
            "theorem pf_cex : ¬ ∀ n : Nat, n + 1 ≠ 3 := fun h => h 2 rfl\n",
        ),
        # A universe-polymorphic, type-generic claim refuted at one instance (α := Nat, so u := 0).
        (
            "pf_lists_short",
            "∀ {α : Type u} (l : List α), l.length < 2",
            "theorem pf_cex (h : ∀ {α : Type} (l : List α), l.length < 2) : False :=\n"
            "  absurd (h [(0 : Nat), 1, 2]) (by decide)\n",
        ),
    ],
)
def test_core_disproof_refutes_the_authentic_statement(pf_db, pf_pkg, tmp_path, target, statement, disproof):
    """The disproof is applied to a fresh hypothesis of the target's statement and kernel-checked as ``P → False``."""
    runner, lp, store, ws = _core_workspace(
        tmp_path, pf_pkg, pf_db,
        project_id="core-refute",
        challenge=f"universe u\n\ntheorem {target} : {statement} := by sorry\n",
        lemmas=[{"name": target, "module_path": "src/Main.lean", "statement": f"theorem {target} : {statement}"}],
    )
    res = lp.submit_disproof(
        project_id="core-refute", code="import Challenge\n\n" + disproof, disproof_theorem="pf_cex",
        target_theorem=target, runner=runner, db_path=pf_db,
    )
    assert res["accepted"] is True, res
    assert set(res["axioms"]) <= set(store.STANDARD_AXIOMS)
    assert store.get_project("core-refute", db_path=pf_db)["status"] == "disproved"
    assert not list((ws / "src" / "Lemmas").glob("PfBridge*.lean"))


@pytest.mark.parametrize(
    ("target", "statement", "disproof"),
    [
        # A correct refutation of a DIFFERENT statement.
        (
            "pf_all_pos",
            "∀ n : Nat, 0 < n",
            "theorem pf_other : ¬ ∀ n : Nat, n < 5 := fun h => absurd (h 5) (by decide)\n",
        ),
        # The statement carries a false assumption, so it holds vacuously; refuting only its conclusion is not a
        # refutation of the statement.
        (
            "pf_vacuous",
            "(1 : Nat) = 2 → ∀ n : Nat, n = 0",
            "theorem pf_other : ¬ ∀ n : Nat, n = 0 := fun h => absurd (h 1) (by decide)\n",
        ),
    ],
)
def test_core_disproof_of_another_statement_is_rejected(pf_db, pf_pkg, tmp_path, target, statement, disproof):
    runner, lp, store, ws = _core_workspace(
        tmp_path, pf_pkg, pf_db,
        project_id="core-mismatch",
        challenge=f"theorem {target} : {statement} := by sorry\n",
        lemmas=[{"name": target, "module_path": "src/Main.lean", "statement": f"theorem {target} : {statement}"}],
    )
    res = lp.submit_disproof(
        project_id="core-mismatch", code="import Challenge\n\n" + disproof, disproof_theorem="pf_other",
        target_theorem=target, runner=runner, db_path=pf_db,
    )
    assert res["accepted"] is False and res["stage"] == "contradiction_bridge", res
    assert "does not elaborate" in res["output"]
    assert store.get_project("core-mismatch", db_path=pf_db)["status"] != "disproved"
    assert not (ws / "src" / "Lemmas" / "Disproof.lean").exists()
    assert not list((ws / "src" / "Lemmas").glob("PfBridge*.lean"))


def test_core_disproof_challenge_declared_statement_axiom_is_not_exempted(pf_db, pf_pkg, tmp_path):
    """The statement needs an axiom that Challenge itself declares. The refutation is genuine, but the documented
    policy admits standard axioms only, so the axiom is reported, classified as a statement axiom, and rejected."""
    challenge = "axiom pfBound : Nat\n\ntheorem pf_below_bound : ∀ n : Nat, n < pfBound := by sorry\n"
    runner, lp, store, _ = _core_workspace(
        tmp_path, pf_pkg, pf_db,
        project_id="core-stmt-axiom",
        challenge=challenge,
        lemmas=[{"name": "pf_below_bound", "module_path": "src/Main.lean",
                 "statement": "theorem pf_below_bound : ∀ n : Nat, n < pfBound"}],
    )
    disproof = (
        "import Challenge\n"
        "\n"
        "theorem pf_bound_refute (h : ∀ n : Nat, n < pfBound) : False :=\n"
        "  Nat.lt_irrefl _ (h pfBound)\n"
    )
    res = lp.submit_disproof(
        project_id="core-stmt-axiom", code=disproof, disproof_theorem="pf_bound_refute",
        target_theorem="pf_below_bound", runner=runner, db_path=pf_db,
    )
    assert res["accepted"] is False and res["stage"] == "contradiction_bridge", res
    assert "pfBound" in res["disallowed_axioms"]
    assert "declared by Challenge itself" in res["output"] and "not exempted" in res["output"]
    assert store.get_project("core-stmt-axiom", db_path=pf_db)["status"] != "disproved"
