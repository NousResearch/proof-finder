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
        # Exact list: the receipts come only from the comparator's own checker section (after its last
        # ``Exporting #[`` line); a change in the comparator's wording must turn this red, not empty the list.
        assert v_now["kernels"] == ["nanoda", "lean-default"], v_now["output_tail"]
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


def test_real_lean_mathlib_submit_disproof_replay_accepts_norm_num(pf_db, pf_pkg):
    """A false real-number identity disproved by an ordinary ``norm_num`` proof is accepted through the replay audit.

    Exercises the production path: Mathlib is a trusted (pinned package) base imported with its extension state,
    while ``Challenge`` and the disproof module are kernel-replayed before the bridge is built and checked.
    """
    import hashlib

    runner_mod = importlib.import_module(f"{pf_pkg}.runner")
    proj_mod = importlib.import_module(f"{pf_pkg}.lean_project")
    lsp_mod = importlib.import_module(f"{pf_pkg}.lean_lsp")
    store = importlib.import_module(f"{pf_pkg}.store")

    runner = runner_mod.LeanRunner(runner_mod.load_runner_config())
    env = runner.probe_environment()
    if not env.get("ready") or not env.get("template_ready"):
        pytest.skip(f"Lean/Mathlib runner unavailable: {env}")

    pid = f"smoke-disproof-{int(time.time()) % 100000}"
    challenge = """import Mathlib

theorem real_identity_claim : (2 : ℝ) + 2 = 5 := by
  sorry
"""
    detail = proj_mod.init_project(
        project_id=pid,
        title="Smoke Mathlib Disproof",
        challenge_code=challenge,
        runner=runner,
    )
    ws = detail["workspace_path"]
    try:
        res = proj_mod.submit_disproof(
            project_id=pid,
            code="import Mathlib\nimport Challenge\n\ntheorem real_identity_false : ¬ ((2 : ℝ) + 2 = 5) := by\n  norm_num\n",
            disproof_theorem="real_identity_false",
            target_theorem="real_identity_claim",
            runner=runner,
        )
        assert res["accepted"] is True and res["stage"] == "disproved", res
        assert set(res["axioms"]) <= set(store.STANDARD_AXIOMS), res
        frozen_sha = store.get_project(pid)["challenge_sha256"]
        assert frozen_sha == hashlib.sha256(runner.read_text(f"{ws}/Challenge.lean").encode("utf-8")).hexdigest()
        assert res["verification"]["mode"] == "disproof" and res["verification"]["status"] == "accepted", res
        assert res["verification"]["challenge_sha256"] == frozen_sha
        receipt = runner.read_text(f"{ws}/logs/disproof-real_identity_false.log")
        assert f"challenge_sha256: {frozen_sha}" in receipt and "mode: disproof" in receipt
        assert "'real_identity_false' depends on axioms:" in receipt, receipt[:4000]
        _assert_clean_audit_output(res, receipt)
        assert store.get_project(pid)["status"] == "disproved"
    finally:
        lsp_mod.get_lsp_pool().reset_workspace(ws)
        if "/proof-finder-workspaces/" in ws and pid in ws:
            runner.run_bash('rm -rf "$1"', args=[ws], timeout=30)


def _assert_clean_audit_output(res, receipt: str) -> None:
    """The audit runs Mathlib's ``initialize`` blocks (extension state of the trusted base); none of the linters they
    register may run afterwards in a frontend, so no PANIC, backtrace or linter output reaches the gate or receipt."""
    texts = {
        "result output": res.get("output") or "",
        "verification output_tail": (res.get("verification") or {}).get("output_tail") or "",
        "receipt": receipt,
    }
    for where, text in texts.items():
        assert "PANIC" not in text, f"{where}:\n{text[:4000]}"
        assert "backtrace" not in text.lower(), f"{where}:\n{text[:4000]}"
        assert "invalid environment extension" not in text, f"{where}:\n{text[:4000]}"


def _mathlib_project(pf_pkg, prefix: str, title: str, challenge: str):
    """Real Mathlib project via ``init_project`` (same skip condition as the ``norm_num`` disproof test)."""
    runner_mod = importlib.import_module(f"{pf_pkg}.runner")
    proj_mod = importlib.import_module(f"{pf_pkg}.lean_project")
    store = importlib.import_module(f"{pf_pkg}.store")
    runner = runner_mod.LeanRunner(runner_mod.load_runner_config())
    env = runner.probe_environment()
    if not env.get("ready") or not env.get("template_ready"):
        pytest.skip(f"Lean/Mathlib runner unavailable: {env}")
    pid = f"{prefix}-{int(time.time()) % 100000}"
    detail = proj_mod.init_project(project_id=pid, title=title, challenge_code=challenge, runner=runner)
    return runner, proj_mod, store, pid, detail["workspace_path"]


def _mathlib_cleanup(pf_pkg, runner, ws: str, pid: str) -> None:
    importlib.import_module(f"{pf_pkg}.lean_lsp").get_lsp_pool().reset_workspace(ws)
    if "/proof-finder-workspaces/" in ws and pid in ws:
        runner.run_bash('rm -rf "$1"', args=[ws], timeout=30)


def _gate_msg(res) -> str:
    return f"stage={res.get('stage')} accepted={res.get('accepted')} axioms={res.get('axioms')}\n{res.get('output')}"


def test_real_lean_mathlib_lemma_replay_rejects_unchecked_proof(pf_db, pf_pkg):
    """A Mathlib-importing lemma whose proof skipped the kernel at build time is rejected by replay and rolled back."""
    challenge = "import Mathlib\n\ntheorem mlx_claim : ∀ x : ℝ, x + 0 = x := by\n  sorry\n"
    runner, proj_mod, store, pid, ws = _mathlib_project(pf_pkg, "smoke-unchecked", "Smoke Mathlib Unchecked", challenge)
    try:
        before = runner.read_text(f"{ws}/src/Main.lean")
        bad = (
            "import Mathlib\n\nopen Lean Elab Tactic in\nset_option debug.skipKernelTC true in\n"
            "theorem mlx_claim : ∀ x : ℝ, x + 0 = x := by\n"
            "  run_tac do (← getMainGoal).assign (mkConst ``True.intro)\n"
        )
        res = proj_mod.submit_lemma(project_id=pid, lemma_ref="mlx_claim", code=bad, runner=runner)
        assert res["accepted"] is False and res["stage"] == "axiom_audit", _gate_msg(res)
        assert "kernel replay rejected" in (res.get("output") or ""), _gate_msg(res)
        assert runner.read_text(f"{ws}/src/Main.lean") == before, _gate_msg(res)
        assert store.resolve_lemma(pid, "mlx_claim")["status"] != "proved", _gate_msg(res)
    finally:
        _mathlib_cleanup(pf_pkg, runner, ws, pid)


def test_real_lean_mathlib_generic_disproof_synthesizes_mathlib_instance(pf_db, pf_pkg):
    """A false statement over ℚ disproved by a theorem generic over ``[Nontrivial α]``: the bridge must synthesize
    ``Nontrivial ℚ`` from Mathlib's (trusted, extension-loaded) instances, then pass the kernel check."""
    challenge = "import Mathlib\n\ntheorem q_all_eq : ∀ x y : ℚ, x = y := by\n  sorry\n"
    runner, proj_mod, store, pid, ws = _mathlib_project(pf_pkg, "smoke-generic", "Smoke Mathlib Generic", challenge)
    try:
        code = (
            "import Mathlib\nimport Challenge\n\n"
            "theorem q_all_eq_false {α : Type} [Nontrivial α] : ¬ (∀ x y : α, x = y) := fun h =>\n"
            "  (exists_pair_ne α).elim fun a ha => ha.elim fun b hab => hab (h a b)\n"
        )
        res = proj_mod.submit_disproof(
            project_id=pid,
            code=code,
            disproof_theorem="q_all_eq_false",
            target_theorem="q_all_eq",
            runner=runner,
        )
        assert res["accepted"] is True and res["stage"] == "disproved", _gate_msg(res)
        assert set(res["axioms"]) <= set(store.STANDARD_AXIOMS), _gate_msg(res)
        assert res["verification"]["status"] == "accepted", _gate_msg(res)
        receipt = runner.read_text(f"{ws}/logs/disproof-q_all_eq_false.log")
        _assert_clean_audit_output(res, receipt)
        assert store.get_project(pid)["status"] == "disproved", _gate_msg(res)
    finally:
        _mathlib_cleanup(pf_pkg, runner, ws, pid)


def test_real_lean_mathlib_lemmas_share_realized_equation_theorems(pf_db, pf_pkg):
    """Two lemma modules that each unfold a Challenge definition with ``norm_num [mdf]`` both realize ``mdf.eq_*``;
    a third lemma importing both is accepted (identical realized duplicates at Mathlib scale)."""
    challenge = "import Mathlib\n\ndef mdf (x : ℚ) : ℚ := x + 1\n\ntheorem mdf_claim : mdf 1 = 2 := by\n  sorry\n"
    runner, proj_mod, store, pid, ws = _mathlib_project(pf_pkg, "smoke-dupeqn", "Smoke Mathlib Dup Eqn", challenge)
    try:
        subs = {"mdf_a": "MdfA", "mdf_b": "MdfB", "mdf_c": "MdfC"}
        store.add_decomposition(
            project_id=pid,
            parent_lemma_ref="mdf_claim",
            sublemmas=[
                {
                    "name": n,
                    "statement": f"theorem {n} : " + ("mdf 1 = 2 ∧ mdf 1 = 2" if n == "mdf_c" else "mdf 1 = 2"),
                    "module_path": f"src/Lemmas/{m}.lean",
                }
                for n, m in subs.items()
            ],
        )
        for name in ("mdf_a", "mdf_b"):
            code = f"import Mathlib\nimport Challenge\n\ntheorem {name} : mdf 1 = 2 := by\n  norm_num [mdf]\n"
            res = proj_mod.submit_lemma(
                project_id=pid, lemma_ref=name, code=code, module_path=f"src/Lemmas/{subs[name]}.lean", runner=runner
            )
            assert res["accepted"] is True, f"{name}: " + _gate_msg(res)
        code = (
            "import Mathlib\nimport Challenge\nimport Lemmas.MdfA\nimport Lemmas.MdfB\n\n"
            "theorem mdf_c : mdf 1 = 2 ∧ mdf 1 = 2 := ⟨mdf_a, mdf_b⟩\n"
        )
        res = proj_mod.submit_lemma(
            project_id=pid, lemma_ref="mdf_c", code=code, module_path="src/Lemmas/MdfC.lean", runner=runner
        )
        assert res["accepted"] is True, "mdf_c: " + _gate_msg(res)
        assert set(res["axioms"]) <= set(store.STANDARD_AXIOMS), "mdf_c: " + _gate_msg(res)
    finally:
        _mathlib_cleanup(pf_pkg, runner, ws, pid)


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
