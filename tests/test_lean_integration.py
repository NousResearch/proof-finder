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


def test_real_export_bundle_with_dependencies_elaborates(pf_db, pf_pkg, tmp_path):
    """The emitted standalone file compiles in a real Mathlib workspace and checks against its statement."""
    import json as _json

    runner_mod = importlib.import_module(f"{pf_pkg}.runner")
    proj_mod = importlib.import_module(f"{pf_pkg}.lean_project")
    export_mod = importlib.import_module(f"{pf_pkg}.export")
    lsp_mod = importlib.import_module(f"{pf_pkg}.lean_lsp")
    store = importlib.import_module(f"{pf_pkg}.store")

    runner = runner_mod.LeanRunner(runner_mod.load_runner_config())
    env = runner.probe_environment()
    if not env.get("ready") or not env.get("template_ready"):
        pytest.skip(f"Lean/Mathlib runner unavailable: {env}")

    pid = f"export-e2e-{int(time.time()) % 100000}"
    challenge = """import Mathlib

theorem export_dvd_add_sum (a b c : ℕ) : a ∣ b → a ∣ c → a ∣ b + c := by
  sorry
"""
    detail = proj_mod.init_project(
        project_id=pid, title="Export E2E", challenge_code=challenge, runner=runner, db_path=pf_db
    )
    ws = detail["workspace_path"]
    try:
        store.add_decomposition(
            project_id=pid,
            parent_lemma_ref="export_dvd_add_sum",
            sublemmas=[
                {
                    "name": "export_divides_sum",
                    "module_path": "src/Lemmas/ExportHelper.lean",
                    "statement": "lemma export_divides_sum (a b c : ℕ) (hb : a ∣ b) (hc : a ∣ c) : a ∣ b + c",
                }
            ],
            db_path=pf_db,
        )
        helper_code = """import Mathlib

lemma export_divides_sum (a b c : ℕ) (hb : a ∣ b) (hc : a ∣ c) : a ∣ b + c := by
  exact dvd_add hb hc
"""
        main_code = """import Mathlib
import Lemmas.ExportHelper

theorem export_dvd_add_sum (a b c : ℕ) : a ∣ b → a ∣ c → a ∣ b + c := by
  intro hb hc
  exact export_divides_sum a b c hb hc
"""
        helper = proj_mod.submit_lemma(
            project_id=pid,
            lemma_ref="export_divides_sum",
            code=helper_code,
            model="test/model",
            runner=runner,
            db_path=pf_db,
        )
        assert helper["accepted"] is True, helper
        root = proj_mod.submit_lemma(
            project_id=pid,
            lemma_ref="export_dvd_add_sum",
            code=main_code,
            model="test/model",
            runner=runner,
            db_path=pf_db,
        )
        assert root["accepted"] is True, root

        out_dir = tmp_path / "export-out"
        result = export_mod.export_bundle(
            pid,
            "export_dvd_add_sum",
            out_dir,
            docstring="If `a` divides `b` and `c`, then it divides their sum.",
            author="Export Test",
            allow_unverified=True,
            runner=runner,
            db_path=pf_db,
        )
        assert result["written"] is True, result
        assert result["audit"]["elaborated"] is True, result
        bundle = out_dir / "export_dvd_add_sum"
        lean_path = bundle / "export_dvd_add_sum.lean"
        text = lean_path.read_text(encoding="utf-8")
        assert "import Lemmas.ExportHelper" not in text
        assert text.index("lemma export_divides_sum") < text.index("theorem export_dvd_add_sum")
        body = (bundle / "PR_DESCRIPTION.md").read_text(encoding="utf-8")
        assert "test/model" in body
        assert "export_divides_sum" in _json.dumps(_json.loads((bundle / "export_dvd_add_sum.provenance.json").read_text(encoding="utf-8"))["dependencies"])

        # Independently compile the emitted standalone file, as a Mathlib checkout would.
        rc, out, err = runner.run_bash(
            'export PATH="$(lean --print-prefix 2>/dev/null)/bin:$PATH"\nlake env lean "$1"',
            args=[str(lean_path)],
            cwd=ws,
            timeout=420,
        )
        assert rc == 0, (out + "\n" + err)[-2000:]

        # A ledger statement that does not match the emitted constant must be rejected by the type check.
        with store.connect(pf_db) as conn:
            conn.execute(
                "UPDATE lemmas SET statement = ? WHERE project_id = ? AND name = ?",
                ("lemma export_divides_sum : True", pid, "export_divides_sum"),
            )
        bad = export_mod.export_bundle(
            pid,
            "export_divides_sum",
            tmp_path / "bad-out",
            docstring="Advertises a statement the constant does not have.",
            author="Export Test",
            allow_unverified=True,
            runner=runner,
            db_path=pf_db,
        )
        assert bad["written"] is False
        assert any("lake env lean" in item for item in bad["blockers"]), bad["blockers"]
        assert not (tmp_path / "bad-out" / "export_divides_sum" / "export_divides_sum.lean").exists()
    finally:
        lsp_mod.get_lsp_pool().reset_workspace(ws)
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
