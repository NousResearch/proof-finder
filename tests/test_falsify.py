"""Unit and real-Lean integration tests for ``lean_falsify`` and Phase 0 / Phase B sanity gates."""

from __future__ import annotations

import importlib
import json
import os
import shutil
import subprocess
import tempfile
import types
from pathlib import Path

import pytest
import yaml


def test_insert_imports_handles_docstrings_comments_module_and_dedup(pf_pkg):
    """Imports are inserted in valid Lean 4 header position before `/-!` docstrings and deduplicated."""
    falsify = importlib.import_module(f"{pf_pkg}.falsify")

    # 1. Leading module docstring `/-!`: imports must appear BEFORE it.
    src_doc = "/-! Module doc -/\ntheorem t : True := by sorry\n"
    out_doc, added_doc = falsify._insert_imports(src_doc, ["Lean", "Plausible"])
    assert added_doc == 2
    assert out_doc.splitlines()[:3] == ["import Lean", "import Plausible", "/-! Module doc -/"]

    # 2. Leading copyright block comment + `module` + existing `import Lean`: deduplicates `Lean`.
    src_mod = "/- Copyright -/\nmodule\nimport Mathlib\npublic import Lean\ntheorem t : True := by sorry\n"
    out_mod, added_mod = falsify._insert_imports(src_mod, ["Lean", "Plausible"])
    assert added_mod == 1
    lines = out_mod.splitlines()
    assert lines.index("import Plausible") == lines.index("public import Lean") + 1
    assert sum(1 for ln in lines if ln.strip() == "import Lean") == 0

    # 3. Single-line block comment followed by a theorem on the same line: imports go before it.
    src_inline = "/- note -/ theorem t : True := by sorry\n"
    out_inline, added_inline = falsify._insert_imports(src_inline, ["Lean"])
    assert added_inline == 1
    assert out_inline.splitlines()[0] == "import Lean"


def test_build_probe_source_rejects_unsafe_identifiers_and_formats_config(pf_pkg):
    """build_probe_source validates theorem identifiers and embeds deterministic Plausible options."""
    falsify = importlib.import_module(f"{pf_pkg}.falsify")

    with pytest.raises(ValueError, match="Unsafe Lean theorem identifier"):
        falsify.build_probe_source("theorem t : True := by sorry\n", ["t; #eval 1"])

    with pytest.raises(ValueError, match="No valid theorem names"):
        falsify.build_probe_source("theorem t : True := by sorry\n", [])

    cfg = falsify.FalsifyConfig.from_args(
        {
            "num_instances": 250,
            "max_size": 80,
            "num_retries": 15,
            "seed": 7,
            "check_vacuity": False,
            "check_trivial": False,
        }
    )
    src, added = falsify.build_probe_source("import Mathlib\ntheorem Demo.t : True := by sorry\n", ["Demo.t"], cfg)
    assert added == 2
    assert "numInst := 250" in src
    assert "maxSize := 80" in src
    assert "numRetries := 15" in src
    assert "randomSeed := some 7" in src
    assert "false false true" in src


def test_parse_plausible_and_classify_all_verdicts(pf_pkg):
    """Classifier handles vacuity, refutation, triviality, counterexamples, gave_up, and duality witnesses."""
    falsify = importlib.import_module(f"{pf_pkg}.falsify")

    raw_items = [
        {"name": "t_vac", "is_prop": True, "vacuous_tactic": "intros; omega"},
        {"name": "t_ref", "is_prop": True, "refuted_tactic": "decide"},
        {"name": "t_triv", "is_prop": True, "trivial_tactic": "intros; rfl"},
        {
            "name": "t_ce",
            "is_prop": True,
            "plausible": {
                "status": "ran",
                "error": (
                    "\n===================\nFound a counter-example!\n"
                    "xs := [0]\nys := [1]\nissue: [0, 1] = [1, 0] does not hold\n"
                    "(3 shrinks)\n-------------------"
                ),
                "errors": [],
                "warnings": [],
                "infos": [],
            },
        },
        {
            "name": "t_ok",
            "is_prop": True,
            "plausible": {
                "status": "ran",
                "error": None,
                "errors": [],
                "warnings": [],
                "infos": ["Unable to find a counter-example"],
            },
        },
        {
            "name": "t_gave_up",
            "is_prop": True,
            "plausible": {
                "status": "ran",
                "error": None,
                "errors": [],
                "warnings": ["Gave up after failing to generate values that fulfill the preconditions 100 times."],
                "infos": [],
            },
        },
        {
            "name": "t_dual_witness",
            "is_prop": True,
            "plausible": {
                "status": "ran",
                "error": "Failed to create a `testable` instance for `∃ p, ...`",
                "errors": [],
                "warnings": [],
                "infos": [],
            },
            "vacuity_plausible": {
                "status": "ran",
                "error": "\n===================\nFound a counter-example!\nn := 11\n(0 shrinks)\n-------------------",
                "errors": [],
                "warnings": [],
                "infos": [],
            },
        },
        {
            "name": "t_dual_gave_up",
            "is_prop": True,
            "plausible": {
                "status": "ran",
                "error": "Failed to create a `testable` instance for `∃ p, ...`",
                "errors": [],
                "warnings": [],
                "infos": [],
            },
            "vacuity_plausible": {
                "status": "ran",
                "error": None,
                "errors": [],
                "warnings": ["Gave up after failing to generate values that fulfill the preconditions 50 times."],
                "infos": [],
            },
        },
    ]
    diags = [{"severity": 3, "line": 999, "message": "__PF_FALSIFY__:" + json.dumps(item)} for item in raw_items]
    expected = [item["name"] for item in raw_items] + ["t_missing"]

    parsed = falsify.parse_probe_diagnostics(
        diags, expected_names=expected, added_import_lines=2, user_line_count=20
    )
    by_name = {r["name"]: r for r in parsed["results"]}

    assert by_name["t_vac"]["status"] == "vacuous"
    assert by_name["t_vac"]["hypotheses_satisfiable"] is False
    assert by_name["t_ref"]["status"] == "refuted"
    assert by_name["t_triv"]["status"] == "trivial"
    assert by_name["t_ce"]["status"] == "counterexample"
    assert by_name["t_ce"]["counterexample"] == {"xs": "[0]", "ys": "[1]"}
    assert by_name["t_ce"]["shrinks"] == 3
    assert by_name["t_ce"]["issues"] == ["[0, 1] = [1, 0] does not hold"]
    assert by_name["t_ok"]["status"] == "plausible"
    assert by_name["t_ok"]["hypotheses_satisfiable"] is True
    assert by_name["t_gave_up"]["status"] == "suspect_vacuous"
    assert by_name["t_gave_up"]["gave_up_count"] == 100
    assert by_name["t_dual_witness"]["status"] == "untestable"
    assert by_name["t_dual_witness"]["hypotheses_satisfiable"] is True
    assert by_name["t_dual_witness"]["hypothesis_witness"] == {"n": "11"}
    assert by_name["t_dual_gave_up"]["status"] == "suspect_vacuous"
    assert by_name["t_missing"]["status"] == "not_found"

    assert [b["name"] for b in parsed["blocking_findings"]] == ["t_vac", "t_ref", "t_ce"]
    assert parsed["clean"] is False
    assert parsed["plausible_available"] is True
    assert "COUNTEREXAMPLE t_ce(xs:=[0], ys:=[1])" in parsed["summary"]
    assert parsed["summary"].endswith(" …")
    assert "non-vacuous t_dual_witness(n:=11)" in falsify.format_audit_summary(
        {"compiles": True, "results": [by_name["t_dual_witness"]]}
    )


def test_falsify_code_falls_back_when_plausible_missing_and_adjusts_user_error_lines(pf_pkg):
    """Missing Plausible import retries cleanly without Plausible; user errors keep original 1-based lines."""
    falsify = importlib.import_module(f"{pf_pkg}.falsify")
    calls: list[dict] = []

    class FakeSession:
        def check_code(self, rel_path, text, timeout=90.0, close=False):
            calls.append({"rel_path": rel_path, "has_plausible": "import Plausible" in text, "close": close})
            if "import Plausible" in text:
                return {
                    "compiles": False,
                    "diagnostics": [
                        {"severity": 1, "line": 2, "col": 1, "message": "unknown module prefix 'Plausible'"}
                    ],
                }
            payload = {"name": "vac_t", "is_prop": True, "vacuous_tactic": "intros; omega"}
            return {
                "compiles": True,
                "diagnostics": [{"severity": 3, "line": 80, "col": 1, "message": "__PF_FALSIFY__:" + json.dumps(payload)}],
            }

    code = "theorem vac_t (n : Nat) (h1 : n > 5) (h2 : n < 3) : n = 0 := by sorry\n"
    res = falsify.falsify_code(FakeSession(), code)
    assert len(calls) == 2
    assert calls[0]["has_plausible"] is True and calls[0]["close"] is True
    assert calls[1]["has_plausible"] is False and calls[1]["close"] is True
    assert calls[0]["rel_path"].startswith("src/Scratch_falsify_")
    assert res["plausible_available"] is False
    assert res["results"][0]["status"] == "vacuous"

    # Verify user compile error lines are adjusted back by -added_import_lines.
    class ErrorSession:
        def check_code(self, rel_path, text, timeout=90.0, close=False):
            # 2 added import lines shift line 2 of user code to line 4.
            return {
                "compiles": False,
                "diagnostics": [{"severity": 1, "line": 4, "end_line": 4, "col": 1, "message": "unknown identifier 'foo'"}],
            }

    err_res = falsify.falsify_code(ErrorSession(), "import Mathlib\ntheorem bad : foo := by sorry\n")
    assert err_res["compiles"] is False
    assert err_res["clean"] is False
    assert err_res["diagnostics"][0]["line"] == 2


def test_lean_falsify_tool_handler_registration_and_validation(pf_db, pf_pkg, monkeypatch, tmp_path):
    """lean_falsify is declared in plugin.yaml & TOOL_SPECS, validates paths, and supports Challenge.lean."""
    tools = importlib.import_module(f"{pf_pkg}.pf_tools")
    store = importlib.import_module(f"{pf_pkg}.store")
    runner_mod = importlib.import_module(f"{pf_pkg}.runner")

    assert "lean_falsify" in [name for name, _, _ in tools.TOOL_SPECS]
    manifest = yaml.safe_load((Path(__file__).resolve().parents[1] / "plugin.yaml").read_text(encoding="utf-8"))
    assert "lean_falsify" in manifest["provides_tools"]

    # Scratch mode requires code.
    err_scratch = json.loads(tools._handle_lean_falsify({}))
    assert "error" in err_scratch and "code" in err_scratch["error"]

    # Project mode rejects non-Lean config files like lakefile.toml and allows Challenge.lean.
    ws = tmp_path / "proj"
    ws.mkdir()
    (ws / "Challenge.lean").write_text("theorem target (n : Nat) : n = n := by sorry\n", encoding="utf-8")
    store.create_project(
        project_id="f-proj",
        title="F Proj",
        description="",
        workspace_path=str(ws),
        runner_mode="local",
        wsl_distro="",
        challenge_sha256="a" * 64,
        theorem_names=["target"],
        root_lemmas=[{"name": "target", "statement": "theorem target (n : Nat) : n = n"}],
        db_path=pf_db,
    )
    monkeypatch.setattr(tools, "load_runner_config", lambda: runner_mod.RunnerConfig(mode="local"))

    bad_rel = json.loads(tools._handle_lean_falsify({"project_id": "f-proj", "rel_path": "lakefile.toml"}))
    assert "error" in bad_rel

    class StubSess:
        def check_code(self, rel_path, text, timeout=90.0, close=False):
            payload = {"name": "target", "is_prop": True, "trivial_tactic": "intros; rfl"}
            return {"compiles": True, "diagnostics": [{"severity": 3, "line": 99, "message": "__PF_FALSIFY__:" + json.dumps(payload)}]}

    monkeypatch.setattr(tools, "get_lsp_pool", lambda: types.SimpleNamespace(get=lambda *a, **k: StubSess()))
    ok_chal = json.loads(tools._handle_lean_falsify({"project_id": "f-proj", "rel_path": "Challenge.lean"}))
    assert ok_chal["scratch"] is False
    assert ok_chal["rel_path"] == "Challenge.lean"
    assert ok_chal["results"][0]["status"] == "trivial"


def test_propose_challenge_auto_audit_blocks_vacuous_and_appends_summary_when_clean(pf_db, pf_pkg, monkeypatch):
    """proof_propose_challenge runs lean_falsify automatically, blocking vacuous/false drafts unless overridden."""
    tools = importlib.import_module(f"{pf_pkg}.pf_tools")
    store = importlib.import_module(f"{pf_pkg}.store")

    class FakeRunner:
        config = types.SimpleNamespace(default_timeout_seconds=30)

        def detect_mathlib_template(self):
            return "/tmp/base"

    class FakeSess:
        def __init__(self, payload):
            self.payload = payload

        def check_code(self, rel_path, text, timeout=30.0, close=False):
            if "__ProofFinderFalsifyProbe" in text:
                return {
                    "compiles": True,
                    "diagnostics": [{"severity": 3, "line": 99, "message": "__PF_FALSIFY__:" + json.dumps(self.payload)}],
                }
            return {"compiles": True, "sorry_count": 1, "diagnostics": []}

    monkeypatch.setattr(tools, "LeanRunner", lambda *a, **k: FakeRunner())
    code = "theorem bad_thm (n : Nat) (h1 : n > 5) (h2 : n < 3) : n = 0 := by sorry\n"

    # 1. Vacuous challenge is refused before creating any draft row.
    vac_payload = {"name": "bad_thm", "is_prop": True, "vacuous_tactic": "intros; omega"}
    monkeypatch.setattr(tools, "get_lsp_pool", lambda: types.SimpleNamespace(get=lambda *a, **k: FakeSess(vac_payload)))
    blocked = json.loads(
        tools._handle_propose_challenge({"slug": "vac-draft", "challenge_code": code, "plain_english": "Vacuous"})
    )
    assert blocked["proposed"] is False
    assert "sanity audit" in blocked["error"]
    assert blocked["sanity_audit"]["blocking_findings"][0]["status"] == "vacuous"
    assert store.list_challenge_drafts(db_path=pf_db) == []

    # 2. Explicit allow_falsify_warnings=True permits proposing (e.g. intentional disproof target).
    allowed = json.loads(
        tools._handle_propose_challenge(
            {
                "slug": "vac-draft-override",
                "challenge_code": code,
                "plain_english": "Intentional test",
                "allow_falsify_warnings": True,
            }
        )
    )
    assert allowed["proposed"] is True
    assert "VACUOUS bad_thm" in allowed["draft"]["checks_summary"]

    # 3. Clean plausible challenge succeeds and appends auto-audit line to checks_summary.
    clean_payload = {
        "name": "good_thm",
        "is_prop": True,
        "plausible": {"status": "ran", "error": None, "errors": [], "warnings": [], "infos": ["Unable to find a counter-example"]},
    }
    monkeypatch.setattr(tools, "get_lsp_pool", lambda: types.SimpleNamespace(get=lambda *a, **k: FakeSess(clean_payload)))
    ok = json.loads(
        tools._handle_propose_challenge(
            {
                "slug": "good-draft",
                "challenge_code": "theorem good_thm (n : Nat) : n = n := by sorry\n",
                "plain_english": "Good theorem",
                "checks_summary": "Manual check ok.",
            }
        )
    )
    assert ok["proposed"] is True
    assert ok["sanity_audit"]["clean"] is True
    assert "Manual check ok." in ok["draft"]["checks_summary"]
    assert "Auto-audit: plausible good_thm" in ok["draft"]["checks_summary"]


def test_compile_blueprint_audit_stubs_surfaces_false_and_trivial_stubs(pf_db, pf_pkg, monkeypatch, tmp_path):
    """proof_compile_blueprint(..., audit_stubs=True) flags counterexample/vacuous stubs and 1-line trivial lemmas."""
    tools = importlib.import_module(f"{pf_pkg}.pf_tools")
    falsify = importlib.import_module(f"{pf_pkg}.falsify")
    store = importlib.import_module(f"{pf_pkg}.store")
    runner_mod = importlib.import_module(f"{pf_pkg}.runner")

    ws = tmp_path / "bp-ws"
    (ws / "src" / "Lemmas").mkdir(parents=True)
    (ws / "src" / "Lemmas" / "Bad.lean").write_text(
        "theorem bad_sub (n : Nat) (h : n > 0) : n - 1 < n - 2 := by sorry\n", encoding="utf-8"
    )
    (ws / "src" / "Lemmas" / "Triv.lean").write_text(
        "theorem triv_sub (a b : Nat) : a - b ≤ a := by sorry\n", encoding="utf-8"
    )
    store.create_project(
        project_id="bp-proj",
        title="Blueprint Audit",
        description="",
        workspace_path=str(ws),
        runner_mode="local",
        wsl_distro="",
        challenge_sha256="b" * 64,
        theorem_names=["root_thm"],
        root_lemmas=[{"name": "root_thm", "statement": "theorem root_thm : True"}],
        db_path=pf_db,
    )

    monkeypatch.setattr(
        tools,
        "compile_blueprint",
        lambda **kw: {
            "compiled": True,
            "written_files": ["src/Lemmas/Bad.lean", "src/Lemmas/Triv.lean", "src/Main.lean"],
            "modules_registered": 2,
            "edges_added": 2,
        },
    )

    class BlueprintSess:
        def check_code(self, rel_path, text, timeout=45.0, close=False):
            if "bad_sub" in text:
                payload = {
                    "name": "bad_sub",
                    "is_prop": True,
                    "plausible": {
                        "status": "ran",
                        "error": "\n===================\nFound a counter-example!\nn := 1\n(0 shrinks)\n-------------------",
                        "errors": [],
                        "warnings": [],
                        "infos": [],
                    },
                }
            else:
                payload = {"name": "triv_sub", "is_prop": True, "trivial_tactic": "intros; omega"}
            return {"compiles": True, "diagnostics": [{"severity": 3, "line": 99, "message": "__PF_FALSIFY__:" + json.dumps(payload)}]}

    monkeypatch.setattr(falsify, "load_runner_config", lambda: runner_mod.RunnerConfig(mode="local"))
    monkeypatch.setattr(falsify, "get_lsp_pool", lambda: types.SimpleNamespace(get=lambda *a, **k: BlueprintSess()))

    res = json.loads(
        tools._handle_compile_blueprint(
            {
                "project_id": "bp-proj",
                "modules": [
                    {"name": "bad_sub", "statement": "theorem bad_sub (n : Nat) (h : n > 0) : n - 1 < n - 2"},
                    {"name": "triv_sub", "statement": "theorem triv_sub (a b : Nat) : a - b ≤ a"},
                ],
                "audit_stubs": True,
            }
        )
    )
    assert res["compiled"] is True
    audit = res["stub_audit"]
    assert audit["clean"] is False
    assert audit["audited_count"] == 2
    assert [f["name"] for f in audit["blocking_findings"]] == ["bad_sub"]
    assert audit["blocking_findings"][0]["counterexample"] == {"n": "1"}
    assert [t["name"] for t in audit["trivial_lemmas"]] == ["triv_sub"]
    assert audit["trivial_lemmas"][0]["tactic"] == "intros; omega"


def test_real_lean4_falsify_probe_end_to_end(pf_pkg):
    """Run the generated Lean 4 MetaM probe against a real `lean` binary when installed."""
    lean_bin = shutil.which("lean")
    if not lean_bin:
        pytest.skip("`lean` binary not found on PATH")

    falsify = importlib.import_module(f"{pf_pkg}.falsify")
    src = """/-! Real Lean 4 probe integration test -/
namespace RealProbe
universe u

theorem vac_arith (n : Nat) (h1 : n > 5) (h2 : n < 3) : n = 0 := by sorry
theorem vac_fin0 (n : Nat) (x : Fin 0) : n = 1 := by sorry
theorem intended_false (n : Nat) (h1 : n > 5) (h2 : n < 3) : False := by sorry
theorem ref_ground : 2 + 2 = 5 := by sorry
theorem ref_fin : ∀ x : Fin 5, x.val < 3 := by sorry
theorem triv_sub (a b : Nat) : a - b ≤ a := by sorry
theorem poly_ok {α : Type u} (x : α) : x = x := by sorry
theorem open_conj (n : Nat) (h : n > 10) : ∃ m : Nat, m * m > n ∧ m > 100 := by sorry
"""
    names = [
        "RealProbe.vac_arith",
        "RealProbe.vac_fin0",
        "RealProbe.intended_false",
        "RealProbe.ref_ground",
        "RealProbe.ref_fin",
        "RealProbe.triv_sub",
        "RealProbe.poly_ok",
        "RealProbe.open_conj",
    ]
    probe_src, added = falsify.build_probe_source(src, names, falsify.FalsifyConfig(use_plausible=False))
    with tempfile.NamedTemporaryFile("w", suffix=".lean", encoding="utf-8", delete=False) as tf:
        tf.write(probe_src)
        lean_path = tf.name
    try:
        proc = subprocess.run([lean_bin, lean_path], capture_output=True, text=True, timeout=60)
        assert proc.returncode == 0, proc.stdout + "\n" + proc.stderr
        diags = [
            {"severity": 3, "line": 999, "message": ln}
            for ln in proc.stdout.splitlines()
            if "__PF_FALSIFY__:" in ln
        ]
        parsed = falsify.parse_probe_diagnostics(
            diags, expected_names=names, added_import_lines=added, user_line_count=len(src.splitlines())
        )
        by_name = {r["name"]: r for r in parsed["results"]}
        assert by_name["RealProbe.vac_arith"]["status"] == "vacuous"
        assert by_name["RealProbe.vac_fin0"]["status"] == "vacuous"
        assert by_name["RealProbe.intended_false"]["status"] == "trivial"  # body is False -> not falsely vacuous
        assert by_name["RealProbe.ref_ground"]["status"] == "refuted"
        assert by_name["RealProbe.ref_fin"]["status"] == "refuted"
        assert by_name["RealProbe.triv_sub"]["status"] == "trivial"
        assert by_name["RealProbe.poly_ok"]["status"] == "trivial"
        assert by_name["RealProbe.open_conj"]["status"] == "untestable"
    finally:
        os.unlink(lean_path)
