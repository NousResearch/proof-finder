"""Mathlib export: gates, naming rules, disclosure text, and bundle contents."""

from __future__ import annotations

import importlib
import json

import pytest

CHALLENGE_SHA = "b" * 64
STATEMENT = "theorem dvd_add_closure (a b c : ℕ) : a ∣ b → a ∣ c → a ∣ b + c"
PROOF = "  intro hb hc\n  exact dvd_add hb hc"


def _modules(pf_pkg):
    return (
        importlib.import_module(f"{pf_pkg}.store"),
        importlib.import_module(f"{pf_pkg}.export"),
    )


def _project(store, db_path, *, verified=True, code=PROOF, name="dvd_add_closure", statement=None, verification_mode="plain"):
    statement = statement or (
        STATEMENT if name == "dvd_add_closure" else f"theorem {name} (a b c : ℕ) : a ∣ b → a ∣ c → a ∣ b + c"
    )
    store.create_project(
        project_id="p1",
        title="Divisibility closure",
        description="",
        workspace_path="/tmp/pf-ws",
        runner_mode="local",
        wsl_distro="Ubuntu",
        challenge_sha256=CHALLENGE_SHA,
        theorem_names=[name],
        root_lemmas=[{"name": name, "statement": statement}],
        db_path=db_path,
    )
    store.record_attempt(
        project_id="p1",
        lemma_ref=name,
        strategy="direct",
        outcome="failed",
        model="deepseek/deepseek-v4.1",
        db_path=db_path,
    )
    store.mark_lemma_proved(
        project_id="p1", lemma_ref=name, code=code, axioms=[], db_path=db_path
    )
    if verified:
        run = store.create_verification(
            project_id="p1",
            mode=verification_mode,
            challenge_sha256=CHALLENGE_SHA,
            solution_sha256="",
            log_path="/tmp/pf-ws/comparator.log",
            db_path=db_path,
        )
        store.finish_verification(
            verification_id=run["id"], status="accepted", exit_code=0, kernels=["ok"], output_tail="", db_path=db_path
        )


def _export(export, db_path, tmp_path, *, lemma="dvd_add_closure", **overrides):
    kwargs = {
        "docstring": "If `a` divides `b` and `c`, then it divides their sum.",
        "author": "Test Author",
        "db_path": db_path,
    }
    kwargs.update(overrides)
    return export.export_bundle("p1", lemma, tmp_path / "out", **kwargs)


def _verify(store, db_path, mode="plain"):
    run = store.create_verification(
        project_id="p1",
        mode=mode,
        challenge_sha256=CHALLENGE_SHA,
        solution_sha256="",
        log_path="/tmp/pf-ws/comparator.log",
        db_path=db_path,
    )
    store.finish_verification(
        verification_id=run["id"], status="accepted", exit_code=0, kernels=["ok"], output_tail="", db_path=db_path
    )


def test_export_writes_lean_provenance_and_pr_body(pf_db, pf_pkg, tmp_path):
    store, export = _modules(pf_pkg)
    _project(store, pf_db)

    result = _export(export, pf_db, tmp_path)

    assert result["written"], result
    assert result["blockers"] == []
    lean_path = tmp_path / "out" / "dvd_add_closure.lean"
    text = lean_path.read_text(encoding="utf-8")
    assert text.startswith("/-\nCopyright (c) ")
    assert "Released under Apache 2.0 license" in text
    assert "Authors: Test Author" in text
    assert "import Mathlib" in text
    assert "/-- If `a` divides `b` and `c`, then it divides their sum. -/" in text
    assert "theorem dvd_add_closure (a b c : ℕ) : a ∣ b → a ∣ c → a ∣ b + c" in text
    assert "exact dvd_add hb hc" in text

    pr_body = (tmp_path / "out" / "PR_DESCRIPTION.md").read_text(encoding="utf-8")
    assert "LLM-generated" in pr_body
    assert "deepseek/deepseek-v4.1" in pr_body
    assert "REQUIRED BEFORE SUBMITTING" in pr_body
    assert "`dvd_add_closure`: (a b c : ℕ) : a ∣ b → a ∣ c → a ∣ b + c" in pr_body
    assert "theorem dvd_add_closure (a b c" not in pr_body.split("## Proof")[0]

    record = json.loads((tmp_path / "out" / "dvd_add_closure.provenance.json").read_text(encoding="utf-8"))
    assert record["schema"] == export.EXPORT_SCHEMA_VERSION
    assert record["attempts"]["by_model"]["deepseek/deepseek-v4.1"]["total"] == 1
    assert record["verification_current"] is True
    assert record["export"]["lean_sha256"]


def test_export_refuses_a_proof_with_sorry(pf_db, pf_pkg, tmp_path):
    store, export = _modules(pf_pkg)
    _project(store, pf_db, code="  sorry")

    result = _export(export, pf_db, tmp_path)

    assert result["written"] is False
    assert any("sorry" in item for item in result["blockers"])
    assert not (tmp_path / "out" / "dvd_add_closure.lean").exists()


def test_export_refuses_without_an_accepted_verification(pf_db, pf_pkg, tmp_path):
    store, export = _modules(pf_pkg)
    _project(store, pf_db, verified=False)

    blocked = _export(export, pf_db, tmp_path)
    assert blocked["written"] is False
    assert any("proof_verify" in item for item in blocked["blockers"])

    preview = _export(export, pf_db, tmp_path, allow_unverified=True)
    assert preview["written"] is True
    assert any("proof_verify" in item for item in preview["warnings"])
    assert preview["verification_current"] is False
    body = (tmp_path / "out" / "PR_DESCRIPTION.md").read_text(encoding="utf-8")
    assert "not verified for this challenge" in body


def test_export_requires_docstring_and_author(pf_db, pf_pkg, tmp_path):
    store, export = _modules(pf_pkg)
    _project(store, pf_db)

    result = _export(export, pf_db, tmp_path, docstring="  ", author="")

    assert result["written"] is False
    joined = " ".join(result["blockers"])
    assert "docstring" in joined
    assert "author" in joined


@pytest.mark.parametrize(
    "name, expected",
    [
        ("dvd_add_closure", None),
        ("DvdAddClosure", "snake_case"),
        ("dvd_add_", "trailing separator"),
        ("dvd__add", "double underscore"),
        ("dvd_add_aux", "internal artefact"),
        ("xy", "too short"),
    ],
)
def test_naming_rules_match_mathlib_conventions(pf_pkg, name, expected):
    _, export = _modules(pf_pkg)
    problems = export.check_mathlib_name(name)
    if expected is None:
        assert problems == []
    else:
        assert any(expected in problem for problem in problems), problems


def test_export_includes_dependency_lemmas_before_the_target(pf_db, pf_pkg, tmp_path):
    store, export = _modules(pf_pkg)
    _project(store, pf_db, verified=False, code="  intro hb hc\n  exact divides_sum hb hc")
    store.add_decomposition(
        project_id="p1",
        parent_lemma_ref="dvd_add_closure",
        sublemmas=[
            {
                "name": "divides_sum",
                "statement": "theorem divides_sum (a b c : ℕ) (hb : a ∣ b) (hc : a ∣ c) : a ∣ b + c",
            }
        ],
        db_path=pf_db,
    )
    store.mark_lemma_proved(
        project_id="p1",
        lemma_ref="divides_sum",
        code="  exact dvd_add hb hc",
        axioms=[],
        db_path=pf_db,
    )
    _verify(store, pf_db)

    result = _export(export, pf_db, tmp_path)

    assert result["written"], result
    assert result["dependencies"] == ["divides_sum"]
    text = (tmp_path / "out" / "dvd_add_closure.lean").read_text(encoding="utf-8")
    assert text.index("theorem divides_sum") < text.index("theorem dvd_add_closure")


def test_export_refuses_a_lemma_that_is_not_proved(pf_db, pf_pkg, tmp_path):
    store, export = _modules(pf_pkg)
    _project(store, pf_db)
    with store.connect(pf_db) as conn:
        conn.execute("UPDATE lemmas SET status = 'disproved' WHERE project_id = 'p1'")

    result = _export(export, pf_db, tmp_path)

    assert result["written"] is False
    assert any("disproved" in item for item in result["blockers"])


def test_export_rejects_imports_that_are_not_module_names(pf_db, pf_pkg, tmp_path):
    store, export = _modules(pf_pkg)
    _project(store, pf_db)

    with pytest.raises(ValueError):
        _export(export, pf_db, tmp_path, imports=["../etc/passwd"])


def test_tool_spec_exposes_the_export_and_writes_the_bundle(pf_db, pf_pkg, tmp_path):
    store, _ = _modules(pf_pkg)
    _project(store, pf_db)
    tools = importlib.import_module(f"{pf_pkg}.pf_tools")
    specs = {name: (schema, handler) for name, schema, handler in tools.TOOL_SPECS}

    assert "proof_export_mathlib" in specs
    schema, handler = specs["proof_export_mathlib"]
    assert schema["parameters"]["required"] == ["project_id", "lemma", "out_dir", "docstring", "author"]

    payload = json.loads(
        handler(
            {
                "project_id": "p1",
                "lemma": "dvd_add_closure",
                "out_dir": str(tmp_path / "via-tool"),
                "docstring": "If `a` divides `b` and `c`, then it divides their sum.",
                "author": "Test Author",
            }
        )
    )

    assert payload["written"] is True, payload
    assert (tmp_path / "via-tool" / "dvd_add_closure.lean").exists()
    assert (tmp_path / "via-tool" / "PR_DESCRIPTION.md").exists()


def test_export_normalises_proof_indentation(pf_db, pf_pkg, tmp_path):
    """Stored proofs keep the prover's indentation; Lean rejects a jumped-in block."""
    store, export = _modules(pf_pkg)
    _project(store, pf_db, code="    intro hb hc\n    exact dvd_add hb hc")

    result = _export(export, pf_db, tmp_path)

    assert result["written"], result
    text = (tmp_path / "out" / "dvd_add_closure.lean").read_text(encoding="utf-8")
    body = text.split(":= by\n", 1)[1].splitlines()
    assert [line for line in body if line.strip()] == [
        "  intro hb hc",
        "  exact dvd_add hb hc",
    ]


def test_export_preserves_relative_nesting(pf_db, pf_pkg, tmp_path):
    """Dedent by the common baseline, not per line: nesting inside the proof must survive."""
    store, export = _modules(pf_pkg)
    _project(store, pf_db, code="    intro hb hc\n    induction hb with\n    | intro d hd => exact dvd_add hd hc")

    result = _export(export, pf_db, tmp_path)

    assert result["written"], result
    text = (tmp_path / "out" / "dvd_add_closure.lean").read_text(encoding="utf-8")
    body = text.split(":= by\n", 1)[1].splitlines()
    assert [line for line in body if line.strip()] == [
        "  intro hb hc",
        "  induction hb with",
        "  | intro d hd => exact dvd_add hd hc",
    ]


def test_export_refuses_when_the_proof_changed_after_verification(pf_db, pf_pkg, tmp_path):
    """A failed resubmission overwrites the retained proof; the old receipt must not cover it."""
    store, export = _modules(pf_pkg)
    _project(store, pf_db)
    store.record_attempt(
        project_id="p1",
        lemma_ref="dvd_add_closure",
        strategy="retry",
        outcome="failed",
        model="qwen/qwen4-35b",
        code="  intro hb hc",
        db_path=pf_db,
    )

    result = _export(export, pf_db, tmp_path)

    assert result["written"] is False
    joined = " ".join(result["blockers"])
    assert "changed after the verified comparator run finished" in joined
    assert "dvd_add_closure" in joined

    preview = _export(export, pf_db, tmp_path, allow_unverified=True)
    assert preview["written"] is True
    assert any("changed after" in item for item in preview["warnings"])
    assert preview["verification_current"] is False


def test_export_rejects_a_disproof_receipt_as_proof_verification(pf_db, pf_pkg, tmp_path):
    """`submit_disproof` records an accepted verification too; it must not unlock export."""
    store, export = _modules(pf_pkg)
    _project(store, pf_db, verification_mode="disproof")

    result = _export(export, pf_db, tmp_path)

    assert result["written"] is False
    assert any("`disproof` run" in item for item in result["blockers"]), result["blockers"]


def test_export_does_not_mistake_by_cases_for_a_by_keyword(pf_db, pf_pkg, tmp_path):
    store, export = _modules(pf_pkg)
    _project(store, pf_db, code="  by_cases h : a ∣ b\n  · exact dvd_add h h\n  · exact dvd_add h h")

    result = _export(export, pf_db, tmp_path)

    assert result["written"], result
    text = (tmp_path / "out" / "dvd_add_closure.lean").read_text(encoding="utf-8")
    assert ":= by\n  by_cases h : a ∣ b" in text
    assert ":= by_cases" not in text


def test_export_lifts_the_declaration_out_of_a_full_module_submission(pf_db, pf_pkg, tmp_path):
    """`submit_lemma` stores the whole module; that source cannot follow `:= by`."""
    store, export = _modules(pf_pkg)
    module = (
        "import Mathlib\n\n"
        "/-- Closure of divisibility. -/\n"
        "theorem dvd_add_closure (a b c : ℕ) : a ∣ b → a ∣ c → a ∣ b + c := by\n"
        "  intro hb hc\n"
        "  exact dvd_add hb hc\n"
    )
    _project(store, pf_db, code=module)

    result = _export(export, pf_db, tmp_path)

    assert result["written"], result
    text = (tmp_path / "out" / "dvd_add_closure.lean").read_text(encoding="utf-8")
    assert text.count("import Mathlib") == 1
    assert ":= by\n  intro hb hc" in text
    assert ":= by\nimport" not in text
    declaration = next(line for line in text.splitlines() if line.startswith("theorem "))
    assert declaration == (
        "theorem dvd_add_closure (a b c : ℕ) : a ∣ b → a ∣ c → a ∣ b + c := by"
    )


def test_export_requalifies_a_namespaced_declaration(pf_db, pf_pkg, tmp_path):
    store, export = _modules(pf_pkg)
    module = (
        "import Mathlib\n\n"
        "namespace Demo\n\n"
        "theorem dvd_add_closure (a b c : ℕ) : a ∣ b → a ∣ c → a ∣ b + c := by\n"
        "  intro hb hc\n"
        "  exact dvd_add hb hc\n\n"
        "end Demo\n"
    )
    _project(store, pf_db, name="Demo.dvd_add_closure", code=module)

    result = _export(export, pf_db, tmp_path, lemma="Demo.dvd_add_closure")

    assert result["written"], result
    text = (tmp_path / "out" / "dvd_add_closure.lean").read_text(encoding="utf-8")
    declaration = next(line for line in text.splitlines() if line.startswith("theorem "))
    assert declaration == (
        "theorem Demo.dvd_add_closure (a b c : ℕ) : a ∣ b → a ∣ c → a ∣ b + c := by"
    )
    assert "namespace Demo" not in text
    assert "`Demo.dvd_add_closure.provenance.json`" not in text
    assert "`dvd_add_closure.provenance.json`" in text
    assert (tmp_path / "out" / "dvd_add_closure.provenance.json").exists()


def test_export_blocks_a_dependency_with_an_unfinished_proof(pf_db, pf_pkg, tmp_path):
    """Dependencies are part of the contribution, so they pass the same gates."""
    store, export = _modules(pf_pkg)
    _project(store, pf_db, code="  intro hb hc\n  exact divides_sum hb hc")
    store.add_decomposition(
        project_id="p1",
        parent_lemma_ref="dvd_add_closure",
        sublemmas=[
            {
                "name": "divides_sum",
                "statement": "theorem divides_sum (a b c : ℕ) (hb : a ∣ b) (hc : a ∣ c) : a ∣ b + c",
            }
        ],
        db_path=pf_db,
    )
    store.mark_lemma_proved(
        project_id="p1", lemma_ref="divides_sum", code="  sorry", axioms=[], db_path=pf_db
    )

    result = _export(export, pf_db, tmp_path)

    assert result["written"] is False
    joined = " ".join(result["blockers"])
    assert "Dependency `divides_sum`" in joined
    assert "sorry" in joined


def test_export_records_provenance_for_every_dependency(pf_db, pf_pkg, tmp_path):
    store, export = _modules(pf_pkg)
    _project(store, pf_db, verified=False, code="  intro hb hc\n  exact divides_sum hb hc")
    store.add_decomposition(
        project_id="p1",
        parent_lemma_ref="dvd_add_closure",
        sublemmas=[
            {
                "name": "divides_sum",
                "statement": "theorem divides_sum (a b c : ℕ) (hb : a ∣ b) (hc : a ∣ c) : a ∣ b + c",
            }
        ],
        db_path=pf_db,
    )
    store.record_attempt(
        project_id="p1",
        lemma_ref="divides_sum",
        strategy="direct",
        outcome="proved",
        model="qwen/qwen4-35b",
        db_path=pf_db,
    )
    store.mark_lemma_proved(
        project_id="p1", lemma_ref="divides_sum", code="  exact dvd_add hb hc", axioms=[], db_path=pf_db
    )
    _verify(store, pf_db)

    result = _export(export, pf_db, tmp_path)

    assert result["written"], result
    record = json.loads(
        (tmp_path / "out" / "dvd_add_closure.provenance.json").read_text(encoding="utf-8")
    )
    dependency = record["dependencies"][0]
    assert dependency["name"] == "divides_sum"
    assert "qwen/qwen4-35b" in dependency["attempts"]["by_model"]
    assert "deepseek/deepseek-v4.1" in record["attempts"]["by_model"]
    body = (tmp_path / "out" / "PR_DESCRIPTION.md").read_text(encoding="utf-8")
    assert "qwen/qwen4-35b" in body
    assert "qwen/qwen4-35b" in body.split("## Provenance")[1]


def test_provenance_keeps_every_attempt_beyond_the_detail_page(pf_db, pf_pkg, tmp_path):
    store, export = _modules(pf_pkg)
    _project(store, pf_db, verified=False)
    for index in range(60):
        store.record_attempt(
            project_id="p1",
            lemma_ref="dvd_add_closure",
            strategy=f"s{index}",
            outcome="failed",
            model="deepseek/deepseek-v4.1",
            db_path=pf_db,
        )
    _verify(store, pf_db)

    result = _export(export, pf_db, tmp_path)

    assert result["written"], result
    record = json.loads(
        (tmp_path / "out" / "dvd_add_closure.provenance.json").read_text(encoding="utf-8")
    )
    assert record["attempts"]["total"] == 61
    body = (tmp_path / "out" / "PR_DESCRIPTION.md").read_text(encoding="utf-8")
    assert "| 61 |" in body


def test_export_tool_handler_tolerates_dispatcher_metadata(pf_db, pf_pkg, tmp_path):
    store, _ = _modules(pf_pkg)
    _project(store, pf_db)
    tools = importlib.import_module(f"{pf_pkg}.pf_tools")
    specs = {name: handler for name, _, handler in tools.TOOL_SPECS}

    payload = json.loads(
        specs["proof_export_mathlib"](
            {
                "project_id": "p1",
                "lemma": "dvd_add_closure",
                "out_dir": str(tmp_path / "via-dispatch"),
                "docstring": "If `a` divides `b` and `c`, then it divides their sum.",
                "author": "Test Author",
            },
            task_id="worker-7",
            request_id="r1",
        )
    )

    assert payload["written"] is True, payload


def test_export_tool_reports_blockers_instead_of_writing(pf_db, pf_pkg, tmp_path):
    """A refused export still answers the caller, with every blocker and no files on disk."""
    store, _ = _modules(pf_pkg)
    _project(store, pf_db)
    tools = importlib.import_module(f"{pf_pkg}.pf_tools")
    specs = {name: handler for name, _, handler in tools.TOOL_SPECS}

    payload = json.loads(
        specs["proof_export_mathlib"](
            {
                "project_id": "p1",
                "lemma": "dvd_add_closure",
                "out_dir": str(tmp_path / "refused"),
                "docstring": "",
                "author": "Test Author",
            }
        )
    )

    assert payload["written"] is False
    assert any("docstring is required" in item for item in payload["blockers"])
    assert not (tmp_path / "refused").exists()
