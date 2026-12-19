"""Mathlib export: workspace-based bundles, hashes, Lean audit, naming, disclosure and tool wiring."""

from __future__ import annotations

import hashlib
import importlib
import json
import re
import types
from pathlib import Path

import pytest

CHALLENGE_SHA = "b" * 64
STATEMENT = "theorem dvd_add_closure (a b c : ℕ) : a ∣ b → a ∣ c → a ∣ b + c"
DEFAULT_DOCSTRING = "If `a` divides `b` and `c`, then it divides their sum."
DEFAULT_MAIN = """import Mathlib

theorem dvd_add_closure (a b c : ℕ) : a ∣ b → a ∣ c → a ∣ b + c := by
  intro hb hc
  exact dvd_add hb hc
"""
DEPENDENCY_SOURCE = """import Mathlib

lemma divides_sum (a b c : ℕ) (hb : a ∣ b) (hc : a ∣ c) : a ∣ b + c := by
  exact dvd_add hb hc
"""
DEPENDENCY_MAIN = """import Mathlib
import Lemmas.DividesSum

theorem dvd_add_closure (a b c : ℕ) : a ∣ b → a ∣ c → a ∣ b + c := by
  intro hb hc
  exact divides_sum a b c hb hc
"""
DEPENDENCY_STATEMENT = "lemma divides_sum (a b c : ℕ) (hb : a ∣ b) (hc : a ∣ c) : a ∣ b + c"


def _modules(pf_pkg):
    return (
        importlib.import_module(f"{pf_pkg}.store"),
        importlib.import_module(f"{pf_pkg}.export"),
    )


def _sha_file(path: Path) -> str:
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def _write_files(ws: Path, files: dict[str, str]) -> None:
    for rel, content in files.items():
        target = ws / rel
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_text(content, encoding="utf-8")


class FakeRunner:
    """Local file access plus a deterministic stand-in for the Lean audit subprocess."""

    def __init__(self, *, audit_rc: int = 0, audit_out: str = "", axioms=None, suppress_axioms: bool = False):
        self.config = types.SimpleNamespace(default_timeout_seconds=5)
        self.audit_rc = audit_rc
        self.audit_out = audit_out
        self.axioms = axioms or {}
        self.suppress_axioms = suppress_axioms
        self.audit_inputs: list[str] = []

    def path_exists(self, path):
        return Path(path).exists()

    def read_text(self, path):
        return Path(path).read_text(encoding="utf-8")

    def write_text(self, path, text):
        target = Path(path)
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_text(text, encoding="utf-8", newline="\n")

    def file_sha256(self, path):
        return _sha_file(Path(path))

    def run_bash(self, script, *, args=None, cwd=None, stdin_text=None, timeout=120):
        if "lake env lean" not in script:
            return (0, "", "")
        source = stdin_text or ""
        self.audit_inputs.append(source)
        if self.audit_rc != 0:
            return (self.audit_rc, self.audit_out, "error: type mismatch")
        names = re.findall(r"^#print axioms (\S+)$", source, re.MULTILINE)
        lines: list[str] = []
        if not self.suppress_axioms:
            for name in names:
                declared = self.axioms.get(name)
                if declared:
                    lines.append(f"'{name}' depends on axioms: [{', '.join(declared)}]")
                else:
                    lines.append(f"'{name}' does not depend on any axioms")
        output = "\n".join(lines)
        if self.audit_out:
            output = (output + "\n" + self.audit_out).strip()
        return (0, output, "")


def _finish_accepted(store, db_path, ws, *, manifest_files=None, sha=None, mode="plain"):
    run = store.create_verification(
        project_id="p1",
        mode=mode,
        challenge_sha256=CHALLENGE_SHA,
        solution_sha256=sha if sha is not None else _sha_file(ws / "src/Main.lean"),
        log_path=str(ws / "logs" / "comparator.log"),
        solution_files=manifest_files,
        db_path=db_path,
    )
    store.finish_verification(
        verification_id=run["id"],
        status="accepted",
        exit_code=0,
        kernels=["nanoda", "lean-default"],
        output_tail="Your solution is okay!",
        db_path=db_path,
    )


def _project(
    store,
    db_path,
    tmp_path,
    *,
    name="dvd_add_closure",
    statement=None,
    main_code=None,
    extra_files=None,
    verified=True,
    manifest_files=None,
    solution_sha=None,
    verification_mode="plain",
    title="Divisibility closure",
):
    ws = tmp_path / "ws"
    statement = statement or (
        STATEMENT if name == "dvd_add_closure" else f"theorem {name} (a b c : ℕ) : a ∣ b → a ∣ c → a ∣ b + c"
    )
    main_code = DEFAULT_MAIN if main_code is None else main_code
    files = {"src/Main.lean": main_code, **(extra_files or {})}
    _write_files(ws, files)
    store.create_project(
        project_id="p1",
        title=title,
        description="",
        workspace_path=str(ws),
        runner_mode="local",
        wsl_distro="Ubuntu",
        challenge_sha256=CHALLENGE_SHA,
        theorem_names=[name],
        root_lemmas=[{"name": name, "module_path": "src/Main.lean", "statement": statement}],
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
        project_id="p1", lemma_ref=name, code=main_code, axioms=["propext"], db_path=db_path
    )
    if verified:
        _finish_accepted(
            store,
            db_path,
            ws,
            manifest_files=manifest_files,
            sha=solution_sha,
            mode=verification_mode,
        )
    return ws


def _project_with_dependency(
    store,
    db_path,
    tmp_path,
    *,
    main_code=None,
    dep_code=None,
    dep_statement=None,
    dep_mark=True,
    dep_status=None,
    verified=True,
    manifest=True,
    solution_sha=None,
):
    ws = tmp_path / "ws"
    main_code = DEPENDENCY_MAIN if main_code is None else main_code
    dep_code = DEPENDENCY_SOURCE if dep_code is None else dep_code
    _write_files(ws, {"src/Main.lean": main_code, "src/Lemmas/DividesSum.lean": dep_code})
    store.create_project(
        project_id="p1",
        title="Divisibility closure",
        description="",
        workspace_path=str(ws),
        runner_mode="local",
        wsl_distro="Ubuntu",
        challenge_sha256=CHALLENGE_SHA,
        theorem_names=["dvd_add_closure"],
        root_lemmas=[{"name": "dvd_add_closure", "module_path": "src/Main.lean", "statement": STATEMENT}],
        db_path=db_path,
    )
    store.record_attempt(
        project_id="p1",
        lemma_ref="dvd_add_closure",
        strategy="direct",
        outcome="failed",
        model="deepseek/deepseek-v4.1",
        db_path=db_path,
    )
    store.mark_lemma_proved(
        project_id="p1", lemma_ref="dvd_add_closure", code=main_code, axioms=["propext"], db_path=db_path
    )
    store.add_decomposition(
        project_id="p1",
        parent_lemma_ref="dvd_add_closure",
        sublemmas=[
            {
                "name": "divides_sum",
                "module_path": "src/Lemmas/DividesSum.lean",
                "statement": dep_statement or DEPENDENCY_STATEMENT,
            }
        ],
        db_path=db_path,
    )
    store.record_attempt(
        project_id="p1",
        lemma_ref="divides_sum",
        strategy="direct",
        outcome="proved",
        model="qwen/qwen4-35b",
        db_path=db_path,
    )
    if dep_mark:
        store.mark_lemma_proved(
            project_id="p1", lemma_ref="divides_sum", code=dep_code, axioms=["propext"], db_path=db_path
        )
    if dep_status:
        with store.connect(db_path) as conn:
            conn.execute(
                "UPDATE lemmas SET status = ? WHERE project_id = 'p1' AND name = 'divides_sum'",
                (dep_status,),
            )
    if verified:
        manifest_files = None
        if manifest:
            manifest_files = {
                "src/Main.lean": _sha_file(ws / "src/Main.lean"),
                "src/Lemmas/DividesSum.lean": _sha_file(ws / "src/Lemmas/DividesSum.lean"),
            }
        _finish_accepted(store, db_path, ws, manifest_files=manifest_files, sha=solution_sha)
    return ws


def _export(export_mod, db_path, tmp_path, runner, **overrides):
    kwargs = {
        "docstring": DEFAULT_DOCSTRING,
        "author": "Test Author",
        "db_path": db_path,
        "runner": runner,
        "out_dir": tmp_path / "out",
    }
    kwargs.update(overrides)
    lemma = kwargs.pop("lemma", "dvd_add_closure")
    return export_mod.export_bundle("p1", lemma, **kwargs)


def _bundle(tmp_path: Path, name: str = "dvd_add_closure") -> Path:
    return tmp_path / "out" / name


def _read_json(path: Path) -> dict:
    return json.loads(path.read_text(encoding="utf-8"))


def test_export_writes_lean_provenance_and_pr_body(pf_db, pf_pkg, tmp_path):
    store, export_mod = _modules(pf_pkg)
    ws = _project(store, pf_db, tmp_path, manifest_files=None)
    runner = FakeRunner()

    result = _export(export_mod, pf_db, tmp_path, runner)

    assert result["written"], result
    assert result["blockers"] == []
    assert result["verification_current"] is True
    assert result["comparator"]["status"] == "accepted"
    assert result["audit"]["elaborated"] is True
    bundle = _bundle(tmp_path)
    assert result["bundle_dir"] == str(bundle)
    lean_path = bundle / "dvd_add_closure.lean"
    text = lean_path.read_text(encoding="utf-8")
    assert text.startswith("/-\nCopyright (c) ")
    assert "Released under Apache 2.0 license" in text
    assert "Authors: Test Author" in text
    assert text.count("import Mathlib") == 1
    assert f"/-- {DEFAULT_DOCSTRING} -/" in text
    assert "theorem dvd_add_closure (a b c : ℕ) : a ∣ b → a ∣ c → a ∣ b + c" in text
    assert "exact dvd_add hb hc" in text
    assert "section" in text

    pr_body = (bundle / "PR_DESCRIPTION.md").read_text(encoding="utf-8")
    assert "LLM-generated" in pr_body
    assert "deepseek/deepseek-v4.1" in pr_body
    assert "REQUIRED BEFORE SUBMITTING" in pr_body
    assert "`dvd_add_closure`: (a b c : ℕ) : a ∣ b → a ∣ c → a ∣ b + c" in pr_body
    assert "| Comparator | accepted |" in pr_body
    assert "Ready to open as a pull request." in pr_body

    record = _read_json(bundle / "dvd_add_closure.provenance.json")
    assert record["schema"] == export_mod.EXPORT_SCHEMA_VERSION
    assert record["attempts"]["by_model"]["deepseek/deepseek-v4.1"]["total"] == 1
    assert record["verification_current"] is True
    assert record["export"]["lean_sha256"] == hashlib.sha256(text.encode("utf-8")).hexdigest()
    assert record["modules"] == [
        {
            "module": "Main",
            "path": "src/Main.lean",
            "sha256": _sha_file(ws / "src/Main.lean"),
        }
    ]
    assert record["export"]["lean_audit"]["elaborated"] is True

    audit_input = runner.audit_inputs[-1]
    assert "#print axioms dvd_add_closure" in audit_input
    assert "example : ∀ (a b c : ℕ), a ∣ b → a ∣ c → a ∣ b + c := dvd_add_closure" in audit_input


def test_export_refuses_a_proof_with_sorry_in_the_workspace(pf_db, pf_pkg, tmp_path):
    store, export_mod = _modules(pf_pkg)
    _project(
        store,
        pf_db,
        tmp_path,
        main_code="""import Mathlib

theorem dvd_add_closure (a b c : ℕ) : a ∣ b → a ∣ c → a ∣ b + c := by
  intro hb hc
  sorry
""",
    )

    result = _export(export_mod, pf_db, tmp_path, FakeRunner())

    assert result["written"] is False
    assert any("sorry" in item for item in result["blockers"]), result["blockers"]
    assert not _bundle(tmp_path).exists()


def test_export_ignores_sorry_inside_comments(pf_db, pf_pkg, tmp_path):
    store, export_mod = _modules(pf_pkg)
    _project(
        store,
        pf_db,
        tmp_path,
        main_code="""import Mathlib

-- no sorry remains here
theorem dvd_add_closure (a b c : ℕ) : a ∣ b → a ∣ c → a ∣ b + c := by
  intro hb hc
  exact dvd_add hb hc
""",
    )

    result = _export(export_mod, pf_db, tmp_path, FakeRunner())

    assert result["written"], result


def test_export_refuses_without_an_accepted_verification(pf_db, pf_pkg, tmp_path):
    store, export_mod = _modules(pf_pkg)
    _project(store, pf_db, tmp_path, verified=False)

    blocked = _export(export_mod, pf_db, tmp_path, FakeRunner())
    assert blocked["written"] is False
    assert any("proof_verify" in item for item in blocked["blockers"]), blocked["blockers"]

    preview = _export(export_mod, pf_db, tmp_path, FakeRunner(), allow_unverified=True)
    assert preview["written"] is True
    assert any("proof_verify" in item for item in preview["warnings"])
    assert preview["verification_current"] is False
    body = (_bundle(tmp_path) / "PR_DESCRIPTION.md").read_text(encoding="utf-8")
    assert "not verified for this challenge" in body
    assert "DRAFT" in body
    assert "Ready to open as a pull request." not in body


def test_export_refuses_when_main_changed_after_verification(pf_db, pf_pkg, tmp_path):
    store, export_mod = _modules(pf_pkg)
    ws = _project(store, pf_db, tmp_path, manifest_files=None)
    main_path = ws / "src/Main.lean"
    main_path.write_text(main_path.read_text(encoding="utf-8") + "\n-- edited after verification\n", encoding="utf-8")

    result = _export(export_mod, pf_db, tmp_path, FakeRunner())

    assert result["written"] is False
    joined = " ".join(result["blockers"])
    assert "solution hash mismatch" in joined
    assert "src/Main.lean" in joined

    preview = _export(export_mod, pf_db, tmp_path, FakeRunner(), allow_unverified=True)
    assert preview["written"] is True
    assert preview["verification_current"] is False
    assert any("solution hash mismatch" in item for item in preview["warnings"])


def test_export_refuses_when_a_dependency_changed_after_verification(pf_db, pf_pkg, tmp_path):
    store, export_mod = _modules(pf_pkg)
    ws = _project_with_dependency(store, pf_db, tmp_path, manifest=True)
    dep_path = ws / "src/Lemmas/DividesSum.lean"
    dep_path.write_text(dep_path.read_text(encoding="utf-8") + "\n-- edited after verification\n", encoding="utf-8")

    result = _export(export_mod, pf_db, tmp_path, FakeRunner())

    assert result["written"] is False
    joined = " ".join(result["blockers"])
    assert "solution manifest mismatch" in joined
    assert "src/Lemmas/DividesSum.lean" in joined


def test_export_blocks_legacy_receipt_without_manifest_when_dependencies_exist(pf_db, pf_pkg, tmp_path):
    store, export_mod = _modules(pf_pkg)
    _project_with_dependency(store, pf_db, tmp_path, manifest=False)

    result = _export(export_mod, pf_db, tmp_path, FakeRunner())

    assert result["written"] is False
    assert result["files"] == {}
    assert any("per-file solution manifest" in item for item in result["blockers"])


def test_export_rejects_a_disproof_receipt_as_proof_verification(pf_db, pf_pkg, tmp_path):
    store, export_mod = _modules(pf_pkg)
    _project(store, pf_db, tmp_path, verification_mode="disproof")

    result = _export(export_mod, pf_db, tmp_path, FakeRunner())

    assert result["written"] is False
    assert any("`disproof` run" in item for item in result["blockers"]), result["blockers"]


def test_export_ignores_rejected_retry_code_and_uses_verified_workspace(pf_db, pf_pkg, tmp_path):
    """A failed resubmission overwrites lemmas.code in the ledger; export reads the retained workspace file."""
    store, export_mod = _modules(pf_pkg)
    ws = _project(store, pf_db, tmp_path, manifest_files=None)
    store.record_attempt(
        project_id="p1",
        lemma_ref="dvd_add_closure",
        strategy="retry",
        outcome="failed",
        model="qwen/qwen4-35b",
        code="  intro hb hc\n  exact rejected_tactic_that_never_compiled",
        db_path=pf_db,
    )

    result = _export(export_mod, pf_db, tmp_path, FakeRunner())

    assert result["written"], result
    assert result["verification_current"] is True
    text = (_bundle(tmp_path) / "dvd_add_closure.lean").read_text(encoding="utf-8")
    assert "rejected_tactic_that_never_compiled" not in text
    assert "exact dvd_add hb hc" in text
    assert _sha_file(ws / "src/Main.lean") == _read_json(_bundle(tmp_path) / "dvd_add_closure.provenance.json")["lemma"]["module_sha256"]


def test_export_requires_docstring_and_author(pf_db, pf_pkg, tmp_path):
    store, export_mod = _modules(pf_pkg)
    _project(store, pf_db, tmp_path)

    result = _export(export_mod, pf_db, tmp_path, FakeRunner(), docstring="  ", author="")

    assert result["written"] is False
    joined = " ".join(result["blockers"])
    assert "docstring" in joined
    assert "author" in joined


def test_export_rejects_comment_delimiters_in_metadata(pf_db, pf_pkg, tmp_path):
    store, export_mod = _modules(pf_pkg)
    _project(store, pf_db, tmp_path)

    payload = "Doc. -/\naxiom injected_cheat : False\n/-- Legit."
    result = _export(export_mod, pf_db, tmp_path, FakeRunner(), docstring=payload)
    assert result["written"] is False
    assert any("comment delimiters" in item for item in result["blockers"]), result["blockers"]
    assert not _bundle(tmp_path).exists()

    attack_author = _export(export_mod, pf_db, tmp_path, FakeRunner(), author="Evil -/ axiom injected : False /--")
    assert attack_author["written"] is False
    assert any("comment delimiters" in item for item in attack_author["blockers"])
    assert not _bundle(tmp_path).exists()


def test_export_rejects_comment_delimiters_in_project_title(pf_db, pf_pkg, tmp_path):
    store, export_mod = _modules(pf_pkg)
    _project(store, pf_db, tmp_path, title="Title -/ axiom injected_cheat : False /--")

    result = _export(export_mod, pf_db, tmp_path, FakeRunner())

    assert result["written"] is False
    assert any("project title" in item for item in result["blockers"]), result["blockers"]


@pytest.mark.parametrize(
    "name, expected",
    [
        ("dvd_add_closure", None),
        ("isUnit_iff_ne_zero", None),
        ("dvd_add'", None),
        ("Nat.dvd_add_closure", None),
        ("DvdAddClosure", "snake_case"),
        ("dvd_add_", "trailing separator"),
        ("dvd__add", "double underscore"),
        ("dvd_add_aux", "internal artefact"),
        ("xy", "too short"),
        ("nat.dvd_add_closure", "UpperCamelCase"),
    ],
)
def test_naming_rules_match_mathlib_conventions(pf_pkg, name, expected):
    _, export_mod = _modules(pf_pkg)
    problems = export_mod.check_mathlib_name(name)
    if expected is None:
        assert problems == [], problems
    else:
        assert any(expected in problem for problem in problems), problems


def test_export_includes_workspace_dependencies_before_the_target(pf_db, pf_pkg, tmp_path):
    store, export_mod = _modules(pf_pkg)
    ws = _project_with_dependency(store, pf_db, tmp_path)
    runner = FakeRunner()

    result = _export(export_mod, pf_db, tmp_path, runner)

    assert result["written"], result
    assert result["dependencies"] == ["divides_sum"]
    assert result["modules"] == ["Lemmas.DividesSum", "Main"]
    bundle = _bundle(tmp_path)
    text = (bundle / "dvd_add_closure.lean").read_text(encoding="utf-8")
    assert "import Lemmas.DividesSum" not in text
    assert text.count("import Mathlib") == 1
    assert text.index("lemma divides_sum") < text.index("theorem dvd_add_closure")
    assert "-- From src/Lemmas/DividesSum.lean (Lemmas.DividesSum)" in text
    assert "-- From src/Main.lean (Main)" in text
    assert "/-- " + DEFAULT_DOCSTRING + " -/" in text

    record = _read_json(bundle / "dvd_add_closure.provenance.json")
    dependency = record["dependencies"][0]
    assert dependency["name"] == "divides_sum"
    assert dependency["module_path"] == "src/Lemmas/DividesSum.lean"
    assert dependency["module_sha256"] == _sha_file(ws / "src/Lemmas/DividesSum.lean")
    assert "qwen/qwen4-35b" in dependency["attempts"]["by_model"]
    assert "deepseek/deepseek-v4.1" in record["attempts"]["by_model"]
    body = (bundle / "PR_DESCRIPTION.md").read_text(encoding="utf-8")
    assert "qwen/qwen4-35b" in body
    assert "qwen/qwen4-35b" in body.split("## Provenance")[1]

    audit_input = runner.audit_inputs[-1]
    assert "#print axioms divides_sum" in audit_input
    assert "#print axioms dvd_add_closure" in audit_input
    assert "example : ∀ (a b c : ℕ) (hb : a ∣ b) (hc : a ∣ c), a ∣ b + c := divides_sum" in audit_input


def test_export_include_dependencies_false_blocks_when_helpers_are_required(pf_db, pf_pkg, tmp_path):
    store, export_mod = _modules(pf_pkg)
    _project_with_dependency(store, pf_db, tmp_path)

    result = _export(export_mod, pf_db, tmp_path, FakeRunner(), include_dependencies=False)

    assert result["written"] is False
    joined = " ".join(result["blockers"])
    assert "include_dependencies=False" in joined
    assert "divides_sum" in joined
    assert not _bundle(tmp_path).exists()


def test_export_include_dependencies_false_is_fine_without_local_helpers(pf_db, pf_pkg, tmp_path):
    store, export_mod = _modules(pf_pkg)
    _project(store, pf_db, tmp_path)

    result = _export(export_mod, pf_db, tmp_path, FakeRunner(), include_dependencies=False)

    assert result["written"], result


def test_export_blocks_a_dependency_with_an_unfinished_proof(pf_db, pf_pkg, tmp_path):
    store, export_mod = _modules(pf_pkg)
    _project_with_dependency(store, pf_db, tmp_path, dep_status="open")

    result = _export(export_mod, pf_db, tmp_path, FakeRunner())

    assert result["written"] is False
    joined = " ".join(result["blockers"])
    assert "Dependency `divides_sum`" in joined
    assert "only a proved lemma" in joined


def test_export_blocks_a_dependency_module_with_sorry(pf_db, pf_pkg, tmp_path):
    store, export_mod = _modules(pf_pkg)
    _project_with_dependency(
        store,
        pf_db,
        tmp_path,
        dep_code="""import Mathlib

lemma divides_sum (a b c : ℕ) (hb : a ∣ b) (hc : a ∣ c) : a ∣ b + c := by
  exact dvd_add hb hc

lemma unfinished_extra : True := by
  sorry
""",
        dep_statement=DEPENDENCY_STATEMENT,
    )

    result = _export(export_mod, pf_db, tmp_path, FakeRunner())

    assert result["written"] is False
    joined = " ".join(result["blockers"])
    assert "src/Lemmas/DividesSum.lean" in joined
    assert "sorry" in joined


def test_export_refuses_a_lemma_that_is_not_proved(pf_db, pf_pkg, tmp_path):
    store, export_mod = _modules(pf_pkg)
    _project(store, pf_db, tmp_path)
    with store.connect(pf_db) as conn:
        conn.execute("UPDATE lemmas SET status = 'disproved' WHERE project_id = 'p1'")

    result = _export(export_mod, pf_db, tmp_path, FakeRunner())

    assert result["written"] is False
    assert any("disproved" in item for item in result["blockers"])


def test_export_rejects_imports_that_are_not_module_names(pf_db, pf_pkg, tmp_path):
    store, export_mod = _modules(pf_pkg)
    _project(store, pf_db, tmp_path)

    with pytest.raises(ValueError):
        _export(export_mod, pf_db, tmp_path, FakeRunner(), imports=["../etc/passwd"])


def test_export_accepts_a_bare_string_import_without_splitting_characters(pf_db, pf_pkg, tmp_path):
    store, export_mod = _modules(pf_pkg)
    _project(store, pf_db, tmp_path)

    result = _export(export_mod, pf_db, tmp_path, FakeRunner(), imports="Mathlib.Tactic")

    assert result["written"], result
    text = (_bundle(tmp_path) / "dvd_add_closure.lean").read_text(encoding="utf-8")
    assert "import Mathlib.Tactic" in text
    assert "import M\n" not in text


def test_export_marks_non_root_lemma_as_not_checked_by_comparator(pf_db, pf_pkg, tmp_path):
    store, export_mod = _modules(pf_pkg)
    _project_with_dependency(store, pf_db, tmp_path, verified=True)
    # The root receipt covers Main.lean; the sublemma lives in its own module and is exported alone.
    result = _export(export_mod, pf_db, tmp_path, FakeRunner(), lemma="divides_sum")

    assert result["written"], result
    assert result["verification_current"] is False
    assert result["comparator"]["checked"] is False
    assert result["comparator"]["status"] == "not checked by comparator (non-root lemma)"
    assert any("non-root sublemma" in item for item in result["warnings"])
    bundle = _bundle(tmp_path, "divides_sum")
    body = (bundle / "PR_DESCRIPTION.md").read_text(encoding="utf-8")
    assert "not checked by comparator (non-root lemma)" in body
    assert "| Comparator | accepted |" not in body
    assert "DRAFT" in body
    text = (bundle / "divides_sum.lean").read_text(encoding="utf-8")
    assert "import Mathlib" in text
    assert "lemma divides_sum" in text
    assert "theorem dvd_add_closure" not in text


def test_export_requalifies_nothing_for_namespaced_workspace_declaration(pf_db, pf_pkg, tmp_path):
    store, export_mod = _modules(pf_pkg)
    module = """import Mathlib

namespace Demo

theorem dvd_add_closure (a b c : ℕ) : a ∣ b → a ∣ c → a ∣ b + c := by
  intro hb hc
  exact dvd_add hb hc

end Demo
"""
    statement = "theorem Demo.dvd_add_closure (a b c : ℕ) : a ∣ b → a ∣ c → a ∣ b + c"
    _project(store, pf_db, tmp_path, name="Demo.dvd_add_closure", statement=statement, main_code=module)

    result = _export(
        export_mod, pf_db, tmp_path, FakeRunner(), lemma="Demo.dvd_add_closure", namespace="Demo"
    )

    assert result["written"], result
    bundle = _bundle(tmp_path, "Demo.dvd_add_closure")
    text = (bundle / "dvd_add_closure.lean").read_text(encoding="utf-8")
    assert "namespace Demo" in text
    assert "theorem dvd_add_closure" in text
    assert "Demo.Demo.dvd_add_closure" not in text
    assert "`dvd_add_closure.provenance.json`" in text
    record = _read_json(bundle / "dvd_add_closure.provenance.json")
    assert record["export"]["namespace"] == "Demo"

    with pytest.raises(ValueError, match="does not prefix"):
        _export(
            export_mod, pf_db, tmp_path, FakeRunner(), lemma="Demo.dvd_add_closure", namespace="Other"
        )


def test_export_blocks_when_emitted_bundle_fails_lean_elaboration(pf_db, pf_pkg, tmp_path):
    store, export_mod = _modules(pf_pkg)
    _project(store, pf_db, tmp_path)
    runner = FakeRunner(audit_rc=1, audit_out="error: type mismatch in emitted bundle")

    result = _export(export_mod, pf_db, tmp_path, runner)

    assert result["written"] is False
    joined = " ".join(result["blockers"])
    assert "lake env lean" in joined
    assert "type mismatch in emitted bundle" in joined
    assert not _bundle(tmp_path).exists()


def test_export_blocks_when_emitted_bundle_uses_a_disallowed_axiom(pf_db, pf_pkg, tmp_path):
    store, export_mod = _modules(pf_pkg)
    _project(store, pf_db, tmp_path)
    runner = FakeRunner(axioms={"dvd_add_closure": ["sorryAx"]})

    result = _export(export_mod, pf_db, tmp_path, runner)

    assert result["written"] is False
    assert any("sorryAx" in item for item in result["blockers"]), result["blockers"]


def test_export_blocks_when_axioms_report_line_is_missing(pf_db, pf_pkg, tmp_path):
    store, export_mod = _modules(pf_pkg)
    _project(store, pf_db, tmp_path)
    runner = FakeRunner(suppress_axioms=True)

    result = _export(export_mod, pf_db, tmp_path, runner)

    assert result["written"] is False
    assert any("no report line" in item for item in result["blockers"]), result["blockers"]


def test_export_refuses_to_overwrite_unless_requested(pf_db, pf_pkg, tmp_path):
    store, export_mod = _modules(pf_pkg)
    _project(store, pf_db, tmp_path)
    first = _export(export_mod, pf_db, tmp_path, FakeRunner())
    assert first["written"], first

    with pytest.raises(ValueError, match="already exists"):
        _export(export_mod, pf_db, tmp_path, FakeRunner())

    second = _export(export_mod, pf_db, tmp_path, FakeRunner(), overwrite=True)
    assert second["written"], second


def test_two_lemmas_in_the_same_out_dir_do_not_clobber_each_other(pf_db, pf_pkg, tmp_path):
    store, export_mod = _modules(pf_pkg)
    _project_with_dependency(store, pf_db, tmp_path)

    root = _export(export_mod, pf_db, tmp_path, FakeRunner())
    sub = _export(export_mod, pf_db, tmp_path, FakeRunner(), lemma="divides_sum")

    assert root["written"] and sub["written"]
    assert (_bundle(tmp_path, "dvd_add_closure") / "PR_DESCRIPTION.md").exists()
    assert (_bundle(tmp_path, "divides_sum") / "PR_DESCRIPTION.md").exists()
    root_pr = (_bundle(tmp_path, "dvd_add_closure") / "PR_DESCRIPTION.md").read_text(encoding="utf-8")
    assert "`dvd_add_closure`" in root_pr


def test_provenance_keeps_every_attempt_beyond_the_detail_page(pf_db, pf_pkg, tmp_path):
    store, export_mod = _modules(pf_pkg)
    _project(store, pf_db, tmp_path, verified=False)
    for index in range(60):
        store.record_attempt(
            project_id="p1",
            lemma_ref="dvd_add_closure",
            strategy=f"s{index}",
            outcome="failed",
            model="deepseek/deepseek-v4.1",
            db_path=pf_db,
        )
    ws = tmp_path / "ws"
    _finish_accepted(store, pf_db, ws)

    result = _export(export_mod, pf_db, tmp_path, FakeRunner())

    assert result["written"], result
    record = _read_json(_bundle(tmp_path) / "dvd_add_closure.provenance.json")
    assert record["attempts"]["total"] == 61
    body = (_bundle(tmp_path) / "PR_DESCRIPTION.md").read_text(encoding="utf-8")
    assert "| 61 |" in body


def test_export_flags_missing_model_attribution(pf_db, pf_pkg, tmp_path):
    store, export_mod = _modules(pf_pkg)
    ws = _project(store, pf_db, tmp_path, verified=False)
    store.record_attempt(
        project_id="p1",
        lemma_ref="dvd_add_closure",
        strategy="direct",
        outcome="proved",
        model="",
        db_path=pf_db,
    )
    _finish_accepted(store, pf_db, ws)

    result = _export(export_mod, pf_db, tmp_path, FakeRunner())

    assert result["written"], result
    assert any("no recorded model" in item for item in result["warnings"])
    body = (_bundle(tmp_path) / "PR_DESCRIPTION.md").read_text(encoding="utf-8")
    assert "unattributed" in body


def test_tool_spec_exposes_the_export_and_writes_the_bundle(pf_db, pf_pkg, tmp_path, monkeypatch):
    store, export_mod = _modules(pf_pkg)
    ws = _project(store, pf_db, tmp_path)
    runner = FakeRunner()
    monkeypatch.setattr(export_mod, "LeanRunner", lambda *_args, **_kwargs: runner)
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
                "out_dir": "exports",
                "docstring": DEFAULT_DOCSTRING,
                "author": "Test Author",
                "imports": "Mathlib",
            }
        )
    )

    assert payload["written"] is True, payload
    bundle = ws / "exports" / "dvd_add_closure"
    assert (bundle / "dvd_add_closure.lean").exists()
    assert (bundle / "PR_DESCRIPTION.md").exists()
    text = (bundle / "dvd_add_closure.lean").read_text(encoding="utf-8")
    assert "import Mathlib" in text
    assert "import M\n" not in text


def test_export_tool_handler_tolerates_dispatcher_metadata(pf_db, pf_pkg, tmp_path, monkeypatch):
    store, export_mod = _modules(pf_pkg)
    ws = _project(store, pf_db, tmp_path)
    monkeypatch.setattr(export_mod, "LeanRunner", lambda *_args, **_kwargs: FakeRunner())
    tools = importlib.import_module(f"{pf_pkg}.pf_tools")
    specs = {name: handler for name, _, handler in tools.TOOL_SPECS}

    payload = json.loads(
        specs["proof_export_mathlib"](
            {
                "project_id": "p1",
                "lemma": "dvd_add_closure",
                "out_dir": "via-dispatch",
                "docstring": DEFAULT_DOCSTRING,
                "author": "Test Author",
            },
            task_id="worker-7",
            request_id="r1",
        )
    )

    assert payload["written"] is True, payload
    assert (ws / "via-dispatch" / "dvd_add_closure" / "dvd_add_closure.lean").exists()


def test_export_tool_confines_out_dir_to_the_project_workspace(pf_db, pf_pkg, tmp_path, monkeypatch):
    store, export_mod = _modules(pf_pkg)
    _project(store, pf_db, tmp_path)
    monkeypatch.setattr(export_mod, "LeanRunner", lambda *_args, **_kwargs: FakeRunner())
    tools = importlib.import_module(f"{pf_pkg}.pf_tools")
    specs = {name: handler for name, _, handler in tools.TOOL_SPECS}
    handler = specs["proof_export_mathlib"]

    outside = json.loads(
        handler(
            {
                "project_id": "p1",
                "lemma": "dvd_add_closure",
                "out_dir": str(tmp_path / "elsewhere"),
                "docstring": DEFAULT_DOCSTRING,
                "author": "Test Author",
            }
        )
    )
    assert "error" in outside
    assert "must stay inside the project workspace" in outside["error"]
    assert not (tmp_path / "elsewhere").exists()

    traversal = json.loads(
        handler(
            {
                "project_id": "p1",
                "lemma": "dvd_add_closure",
                "out_dir": "../escape",
                "docstring": DEFAULT_DOCSTRING,
                "author": "Test Author",
            }
        )
    )
    assert "error" in traversal
    assert not (tmp_path / "escape").exists()


def test_export_tool_reports_blockers_instead_of_writing(pf_db, pf_pkg, tmp_path, monkeypatch):
    """A refused export still answers the caller, with every blocker and no files on disk."""
    store, export_mod = _modules(pf_pkg)
    ws = _project(store, pf_db, tmp_path)
    monkeypatch.setattr(export_mod, "LeanRunner", lambda *_args, **_kwargs: FakeRunner())
    tools = importlib.import_module(f"{pf_pkg}.pf_tools")
    specs = {name: handler for name, _, handler in tools.TOOL_SPECS}

    payload = json.loads(
        specs["proof_export_mathlib"](
            {
                "project_id": "p1",
                "lemma": "dvd_add_closure",
                "out_dir": "refused",
                "docstring": "",
                "author": "Test Author",
            }
        )
    )

    assert payload["written"] is False
    assert any("docstring is required" in item for item in payload["blockers"])
    assert not (ws / "refused").exists()


def test_plugin_manifest_declares_every_registered_tool(pf_db, pf_pkg):
    import yaml

    tools = importlib.import_module(f"{pf_pkg}.pf_tools")
    manifest = yaml.safe_load((Path(__file__).resolve().parent.parent / "plugin.yaml").read_text(encoding="utf-8"))
    declared = set(manifest.get("provides_tools") or [])
    registered = {name for name, _schema, _handler in tools.TOOL_SPECS}
    assert registered <= declared, sorted(registered - declared)


def test_submit_lemma_records_the_model_on_success_and_failure(pf_db, pf_pkg):
    store, _ = _modules(pf_pkg)
    lean_project = importlib.import_module(f"{pf_pkg}.lean_project")
    tmp_path = Path(pf_db).parent / "ws-submit"
    _write_files(tmp_path, {"src/Main.lean": "import Mathlib\ntheorem demo_thm : True := trivial\n"})
    store.create_project(
        project_id="p1",
        title="Model attribution",
        description="",
        workspace_path=str(tmp_path),
        runner_mode="local",
        wsl_distro="Ubuntu",
        challenge_sha256=CHALLENGE_SHA,
        theorem_names=["demo_thm"],
        root_lemmas=[{"name": "demo_thm", "module_path": "src/Main.lean", "statement": "theorem demo_thm : True"}],
        db_path=pf_db,
    )

    class SubmitRunner:
        mode = "local"
        config = types.SimpleNamespace(default_timeout_seconds=10)

        def path_exists(self, p):
            return Path(p).exists()

        def read_text(self, p):
            return Path(p).read_text(encoding="utf-8")

        def write_text(self, p, text):
            Path(p).parent.mkdir(parents=True, exist_ok=True)
            Path(p).write_text(text, encoding="utf-8")

        def file_sha256(self, p):
            return _sha_file(Path(p))

        def run_bash(self, script, *, args=None, cwd=None, stdin_text=None, timeout=10):
            if "lake build" in script:
                return (0, "built", "")
            if "lake env lean --stdin" in script:
                return (0, "'demo_thm' does not depend on any axioms\n", "")
            return (0, "", "")

    code = "import Mathlib\ntheorem demo_thm : True := trivial\n"
    res = lean_project.submit_lemma(
        project_id="p1",
        lemma_ref="demo_thm",
        code=code,
        model="deepseek/deepseek-v4.1",
        runner=SubmitRunner(),
        db_path=pf_db,
    )
    assert res["accepted"] is True, res
    lemma = store.resolve_lemma("p1", "demo_thm", db_path=pf_db)
    detail = store.get_lemma_detail(lemma["id"], db_path=pf_db)
    assert detail["attempts"][0]["model"] == "deepseek/deepseek-v4.1"

    failing_runner = SubmitRunner()
    failing_runner.run_bash = lambda script, **kwargs: (1, "", "type mismatch") if "lake build" in script else (0, "", "")
    failed = lean_project.submit_lemma(
        project_id="p1",
        lemma_ref="demo_thm",
        code="import Mathlib\ntheorem demo_thm : True := broken\n",
        model="qwen/qwen4-35b",
        runner=failing_runner,
        db_path=pf_db,
    )
    assert failed["accepted"] is False
    detail = store.get_lemma_detail(lemma["id"], db_path=pf_db)
    assert detail["attempts"][0]["model"] == "qwen/qwen4-35b"


def test_submit_lemma_tool_handler_forwards_model(pf_db, pf_pkg, monkeypatch):
    tools = importlib.import_module(f"{pf_pkg}.pf_tools")
    captured: dict = {}

    def fake_submit(**kwargs):
        captured.update(kwargs)
        return {"accepted": True}

    monkeypatch.setattr(tools, "submit_lemma", fake_submit)
    payload = json.loads(
        tools._handle_submit_lemma(
            {"project_id": "p1", "lemma": "demo_thm", "code": "theorem demo_thm : True := trivial", "model": "deepseek/deepseek-v4.1"}
        )
    )
    assert payload["accepted"] is True
    assert captured["model"] == "deepseek/deepseek-v4.1"


def test_export_bundle_uses_runner_write_text_with_posix_paths(pf_db, pf_pkg, tmp_path):
    store, export_mod = _modules(pf_pkg)
    _project(store, pf_db, tmp_path)

    class RecordingWslRunner(FakeRunner):
        mode = "wsl"

        def __init__(self):
            super().__init__()
            self.written: dict[str, str] = {}

        def write_text(self, path, text):
            self.written[path] = text
            super().write_text(path, text)

    runner = RecordingWslRunner()
    result = _export(export_mod, pf_db, tmp_path, runner)

    assert result["written"], result
    expected_dir = f"{tmp_path / 'out'}/dvd_add_closure"
    assert result["bundle_dir"] == expected_dir
    assert set(runner.written) == {
        f"{expected_dir}/dvd_add_closure.lean",
        f"{expected_dir}/dvd_add_closure.provenance.json",
        f"{expected_dir}/PR_DESCRIPTION.md",
    }
    lean_path = Path(result["files"]["lean"])
    assert lean_path.read_bytes() == runner.written[str(lean_path)].encode("utf-8")
    assert _read_json(Path(result["files"]["provenance"]))["export"]["lean_sha256"] == hashlib.sha256(
        lean_path.read_bytes()
    ).hexdigest()


def test_confine_export_dir_handles_windows_and_wsl_workspace_paths(pf_pkg):
    tools = importlib.import_module(f"{pf_pkg}.pf_tools")
    windows = {"workspace_path": r"C:\Users\Hasan\proof-finder-workspaces\proj"}
    assert (
        tools._confine_export_dir(windows, "exports")
        == "C:/Users/Hasan/proof-finder-workspaces/proj/exports"
    )
    assert (
        tools._confine_export_dir(windows, r"C:\Users\Hasan\proof-finder-workspaces\proj\out")
        == "C:/Users/Hasan/proof-finder-workspaces/proj/out"
    )
    with pytest.raises(ValueError):
        tools._confine_export_dir(windows, r"C:\Users\Hasan\elsewhere")
    wsl = {"workspace_path": "/home/hasan/proof-finder-workspaces/proj"}
    assert (
        tools._confine_export_dir(wsl, "exports")
        == "/home/hasan/proof-finder-workspaces/proj/exports"
    )
    with pytest.raises(ValueError):
        tools._confine_export_dir(wsl, r"C:\escape")
