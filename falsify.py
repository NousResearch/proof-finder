"""Automated Lean 4 counterexample search, vacuity auditing, and triviality probing.

Runs entirely in memory inside the warm Lean LSP server (zero disk writes) by appending an
isolated ``Lean.Elab.Command`` / ``MetaM`` probe block to an ephemeral scratch URI. For every
target theorem ``T``, the probe checks (in short-circuit order):

1. **Vacuity** (when ``T`` has binders and its body is not ``False``): tries fast kernel tactics
   on ``∀ binders, H₁ → ... → Hₖ → False`` to catch contradictory hypotheses or empty domains
   (``Fin 0``, ``Empty``) before wasting proof rounds.
2. **Kernel refutation**: tries fast kernel tactics on ``¬ T``.
3. **Triviality**: tries fast kernel tactics on ``T`` to catch accidental tautologies in
   ``Challenge.lean`` (e.g. ``ℕ`` truncated subtraction) or 1-line blueprint stubs.
4. **Property-based counterexample search (`plausible`)** using Mathlib's bundled ``Plausible``
   package: finds shrunk concrete counterexamples (carrying an internal Lean proof of ``¬ T``,
   so zero false positives), flags ``Gave up`` preconditions as suspected vacuity, and when the
   conclusion itself is undecidable (e.g. ``∃ p, Nat.Prime p ∧ ...``), runs ``plausible`` on the
   vacuity dual ``∀ binders, H₁ → ... → Hₖ → False`` — a counterexample to the dual is a concrete
   **satisfiability witness** proving the hypotheses are non-vacuous.
"""

from __future__ import annotations

import json
import logging
import re
import time
import uuid
from dataclasses import dataclass, replace
from typing import Any, Optional

from .lean_lsp import get_lsp_pool
from .lean_project import _SAFE_LEAN_IDENT_RE, _validate_src_rel_path, parse_theorems_from_challenge
from .runner import LeanRunner, load_runner_config

logger = logging.getLogger(__name__)

_PROBE_PREFIX = "__PF_FALSIFY__:"
_MAX_THEOREMS_PER_FILE = 40
_MAX_BLUEPRINT_MODULES = 25

BLOCKING_STATUSES = frozenset({"vacuous", "refuted", "counterexample"})
FINDING_STATUSES = frozenset({"vacuous", "refuted", "counterexample", "trivial", "suspect_vacuous"})

_IMPORT_LINE_RE = re.compile(
    r"^\s*(?:(?:public|meta|private)\s+)*import\s+([A-Za-z_][A-Za-z0-9_'.]*)\b"
)
_PLAUSIBLE_MISSING_RE = re.compile(
    r"(?:unknown module prefix|object file .* does not exist|unknown package).*Plausible"
    r"|Plausible.*(?:unknown module prefix|does not exist)",
    re.IGNORECASE,
)
_GAVE_UP_RE = re.compile(r"Gave up after failing to generate values.*?(\d+)\s+times", re.IGNORECASE | re.DOTALL)
_SHRINKS_RE = re.compile(r"\((\d+)\s+shrinks?\)")
_BINDING_LINE_RE = re.compile(r"^([A-Za-z_][A-Za-z0-9_'.]*)\s*:=\s*(.+)$")


def _clamp_int(value: Any, default: int, lo: int, hi: int) -> int:
    if value is None or str(value).strip() == "":
        return default
    try:
        return max(lo, min(hi, int(value)))
    except (TypeError, ValueError):
        return default


@dataclass(frozen=True)
class FalsifyConfig:
    """Configuration for a single ``lean_falsify`` probe run."""

    num_instances: int = 100
    max_size: int = 100
    num_retries: int = 10
    seed: Optional[int] = None
    check_vacuity: bool = True
    check_trivial: bool = True
    use_plausible: bool = True
    tactic_heartbeats: int = 50000

    @classmethod
    def from_args(cls, args: Optional[dict[str, Any]] = None) -> "FalsifyConfig":
        raw = args or {}
        raw_seed = raw.get("seed")
        seed: Optional[int] = None
        if raw_seed is not None and str(raw_seed).strip() != "":
            seed = max(0, int(raw_seed))
        return cls(
            num_instances=_clamp_int(raw.get("num_instances"), 100, 1, 1000),
            max_size=_clamp_int(raw.get("max_size"), 100, 1, 1000),
            num_retries=_clamp_int(raw.get("num_retries"), 10, 1, 100),
            seed=seed,
            check_vacuity=bool(raw.get("check_vacuity", True)),
            check_trivial=bool(raw.get("check_trivial", True)),
            use_plausible=bool(raw.get("use_plausible", True)),
            tactic_heartbeats=_clamp_int(raw.get("tactic_heartbeats"), 50000, 5000, 200000),
        )


def _insert_imports(source: str, extra_imports: list[str]) -> tuple[str, int]:
    """Insert missing Lean ``import`` lines into the file header without breaking comments or ``module``.

    Returns ``(updated_source, added_line_count)`` with normalized ``\\n`` line endings.
    """
    norm = (source or "").replace("\r\n", "\n").replace("\r", "\n")
    lines = norm.split("\n")
    existing_modules: set[str] = set()
    insert_at = 0
    block_depth = 0

    for idx, line in enumerate(lines):
        stripped = line.strip()
        if block_depth > 0:
            block_depth += line.count("/-") - line.count("-/")
            if block_depth < 0:
                block_depth = 0
            insert_at = idx + 1
            continue
        if not stripped or stripped.startswith("--"):
            insert_at = idx + 1
            continue
        if stripped.startswith("/-") and not stripped.startswith("/-!"):
            delta = line.count("/-") - line.count("-/")
            if delta <= 0 and line.rsplit("-/", 1)[-1].strip():
                break
            block_depth = max(0, block_depth + delta)
            insert_at = idx + 1
            continue
        if stripped in ("prelude", "module"):
            insert_at = idx + 1
            continue
        m = _IMPORT_LINE_RE.match(line)
        if m:
            existing_modules.add(m.group(1))
            insert_at = idx + 1
            continue
        break

    to_add: list[str] = []
    for mod in extra_imports:
        clean = mod.strip()
        if not clean or clean in existing_modules:
            continue
        existing_modules.add(clean)
        to_add.append(f"import {clean}")

    if not to_add:
        return norm, 0

    updated = lines[:insert_at] + to_add + lines[insert_at:]
    return "\n".join(updated), len(to_add)


def _plausible_config_literal(config: FalsifyConfig) -> str:
    fields = [
        f"numInst := {int(config.num_instances)}",
        f"maxSize := {int(config.max_size)}",
        f"numRetries := {int(config.num_retries)}",
    ]
    if config.seed is not None:
        fields.append(f"randomSeed := some {int(config.seed)}")
    return "{ " + ", ".join(fields) + " }"


def _lean_string_literal(value: str) -> str:
    return json.dumps(value, ensure_ascii=False)


def build_probe_source(
    code: str,
    theorem_names: list[str],
    config: Optional[FalsifyConfig] = None,
) -> tuple[str, int]:
    """Build an in-memory Lean 4 file that elaborates ``code`` and runs isolated sanity probes.

    Returns ``(probe_source, added_import_lines)``.
    """
    cfg = config or FalsifyConfig()
    clean_names: list[str] = []
    seen: set[str] = set()
    for raw_name in theorem_names:
        name = str(raw_name or "").strip().removeprefix("_root_.")
        if not name or name in seen:
            continue
        if not _SAFE_LEAN_IDENT_RE.fullmatch(name):
            raise ValueError(f"Unsafe Lean theorem identifier: {raw_name!r}")
        seen.add(name)
        clean_names.append(name)
        if len(clean_names) >= _MAX_THEOREMS_PER_FILE:
            break
    if not clean_names:
        raise ValueError("No valid theorem names supplied for lean_falsify.")

    extra_imports = ["Lean"]
    if cfg.use_plausible:
        extra_imports.append("Plausible")
    base_src, added_lines = _insert_imports(code, extra_imports)

    names_lean = "[" + ", ".join(_lean_string_literal(n) for n in clean_names) + "]"
    plausible_cfg_lean = _lean_string_literal(_plausible_config_literal(cfg))
    check_vac_lean = "true" if cfg.check_vacuity else "false"
    check_triv_lean = "true" if cfg.check_trivial else "false"
    use_plausible_lean = "true" if cfg.use_plausible else "false"
    hb_lean = str(int(cfg.tactic_heartbeats))

    probe_block = f"""
section __ProofFinderFalsifyProbe
open _root_.Lean _root_.Lean.Elab _root_.Lean.Elab.Command _root_.Lean.Meta _root_.Lean.Elab.Tactic

private def __pfNameOfString (s : _root_.String) : Name :=
  (s.splitOn ".").foldl Name.mkStr Name.anonymous

private def __pfTryTactics (goalType : Expr) (tactics : _root_.List _root_.String) : TermElabM (_root_.Option _root_.String) := do
  let env ← getEnv
  for tacStr in tactics do
    match Parser.runParserCategory env `tactic s!"({{tacStr}})" with
    | .error _ => pure ()
    | .ok stx =>
      let savedState ← saveState
      let savedLog ← Core.getMessageLog
      try
        Core.resetMessageLog
        let mvar ← mkFreshExprMVar (some goalType)
        let remaining ← withOptions (fun opts => _root_.Lean.maxHeartbeats.set opts {hb_lean}) do
          Core.withCurrHeartbeats do
            Term.withoutErrToSorry do
              Tactic.run mvar.mvarId! (Tactic.evalTactic stx)
        if remaining.isEmpty then
          let pf ← instantiateMVars mvar
          if !pf.hasSorry && !pf.hasExprMVar then
            let log ← Core.getMessageLog
            if !log.hasErrors then
              Core.setMessageLog savedLog
              savedState.restore
              return some tacStr
        Core.setMessageLog savedLog
        savedState.restore
      catch _ =>
        Core.setMessageLog savedLog
        savedState.restore
  return none

private def __pfRunPlausible (goalType : Expr) (cfgStr : _root_.String) : TermElabM Json := do
  let env ← getEnv
  let tacStr := s!"plausible (config := {{cfgStr}})"
  match Parser.runParserCategory env `tactic tacStr with
  | .error err =>
    return Json.mkObj [("status", "unavailable"), ("message", toJson err)]
  | .ok stx =>
    let savedState ← saveState
    let savedLog ← Core.getMessageLog
    try
      Core.resetMessageLog
      let mvar ← mkFreshExprMVar (some goalType)
      let mut errMsg : _root_.Option _root_.String := none
      try
        let _ ← Core.withCurrHeartbeats do
          Term.withoutErrToSorry do
            Tactic.run mvar.mvarId! (Tactic.evalTactic stx)
      catch e =>
        errMsg := some (← e.toMessageData.toString)
      let log ← Core.getMessageLog
      let mut infos : _root_.List _root_.String := []
      let mut warns : _root_.List _root_.String := []
      let mut errs : _root_.List _root_.String := []
      for msg in log.toList do
        let txt ← msg.toString
        match msg.severity with
        | .error => errs := errs ++ [txt]
        | .warning => warns := warns ++ [txt]
        | .information => infos := infos ++ [txt]
      Core.setMessageLog savedLog
      savedState.restore
      return Json.mkObj [
        ("status", "ran"),
        ("error", match errMsg with | some s => toJson s | none => Json.null),
        ("errors", toJson errs),
        ("warnings", toJson warns),
        ("infos", toJson infos)
      ]
    catch e =>
      let msg ← e.toMessageData.toString
      Core.setMessageLog savedLog
      savedState.restore
      return Json.mkObj [("status", "error"), ("error", toJson msg)]

private def __pfPlausibleWasUntestable (res : Json) : _root_.Bool :=
  match res.getObjValAs? _root_.String "error" with
  | .ok s => (s.splitOn "testable").length > 1 || (s.splitOn "Testable").length > 1
  | .error _ => false

private def __pfRunOne
    (declStr : _root_.String)
    (cfgStr : _root_.String)
    (checkVac checkTriv usePlausible : _root_.Bool) : CommandElabM _root_.Unit := do
  let env ← getEnv
  let declName := __pfNameOfString declStr
  let some ci := env.find? declName | do
    logInfo s!"{_PROBE_PREFIX}{{Json.compress (Json.mkObj [("name", toJson declStr), ("not_found", toJson true)])}}"
    return
  let resJson ← liftTermElabM do
    Term.withLevelNames ci.levelParams do
      let ty := ci.type
      let propCheck ← isProp ty
      if !propCheck then
        return Json.mkObj [("name", toJson declStr), ("is_prop", toJson false)]
      let ty0 := ci.instantiateTypeLevelParams (ci.levelParams.map fun _ => Level.zero)
      let (vacTactic, hasBinders, bodyIsFalse) ← forallTelescope ty fun xs body => do
        let isF := body.isConstOf ``_root_.False
        if !checkVac || xs.isEmpty || isF then
          return (none, !xs.isEmpty, isF)
        let vacTy ← mkForallFVars xs (mkConst ``_root_.False)
        let tac ← __pfTryTactics vacTy [
          "intros; contradiction",
          "intros; exact (by assumption : Fin 0).elim0",
          "intros; exact (by assumption : Empty).elim",
          "intros; exact (by assumption : PEmpty).elim",
          "intros; omega",
          "intros; decide",
          "intros; linarith",
          "intros; tauto",
          "intros; simp_all"
        ]
        return (tac, true, false)
      let mut refTactic : _root_.Option _root_.String := none
      if vacTactic.isNone then
        let negTy := mkApp (mkConst ``_root_.Not) ty
        refTactic ← __pfTryTactics negTy [
          "decide",
          "omega",
          "norm_num",
          "simp"
        ]
      let mut trivTactic : _root_.Option _root_.String := none
      if checkTriv && vacTactic.isNone && refTactic.isNone then
        trivTactic ← __pfTryTactics ty [
          "intros; rfl",
          "intros; trivial",
          "intros; decide",
          "intros; omega",
          "intros; norm_num",
          "intros; linarith",
          "intros; tauto",
          "intros; simp"
        ]
      let mut plausibleRes := Json.null
      let mut vacPlausible := Json.null
      if usePlausible && vacTactic.isNone && refTactic.isNone && trivTactic.isNone then
        plausibleRes ← __pfRunPlausible ty0 cfgStr
        if checkVac && hasBinders && !bodyIsFalse && __pfPlausibleWasUntestable plausibleRes then
          let vacTy0 ← forallTelescope ty0 fun xs0 _ => mkForallFVars xs0 (mkConst ``_root_.False)
          vacPlausible ← __pfRunPlausible vacTy0 cfgStr
      return Json.mkObj [
        ("name", toJson declStr),
        ("is_prop", toJson true),
        ("has_binders", toJson hasBinders),
        ("body_is_false", toJson bodyIsFalse),
        ("vacuous_tactic", match vacTactic with | some t => toJson t | none => Json.null),
        ("refuted_tactic", match refTactic with | some t => toJson t | none => Json.null),
        ("trivial_tactic", match trivTactic with | some t => toJson t | none => Json.null),
        ("plausible", plausibleRes),
        ("vacuity_plausible", vacPlausible)
      ]
  logInfo s!"{_PROBE_PREFIX}{{Json.compress resJson}}"

#eval show CommandElabM _root_.Unit from do
  for n in {names_lean} do
    __pfRunOne n {plausible_cfg_lean} {check_vac_lean} {check_triv_lean} {use_plausible_lean}
end __ProofFinderFalsifyProbe
"""
    return base_src.rstrip("\n") + "\n" + probe_block, added_lines


def _extract_counterexample_block(text: str) -> tuple[dict[str, str], list[str], Optional[int]]:
    """Parse Lean ``Plausible.Testable.formatFailure`` text into bindings, issues, and shrink count."""
    bindings: dict[str, str] = {}
    issues: list[str] = []
    shrinks: Optional[int] = None
    for raw_line in (text or "").splitlines():
        line = raw_line.strip()
        if not line:
            continue
        if set(line) <= {"=", "-"} and len(line) >= 3:
            continue
        if line in ("Found a counter-example!", "Found problems!"):
            continue
        sm = _SHRINKS_RE.search(line)
        if sm:
            shrinks = int(sm.group(1))
            continue
        if line.lower().startswith("issue:"):
            issues.append(line.split(":", 1)[1].strip())
            continue
        bm = _BINDING_LINE_RE.match(line)
        if bm:
            bindings[bm.group(1)] = bm.group(2).strip()
    return bindings, issues, shrinks


def parse_plausible_payload(raw: Any) -> dict[str, Any]:
    """Normalize the raw JSON emitted by ``__pfRunPlausible`` into a typed outcome dict."""
    if not isinstance(raw, dict):
        return {"outcome": "skipped"}
    status = str(raw.get("status") or "")
    if status == "unavailable":
        return {"outcome": "unavailable", "reason": str(raw.get("message") or "plausible tactic unavailable")}

    err_parts = [str(raw.get("error") or "").strip()]
    err_parts.extend(str(e).strip() for e in (raw.get("errors") or []) if str(e).strip())
    warn_parts = [str(w).strip() for w in (raw.get("warnings") or []) if str(w).strip()]
    info_parts = [str(i).strip() for i in (raw.get("infos") or []) if str(i).strip()]
    all_err = "\n".join(p for p in err_parts if p)
    all_warn = "\n".join(warn_parts)
    all_info = "\n".join(info_parts)

    if "Found a counter-example!" in all_err or "Found problems!" in all_err:
        bindings, issues, shrinks = _extract_counterexample_block(all_err)
        out: dict[str, Any] = {
            "outcome": "counterexample",
            "bindings": bindings,
            "raw": all_err[:1200],
        }
        if issues:
            out["issues"] = issues
        if shrinks is not None:
            out["shrinks"] = shrinks
        return out

    gm = _GAVE_UP_RE.search(all_warn) or _GAVE_UP_RE.search(all_err)
    if gm:
        return {
            "outcome": "gave_up",
            "gave_up_count": int(gm.group(1)),
            "raw": (all_warn or all_err)[:600],
        }

    if "Unable to find a counter-example" in all_info:
        return {"outcome": "no_counterexample"}

    if all_err and ("testable" in all_err.lower() or "sampleable" in all_err.lower()):
        first_line = all_err.splitlines()[0].strip() if all_err.splitlines() else all_err
        return {"outcome": "untestable", "reason": first_line[:300]}

    if all_err:
        return {"outcome": "error", "reason": all_err[:400]}

    return {"outcome": "error", "reason": "plausible returned no diagnostic"}


def classify_theorem_result(raw_item: dict[str, Any]) -> dict[str, Any]:
    """Classify one theorem's raw probe JSON into a concise, actionable audit record."""
    name = str(raw_item.get("name") or "")
    if raw_item.get("not_found"):
        return {"name": name, "status": "not_found", "detail": "Declaration not found in elaborated environment."}
    if raw_item.get("is_prop") is False:
        return {"name": name, "status": "not_prop", "detail": "Declaration is not a Prop theorem."}

    vac_tac = raw_item.get("vacuous_tactic")
    if vac_tac:
        return {
            "name": name,
            "status": "vacuous",
            "tactic": str(vac_tac),
            "hypotheses_satisfiable": False,
            "detail": f"Hypotheses/domain imply False (proved by `{vac_tac}`).",
        }

    ref_tac = raw_item.get("refuted_tactic")
    if ref_tac:
        return {
            "name": name,
            "status": "refuted",
            "tactic": str(ref_tac),
            "detail": f"Negation proved directly by Lean kernel (`{ref_tac}`).",
        }

    triv_tac = raw_item.get("trivial_tactic")
    if triv_tac:
        return {
            "name": name,
            "status": "trivial",
            "tactic": str(triv_tac),
            "detail": f"Theorem closes immediately without non-trivial proof (`{triv_tac}`).",
        }

    pl = parse_plausible_payload(raw_item.get("plausible"))
    outcome = pl.get("outcome")
    if outcome == "counterexample":
        rec: dict[str, Any] = {
            "name": name,
            "status": "counterexample",
            "counterexample": pl.get("bindings") or {},
            "hypotheses_satisfiable": True,
        }
        if pl.get("shrinks") is not None:
            rec["shrinks"] = pl["shrinks"]
        if pl.get("issues"):
            rec["issues"] = pl["issues"]
        rec["detail"] = _format_bindings_detail("Plausible found a counterexample", rec["counterexample"])
        return rec

    if outcome == "no_counterexample":
        return {
            "name": name,
            "status": "plausible",
            "hypotheses_satisfiable": True,
            "detail": "Plausible tested valid instances with no counterexample found.",
        }

    if outcome == "gave_up":
        n = int(pl.get("gave_up_count") or 0)
        return {
            "name": name,
            "status": "suspect_vacuous",
            "gave_up_count": n,
            "hypotheses_satisfiable": False,
            "detail": f"Plausible gave up after failing to satisfy preconditions {n} times (suspected vacuity).",
        }

    # Conclusion was untestable or plausible unavailable: check duality witness probe on `H -> False`.
    vp = parse_plausible_payload(raw_item.get("vacuity_plausible"))
    vp_outcome = vp.get("outcome")
    if vp_outcome == "gave_up":
        n = int(vp.get("gave_up_count") or 0)
        return {
            "name": name,
            "status": "suspect_vacuous",
            "gave_up_count": n,
            "hypotheses_satisfiable": False,
            "detail": (
                f"Conclusion is untestable, and Plausible failed to satisfy hypotheses {n} times "
                "(suspected vacuity)."
            ),
        }

    rec = {
        "name": name,
        "status": "untestable",
        "reason": str(pl.get("reason") or "no decidable/sampleable Plausible instance"),
    }
    if vp_outcome == "counterexample":
        # A counterexample to `H1 -> ... -> Hk -> False` is a verified satisfiability witness!
        witness = vp.get("bindings") or {}
        rec["hypotheses_satisfiable"] = True
        rec["hypothesis_witness"] = witness
        rec["detail"] = _format_bindings_detail(
            "Conclusion untestable by Plausible, but hypotheses verified satisfiable",
            witness,
        )
    else:
        rec["hypotheses_satisfiable"] = None
        rec["detail"] = f"No kernel vacuity/refutation/triviality found; Plausible: {rec['reason']}."
    return rec


def _format_bindings_detail(prefix: str, bindings: dict[str, str]) -> str:
    if not bindings:
        return f"{prefix}."
    parts = [f"{k} := {v}" for k, v in list(bindings.items())[:6]]
    return f"{prefix} ({', '.join(parts)})."


def format_audit_summary(audit: dict[str, Any]) -> str:
    """Render a compact 1-line summary suitable for tool results and Phase 0 draft cards."""
    if not audit.get("compiles", True):
        return "Auto-audit: source failed to compile."
    results = audit.get("results") or []
    if not results:
        return "Auto-audit: no theorems audited."

    parts: list[str] = []
    for r in results:
        st = str(r.get("status") or "unknown")
        nm = str(r.get("name") or "?")
        if st == "counterexample":
            ce = r.get("counterexample") or {}
            witness = ", ".join(f"{k}:={v}" for k, v in list(ce.items())[:3])
            parts.append(f"COUNTEREXAMPLE {nm}({witness})" if witness else f"COUNTEREXAMPLE {nm}")
        elif st == "refuted":
            parts.append(f"REFUTED {nm} ({r.get('tactic', '')})")
        elif st == "vacuous":
            parts.append(f"VACUOUS {nm} ({r.get('tactic', '')})")
        elif st == "suspect_vacuous":
            parts.append(f"SUSPECT_VACUOUS {nm}")
        elif st == "trivial":
            parts.append(f"TRIVIAL {nm} ({r.get('tactic', '')})")
        elif st == "plausible":
            parts.append(f"plausible {nm}")
        elif st == "untestable":
            wit = r.get("hypothesis_witness") or {}
            if wit:
                w_str = ", ".join(f"{k}:={v}" for k, v in list(wit.items())[:2])
                parts.append(f"non-vacuous {nm}({w_str})")
            else:
                parts.append(f"untestable {nm}")
        else:
            parts.append(f"{st} {nm}")
    return "Auto-audit: " + "; ".join(parts[:6]) + (" …" if len(parts) > 6 else "")


def parse_probe_diagnostics(
    diagnostics: list[dict[str, Any]],
    *,
    expected_names: list[str],
    added_import_lines: int,
    user_line_count: int,
) -> dict[str, Any]:
    """Parse ``LeanLspSession.check_code`` diagnostics from a probe run into structured results."""
    raw_items: dict[str, dict[str, Any]] = {}
    user_errors: list[dict[str, Any]] = []
    plausible_import_missing = False
    max_user_line = user_line_count + added_import_lines

    for diag in diagnostics or []:
        msg = str(diag.get("message") or "")
        sev = int(diag.get("severity") or 1)
        line = int(diag.get("line") or 1)

        if _PROBE_PREFIX in msg:
            for mline in msg.splitlines():
                idx = mline.find(_PROBE_PREFIX)
                if idx == -1:
                    continue
                payload_txt = mline[idx + len(_PROBE_PREFIX) :].strip()
                try:
                    parsed = json.loads(payload_txt)
                    if isinstance(parsed, dict) and parsed.get("name"):
                        raw_items[str(parsed["name"])] = parsed
                except ValueError:
                    logger.debug("Malformed falsify probe JSON: %r", payload_txt[:200])
            continue

        if sev == 1:
            if _PLAUSIBLE_MISSING_RE.search(msg):
                plausible_import_missing = True
            elif line <= max_user_line:
                adj = dict(diag)
                adj["line"] = max(1, line - added_import_lines)
                if "end_line" in adj:
                    adj["end_line"] = max(adj["line"], int(adj["end_line"]) - added_import_lines)
                user_errors.append(adj)

    ordered_results: list[dict[str, Any]] = []
    plausible_available = False
    for name in expected_names:
        clean = name.strip().removeprefix("_root_.")
        raw = raw_items.get(clean)
        if raw is None:
            ordered_results.append(
                {
                    "name": clean,
                    "status": "not_found",
                    "detail": "Probe produced no output for declaration (earlier compile error or timeout).",
                }
            )
            continue
        for key in ("plausible", "vacuity_plausible"):
            sub = raw.get(key)
            if isinstance(sub, dict) and sub.get("status") == "ran":
                plausible_available = True
        ordered_results.append(classify_theorem_result(raw))

    blocking = [r for r in ordered_results if r["status"] in BLOCKING_STATUSES]
    findings = [r for r in ordered_results if r["status"] in FINDING_STATUSES]
    missing = [r for r in ordered_results if r["status"] == "not_found"]
    compiles = len(user_errors) == 0 and not plausible_import_missing

    out = {
        "compiles": compiles,
        "clean": compiles and len(findings) == 0 and len(missing) == 0,
        "blocking_findings": blocking,
        "findings_count": len(findings),
        "plausible_available": plausible_available,
        "plausible_import_missing": plausible_import_missing,
        "results": ordered_results,
        "diagnostics": user_errors[:15],
    }
    out["summary"] = format_audit_summary(out)
    return out


def falsify_code(
    sess: Any,
    code: str,
    *,
    theorem_names: Optional[list[str]] = None,
    config: Optional[FalsifyConfig] = None,
    timeout: float = 90.0,
) -> dict[str, Any]:
    """Run ``lean_falsify`` in memory against a warm ``LeanLspSession`` without modifying disk."""
    cfg = config or FalsifyConfig()
    parsed_thms = parse_theorems_from_challenge(code, theorem_names)
    resolved_names = [t["name"] for t in parsed_thms]
    user_line_count = len((code or "").replace("\r\n", "\n").split("\n"))

    t0 = time.monotonic()
    probe_rel = f"src/Scratch_falsify_{uuid.uuid4().hex[:8]}.lean"
    probe_src, added_lines = build_probe_source(code, resolved_names, cfg)
    chk = sess.check_code(probe_rel, probe_src, timeout=float(timeout), close=True)
    parsed = parse_probe_diagnostics(
        chk.get("diagnostics") or [],
        expected_names=resolved_names,
        added_import_lines=added_lines,
        user_line_count=user_line_count,
    )

    # Graceful fallback for bare Lean workspaces that do not include the `plausible` package:
    # re-run once without `import Plausible` so kernel vacuity/refutation/triviality probes still run.
    if parsed.pop("plausible_import_missing", False) and cfg.use_plausible:
        fallback_cfg = replace(cfg, use_plausible=False)
        probe_src_fb, added_fb = build_probe_source(code, resolved_names, fallback_cfg)
        chk_fb = sess.check_code(probe_rel, probe_src_fb, timeout=float(timeout), close=True)
        parsed = parse_probe_diagnostics(
            chk_fb.get("diagnostics") or [],
            expected_names=resolved_names,
            added_import_lines=added_fb,
            user_line_count=user_line_count,
        )
        parsed.pop("plausible_import_missing", None)
        parsed["plausible_available"] = False

    parsed["elapsed_ms"] = int((time.monotonic() - t0) * 1000)
    return parsed


def falsify_project_modules(
    project: dict[str, Any],
    rel_paths: list[str],
    *,
    runner: Optional[LeanRunner] = None,
    config: Optional[FalsifyConfig] = None,
    timeout_per_module: float = 45.0,
    max_modules: int = _MAX_BLUEPRINT_MODULES,
) -> dict[str, Any]:
    """Batch-audit a list of Lean modules (e.g. blueprint or decomposition stubs) in one warm LSP."""
    r = runner or LeanRunner(load_runner_config())
    ws = project["workspace_path"].rstrip("/")
    sess = get_lsp_pool().get(ws, runner=r)
    cfg = config or FalsifyConfig()

    unique_paths: list[str] = []
    for rp in rel_paths:
        clean = _validate_src_rel_path(rp)
        if clean not in unique_paths:
            unique_paths.append(clean)

    cap = max(1, min(int(max_modules), _MAX_BLUEPRINT_MODULES))
    truncated = len(unique_paths) > cap
    target_paths = unique_paths[:cap]

    t0 = time.monotonic()
    modules_out: list[dict[str, Any]] = []
    all_findings: list[dict[str, Any]] = []
    blocking_findings: list[dict[str, Any]] = []
    trivial_lemmas: list[dict[str, Any]] = []

    for rel in target_paths:
        try:
            src = r.read_text(f"{ws}/{rel}")
            try:
                audit = falsify_code(sess, src, config=cfg, timeout=timeout_per_module)
            except ValueError as exc:
                if "No theorem declarations" in str(exc):
                    # Module has only definitions/imports and no theorem declarations.
                    continue
                raise
        except Exception as exc:
            modules_out.append({"rel_path": rel, "error": str(exc)})
            continue

        modules_out.append(
            {
                "rel_path": rel,
                "compiles": audit["compiles"],
                "clean": audit["clean"],
                "summary": audit["summary"],
                "results": audit["results"],
            }
        )
        for item in audit["results"]:
            tagged = {"rel_path": rel, **item}
            if item["status"] in BLOCKING_STATUSES:
                blocking_findings.append(tagged)
                all_findings.append(tagged)
            elif item["status"] == "suspect_vacuous":
                all_findings.append(tagged)
            elif item["status"] == "trivial":
                trivial_lemmas.append(tagged)

    return {
        "clean": len(all_findings) == 0
        and all("error" not in m and m.get("compiles", True) for m in modules_out),
        "audited_count": len(modules_out),
        "truncated": truncated,
        "blocking_findings": blocking_findings,
        "findings": all_findings,
        "trivial_lemmas": trivial_lemmas,
        "modules": modules_out,
        "elapsed_ms": int((time.monotonic() - t0) * 1000),
    }
