"""Lean 4 workspace initialization, axiom-checked lemma submission, and async lake comparator gate."""

from __future__ import annotations

import base64
import hashlib
import json
import logging
import os
import re
import secrets
import stat
import shutil
import threading
import time
from pathlib import Path
from typing import Any, Optional

from .events import emit_event
from .lean_lsp import get_lsp_pool
from .runner import LeanRunner, load_runner_config
from . import store

logger = logging.getLogger(__name__)

_AXIOMS_BODY = r"'([^\r\n]+)'\s+(?:(does not depend on any axioms)|depends on axioms:\s*\[([^\]]*)\])\s*$"
_AXIOMS_LINE_RE = re.compile(r"^\s*" + _AXIOMS_BODY, re.MULTILINE)
_SAFE_LEAN_IDENT_RE = re.compile(r"^[A-Za-z_][A-Za-z0-9_'.]*$")
# Comparator receipts. A ``lake comparator`` log is: ``Building Challenge`` + build output + ``Exporting #[...]``,
# ``Building Main`` + build output + ``Exporting #[...]``, then only the comparator's own checker output (``Running
# <kernel> kernel on solution``, ``<kernel> kernel accepts the solution``, ..., ``Your solution is okay!``). Anything a
# submission prints while it is built lands before the last export line, so the verdict line and kernel receipts are
# read only from the text after the LAST line starting with ``Exporting #[`` (``_comparator_checker_section``; empty
# unless both export lines are present), anchored at column 0 and capped by the mode the gate launched. Acceptance needs the exit file, exit code 0 AND the verdict
# line in that section; the kernel list is a receipt only, recorded only on accepted rows.
_KERNEL_PATTERNS = [
    ("nanoda", re.compile(r"^nanoda kernel accepts", re.IGNORECASE | re.MULTILINE)),
    ("lean-default", re.compile(r"^Lean default kernel accepts", re.IGNORECASE | re.MULTILINE)),
    (
        "leanchecker-paranoid",
        re.compile(r"^(?:leanchecker-paranoid\b.*accepts|(?:Lean )?paranoid kernel accepts)", re.IGNORECASE | re.MULTILINE),
    ),
    ("lean4lean", re.compile(r"^lean4lean\b.*accepts", re.IGNORECASE | re.MULTILINE)),
    ("con-leche", re.compile(r"^con-leche\b.*accepts", re.IGNORECASE | re.MULTILINE)),
    ("con-ron", re.compile(r"^con-ron\b.*accepts", re.IGNORECASE | re.MULTILINE)),
]
# Real ``lake comparator`` emits two ``Exporting #[`` headers (Challenge, then Main) before checker output begins.
_COMPARATOR_EXPORT_RE = re.compile(r"^Exporting #\[[^\r\n]*(?:\r?\n|$)", re.MULTILINE)
_COMPARATOR_OK_LINE = "Your solution is okay!"
# Kernels each launched comparator mode runs (plain = nanoda + Lean default kernel, ``--paranoid`` = all checkers).
_MODE_KERNELS: dict[str, frozenset[str]] = {
    "plain": frozenset({"nanoda", "lean-default"}),
    "paranoid": frozenset(name for name, _ in _KERNEL_PATTERNS),
}


_WORKSPACE_LOCKS_GUARD = threading.Lock()
_WORKSPACE_LOCKS: dict[str, threading.RLock] = {}


def _workspace_build_lock(ws: str) -> threading.RLock:
    key = ws.rstrip("/")
    with _WORKSPACE_LOCKS_GUARD:
        lk = _WORKSPACE_LOCKS.get(key)
        if lk is None:
            lk = threading.RLock()
            _WORKSPACE_LOCKS[key] = lk
        return lk


# Cross-process build lock budget. The wait for ``.lake/.pf-build.lock`` is bounded separately from the command's own
# run time, and the outer ``run_bash`` timeout covers both, so a busy lock surfaces as ``_LOCK_BUSY_EXIT`` (the BSD
# ``EX_TEMPFAIL``) instead of the runner killing the command first. The lock is taken with ``flock -w`` on fd 9 (no
# util-linux-only ``flock -E``). ``flock(2)`` locks the open file description, so a lock taken inside the
# ``$(...)`` subshell stays held on the parent's fd 9 for the whole child run. Exit 75 means ONLY contention: ``flock``
# exited 1 and printed nothing (its silent timeout). Any other ``flock`` exit code (e.g. ``EX_USAGE`` 64) or any output
# from it is an operational error and exits 1 with ``pf-lock: flock failed``; failing to open the lock file also
# exits 1, and a child's own exit 75 is remapped to 1. ``_LOCKED_RUN_SH`` expects ``$lock_wait`` and the command in
# ``"$@"``; stdin is left untouched.
_LOCK_BUSY_EXIT = 75
_LOCK_WAIT_SECONDS = 60
_LOCKED_RUN_SH = r"""mkdir -p .lake
if command -v flock >/dev/null 2>&1; then
  if ! exec 9>.lake/.pf-build.lock; then
    echo "pf-lock: cannot open .lake/.pf-build.lock" >&2
    exit 1
  fi
  flock_err=""
  flock_rc=0
  flock_err="$(flock -w "$lock_wait" 9 2>&1)" || flock_rc=$?
  if [ "$flock_rc" -ne 0 ] || [ -n "$flock_err" ]; then
    if [ "$flock_rc" -eq 1 ] && [ -z "$flock_err" ]; then
      echo "pf-lock: workspace build lock busy" >&2
      exit 75
    fi
    printf 'pf-lock: flock failed (rc=%s): %s\n' "$flock_rc" "$flock_err" >&2
    exit 1
  fi
fi
rc=0
"$@" || rc=$?
if [ "$rc" -eq 75 ]; then
  exit 1
fi
exit "$rc"
"""


def _positive_seconds(value: int) -> int:
    return max(1, int(value))


def _run_locked_lake_build(
    r: LeanRunner,
    ws: str,
    modules: list[str],
    *,
    timeout: int = 240,
    lock_wait: int = _LOCK_WAIT_SECONDS,
) -> tuple[int, str, str]:
    """Run ``lake build`` under both an in-process RLock and cross-process ``flock`` on ``.lake/.pf-build.lock``.

    Prevents 10 parallel worker processes from colliding on Lake's ``.olean`` / lock files while
    keeping read-only ``lean_check`` LSP checks and ``math_python`` runs fully parallel. The lock wait is bounded by
    ``lock_wait`` (exit ``_LOCK_BUSY_EXIT`` only when it runs out) and ``lake build`` itself by ``timeout``; ``flock``
    and GNU ``timeout`` are used when present (macOS may lack both). On a local runner without ``flock`` there is no
    lock wait, so the runner timeout stays ``timeout``. When ``flock`` is present without GNU ``timeout``, the outer
    runner timeout (``timeout + lock_wait + 15``) bounds the combined wait and run.
    """
    timeout = _positive_seconds(timeout)
    lock_wait = _positive_seconds(lock_wait)
    script = (
        'export PATH="$(lean --print-prefix 2>/dev/null)/bin:$PATH"\n'
        f"lock_wait={lock_wait}\n"
        'set -- lake build "$@"\n'
        'if command -v timeout >/dev/null 2>&1; then\n'
        f'  set -- timeout -k 5 {timeout} "$@"\n'
        'fi\n'
    ) + _LOCKED_RUN_SH
    no_flock = getattr(r, "mode", "local") == "local" and shutil.which("flock") is None
    outer_timeout = timeout if no_flock else timeout + lock_wait + 15
    with _workspace_build_lock(ws):
        get_lsp_pool().close_workspace_documents(ws)
        return r.run_bash(script, args=modules, cwd=ws, timeout=outer_timeout)


def _extract_qualified_theorems(challenge_code: str) -> dict[str, str]:
    """Scan Challenge.lean tracking Lean ``namespace`` / ``end`` blocks so namespaced theorems resolve cleanly."""
    found: dict[str, str] = {}
    ns_stack: list[list[str]] = []
    # Strip block comments /- ... -/ and line comments -- ... before scanning namespaces/decls.
    cleaned = re.sub(r"/-[\s\S]*?-/", "", challenge_code)
    cleaned = re.sub(r"--[^\n]*", "", cleaned)

    token_re = re.compile(
        r"^(?:"
        r"namespace\s+([A-Za-z_][A-Za-z0-9_'.]*)\s*$"
        r"|end(?:\s+([A-Za-z_][A-Za-z0-9_'.]*))?\s*$"
        r"|(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable)\s+)*(?:theorem|lemma)\s+([A-Za-z_][A-Za-z0-9_'.]*)\b(.*?)(?::=|\bwhere\b|$)"
        r")",
        re.MULTILINE | re.DOTALL,
    )
    for m in token_re.finditer(cleaned):
        ns_open, ns_end, decl_name, decl_rest = m.groups()
        if ns_open:
            ns_stack.append(ns_open.split("."))
        elif m.group(0).lstrip().startswith("end"):
            if ns_stack:
                if ns_end:
                    parts = ns_end.split(".")
                    if ns_stack[-1] == parts:
                        ns_stack.pop()
                    elif len(ns_stack[-1]) > len(parts) and ns_stack[-1][-len(parts) :] == parts:
                        ns_stack[-1] = ns_stack[-1][: -len(parts)]
                else:
                    # Plain `end` closes a `section` or `noncomputable section`, not a named namespace unless matched.
                    pass
        elif decl_name:
            prefix = ".".join(p for frame in ns_stack for p in frame)
            fq = f"{prefix}.{decl_name}" if prefix and not decl_name.startswith("_root_.") else decl_name.removeprefix("_root_.")
            sig = re.sub(r"\s+", " ", f"theorem {fq}{decl_rest or ''}").strip()
            found[fq] = sig
    return found


def parse_theorems_from_challenge(challenge_code: str, theorem_names: Optional[list[str]] = None) -> list[dict[str, str]]:
    """Extract fully-qualified theorem names and signatures from Challenge.lean text."""
    found = _extract_qualified_theorems(challenge_code)

    names = [n.strip() for n in (theorem_names or list(found.keys())) if n and n.strip()]
    if not names:
        raise ValueError("No theorem declarations found in Challenge.lean; pass theorem_names explicitly.")
    for n in names:
        if not _SAFE_LEAN_IDENT_RE.fullmatch(n):
            raise ValueError(f"Invalid Lean theorem name: {n!r}")

    out: list[dict[str, str]] = []
    for n in names:
        out.append(
            {
                "name": n,
                "module_path": "src/Main.lean",
                "statement": found.get(n, f"theorem {n}"),
            }
        )
    return out


# One Lean module name component. Every directory under ``src/`` and the file stem must be one, so ``src/A/B.lean`` and
# module ``A.B`` correspond one-to-one (``src/A.B.lean`` would otherwise map to ``A.B`` while Lake builds
# ``src/A/B.lean``).
_LEAN_MODULE_SEGMENT_RE = re.compile(r"^[A-Za-z_][A-Za-z0-9_']*$")


def _validate_src_rel_path(rel_path: str) -> str:
    norm = (rel_path or "src/Main.lean").replace("\\", "/").strip().lstrip("/")
    parts = [p for p in norm.split("/") if p]
    if len(parts) < 2 or parts[0] != "src" or not parts[-1].endswith(".lean"):
        raise ValueError(f"Writable Lean files must live under src/*.lean (got {rel_path!r}).")
    if any(p in (".", "..") for p in parts):
        raise ValueError(f"Path traversal not allowed: {rel_path!r}")
    for segment in parts[1:-1] + [parts[-1][: -len(".lean")]]:
        if not _LEAN_MODULE_SEGMENT_RE.fullmatch(segment):
            raise ValueError(
                f"Each directory and the file stem under src/ must be a single Lean module name component "
                f"([A-Za-z_][A-Za-z0-9_']*, no dots), so the path maps to exactly one module (got {segment!r} in "
                f"{rel_path!r})."
            )
    # ``Challenge`` is the frozen root-level library (``Challenge.lean`` beside ``src/``): a writable ``src/Challenge``
    # module would name it, and Lake would build and audit the frozen object instead of the submitted file. Compared
    # case-insensitively: on case-insensitive filesystems (APFS, NTFS via /mnt/c) ``src/challenge`` aliases it too.
    first_seg = parts[1][: -len(".lean")] if len(parts) == 2 else parts[1]
    if first_seg.casefold() == "challenge":
        raise ValueError(f"The module name Challenge is reserved for the frozen statement (got {rel_path!r}).")
    # The ``Lemmas`` library's globs (``Lemmas.+``) cover only its submodules: ``lake build Lemmas`` succeeds without
    # compiling a bare ``src/Lemmas.lean``, so the audit could read a stale ``Lemmas.olean`` instead of the submitted
    # source. ``src/Lemmas/<...>.lean`` submodules stay valid. Also case-insensitive, as above.
    if len(parts) == 2 and first_seg.casefold() == "lemmas":
        raise ValueError(
            f"The bare module name Lemmas is reserved (its library builds only Lemmas.* submodules; got {rel_path!r})."
        )
    return "/".join(parts)


def _src_rel_to_module(rel_path: str) -> str:
    clean = _validate_src_rel_path(rel_path)
    without_src = clean[len("src/") :]
    return without_src[:-len(".lean")].replace("/", ".")


def _lake_package_name(project_slug: str) -> str:
    safe_name = re.sub(r"[^A-Za-z0-9_]", "_", project_slug).strip("_") or "ProofProject"
    if safe_name[0].isdigit():
        safe_name = f"P_{safe_name}"
    return safe_name


def _build_lakefile(project_slug: str, mathlib_rev: str) -> str:
    safe_name = _lake_package_name(project_slug)
    return f'''name = "{safe_name}"
srcDir = "src"
defaultTargets = ["Lemmas", "Main"]

[leanOptions]
autoImplicit = false
relaxedAutoImplicit = false

[[require]]
name = "mathlib"
git = "https://github.com/leanprover-community/mathlib4"
rev = "{mathlib_rev}"

[[lean_lib]]
name = "Lemmas"
globs = ["Lemmas.+"]

[[lean_lib]]
name = "Main"
roots = ["Statements", "Main"]

[[lean_lib]]
name = "Challenge"
srcDir = ".."
'''


def init_project(
    *,
    project_id: str,
    title: str,
    challenge_code: str,
    theorem_names: Optional[list[str]] = None,
    description: str = "",
    initial_solution: Optional[str] = None,
    verify_challenge: bool = True,
    runner: Optional[LeanRunner] = None,
    db_path: Optional[Path] = None,
) -> dict[str, Any]:
    """Create a Lean 4 + Mathlib workspace, compile-check Challenge.lean, lock SHA-256, and register in SQLite."""
    pid = store.validate_slug(project_id)
    if not (challenge_code or "").strip():
        raise ValueError("challenge_code must be non-empty Lean code.")
    if store.get_project(pid, db_path=db_path):
        raise ValueError(f"Project {pid!r} already exists.")
    root_lemmas = parse_theorems_from_challenge(challenge_code, theorem_names)
    resolved_names = [item["name"] for item in root_lemmas]

    r = runner or LeanRunner(load_runner_config())
    ws_root = r.expand_path(r.config.workspaces_root).rstrip("/")
    workspace = f"{ws_root}/{pid}"
    template = r.detect_mathlib_template()
    if not template:
        raise RuntimeError(
            "No prebuilt Lean/Mathlib template found. Set plugins.entries.proof-finder.settings.mathlib_template_dir "
            "or run the Lean Mathlib setup first."
        )

    # Read template's mathlib rev and copy filtered manifest + hardlinked packages (0 extra disk!)
    scaffold_script = r"""
set -euo pipefail
tpl="$1"
ws="$2"
proj_name="$3"
mkdir -p "$ws/src/Lemmas" "$ws/.lake/packages" "$ws/logs"
cp "$tpl/lean-toolchain" "$ws/lean-toolchain"
python3 - "$tpl/lake-manifest.json" "$ws/lake-manifest.json" "$proj_name" << 'PY'
import json, sys
src_m = json.load(open(sys.argv[1], encoding="utf-8"))
keep = []
mathlib_rev = ""
for pkg in src_m.get("packages", []):
    name = pkg.get("name", "")
    if name not in {"mathlib", "batteries", "aesop", "Qq", "proofwidgets", "importGraph", "Cli", "LeanSearchClient", "plausible"}:
        continue
    keep.append(pkg)
    if name == "mathlib":
        mathlib_rev = pkg.get("rev", "")
src_m["packages"] = keep
src_m["name"] = sys.argv[3]
json.dump(src_m, open(sys.argv[2], "w", encoding="utf-8"), indent=2)
print(mathlib_rev)
PY
for pkg_dir in "$tpl"/.lake/packages/*; do
  [ -d "$pkg_dir" ] || continue
  base="$(basename "$pkg_dir")"
  case "$base" in
    mathlib|batteries|aesop|Qq|proofwidgets|importGraph|Cli|LeanSearchClient|plausible) ;;
    *) continue ;;
  esac
  if [ ! -e "$ws/.lake/packages/$base" ]; then
    cp -al "$pkg_dir" "$ws/.lake/packages/$base"
  fi
done
"""
    pkg_name = _lake_package_name(pid)
    rc, out, err = r.run_bash(scaffold_script, args=[template, workspace, pkg_name], timeout=120)
    if rc != 0:
        raise RuntimeError(f"Failed to scaffold Lean workspace: {err.strip() or out.strip()}")
    mathlib_rev = (out.strip().splitlines() or [""])[-1].strip()
    if not mathlib_rev:
        raise RuntimeError("Could not determine mathlib revision from template lake-manifest.json.")

    lakefile_toml = _build_lakefile(pid, mathlib_rev)
    solution_code = initial_solution if initial_solution is not None else challenge_code
    comparator_cfg = json.dumps(
        {
            "challenge_module": "Challenge",
            "solution_module": "Main",
            "theorem_names": resolved_names,
            "permitted_axioms": sorted(store.STANDARD_AXIOMS),
            "enable_nanoda": True,
        },
        indent=2,
    ) + "\n"

    r.write_text(f"{workspace}/lakefile.toml", lakefile_toml)
    r.write_text(f"{workspace}/Challenge.lean", challenge_code.rstrip() + "\n")
    r.write_text(f"{workspace}/src/Statements.lean", "import Mathlib\n")
    r.write_text(f"{workspace}/src/Lemmas/Init.lean", "-- Shared helper lemmas live under src/Lemmas/.\n")
    r.write_text(f"{workspace}/src/Main.lean", solution_code.rstrip() + "\n")
    r.write_text(f"{workspace}/comparator.json", comparator_cfg)

    if verify_challenge:
        with _workspace_build_lock(workspace):
            rc_chk, out_chk, err_chk = _run_locked_lake_build(
                r,
                workspace,
                ["Challenge"],
                timeout=max(r.config.default_timeout_seconds, 180),
            )
        if rc_chk != 0:
            # Remove the broken unfrozen scaffold so the failed slug stays free to retry.
            try:
                r.run_bash('rm -rf -- "$1"', args=[workspace], timeout=30)
            except Exception:
                pass
            diag = (out_chk + "\n" + err_chk).strip()[-2500:]
            raise ValueError(
                f"Challenge.lean failed to compile (refusing to freeze a broken challenge):\n{diag}"
            )

    challenge_sha = r.file_sha256(f"{workspace}/Challenge.lean")
    for item in root_lemmas:
        item["code"] = solution_code.rstrip() + "\n"

    detail = store.create_project(
        project_id=pid,
        title=title,
        description=description,
        workspace_path=workspace,
        runner_mode=r.mode,
        wsl_distro=r.config.wsl_distro if r.mode == "wsl" else "",
        challenge_sha256=challenge_sha,
        theorem_names=resolved_names,
        root_lemmas=root_lemmas,
        db_path=db_path,
    )
    emit_event("project.created", {"project_id": pid})
    return detail


def check_challenge_integrity(project: dict[str, Any], runner: Optional[LeanRunner] = None) -> dict[str, Any]:
    r = runner or LeanRunner(load_runner_config())
    challenge_path = f"{project['workspace_path'].rstrip('/')}/Challenge.lean"
    try:
        current_sha = r.file_sha256(challenge_path)
        return {
            "intact": current_sha == project["challenge_sha256"],
            "expected_sha256": project["challenge_sha256"],
            "current_sha256": current_sha,
        }
    except Exception as exc:
        return {
            "intact": False,
            "expected_sha256": project["challenge_sha256"],
            "current_sha256": "",
            "error": str(exc),
        }


def _audit_report_re(token: str) -> re.Pattern[str]:
    """Report lines of ONE audit invocation: ``pf-audit-<token>: '<decl>' depends on axioms: [...]``."""
    return re.compile(r"^pf-audit-" + re.escape(token) + r":\s*" + _AXIOMS_BODY, re.MULTILINE)


def parse_print_axioms(
    output: str, decl_name: Optional[str] = None, token: Optional[str] = None
) -> tuple[bool, list[str]]:
    """Parse Lean's ``#print axioms`` output anchored to exact Lean report lines.

    When ``decl_name`` is given, only lines reporting that exact declaration (stripping any
    leading ``_root_.`` prefix, which Lean omits when printing) are accepted. If multiple
    matching lines appear, their axiom sets are unioned so an earlier stray or spoofed
    ``does not depend on any axioms`` line can never mask a disallowed axiom. When ``token``
    is given, only report lines carrying that audit invocation's token are read at all.
    """
    expected = decl_name.strip().removeprefix("_root_.") if decl_name else None
    matched = False
    axioms: list[str] = []
    seen: set[str] = set()
    line_re = _audit_report_re(token) if token is not None else _AXIOMS_LINE_RE
    for m in line_re.finditer(output or ""):
        reported_decl, is_none, raw_list = m.groups()
        if expected is not None and reported_decl != expected:
            continue
        matched = True
        if is_none is not None:
            continue
        raw = (raw_list or "").strip()
        if raw:
            for tok in raw.split(","):
                clean = tok.strip()
                if clean and clean not in seen:
                    seen.add(clean)
                    axioms.append(clean)
    return matched, axioms


def new_audit_token() -> str:
    """Fresh unguessable token for ONE audit invocation (see ``parse_audit_report``)."""
    return secrets.token_hex(16)


def parse_audit_report(stdout: str, token: str, decl_name: str) -> tuple[bool, list[str]]:
    """Read a kernel-replay audit's verdict from the one report line carrying THIS invocation's token.

    Recognized only if exactly one token-carrying report line exists, nothing but whitespace follows it on stdout
    (the audit's ``main`` prints it as its last act), and it names ``decl_name``. Callers also require exit code 0.
    The token is generated by the gate and exists only in the audit source on stdin, so output from other code in
    the audit process (trusted-base ``initialize`` blocks) cannot produce an accepted verdict.
    """
    matches = list(_audit_report_re(token).finditer(stdout or ""))
    if len(matches) != 1:
        return False, []
    m = matches[0]
    if (stdout or "")[m.end() :].strip():
        return False, []
    return parse_print_axioms(m.group(0), decl_name=decl_name, token=token)


def _no_report_note(decl_name: str, rc: int) -> str:
    return (
        f"pf-gate: no authenticated audit report for '{decl_name}' (rc={rc}); the audit must print exactly one "
        "report line carrying this invocation's token as its last stdout line"
    )


# --- Kernel-replay audit -----------------------------------------------------------------------------------------
# The audit is an ``import Lean`` program run as ``$sysroot/bin/lean --stdin --run`` (``_run_kernel_audit``): Lean
# elaborates the program, then calls ``main``. The submitted module and every other workspace module are never
# imported or elaborated, so their syntax, macros, elaborators, delaborators and ``initialize`` blocks never run. The
# audit reads the compiled data of the workspace modules in the submission's import closure explicitly from
# ``<ws>/.lake/build/lib/lean`` and re-checks the needed declarations with ``Lean.Kernel.Environment.replay`` on a
# base of modules that resolve (realpath) inside the trusted roots: the toolchain sysroot and the packages declared
# by ``lake-manifest.json``. Unsafe, partial, missing or skipped declarations, replayed names already in the trusted
# base (identical theorems excepted, see ``pfReplay``), workspace axioms and any replay failure are rejected; axioms
# are collected from the re-checked environment. The base is imported without extension state,
# so no ``initialize`` block of any module runs in the checker, and no workspace metadata (classes, instances,
# reducibility) is decoded: the disproof bridge is proposed by ordinary Lean elaboration and only kernel-checked here.
# What stays trusted (outside this check): ``readModuleData`` / ``readModuleDataParts`` deserialize compiled ``.olean``
# heap images, for the manifest-declared packages AND for the workspace modules, inside the same process that holds
# ``pfTok``. They assume genuine compiler output, so genuine compiler-produced ``.olean`` files (no crafted ``.olean``
# binaries) are an explicit residual trust assumption outside PR 1. The ``lake build`` step that precedes the audit is
# unconfined: elaboration of submitted code can perform IO with write access to the workspace, so guaranteeing genuine
# compiler-produced ``.olean`` files requires outer build confinement. Also assumed: an authentic toolchain, an
# authentic manifest, that ``Challenge``'s object in ``.lake/build`` was compiled from the SHA-checked
# ``Challenge.lean``, and outer-sandbox isolation keeping the toolchain, ``.lake/packages`` and ``Challenge`` read-only
# (no OS isolation is applied here).
_AUDIT_PRELUDE = r"""import Lean
open Lean Meta

-- Fail by throwing out of ``main``: Lean prints ``uncaught exception: pf-audit: <msg>`` on stderr and exits 1.
def pfFail {α : Type} (msg : String) : IO α :=
  throw (IO.userError s!"pf-audit: {msg}")

-- Verdict channel: ``pfTok`` is a fresh token the gate generated for THIS invocation; the gate accepts only one report
-- line carrying it, last on stdout, with exit code 0 (``parse_audit_report``).
def pfTok : String := __TOKEN__

def pfReport (decl : Name) (axs : Array Name) : IO Unit := do
  if axs.isEmpty then
    IO.println s!"pf-audit-{pfTok}: '{decl}' does not depend on any axioms"
  else
    IO.println s!"pf-audit-{pfTok}: '{decl}' depends on axioms: {(axs.qsort Name.lt).toList}"
  (← IO.getStdout).flush
  (← IO.getStderr).flush

-- Roots fixed by the gate (``_trusted_lean_setup``) and embedded here as data, so no variable-size value travels in
-- argv or the environment: the toolchain realpath, the workspace realpath, the trusted roots (toolchain + canonical
-- manifest-declared package roots) and the search path (Lake's ``LEAN_PATH`` entries inside those roots). The checker
-- re-validates its search path and every trusted-base module against the same roots.
def pfSysroot : String := __SYSROOT__
def pfWs : String := __WS__
def pfTrustedRoots : Array String := #[__ROOTS__]
def pfLeanPath : SearchPath := ([__LEAN_PATH__] : List String).map System.FilePath.mk

structure PfRoots where
  sysroot : String
  ws : String
  trusted : Array String

def pfUnder (root p : String) : Bool :=
  p == root || p.startsWith (root ++ "/")

def pfIsTrusted (rt : PfRoots) (p : String) : Bool :=
  rt.trusted.any (pfUnder · p)

def pfRoots : IO PfRoots := do
  let sysroot := (← IO.FS.realPath pfSysroot).toString
  let ws := (← IO.FS.realPath (← IO.currentDir)).toString
  unless sysroot == pfSysroot && ws == pfWs do
    pfFail s!"toolchain {sysroot} / workspace {ws} differ from the gate's {pfSysroot} / {pfWs}"
  let app := (← IO.FS.realPath (← IO.appPath)).toString
  unless app == sysroot ++ "/bin/lean" || app == sysroot ++ "/bin/lean.exe" do
    pfFail s!"audit binary {app} is not the toolchain's lean under {sysroot}"
  unless pfTrustedRoots.contains sysroot do
    pfFail s!"trusted roots {pfTrustedRoots} do not include the toolchain {sysroot}"
  for r in pfTrustedRoots do
    for w in #[ws ++ "/.lake/build", ws ++ "/src"] do
      if pfUnder r w || pfUnder w r then pfFail s!"trusted root {r} overlaps the workspace directory {w}"
  return { sysroot, ws, trusted := pfTrustedRoots }

def pfCheckSearchPath (rt : PfRoots) : IO Unit := do
  for d in (← searchPathRef.get) do
    let p ← try pure (← IO.FS.realPath d).toString catch _ => pfFail s!"search path entry {d} cannot be resolved"
    unless pfIsTrusted rt p do
      pfFail s!"search path entry {d} resolves outside the trusted roots: {p}"

def pfBuildLib (ws : String) : System.FilePath := ⟨ws ++ "/.lake/build/lib/lean"⟩

structure PfClosure where
  localMods : Array Name := #[]
  trusted : Array Import := #[]
  consts : Std.HashMap Name ConstantInfo := {}
  owners : Std.HashMap Name (Array Name) := {}

-- Several modules may export the SAME realized theorem (``f.eq_1`` etc.; ``importModules`` merges them when one
-- subsumes the other). Stricter than Lean: both must be theorems with identical values; any other duplicate fails.
def pfSameRealizedThm : ConstantInfo → ConstantInfo → Bool
  | .thmInfo a, .thmInfo b =>
    a.name == b.name && a.levelParams == b.levelParams && a.type == b.type && a.value == b.value && a.all == b.all
  | _, _ => false

-- Compiled data of a workspace module (all ``module``-system parts, so private proofs are replayed too).
def pfReadLocal (f : System.FilePath) : IO ModuleData := do
  let (main, _) ← readModuleData f
  if !main.isModule then return main
  let parts ← readModuleDataParts #[f, ⟨f.toString ++ ".server"⟩, ⟨f.toString ++ ".private"⟩]
  let some (d, _) := parts.back? | pfFail s!"cannot read module parts of {f}"
  return d

def pfAddConsts (m : Name) (d : ModuleData) : StateT PfClosure IO Unit := do
  for c in d.constants do
    match (← get).consts[c.name]? with
    | some prev =>
      unless pfSameRealizedThm prev c do pfFail s!"constant {c.name} is declared by two workspace modules"
      modify fun s => { s with owners := s.owners.insert c.name ((s.owners.getD c.name #[]).push m) }
    | none => modify fun s => { s with consts := s.consts.insert c.name c, owners := s.owners.insert c.name #[m] }

-- A trusted module can be imported several times with different flags (``import`` / ``import all``, public /
-- private, ``meta``); like Lean's importer, the base import keeps the strongest value of each flag.
def pfMergeImport (a b : Import) : Import :=
  { module := a.module, importAll := a.importAll || b.importAll, isExported := a.isExported || b.isExported,
    isMeta := a.isMeta || b.isMeta }

-- Provenance by resolved object location, never by name: in the workspace build => read and replayed (it must not
-- shadow a trusted module and must stay inside ``<ws>/.lake/build``); otherwise on the trusted-only search path =>
-- trusted base, imported with its (merged) import flags; anything else fails.
partial def pfCollect (rt : PfRoots) (i : Import) : StateT PfClosure IO Unit := do
  let m := i.module
  if (← get).localMods.contains m then return
  if let some k := (← get).trusted.findIdx? (·.module == m) then
    modify fun s => { s with trusted := s.trusted.set! k (pfMergeImport s.trusted[k]! i) }
    return
  let localF := modToFilePath (pfBuildLib rt.ws) m "olean"
  let trustedF? ← SearchPath.findModuleWithExt (← searchPathRef.get) "olean" m
  if (← localF.pathExists) then
    if let some t := trustedF? then pfFail s!"module {m} shadows trusted-base module {t}"
    let p := (← IO.FS.realPath localF).toString
    unless p.startsWith (rt.ws ++ "/.lake/build/") do
      pfFail s!"workspace module {m} resolves outside the workspace build directory: {p}"
    let d ← pfReadLocal localF
    modify fun s => { s with localMods := s.localMods.push m }
    pfAddConsts m d
    for j in d.imports do pfCollect rt j
  else
    let some t := trustedF? | pfFail s!"module {m} not found in the workspace build or the trusted search path"
    let p := (← IO.FS.realPath t).toString
    unless pfIsTrusted rt p do
      pfFail s!"module {m} resolves outside the toolchain and the manifest-declared packages: {p}"
    modify fun s => { s with trusted := s.trusted.push i }

partial def pfNeeded (consts : Std.HashMap Name ConstantInfo) (n : Name) : StateT NameSet IO Unit := do
  if (← get).contains n then return
  let some ci := consts[n]? | return
  modify (·.insert n)
  for d in ci.getUsedConstantsAsSet do pfNeeded consts d
  match ci with
  | .inductInfo v => for x in v.all ++ v.ctors do pfNeeded consts x
  | .ctorInfo v => pfNeeded consts v.induct
  | .recInfo v => for x in v.all do pfNeeded consts x
  | _ => pure ()

-- Kernel-replay ``roots`` (each paired with the module that must declare it) and their workspace dependency closure
-- onto the trusted base. The base is imported WITHOUT extension state, so no initializer of any module runs in the
-- checker. Returns the base, the re-checked kernel environment, the replayed constants, the axioms DECLARED in that
-- closure (every legitimate axiom lives in the trusted base) and all constants of the collected workspace modules.
def pfReplay (rt : PfRoots) (mods : Array Name) (roots : Array (Name × Name)) :
    IO (Environment × Kernel.Environment × Std.HashMap Name ConstantInfo × Array Name ×
      Std.HashMap Name ConstantInfo) := do
  let ((), cl) ← (mods.forM fun m => pfCollect rt { module := m }).run ({} : PfClosure)
  for m in mods do
    unless cl.localMods.contains m do pfFail s!"module {m} is not a workspace-built module"
  for (r, m) in roots do
    let some ci := cl.consts[r]? | pfFail s!"declaration {r} not found in workspace module {m}"
    unless (cl.owners.getD r #[]).contains m do pfFail s!"declaration {r} is not declared in module {m}"
    if ci.isUnsafe then pfFail s!"declaration {r} is unsafe"
    if ci.isPartial then pfFail s!"declaration {r} is partial"
  let ((), needed) ← (roots.forM fun (rm : Name × Name) => pfNeeded cl.consts rm.1).run ({} : NameSet)
  let mut todo : Std.HashMap Name ConstantInfo := {}
  let mut wsAxioms : Array Name := #[]
  for n in needed do
    let ci := cl.consts[n]!
    if ci.isUnsafe || ci.isPartial then pfFail s!"dependency {n} is unsafe or partial and cannot be kernel-checked"
    if ci matches .axiomInfo _ then wsAxioms := wsAxioms.push n
    todo := todo.insert n ci
  let base ← importModules cl.trusted {} (loadExts := false)
  let kbase := base.toKernelEnv
  for (r, _) in roots do
    if base.contains r || (kbase.find? r).isSome then pfFail s!"declaration {r} already exists in the trusted base"
  -- Every replayed name must be new to the trusted base, not only the roots. Sole exception: a theorem identical in
  -- every field (value included) to the base's copy. Lean's importer merges such duplicates (``finalizeImport``), and
  -- ``Kernel.Environment.replay`` itself skips a theorem already present with the same name, type, universe
  -- parameters and ``all`` WITHOUT re-checking its value, so it is dropped here and the base's checked copy is used.
  for (n, ci) in todo.toList do
    match kbase.find? n with
    | some b =>
      if pfSameRealizedThm b ci then todo := todo.erase n
      else pfFail s!"workspace declaration {n} collides with a trusted-base declaration"
    | none => if base.contains n then pfFail s!"workspace declaration {n} collides with a trusted-base declaration"
  let kenv ← try
      kbase.replay todo
    catch e => pfFail s!"kernel replay rejected the submission: {e}"
  -- Completeness: every replayed constant must be present afterwards with the type and value that were read.
  for (n, ci) in todo.toList do
    match kenv.find? n with
    | some k =>
      unless k.type == ci.type && k.value? (allowOpaque := true) == ci.value? (allowOpaque := true) do
        pfFail s!"kernel replay produced a different {n}"
    | none => pfFail s!"kernel replay skipped declaration {n}"
  return (base, kenv, todo, wsAxioms, cl.consts)

-- Called after ``pfReport`` (so the reported axiom list stays accurate): a non-empty result fails the audit.
def pfRejectWorkspaceAxioms (wsAxioms : Array Name) : IO Unit := do
  unless wsAxioms.isEmpty do
    pfFail s!"workspace modules declare axioms {(wsAxioms.qsort Name.lt).toList}; only trusted-base axioms are allowed"

-- Every constant reachable from a declaration through types AND values (plus inductive blocks, constructors and
-- recursors), read only from the checked kernel environment (no extension state). A missing constant fails.
partial def pfReach (kenv : Kernel.Environment) (n : Name) : StateT NameSet IO Unit := do
  if (← get).contains n then return
  modify (·.insert n)
  let some ci := kenv.find? n | pfFail s!"constant {n} is missing from the checked environment"
  for d in ci.getUsedConstantsAsSet do pfReach kenv d
  match ci with
  | .inductInfo v => for x in v.all ++ v.ctors do pfReach kenv x
  | .ctorInfo v => pfReach kenv v.induct
  | .recInfo v => for x in v.all do pfReach kenv x
  | _ => pure ()

def pfReachAll (kenv : Kernel.Environment) (ns : Array Name) : IO NameSet := do
  let ((), s) ← (ns.forM (pfReach kenv)).run ({} : NameSet)
  return s

def pfAxiomsIn (kenv : Kernel.Environment) (s : NameSet) : Array Name := Id.run do
  let mut out : Array Name := #[]
  for n in s do
    if kenv.find? n matches some (.axiomInfo _) then out := out.push n
  return out

-- Universe instantiation of the target's level parameters ``ps`` under which elaboration stated the bridge
-- hypothesis ``e`` (its copy of the target type ``pat``). Only a hint: the statement is rebuilt from the authentic
-- target type with it, and the kernel then checks the proposed refutation against that rebuilt statement.
partial def pfLevelHintL (ps : List Name) (σ : Std.HashMap Name Level) : Level → Level → Std.HashMap Name Level
  | .param p, l => if ps.contains p && !σ.contains p then σ.insert p l else σ
  | .succ a, .succ b => pfLevelHintL ps σ a b
  | .max a b, .max c d => pfLevelHintL ps (pfLevelHintL ps σ a c) b d
  | .imax a b, .imax c d => pfLevelHintL ps (pfLevelHintL ps σ a c) b d
  | _, _ => σ

partial def pfLevelHint (ps : List Name) (σ : Std.HashMap Name Level) : Expr → Expr → Std.HashMap Name Level
  | .sort a, .sort b => pfLevelHintL ps σ a b
  | .const _ us, .const _ vs => (us.zip vs).foldl (fun σ (a, b) => pfLevelHintL ps σ a b) σ
  | .app f a, .app g b => pfLevelHint ps (pfLevelHint ps σ f g) a b
  | .lam _ t b _, .lam _ t' b' _ => pfLevelHint ps (pfLevelHint ps σ t t') b b'
  | .forallE _ t b _, .forallE _ t' b' _ => pfLevelHint ps (pfLevelHint ps σ t t') b b'
  | .letE _ t v b _, .letE _ t' v' b' _ => pfLevelHint ps (pfLevelHint ps (pfLevelHint ps σ t t') v v') b b'
  | .proj _ _ a, .proj _ _ b => pfLevelHint ps σ a b
  | .mdata _ a, b => pfLevelHint ps σ a b
  | a, .mdata _ b => pfLevelHint ps σ a b
  | _, _ => σ

-- Callee of the bridge's body, inspected after at most ``fuel`` ordinary head beta steps (``Expr.headBeta``: de Bruijn
-- instantiation, so capture-free; no delta, zeta or other unfolding). Elaboration of a trailing default argument
-- yields ``(fun h => d h 0) h``. ``none`` if a head beta redex remains once the fuel is spent (the caller fails).
-- Used only for this shape check; the kernel checks the ORIGINAL, unreduced value.
def pfHeadAfterBeta : Nat → Expr → Option Expr
  | 0, e => if e.consumeMData.isHeadBetaTarget then none else some e.consumeMData.getAppFn
  | fuel + 1, e =>
    let e := e.consumeMData
    if e.isHeadBetaTarget then pfHeadAfterBeta fuel e.headBeta else some e.getAppFn
"""

# ``submit_lemma`` audits compilation, kernel replay of a ``theorem`` / ``def`` owned by the submitted module, and
# standard-axiom hygiene. Full statement equivalence against frozen ``Challenge.lean`` is checked by ``lake comparator``
# (``verify_project``) for proofs and by ``_DISPROOF_AUDIT_BODY`` for disproofs.
_LEMMA_AUDIT_BODY = r"""
def main : IO Unit := do
  let rt ← pfRoots
  initSearchPath ⟨rt.sysroot⟩ pfLeanPath
  pfCheckSearchPath rt
  let decl : Name := __DECL__.toName
  let mod : Name := __MODULE__.toName
  let (_, kenv, _, wsAxioms, _) ← pfReplay rt #[mod] #[(decl, mod)]
  match kenv.find? decl with
  | some (.thmInfo _) | some (.defnInfo _) => pure ()
  | some _ => pfFail s!"declaration {decl} is not a theorem or definition"
  | none => pfFail s!"declaration {decl} is missing after replay"
  -- Same pure kernel-environment walk as the disproof audit (types and values; a missing constant fails).
  let reach ← pfReachAll kenv #[decl]
  let axs := pfAxiomsIn kenv reach
  pfReport decl axs
  pfRejectWorkspaceAxioms wsAxioms
"""

# Disproof audit: an independently kernel-checked refutation ``P → False`` of the target's AUTHENTIC statement ``P``
# (the type of ``<target>`` as compiled from the frozen ``Challenge``; its placeholder proof is never used).
# Ordinary Lean elaboration only PROPOSES the term: the gate writes a bridge module
# (``fun (h : type_of% @<target>) => (<disproof> h : False)``, see ``_bridge_source``) and Lake builds it, so class
# metadata, instance priorities, default arguments and ``autoParam`` tactics behave exactly as in Lean. That build is
# as untrusted as the submission's own; only its compiled constants are used, after kernel replay. This program then
# rebuilds the statement ``(h : P) → False`` itself from the target's type (target universes instantiated as
# elaboration chose, consistently for every occurrence), has the kernel check the proposed term against it, and
# audits every constant the checked refutation reaches through types and values.
# Statement policy: ``Challenge`` may import only trusted-base modules, and the documented gate policy is "standard
# axioms only" (docs/architecture.md), so an axiom that ``Challenge`` itself declares and the statement needs is
# reported separately but NOT exempted (conservative rejection).
_DISPROOF_AUDIT_BODY = r"""
def main : IO Unit := do
  let rt ← pfRoots
  initSearchPath ⟨rt.sysroot⟩ pfLeanPath
  pfCheckSearchPath rt
  let challenge : Name := "Challenge".toName
  let target : Name := __TARGET__.toName
  let dis : Name := __DECL__.toName
  let mod : Name := __MODULE__.toName
  let bridge : Name := __BRIDGE__.toName
  let bridgeMod : Name := __BRIDGE_MODULE__.toName
  if mod == challenge then pfFail s!"disproof {dis} must not come from Challenge"
  -- The statement must be determined by trusted data: Challenge itself plus trusted-base modules only.
  let ((), ch) ← (pfCollect rt { module := challenge }).run ({} : PfClosure)
  unless ch.localMods == #[challenge] do
    pfFail s!"unsupported Challenge layout: Challenge imports workspace modules \
      {(ch.localMods.filter (· != challenge)).toList}, so its statement is not fixed by the toolchain and the \
      manifest-declared packages"
  if ch.consts.contains dis then pfFail s!"disproof {dis} must not come from Challenge"
  -- Target declared by Challenge, disproof by the submission, bridge by the gate's bridge module (owners checked);
  -- all three and their whole workspace closure are kernel-replayed.
  let (_, kenv, _, _, wsConsts) ←
    pfReplay rt #[bridgeMod, mod, challenge] #[(target, challenge), (dis, mod), (bridge, bridgeMod)]
  let some (.thmInfo tv) := kenv.find? target | pfFail s!"target {target} is not a theorem of Challenge"
  -- The proposal must be ``fun h => <dis applied ...>``: a function of a fresh hypothesis, headed by the disproof.
  let some bci := kenv.find? bridge | pfFail s!"bridge {bridge} is missing after replay"
  let some bval := bci.value? (allowOpaque := true) | pfFail s!"bridge {bridge} has no value"
  let .lam _ hTy body _ := bval.consumeMData | pfFail s!"bridge {bridge} is not a function of a hypothesis"
  let some callee := pfHeadAfterBeta 8 body
    | pfFail s!"bridge {bridge}: head beta reduction of its body did not finish within 8 steps"
  unless callee.isConstOf dis do pfFail s!"bridge {bridge} is not an application of {dis}"
  -- The refutation statement is built HERE from the authentic target type; the kernel checks the proposal against it.
  let ps := tv.levelParams
  let σ := pfLevelHint ps {} tv.type hTy
  let stmt := tv.type.instantiateLevelParams ps (ps.map fun p => σ.getD p Level.zero)
  let refName := bridge.str "pfRefutation"
  if (kenv.find? refName).isSome then pfFail s!"{refName} already exists"
  let refDecl := Declaration.thmDecl
    { name := refName, levelParams := bci.levelParams, type := .forallE `h stmt (mkConst ``False) .default,
      value := bval }
  let kenv ← match kenv.addDeclCore 0 0 refDecl none with
    | .ok e => pure e
    | .error e => do
      pfFail s!"the kernel rejects the proposed term as a proof of (statement of {target}) → False: \
        {← (e.toMessageData {}).toString}"
  -- The separate disproof and the whole refutation, through all types and values: neither may reach the target
  -- (whose frozen proof is a placeholder), directly or via any dependency.
  let disReach ← pfReachAll kenv #[dis]
  if disReach.contains target then pfFail s!"disproof {dis} depends on {target}, whose frozen proof is a placeholder"
  let refReach ← pfReachAll kenv #[refName]
  if refReach.contains target then pfFail s!"the refutation depends on {target}, whose frozen proof is a placeholder"
  -- Reported: every axiom the checked refutation reaches (statement, disproof, bridge; the disproof's own axioms are
  -- a subset). Workspace-declared axioms are then rejected, classified for the diagnostic.
  let axs := pfAxiomsIn kenv refReach
  let stmtReach ← pfReachAll kenv tv.type.getUsedConstants
  let wsAx := axs.filter fun n => wsConsts[n]? matches some (.axiomInfo _)
  let stmtAx := wsAx.filter fun n => ch.consts.contains n && stmtReach.contains n
  let subAx := wsAx.filter fun n => !stmtAx.contains n
  pfReport dis axs
  unless subAx.isEmpty do
    pfFail s!"workspace modules declare axioms {(subAx.qsort Name.lt).toList}; only trusted-base axioms are allowed"
  unless stmtAx.isEmpty do
    pfFail s!"unsupported Challenge: the target statement needs axioms {(stmtAx.qsort Name.lt).toList} declared by \
      Challenge itself; the documented policy admits standard axioms only, so they are not exempted"
"""


def _lean_str(value: str) -> str:
    return json.dumps(value)


def _strip_root(name: str) -> str:
    return name[len("_root_.") :] if name.startswith("_root_.") else name


_CONTROL_CHAR_RE = re.compile(r"[\x00-\x1f\x7f]")


def _lean_path_str(path: str) -> str:
    """A filesystem path as a Lean string literal (only ``"`` and ``\\`` need escaping once control chars are refused)."""
    if _CONTROL_CHAR_RE.search(path):
        raise ValueError(f"path {path!r} contains control characters")
    return json.dumps(path, ensure_ascii=False)


def _fill(template: str, values: dict[str, str]) -> str:
    """Substitute ``__KEY__`` placeholders in one pass (a substituted value is never re-scanned)."""
    return re.sub(r"__([A-Z_]+?)__", lambda m: values.get(m.group(1), m.group(0)), template)


def _audit_prelude(token: str, setup: dict[str, Any]) -> str:
    return _fill(
        _AUDIT_PRELUDE,
        {
            "TOKEN": _lean_str(token),
            "SYSROOT": _lean_path_str(setup["sysroot"]),
            "WS": _lean_path_str(setup["ws"]),
            "ROOTS": ", ".join(_lean_path_str(p) for p in setup["roots"]),
            "LEAN_PATH": ", ".join(_lean_path_str(p) for p in setup["lean_path"]),
        },
    )


def _lemma_audit_body(module_name: str, decl_name: str) -> str:
    return _fill(_LEMMA_AUDIT_BODY, {"DECL": _lean_str(_strip_root(decl_name)), "MODULE": _lean_str(module_name)})


def _disproof_audit_body(
    module_name: str, disproof_ident: str, target_ident: str, bridge_module: str, bridge_decl: str
) -> str:
    return _fill(
        _DISPROOF_AUDIT_BODY,
        {
            "DECL": _lean_str(_strip_root(disproof_ident)),
            "TARGET": _lean_str(_strip_root(target_ident)),
            "MODULE": _lean_str(module_name),
            "BRIDGE_MODULE": _lean_str(bridge_module),
            "BRIDGE": _lean_str(bridge_decl),
        },
    )


def _bridge_source(module_name: str, disproof_ident: str, target_ident: str, bridge_decl: str) -> str:
    """Gate-written bridge module: ordinary Lean elaborates ``disproof h`` for a FRESH hypothesis ``h`` whose type is
    the target's statement (``type_of% @target`` reads only the type, never the target's placeholder proof), with
    instances by their real priorities, default arguments and ``autoParam`` tactics. A ``def`` without a type
    ascription lets elaboration instantiate the target's universes as the disproof needs. Only the compiled value is
    used: ``_DISPROOF_AUDIT_BODY`` re-checks it in the kernel against the statement it rebuilds itself."""
    return (
        "import Challenge\n"
        f"import {module_name}\n"
        "\n"
        f"noncomputable def {bridge_decl} :=\n"
        f"  fun (h : type_of% @_root_.{_strip_root(target_ident)}) => ((_root_.{_strip_root(disproof_ident)}) h : False)\n"
    )


# --- Trusted library resolution (one definition, shared by the launcher and the Lean checker) ----------------------
_MIN_LEAN_VERSION = (4, 35, 0)
_LEAN_VERSION_RE = re.compile(r"version (\d+)\.(\d+)\.(\d+)(-[0-9A-Za-z.]+)?")
_MANIFEST_PKG_NAME_RE = re.compile(r"^[A-Za-z0-9_][A-Za-z0-9_.'-]*$")


def _lean_version_problem(version_line: str) -> Optional[str]:
    """``None`` if ``lean --version`` output names a toolchain the audit supports, else one compact diagnostic.

    The audit program uses ``Lean.Kernel.Environment.replay`` and the module-system object parts (``readModuleDataParts``)
    as they exist in v4.35.0 (also present in the v4.36.0-rc2 sources); older toolchains would only print raw
    elaboration errors. Pre-releases of v4.35.0 count as older. Newer versions are not known to be compatible: they
    are let through and any incompatibility surfaces as a failed (never an accepted) audit.
    """
    m = _LEAN_VERSION_RE.search(version_line or "")
    if m is None:
        seen = (version_line or "").strip()[:120] or "no output"
        return f"pf-audit: the kernel-replay audit requires Lean >= v4.35.0; could not read the toolchain version ({seen})"
    found = tuple(int(g) for g in m.groups()[:3])
    if found < _MIN_LEAN_VERSION or (found == _MIN_LEAN_VERSION and m.group(4)):
        version = m.group(0)[len("version ") :]
        return f"pf-audit: the kernel-replay audit requires Lean >= v4.35.0; this workspace's toolchain is {version}"
    return None


def _manifest_package_dirs(manifest_text: str) -> list[str]:
    """Package directories declared by ``lake-manifest.json``, laid out as Lake does (relative to the workspace).

    ``git`` packages live in ``<packagesDir>/<name>`` (default ``.lake/packages``), ``path`` packages at ``dir``.
    Raises ``ValueError`` for anything that is not a well-formed manifest entry. The manifest itself is NOT
    authenticated here (nothing in scope pins its digest): it must be the operator's (see ``_trusted_lean_setup``).
    """
    data = json.loads(manifest_text)
    if not isinstance(data, dict) or not isinstance(data.get("packages") or [], list):
        raise ValueError("lake-manifest.json is not a Lake manifest")
    pkgs_dir = data.get("packagesDir") or ".lake/packages"
    if not isinstance(pkgs_dir, str) or _CONTROL_CHAR_RE.search(pkgs_dir):
        raise ValueError("lake-manifest.json has an invalid packagesDir")
    dirs: list[str] = []
    for pkg in data.get("packages") or []:
        name = pkg.get("name") if isinstance(pkg, dict) else None
        if not isinstance(name, str) or not _MANIFEST_PKG_NAME_RE.fullmatch(name) or ".." in name:
            raise ValueError(f"lake-manifest.json has an invalid package name {name!r}")
        kind = pkg.get("type")
        if kind == "git":
            dirs.append(f"{pkgs_dir.rstrip('/')}/{name}")
        elif kind == "path":
            pkg_dir = pkg.get("dir")
            if not isinstance(pkg_dir, str) or not pkg_dir.strip() or _CONTROL_CHAR_RE.search(pkg_dir):
                raise ValueError(f"lake-manifest.json package {name!r} has no usable dir")
            dirs.append(pkg_dir)
        else:
            raise ValueError(f"lake-manifest.json package {name!r} has unsupported type {kind!r}")
    return dirs


def _parse_env_probe(out: str) -> dict[str, Any]:
    """Parse ``_TRUSTED_ENV_PROBE_SH`` output (``key=value`` lines).

    ``root=<i>:<realpath>`` / ``missing=<i>`` refer to the i-th declared package directory; ``path`` / ``lib`` repeat.
    ``has_flock=0`` reports that the workspace shell has no ``flock`` (assumed present when the line is absent).
    """
    info: dict[str, Any] = {
        "sysroot": "", "ws": "", "version": "", "roots": [], "missing": [], "paths": [], "libs": [], "has_flock": True,
    }
    for raw in (out or "").splitlines():
        key, sep, value = raw.rstrip("\r").partition("=")
        if not sep:
            continue
        if key in ("sysroot", "ws", "version"):
            info[key] = info[key] or value
        elif key == "root":
            idx, colon, path = value.partition(":")
            if colon and idx.isdigit():
                info["roots"].append((int(idx), path))
        elif key == "missing" and value.isdigit():
            info["missing"].append(int(value))
        elif key == "path":
            info["paths"].append(value)
        elif key == "lib":
            info["libs"].append(value)
        elif key == "has_flock":
            info["has_flock"] = value.strip() != "0"
    return info


def _path_within(path: str, root: str) -> bool:
    """``path`` is ``root`` or below it, by whole path components (both already realpaths)."""
    root = root.rstrip("/")
    return path == root or path.startswith(root + "/") or (root == "" and path.startswith("/"))


def _overlaps(a: str, b: str) -> bool:
    return _path_within(a, b) or _path_within(b, a)


def _trusted_lean_setup(
    probe: dict[str, Any], declared: Optional[list[str]] = None
) -> tuple[Optional[dict[str, Any]], str]:
    """Trusted roots, search path and native library path for the audit, or ``(None, diagnostic)``.

    Trusted roots are the toolchain sysroot plus the CANONICAL (realpath) location of every package directory the
    manifest declares, wherever it lives: ``<packagesDir>/<name>`` for any ``packagesDir``, a ``path`` dependency inside
    the workspace (``vendor/Dep``) or outside it, a symlink into a shared cache. Nothing else becomes a root, and the
    search path / library path keep only Lake's entries inside a root.
    What is checked: every root is kept apart, in BOTH directions, from the workspace build output
    (``<ws>/.lake/build``), the worker-writable sources (``<ws>/src``) and, for package roots, the toolchain; the
    toolchain must not overlap the workspace. A layout violating this is refused with an "unsupported package layout"
    diagnostic rather than trusted.
    What is NOT guaranteed here (preconditions of the operator's setup): that the manifest is the operator's own (it is
    read from the workspace and not digest-pinned in scope), that package and toolchain objects were not modified --
    including a workspace-local ``path`` package's own ``.lake/build``, which Lake (re)builds during the unconfined
    workspace build -- and any outer isolation. This code performs path separation only.
    """
    sysroot, ws = str(probe.get("sysroot") or ""), str(probe.get("ws") or "")
    if not sysroot.startswith("/") or not ws.startswith("/"):
        return None, "pf-audit: could not resolve the Lean toolchain prefix or the workspace path"
    problem = _lean_version_problem(str(probe.get("version") or ""))
    if problem:
        return None, problem
    names = declared or []
    guarded = {"workspace build output": f"{ws}/.lake/build", "workspace sources": f"{ws}/src"}
    if _overlaps(sysroot, ws) or _CONTROL_CHAR_RE.search(sysroot + ws):
        return None, f"pf-audit: unsupported layout: toolchain {sysroot} overlaps the workspace {ws}"
    roots: list[str] = [sysroot]
    for idx, root in probe.get("roots", []):
        label = repr(names[idx]) if 0 <= idx < len(names) else f"#{idx}"
        clash = next((what for what, p in guarded.items() if _overlaps(root, p)), None)
        if clash is None and _overlaps(root, sysroot):
            clash = "Lean toolchain"
        if not root.startswith("/") or _CONTROL_CHAR_RE.search(root):
            clash = "nothing usable (not an absolute path)"
        if clash:
            return None, (
                f"pf-audit: unsupported package layout: manifest package directory {label} resolves to {root}, which "
                f"overlaps the {clash}; a trusted package root must be separate from the workspace build output, the "
                "workspace sources and the toolchain"
            )
        if root not in roots:
            roots.append(root)

    def _keep(entries: list[str]) -> list[str]:
        kept: list[str] = []
        for entry in entries:
            if entry not in kept and not _CONTROL_CHAR_RE.search(entry) and any(_path_within(entry, r) for r in roots):
                kept.append(entry)
        return kept

    missing = [names[i] if 0 <= i < len(names) else f"#{i}" for i in probe.get("missing", [])]
    return {
        "sysroot": sysroot,
        "ws": ws,
        "roots": roots,
        "lean_path": _keep(probe.get("paths", [])),
        "lib_path": [p for p in _keep(probe.get("libs", [])) if ":" not in p],
        "missing": missing,
        "has_flock": bool(probe.get("has_flock", True)),
    }, ""


# Probe, run in the workspace. Argv is constant: the declared package directories arrive on stdin, one per line.
# ``lake env`` with no command only prints its variables. Paths are printed as realpaths (``pwd -P``); a path that
# contains a line break is never printed (it is reported missing). Nothing here decides trust.
_TRUSTED_ENV_PROBE_SH = r"""# pf-trusted-env-probe
nl='
'
# Exact realpath of a directory; fails for a missing directory or a path containing a line break.
pf_real() {
  local r
  r="$(cd -- "$1" 2>/dev/null && pwd -P && printf x)" || return 1
  r="${r%x}"
  r="${r%"$nl"}"
  case "$r" in ""|*"$nl"*) return 1 ;; esac
  printf '%s' "$r"
}
prefix="$(lean --print-prefix </dev/null 2>/dev/null)"
if [ -z "$prefix" ] || ! sysroot="$(pf_real "$prefix")"; then
  echo "pf-audit: cannot resolve the Lean toolchain (lean --print-prefix)" >&2
  exit 3
fi
if ! ws="$(pf_real .)"; then
  echo "pf-audit: cannot resolve the workspace path" >&2
  exit 3
fi
printf 'sysroot=%s\n' "$sysroot"
printf 'ws=%s\n' "$ws"
printf 'version=%s\n' "$("$sysroot/bin/lean" --version </dev/null 2>/dev/null | head -n 1)"
if command -v flock >/dev/null 2>&1; then echo has_flock=1; else echo has_flock=0; fi
i=0
while IFS= read -r d; do
  if rp="$(pf_real "$d")"; then printf 'root=%s:%s\n' "$i" "$rp"; else printf 'missing=%s\n' "$i"; fi
  i=$((i + 1))
done
if ! envout="$("$sysroot/bin/lake" env </dev/null)"; then
  echo "pf-audit: lake env failed in the workspace" >&2
  exit 3
fi
pf_emit() {
  local key="$1" val d rp parts=()
  val="$(printf '%s\n' "$envout" | sed -n "s/^$2=//p" | head -n 1)"
  IFS=: read -r -a parts <<< "$val"
  for d in ${parts[@]+"${parts[@]}"}; do
    [ -n "$d" ] || continue
    if rp="$(pf_real "$d")"; then printf '%s=%s\n' "$key" "$rp"; fi
  done
}
pf_emit path LEAN_PATH
pf_emit lib LD_LIBRARY_PATH
pf_emit lib DYLD_LIBRARY_PATH
"""

# Launcher with constant argv. Stdin carries three header lines (toolchain realpath, native library path,
# ``<lock_wait> <timeout>`` in seconds) and then the gate-generated Lean program (bash ``read`` consumes exactly the
# header lines from a pipe). The program runs with a clean environment; the native library path is passed as
# ``LD_LIBRARY_PATH`` (``DYLD_LIBRARY_PATH`` on macOS). Never ``lake env lean``: that would put ``<ws>/.lake/build``
# first on ``PATH`` and ``LEAN_PATH``. The lock is taken by ``_LOCKED_RUN_SH``: exit 75 (``_LOCK_BUSY_EXIT``) only on a
# ``flock -w`` timeout; the checker inherits stdin (fd 0) untouched.
_AUDIT_RUN_SH = r"""# pf-kernel-audit
if ! IFS= read -r sysroot || ! IFS= read -r libpath || ! IFS=' ' read -r lock_wait run_timeout budget_rest; then
  echo "pf-audit: launcher header missing on stdin" >&2
  exit 3
fi
case "$sysroot" in
  /*) ;;
  *) echo "pf-audit: launcher header names no toolchain" >&2; exit 3 ;;
esac
pf_pos_int() { case "$1" in ''|0*|*[!0-9]*) return 1 ;; esac; }
if ! pf_pos_int "$lock_wait" || ! pf_pos_int "$run_timeout" || [ -n "$budget_rest" ]; then
  echo "pf-audit: malformed launcher budget header" >&2
  exit 3
fi
set -- /usr/bin/env -i "PATH=$sysroot/bin:/usr/bin:/bin"
if [ -n "$libpath" ]; then
  if [ "$(uname -s)" = Darwin ]; then set -- "$@" "DYLD_LIBRARY_PATH=$libpath"; else set -- "$@" "LD_LIBRARY_PATH=$libpath"; fi
fi
set -- "$@" "$sysroot/bin/lean" --stdin --run
if command -v timeout >/dev/null 2>&1; then
  set -- timeout -k 5 "$run_timeout" "$@"
fi
""" + _LOCKED_RUN_SH


def _read_manifest_package_dirs(r: LeanRunner, ws: str) -> list[str]:
    try:
        text = r.read_text(f"{ws}/lake-manifest.json")
    except FileNotFoundError:
        return []  # no manifest: no package is trusted, only the toolchain
    return _manifest_package_dirs(text)


def _run_kernel_audit(
    r: LeanRunner, ws: str, body: str, token: str, *, timeout: int, lock_wait: int = _LOCK_WAIT_SECONDS
) -> tuple[int, str, str]:
    """Resolve the trusted libraries, then run the checker (prelude + ``body``) with ``$sysroot/bin/lean --stdin --run``.

    Both subprocesses have constant argv; every variable-size value (declared package dirs, roots, search path) travels
    on stdin or inside the generated checker source. Returns ``(rc, stdout, stderr)``; a setup problem (unsupported
    Lean version, unusable manifest, unsupported layout) is ``rc=3`` with one ``pf-audit:`` diagnostic and the checker
    is not started. Declared package directories that do not exist are named in the output of a failed audit. The
    build-lock wait (``lock_wait``) and the checker's run time (``timeout``) are bounded separately; a busy lock is
    ``rc=_LOCK_BUSY_EXIT``. If the probe reports no ``flock`` there is no lock wait and the runner timeout stays
    ``timeout``; with ``flock`` but without GNU ``timeout`` the runner timeout ``timeout + lock_wait + 15`` bounds the
    combined wait and run.
    """
    timeout = _positive_seconds(timeout)
    lock_wait = _positive_seconds(lock_wait)
    try:
        pkg_dirs = _read_manifest_package_dirs(r, ws)
    except (OSError, ValueError) as exc:
        return 3, "", f"pf-audit: cannot use lake-manifest.json: {exc}"
    rc, out, err = r.run_bash(
        _TRUSTED_ENV_PROBE_SH, cwd=ws, stdin_text="".join(f"{d}\n" for d in pkg_dirs), timeout=60
    )
    if rc != 0:
        return 3, "", (err or "").strip() or (out or "").strip() or f"pf-audit: toolchain probe failed (exit {rc})"
    setup, problem = _trusted_lean_setup(_parse_env_probe(out), pkg_dirs)
    if setup is None:
        return 3, "", problem
    source = f"{setup['sysroot']}\n{':'.join(setup['lib_path'])}\n{lock_wait} {timeout}\n" + (
        _audit_prelude(token, setup) + body
    ).replace("\r\n", "\n")
    outer_timeout = (timeout + lock_wait + 15) if setup.get("has_flock", True) else timeout
    with _workspace_build_lock(ws):
        rc, out, err = r.run_bash(_AUDIT_RUN_SH, cwd=ws, stdin_text=source, timeout=outer_timeout)
    if rc != 0 and setup["missing"]:
        err = (err or "") + (
            "\npf-audit: note: manifest-declared package directories not found (modules from them cannot resolve): "
            + ", ".join(setup["missing"])
        )
    return rc, out, err


def _local_stat_exists(path: str) -> Optional[bool]:
    """``os.lstat`` existence check: ``False`` only when the path itself is confirmed absent, ``None`` on any other
    error and for a symlink whose target cannot be stat'ed (dangling or looping).

    ``Path.exists()`` is not used: it maps ``OSError``s such as ``EIO``, ``ESTALE``, ``EACCES`` or ``ELOOP`` to
    ``False`` (on Python 3.14 for all of them), which would make an existing but unreadable file look absent. A
    dangling symlink is not "absent" either: writing through it would create its target elsewhere, and a rollback
    would then delete the link while leaving that target behind.
    """
    try:
        st = os.lstat(path)
    except (FileNotFoundError, NotADirectoryError):
        return False
    except OSError:
        return None
    if stat.S_ISLNK(st.st_mode):
        try:
            os.stat(path)
        except OSError:
            return None
    return True


# Errno-aware existence probe for runners that execute remotely (WSL). ``[ -e ]`` alone is false on EACCES / EIO /
# ELOOP as well as on ENOENT, so a path this user cannot examine would read as ABSENT. ``os.lstat`` (python3) separates
# them, with the same symlink rule as ``_local_stat_exists`` (a dangling or looping symlink is UNKNOWN, never ABSENT);
# without python3, a symlink whose target does not resolve is UNKNOWN, and ABSENT is reported only when the parent
# directory is a readable, searchable directory.
_WSL_PATH_PROBE_SH = (
    "if command -v python3 >/dev/null 2>&1; then\n"
    "  python3 -c 'import os,stat,sys\n"
    "p = sys.argv[1]\n"
    "try: st = os.lstat(p)\n"
    'except (FileNotFoundError, NotADirectoryError): print("ABSENT"); sys.exit(0)\n'
    'except OSError: print("UNKNOWN"); sys.exit(0)\n'
    "if stat.S_ISLNK(st.st_mode):\n"
    "    try: os.stat(p)\n"
    '    except OSError: print("UNKNOWN"); sys.exit(0)\n'
    "print(\"EXISTS\")' \"$1\"\n"
    'elif [ -L "$1" ]; then\n'
    '  if [ -e "$1" ]; then printf EXISTS; else printf UNKNOWN; fi\n'
    'elif [ -e "$1" ]; then\n'
    "  printf EXISTS\n"
    'elif [ -d "$(dirname "$1")" ] && [ -r "$(dirname "$1")" ] && [ -x "$(dirname "$1")" ]; then\n'
    "  printf ABSENT\n"
    "else\n"
    "  printf UNKNOWN\n"
    "fi\n"
)


def _probe_path_exists(r: LeanRunner, path: str) -> Optional[bool]:
    """``True`` / ``False`` only for a CONFIRMED answer, ``None`` when existence could not be determined.

    ``LeanRunner.path_exists`` returns ``rc == 0`` of ``test -e``, so a runner or shell failure (e.g. exit 127) would
    read as "absent". For an unoverridden ``LeanRunner`` this asks the filesystem directly (local, via
    ``_local_stat_exists``) or requires an explicit ``EXISTS`` / ``ABSENT`` answer with exit 0 from the errno-aware
    ``_WSL_PATH_PROBE_SH`` (WSL; ``UNKNOWN``, any other output or a nonzero exit is ``None``). Other runners
    (overriding ``path_exists``) are trusted to answer, and any exception is ``None``.
    """
    if getattr(type(r), "path_exists", None) is LeanRunner.path_exists:
        if getattr(r, "mode", "local") == "local":
            try:
                return _local_stat_exists(path)
            except Exception:
                return None
        try:
            rc, out, _ = r.run_bash(_WSL_PATH_PROBE_SH, args=[path], timeout=15)
        except Exception:
            return None
        answer = (out or "").strip()
        if rc == 0 and answer == "EXISTS":
            return True
        if rc == 0 and answer == "ABSENT":
            return False
        return None
    try:
        return bool(r.path_exists(path)) if hasattr(r, "path_exists") else _local_stat_exists(path)
    except Exception:
        return None


# Prints the file's raw bytes base64-encoded, so nothing in transit (``LeanRunner.run_bash`` drops NUL bytes and
# decodes text) can normalize a malformed sentinel into a valid one.
_WSL_READ_B64_SH = (
    "if command -v python3 >/dev/null 2>&1; then\n"
    "  python3 -c 'import base64,sys; sys.stdout.write(base64.b64encode(open(sys.argv[1],\"rb\").read()).decode(\"ascii\"))'"
    ' "$1"\n'
    "else\n"
    '  base64 < "$1"\n'  # stdin form: also accepted by BSD/macOS ``base64``; a missing file fails the redirect
    "fi\n"
)


def _read_exit_sentinel_bytes(r: LeanRunner, exit_path: str) -> bytes:
    """The exact bytes of a comparator ``.exit`` sentinel (no stripping, no NUL removal, no decoding).

    Unoverridden ``LeanRunner``: read directly (local) or via ``_WSL_READ_B64_SH`` (WSL; a nonzero exit raises
    ``OSError``, invalid base64 raises ``ValueError``). Runners overriding ``read_text`` are asked for text, encoded
    back to UTF-8.
    """
    if getattr(type(r), "read_text", None) is LeanRunner.read_text:
        if getattr(r, "mode", "local") == "local":
            return Path(exit_path).read_bytes()
        rc, out, err = r.run_bash(_WSL_READ_B64_SH, args=[exit_path], timeout=15)
        if rc != 0:
            raise OSError(f"could not read {exit_path} (rc={rc}): {(err or '').strip()}")
        # Whitespace is never part of base64 data: drop the line wrapping coreutils ``base64`` adds every 76 chars.
        return base64.b64decode("".join((out or "").split()), validate=True)
    return r.read_text(exit_path).encode("utf-8")


def _snapshot_file(r: LeanRunner, full_path: str) -> tuple[Optional[bool], Optional[str]]:
    """Capture prior file existence and contents so rejected submissions can roll back cleanly.

    ``(None, None)`` when existence could not be determined (``_probe_path_exists``): callers must then leave the
    file untouched. ``(False, None)`` only when the file genuinely does not exist. ``(True, None)`` when it exists
    but could not be read: callers must not overwrite it either.
    """
    exists = _probe_path_exists(r, full_path)
    if exists is None:
        return None, None
    if not exists:
        return False, None
    try:
        if hasattr(r, "read_text"):
            return True, r.read_text(full_path)
        if getattr(r, "mode", "local") == "local":
            return True, Path(full_path).read_text(encoding="utf-8")
    except Exception:
        pass
    return True, None


def _remove_module_artifacts(
    r: LeanRunner, ws: str, module_name: str, *, timeout: int = 15, lock_wait: int = _LOCK_WAIT_SECONDS
) -> Optional[str]:
    """Delete ``module_name``'s compiled build artifacts (``.olean`` parts and their hashes, ``.ilean``, ``.trace``,
    the module-system ``.ir`` / ``.ir.sig`` files, and the C IR).

    Runs under the in-process workspace lock and the cross-process build lock (``_LOCKED_RUN_SH``), so it never races
    a concurrent ``lake build``. Returns ``None`` on success, otherwise a diagnostic (also logged as a warning).
    """
    timeout = _positive_seconds(timeout)
    lock_wait = _positive_seconds(lock_wait)
    # ``$1`` (the module path, e.g. ``Lemmas/Good``) is expanded before ``set --`` replaces the positional parameters.
    # Paths are workspace-relative because the script runs with ``cwd=ws`` (``run_bash`` consumes the workspace as its
    # own ``cd`` argument): a ``"$ws/..."`` prefix would double a relative ``ws`` and silently remove nothing. There is
    # deliberately no legacy ``.lake/build/lib/${1}.*`` entry: for a module ``lean.<Mod>`` it would expand to
    # ``.lake/build/lib/lean/<Mod>.*`` and delete the unrelated module ``<Mod>``'s artifacts.
    script = (
        f"lock_wait={lock_wait}\n"
        'set -- rm -f -- '
        '".lake/build/lib/lean/${1}.olean" ".lake/build/lib/lean/${1}.olean.hash" '
        '".lake/build/lib/lean/${1}.olean.server" ".lake/build/lib/lean/${1}.olean.private" '
        '".lake/build/lib/lean/${1}.olean.server.hash" ".lake/build/lib/lean/${1}.olean.private.hash" '
        '".lake/build/lib/lean/${1}.ir" ".lake/build/lib/lean/${1}.ir.hash" '
        '".lake/build/lib/lean/${1}.ir.sig" ".lake/build/lib/lean/${1}.ir.sig.hash" '
        '".lake/build/lib/lean/${1}.ilean" ".lake/build/lib/lean/${1}.ilean.hash" '
        '".lake/build/lib/lean/${1}.trace" '
        '".lake/build/ir/${1}.c" ".lake/build/ir/${1}.c.hash" ".lake/build/ir/${1}.setup.json"\n'
    ) + _LOCKED_RUN_SH
    no_flock = getattr(r, "mode", "local") == "local" and shutil.which("flock") is None
    outer_timeout = timeout if no_flock else timeout + lock_wait + 15
    try:
        with _workspace_build_lock(ws):
            rc, out, err = r.run_bash(script, args=[module_name.replace(".", "/")], cwd=ws, timeout=outer_timeout)
    except Exception as exc:
        logger.warning("Artifact cleanup failed for %s: %s", module_name, exc)
        return f"artifact cleanup failed for {module_name}: {exc}"
    if rc != 0:
        msg = f"artifact cleanup failed for {module_name} (rc={rc}): {(err or out or '').strip()}"
        logger.warning("%s", msg)
        return msg
    return None


def _restore_file(
    r: LeanRunner,
    ws: str,
    full_path: str,
    module_name: str,
    prev_existed: Optional[bool],
    prev_content: Optional[str],
    *,
    rebuild_olean: bool,
) -> Optional[str]:
    """Restore a workspace source file (and rebuild/remove its .olean) after a rejected submission.

    The module is rebuilt only from successfully restored prior source. If the source could not be restored (write
    failure or no snapshot), or the rebuild fails, raises, or finds the build lock busy, the module's build artifacts
    are removed so no ``.olean`` compiled from the rejected submission stays on disk. The source file is deleted only
    when it is known not to have existed (``prev_existed is False``); when that is unknown (``None``) it is left
    untouched and reported. Returns ``None`` when the rollback completed, otherwise the joined failure messages (also
    logged as a warning), including a failed rebuild even when the fallback artifact removal succeeded.
    """
    errors: list[str] = []

    def _clean_artifacts() -> None:
        cleanup = _remove_module_artifacts(r, ws, module_name)
        if cleanup:
            errors.append(cleanup)

    if prev_existed is None:
        errors.append(f"could not determine whether {full_path} existed before submission; source left untouched")
        if rebuild_olean:
            _clean_artifacts()
    elif prev_existed:
        restored_src = False
        if prev_content is None:
            errors.append(f"could not restore {full_path}: prior source snapshot unavailable")
        else:
            try:
                r.write_text(full_path, prev_content)
                restored_src = True
            except Exception as exc:
                errors.append(f"could not restore {full_path}: {exc}")
        if rebuild_olean:
            if not restored_src:
                # Never rebuild: the file may still hold the rejected source.
                _clean_artifacts()
            else:
                rc_rb: Optional[int] = None
                try:
                    rc_rb, out_rb, err_rb = _run_locked_lake_build(
                        r,
                        ws,
                        [module_name],
                        timeout=max(r.config.default_timeout_seconds, 180),
                    )
                    if rc_rb != 0:
                        errors.append(
                            f"rollback rebuild of {module_name} failed (rc={rc_rb}): "
                            f"{(err_rb or out_rb or '').strip()[-400:]}"
                        )
                except Exception as exc:
                    errors.append(f"rollback rebuild of {module_name} raised: {exc}")
                if rc_rb != 0:
                    _clean_artifacts()
    else:
        try:
            if getattr(r, "mode", "local") == "local":
                Path(full_path).unlink(missing_ok=True)
            else:
                rc_rm, out_rm, err_rm = r.run_bash('rm -f -- "$1"', args=[full_path], timeout=15)
                if rc_rm != 0:
                    errors.append(f"could not remove {full_path} (rc={rc_rm}): {(err_rm or out_rm or '').strip()}")
        except Exception as exc:
            errors.append(f"could not remove {full_path}: {exc}")
        if rebuild_olean:
            _clean_artifacts()
    if errors:
        msg = "; ".join(errors)
        logger.warning("Rollback cleanup failed for %s: %s", full_path, msg)
        return msg
    return None


def _rollback_fields(*warnings: Optional[str]) -> dict[str, str]:
    """``{"rollback_warning": ...}`` for a non-accepted reply when any rollback step failed, else ``{}``."""
    joined = "; ".join(w for w in warnings if w)
    return {"rollback_warning": joined} if joined else {}


def _default_sublemma_module_path(name: str) -> str:
    parts = [p for p in re.split(r"[^A-Za-z0-9]+", name.strip()) if p]
    stem = "".join(p[:1].upper() + p[1:] for p in parts) or "Helper"
    if stem[0].isdigit():
        stem = f"L_{stem}"  # a module name component must not start with a digit (``_validate_src_rel_path``)
    return f"src/Lemmas/{stem}.lean"


def _format_stub_source(name: str, statement: str, stub_imports: str = "import Mathlib") -> str:
    stmt = (statement or "").strip()
    if not stmt:
        stmt = f"theorem {name} : True"
    if not re.match(r"^(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable)\s+)*(?:theorem|lemma|def)\b", stmt):
        stmt = f"theorem {name} {stmt}" if stmt.startswith(("(", "{", "[", ":")) else f"theorem {name} : {stmt}"
    if ":=" not in stmt:
        stmt = f"{stmt} := by\n  sorry"
    return f"{stub_imports.strip()}\n\n{stmt}\n"


def prepare_decomposition_stubs(
    project: dict[str, Any],
    sublemmas: list[dict[str, Any]],
    *,
    runner: Optional[LeanRunner] = None,
) -> dict[str, Any]:
    """Ensure every sublemma file under ``src/`` exists and has a built ``.olean`` before skeleton checking.

    Fixes two real pitfalls:
      1. ``proof_decompose`` can check ``parent_code`` importing ``Lemmas.<Name>`` in one atomic call.
      2. Resets the workspace LSP after building new stub ``.olean``s so Lean never caches a stale
         ``lake setup-file`` import failure.
    """
    r = runner or LeanRunner(load_runner_config())
    ws = project["workspace_path"].rstrip("/")
    created_files: list[str] = []
    modules_to_build: list[str] = []

    for sub in sublemmas:
        name = str(sub.get("name") or "").strip()
        if not name:
            continue
        raw_path = str(sub.get("module_path") or "").strip() or _default_sublemma_module_path(name)
        rel_path = _validate_src_rel_path(raw_path)
        sub["module_path"] = rel_path
        full_path = f"{ws}/{rel_path}"
        rc_ex, _, _ = r.run_bash('test -f "$1"', args=[full_path], timeout=10)
        if rc_ex != 0:
            stub_code = str(sub.get("code") or "").strip()
            if not stub_code:
                stub_code = _format_stub_source(name, str(sub.get("statement") or ""))
            r.write_text(full_path, stub_code.rstrip() + "\n")
            created_files.append(rel_path)
            mod = _src_rel_to_module(rel_path)
            if mod not in modules_to_build:
                modules_to_build.append(mod)

    build_ok = True
    build_output = ""
    if modules_to_build:
        rc_b, out_b, err_b = _run_locked_lake_build(
            r,
            ws,
            modules_to_build,
            timeout=max(r.config.default_timeout_seconds, 180),
        )
        build_output = (out_b + "\n" + err_b).strip()
        build_ok = rc_b == 0
        # Always reset the workspace LSP so downstream modules see the newly created files/oleans.
        get_lsp_pool().reset_workspace(ws)

    return {
        "created_files": created_files,
        "built_modules": modules_to_build,
        "build_ok": build_ok,
        "build_output": build_output[-2000:],
    }


def compile_blueprint(
    *,
    project_id: str,
    modules: list[dict[str, Any]],
    main_code: Optional[str] = None,
    runner: Optional[LeanRunner] = None,
    db_path: Optional[Path] = None,
) -> dict[str, Any]:
    """Top-down bulk blueprint compiler for 10-100+ module proof trees.

    Writes every module stub (and optional ``src/Main.lean`` wiring), verifies the entire skeleton
    type-checks in a single locked ``lake build``, resets the warm LSP once, and atomically registers
    all nodes and dependency edges so parallel workers can prove every layer simultaneously.
    """
    if not isinstance(modules, list) or not modules:
        raise ValueError("modules must be a non-empty list of blueprint module descriptors.")
    if len(modules) > 120:
        raise ValueError("At most 120 modules may be compiled per blueprint call; batch larger trees in layers.")

    proj = store.get_project_detail(project_id, attempts_limit=5, db_path=db_path)
    r = runner or LeanRunner(load_runner_config())
    ws = proj["workspace_path"].rstrip("/")

    proved_paths = {
        lem["module_path"]
        for lem in (proj.get("lemmas") or [])
        if lem.get("status") in ("proved", "verified")
    }
    prepared: list[dict[str, Any]] = []
    written_files: list[str] = []
    modules_to_build: list[str] = []

    with _workspace_build_lock(ws):
        for raw_mod in modules:
            m = dict(raw_mod)
            name = str(m.get("name") or "").strip()
            if not name:
                raise ValueError("Every blueprint module entry requires a non-empty `name`.")
            raw_path = str(m.get("module_path") or "").strip() or _default_sublemma_module_path(name)
            rel_path = _validate_src_rel_path(raw_path)
            m["module_path"] = rel_path

            # Never overwrite an already-proved module.
            if rel_path not in proved_paths:
                code_str = str(m.get("code") or "").strip()
                if not code_str:
                    imports = m.get("imports") or ["import Mathlib"]
                    if isinstance(imports, str):
                        imports = [ln.strip() for ln in imports.splitlines() if ln.strip()]
                    import_block = "\n".join(
                        ln if ln.startswith("import ") else f"import {ln}" for ln in imports
                    )
                    code_str = _format_stub_source(name, str(m.get("statement") or ""), stub_imports=import_block)
                m["code"] = code_str.rstrip() + "\n"
                r.write_text(f"{ws}/{rel_path}", m["code"])
                written_files.append(rel_path)
                mod_name = _src_rel_to_module(rel_path)
                if mod_name not in modules_to_build:
                    modules_to_build.append(mod_name)
            prepared.append(m)

        if main_code is not None and main_code.strip():
            r.write_text(f"{ws}/src/Main.lean", main_code.rstrip() + "\n")
            written_files.append("src/Main.lean")
            if "Main" not in modules_to_build:
                modules_to_build.append("Main")

        t0 = time.monotonic()
        rc_b, out_b, err_b = _run_locked_lake_build(
            r,
            ws,
            modules_to_build,
            timeout=max(r.config.default_timeout_seconds, 300),
        )
        elapsed_ms = int((time.monotonic() - t0) * 1000)
        build_output = (out_b + "\n" + err_b).strip()
        get_lsp_pool().reset_workspace(ws)

    if rc_b != 0:
        return {
            "compiled": False,
            "written_files": written_files,
            "built_modules": modules_to_build,
            "elapsed_ms": elapsed_ms,
            "build_output": build_output[-4000:],
            "error": "Blueprint skeleton failed `lake build`; fix module statements/imports and retry.",
        }

    reg = store.bulk_register_blueprint(
        project_id=project_id,
        modules=prepared,
        main_code=main_code.rstrip() + "\n" if main_code is not None and main_code.strip() else None,
        db_path=db_path,
    )
    emit_event("dag.updated", {"project_id": project_id, "blueprint_modules": reg["modules_registered"]})
    return {
        "compiled": True,
        "written_files": written_files,
        "built_modules": modules_to_build,
        "modules_registered": reg["modules_registered"],
        "edges_added": reg["edges_added"],
        "elapsed_ms": elapsed_ms,
        "build_output": build_output[-1200:],
    }


def _workspace_busy_response(output: str, elapsed_ms: int, **ids: Any) -> dict[str, Any]:
    """Retryable rejection when the cross-process build lock stayed busy: nothing was checked, recorded or accepted."""
    return {
        "accepted": False,
        "retryable": True,
        "stage": "workspace_busy",
        "error": (
            "The workspace build lock (.lake/.pf-build.lock) stayed busy; the submission was rolled back without "
            "being checked. Retry it."
        ),
        **ids,
        "output": output.strip()[-2000:],
        "elapsed_ms": elapsed_ms,
    }


def _snapshot_failed_response(full_path: str, elapsed_ms: int, **ids: Any) -> dict[str, Any]:
    """Retryable rejection when the target file's prior existence could not be determined: nothing was written."""
    return {
        "accepted": False,
        "retryable": True,
        "stage": "snapshot_failed",
        "error": f"could not inspect {full_path} before submission; workspace left untouched",
        **ids,
        "elapsed_ms": elapsed_ms,
    }


def submit_lemma(
    *,
    project_id: str,
    lemma_ref: str,
    code: str,
    module_path: Optional[str] = None,
    worker_id: str = "",
    runner: Optional[LeanRunner] = None,
    db_path: Optional[Path] = None,
) -> dict[str, Any]:
    """Write a lemma under src/, run ``lake build``, kernel-replay it and audit its axioms; promote only if clean."""
    proj = store.get_project(project_id, db_path=db_path)
    if not proj:
        raise KeyError(f"Project {project_id!r} not found.")
    lemma = store.resolve_lemma(project_id, lemma_ref, db_path=db_path)
    rel_path = _validate_src_rel_path(module_path or lemma["module_path"])
    module_name = _src_rel_to_module(rel_path)
    if not _SAFE_LEAN_IDENT_RE.fullmatch(module_name):
        raise ValueError(f"Unsafe Lean module name: {module_name!r}")
    decl_name = lemma["name"]
    if not _SAFE_LEAN_IDENT_RE.fullmatch(decl_name):
        raise ValueError(f"Unsafe declaration name: {decl_name!r}")

    r = runner or LeanRunner(load_runner_config())
    ws = proj["workspace_path"].rstrip("/")
    full_path = f"{ws}/{rel_path}"
    fq_decl = decl_name.removeprefix("_root_.")
    # Snapshot, build, and axiom-audit atomically under the workspace lock so parallel workers
    # never race on the module or inherit a broken / axiom-tainted file or .olean on rejection.
    t0 = time.monotonic()
    rc_ax = 0
    out_ax = ""
    err_ax = ""
    recognized = False
    axioms: list[str] = []
    disallowed: list[str] = []
    rollback_warning: Optional[str] = None
    with _workspace_build_lock(ws):
        prev_existed, prev_content = _snapshot_file(r, full_path)
        if prev_existed is None or (prev_existed and prev_content is None):
            # Prior state unknown, or an existing file whose source could not be read: never write, build or roll
            # back this path (a rollback could delete real source, an overwrite could lose it for good).
            return _snapshot_failed_response(
                full_path, int((time.monotonic() - t0) * 1000), lemma_id=lemma["id"], module=module_name
            )
        wrote_file = False
        try:
            # Set before the write: a write that fails part-way may already have changed the file.
            wrote_file = True
            r.write_text(full_path, code.rstrip() + "\n")
            rc_build, out_build, err_build = _run_locked_lake_build(
                r,
                ws,
                [module_name],
                timeout=max(r.config.default_timeout_seconds, 180),
            )
            if rc_build != 0:
                # A real failed build may still have compiled this module (or left partial outputs): rebuild from the
                # restored source or remove the artifacts. Only a busy lock (``flock`` timed out before ``lake build``
                # started) built nothing, so it neither contends on the lock again nor touches a healthy prior .olean.
                rollback_warning = _restore_file(
                    r, ws, full_path, module_name, prev_existed, prev_content,
                    rebuild_olean=(rc_build != _LOCK_BUSY_EXIT),
                )
            else:
                # Kernel replay of the lemma and its workspace closure; the verdict is read only from the report
                # line carrying this invocation's token on stdout (``parse_audit_report``), plus exit code 0.
                audit_token = new_audit_token()
                rc_ax, out_ax, err_ax = _run_kernel_audit(
                    r,
                    ws,
                    _lemma_audit_body(module_name, fq_decl),
                    audit_token,
                    timeout=max(r.config.default_timeout_seconds, 120),
                )
                recognized, axioms = parse_audit_report(out_ax, audit_token, fq_decl)
                disallowed = [a for a in axioms if a not in store.STANDARD_AXIOMS]
                if rc_ax != 0 or not recognized or disallowed:
                    rollback_warning = _restore_file(
                        r, ws, full_path, module_name, prev_existed, prev_content, rebuild_olean=True
                    )
        except BaseException:
            _restore_file(r, ws, full_path, module_name, prev_existed, prev_content, rebuild_olean=wrote_file)
            raise
    elapsed_ms = int((time.monotonic() - t0) * 1000)
    if rc_build == _LOCK_BUSY_EXIT or rc_ax == _LOCK_BUSY_EXIT:
        # Rolled back above (``rc != 0``); not a failed proof attempt, so nothing is recorded.
        busy_out = out_build + "\n" + err_build if rc_build == _LOCK_BUSY_EXIT else out_ax + "\n" + err_ax
        return _workspace_busy_response(
            busy_out, elapsed_ms, lemma_id=lemma["id"], module=module_name, **_rollback_fields(rollback_warning)
        )
    combined_build = (out_build + "\n" + err_build).strip()
    if rc_build != 0:
        store.record_attempt(
            project_id=project_id,
            lemma_ref=lemma["id"],
            strategy="submit_lemma (lake build failed)",
            outcome="failed",
            lesson=combined_build[-600:],
            worker_id=worker_id,
            error_count=1,
            duration_ms=elapsed_ms,
            code=code,
            db_path=db_path,
        )
        emit_event("lemma.updated", {"project_id": project_id, "lemma_id": lemma["id"]})
        return {
            "accepted": False,
            "stage": "lake_build",
            "lemma_id": lemma["id"],
            "module": module_name,
            "output": combined_build[-3000:],
            "elapsed_ms": elapsed_ms,
            **_rollback_fields(rollback_warning),
        }

    combined_ax = (out_ax + "\n" + err_ax).strip()
    if not recognized:
        combined_ax = (combined_ax + "\n" + _no_report_note(fq_decl, rc_ax)).strip()
    if rc_ax != 0 or not recognized or disallowed:
        reason = (
            f"Disallowed axioms: {disallowed}"
            if disallowed
            else f"Axiom check failed (rc={rc_ax}): {combined_ax[-400:]}"
        )
        store.record_attempt(
            project_id=project_id,
            lemma_ref=lemma["id"],
            strategy="submit_lemma (axiom audit failed)",
            outcome="failed",
            lesson=reason,
            worker_id=worker_id,
            sorry_count=1 if "sorryAx" in disallowed else 0,
            error_count=1,
            duration_ms=elapsed_ms,
            code=code,
            db_path=db_path,
        )
        emit_event("lemma.updated", {"project_id": project_id, "lemma_id": lemma["id"]})
        return {
            "accepted": False,
            "stage": "axiom_audit",
            "lemma_id": lemma["id"],
            "module": module_name,
            "axioms": axioms,
            "disallowed_axioms": disallowed,
            "output": combined_ax[-2000:],
            "elapsed_ms": elapsed_ms,
            **_rollback_fields(rollback_warning),
        }

    # Refresh warm LSP cache if a session exists for this workspace so sibling modules see new oleans.
    if rel_path != "src/Main.lean":
        get_lsp_pool().reset_workspace(ws)

    updated = store.mark_lemma_proved(
        project_id=project_id,
        lemma_ref=lemma["id"],
        code=code.rstrip() + "\n",
        axioms=axioms,
        worker_id=worker_id,
        db_path=db_path,
    )
    store.record_attempt(
        project_id=project_id,
        lemma_ref=lemma["id"],
        strategy="submit_lemma (lake build + axiom audit passed)",
        outcome="proved",
        lesson=f"Accepted with axioms: {axioms}",
        worker_id=worker_id,
        duration_ms=elapsed_ms,
        code=code.rstrip() + "\n",
        db_path=db_path,
    )
    emit_event("lemma.proved", {"project_id": project_id, "lemma_id": lemma["id"], "axioms": axioms})
    return {
        "accepted": True,
        "stage": "proved",
        "lemma": updated,
        "axioms": axioms,
        "elapsed_ms": elapsed_ms,
    }


def submit_disproof(
    *,
    project_id: str,
    code: str,
    disproof_theorem: str,
    target_theorem: str = "",
    witness_summary: str = "",
    module_path: str = "src/Lemmas/Disproof.lean",
    worker_id: str = "",
    runner: Optional[LeanRunner] = None,
    db_path: Optional[Path] = None,
) -> dict[str, Any]:
    """Verify a Lean 4 disproof (negation) of frozen ``Challenge.lean`` via kernel contradiction bridge + axiom audit.

    The audit never imports or elaborates submitted Lean source. Explicit prerequisites remain (see
    ``_AUDIT_PRELUDE``): genuine compiler-produced ``.olean`` objects (not crafted binary ``.olean`` files), which
    requires outer confinement of the unconfined ``lake build`` step (elaboration-time IO there has workspace write
    access); an authentic toolchain, manifest and packages; the compiled ``Challenge`` object built from the
    SHA-checked source; and outer-sandbox isolation of the toolchain, ``.lake/packages`` and ``Challenge``:
      1. Confirms frozen ``Challenge.lean`` SHA-256 is unchanged.
      2. Builds ``src/Lemmas/Disproof.lean`` under workspace build lock.
      3. Has ordinary Lean PROPOSE ``fun (h : <target statement>) => (<disproof_theorem> h : False)`` in a temporary
         gate-written bridge module (real instance priorities and default arguments), kernel-replays that bridge, the
         target, the disproof and their workspace closure onto the trusted base, kernel-checks the proposed term
         against ``P → False`` for the target's authentic statement ``P`` (fresh hypothesis; the target's
         placeholder proof may not be reached through any type or value), and requires ONLY ``STANDARD_AXIOMS``
         across the whole refutation (zero ``sorryAx``, zero ``native_decide`` / ``Lean.ofReduceBool``, no axiom
         declared in the workspace, including by ``Challenge``); see ``_DISPROOF_AUDIT_BODY``.
      4. On acceptance, marks the project ``disproved``, closes active campaigns, and emits ``project.disproved``.
    """
    proj = store.get_project(project_id, db_path=db_path)
    if not proj:
        raise KeyError(f"Project {project_id!r} not found.")

    disproof_ident = (disproof_theorem or "").strip()
    if not _SAFE_LEAN_IDENT_RE.fullmatch(disproof_ident):
        raise ValueError(f"Unsafe disproof_theorem identifier: {disproof_theorem!r}")

    theorems = proj.get("theorem_names") or []
    target_ident = (target_theorem or (theorems[0] if theorems else "")).strip()
    if not target_ident or not _SAFE_LEAN_IDENT_RE.fullmatch(target_ident):
        raise ValueError(f"Could not resolve a valid target_theorem (got {target_ident!r}).")
    if theorems and target_ident not in theorems:
        raise ValueError(f"target_theorem {target_ident!r} is not in frozen Challenge.lean theorems {theorems!r}.")

    rel_path = _validate_src_rel_path(module_path or "src/Lemmas/Disproof.lean")
    if rel_path == "src/Main.lean":
        raise ValueError("Disproof must live in a dedicated module (default src/Lemmas/Disproof.lean), not src/Main.lean.")
    module_name = _src_rel_to_module(rel_path)
    if not _SAFE_LEAN_IDENT_RE.fullmatch(module_name):
        raise ValueError(f"Unsafe Lean module name: {module_name!r}")

    r = runner or LeanRunner(load_runner_config())
    integrity = check_challenge_integrity(proj, runner=r)
    if not integrity["intact"]:
        return {
            "accepted": False,
            "stage": "challenge_integrity",
            "error": (
                "Challenge.lean hash mismatch: cannot accept disproof when statement file changed "
                f"(expected {integrity['expected_sha256'][:12]}, got {integrity.get('current_sha256', '')[:12]})."
            ),
        }

    # Quick pre-check blocking obvious cheat tokens before invoking lake build.
    if re.search(r"\b(?:sorry|admit|native_decide)\b", code or ""):
        return {
            "accepted": False,
            "stage": "static_guard",
            "error": "Disproof code contains forbidden token (sorry, admit, or native_decide).",
        }

    ws = proj["workspace_path"].rstrip("/")
    full_path = f"{ws}/{rel_path}"
    fq_disproof = disproof_ident.removeprefix("_root_.")
    fq_target = target_ident.removeprefix("_root_.")
    t0 = time.monotonic()
    rc_ax = 0
    out_ax = ""
    err_ax = ""
    recognized = False
    axioms: list[str] = []
    disallowed: list[str] = []
    rollback_warning: Optional[str] = None
    bridge_cleanup_warning: Optional[str] = None
    with _workspace_build_lock(ws):
        prev_existed, prev_content = _snapshot_file(r, full_path)
        if prev_existed is None or (prev_existed and prev_content is None):
            # Prior state unknown, or an existing file whose source could not be read: never write, build or roll
            # back this path (a rollback could delete real source, an overwrite could lose it for good).
            return _snapshot_failed_response(
                full_path,
                int((time.monotonic() - t0) * 1000),
                module=module_name,
                disproof_theorem=disproof_ident,
                target_theorem=target_ident,
            )
        wrote_file = False
        try:
            # Set before the write: a write that fails part-way may already have changed the file.
            wrote_file = True
            r.write_text(full_path, code.rstrip() + "\n")
            rc_build, out_build, err_build = _run_locked_lake_build(
                r,
                ws,
                ["Challenge", module_name],
                timeout=max(r.config.default_timeout_seconds, 180),
            )
            if rc_build != 0:
                # As in ``submit_lemma``: a real failed build may have compiled this module, so rebuild from the
                # restored source or remove its artifacts; only a busy lock (no build started) skips that.
                rollback_warning = _restore_file(
                    r, ws, full_path, module_name, prev_existed, prev_content,
                    rebuild_olean=(rc_build != _LOCK_BUSY_EXIT),
                )
            else:
                # Ordinary Lean elaboration PROPOSES the contradiction term in a temporary gate-written bridge module;
                # the kernel-replay audit then checks it (verdict only from the token report line). The bridge module
                # and its build outputs are always removed again.
                tag = secrets.token_hex(6)
                bridge_rel = f"src/Lemmas/PfBridge{tag}.lean"
                bridge_mod = _src_rel_to_module(bridge_rel)
                bridge_decl = f"pfAuditBridge_{tag}"
                bridge_full = f"{ws}/{bridge_rel}"
                try:
                    r.write_text(bridge_full, _bridge_source(module_name, fq_disproof, fq_target, bridge_decl))
                    rc_br, out_br, err_br = _run_locked_lake_build(
                        r, ws, [bridge_mod], timeout=max(r.config.default_timeout_seconds, 180)
                    )
                    if rc_br == _LOCK_BUSY_EXIT:
                        rc_ax, out_ax, err_ax = rc_br, out_br, err_br
                    elif rc_br != 0:
                        rc_ax, out_ax = rc_br, ""
                        err_ax = (
                            f"pf-gate: the contradiction bridge `fun (h : <statement of {fq_target}>) => "
                            f"({fq_disproof} h : False)` does not elaborate:\n" + (out_br + "\n" + err_br).strip()
                        )
                    else:
                        audit_token = new_audit_token()
                        rc_ax, out_ax, err_ax = _run_kernel_audit(
                            r,
                            ws,
                            _disproof_audit_body(module_name, fq_disproof, fq_target, bridge_mod, bridge_decl),
                            audit_token,
                            timeout=max(r.config.default_timeout_seconds, 120),
                        )
                        recognized, axioms = parse_audit_report(out_ax, audit_token, fq_disproof)
                finally:
                    bridge_cleanup_warning = _restore_file(r, ws, bridge_full, bridge_mod, False, None, rebuild_olean=True)
                disallowed = [a for a in axioms if a not in store.STANDARD_AXIOMS]
                if rc_ax != 0 or not recognized or disallowed:
                    rollback_warning = _restore_file(
                        r, ws, full_path, module_name, prev_existed, prev_content, rebuild_olean=True
                    )
        except BaseException:
            _restore_file(r, ws, full_path, module_name, prev_existed, prev_content, rebuild_olean=wrote_file)
            raise
    elapsed_ms = int((time.monotonic() - t0) * 1000)
    if rc_build == _LOCK_BUSY_EXIT or rc_ax == _LOCK_BUSY_EXIT:
        # Rolled back above (``rc != 0``; the bridge module is always removed): retryable, never a rejection verdict.
        busy_out = out_build + "\n" + err_build if rc_build == _LOCK_BUSY_EXIT else out_ax + "\n" + err_ax
        return _workspace_busy_response(
            busy_out,
            elapsed_ms,
            module=module_name,
            disproof_theorem=disproof_ident,
            target_theorem=target_ident,
            **_rollback_fields(rollback_warning, bridge_cleanup_warning),
        )
    combined_build = (out_build + "\n" + err_build).strip()
    if rc_build != 0:
        return {
            "accepted": False,
            "stage": "lake_build",
            "module": module_name,
            "output": combined_build[-3000:],
            "elapsed_ms": elapsed_ms,
            **_rollback_fields(rollback_warning),
        }

    combined_ax = (out_ax + "\n" + err_ax).strip()
    if not recognized and not combined_ax.startswith("pf-gate: the contradiction bridge"):
        combined_ax = (combined_ax + "\n" + _no_report_note(fq_disproof, rc_ax)).strip()
    if rc_ax != 0 or not recognized or disallowed:
        return {
            "accepted": False,
            "stage": "contradiction_bridge",
            "module": module_name,
            "disproof_theorem": disproof_ident,
            "target_theorem": target_ident,
            "axioms": axioms,
            "disallowed_axioms": disallowed,
            "output": combined_ax[-3000:],
            "elapsed_ms": elapsed_ms,
            **_rollback_fields(rollback_warning, bridge_cleanup_warning),
        }

    # Record a uniform verification receipt + log in the verifications ledger so disproofs carry
    # the same cryptographic audit trail (Challenge.lean SHA-256, Disproof SHA-256, axioms, log)
    # as verified proofs.
    try:
        disproof_sha = r.file_sha256(full_path)
    except Exception:
        disproof_sha = hashlib.sha256((code.rstrip() + "\n").encode("utf-8")).hexdigest()
    safe_ident_slug = re.sub(r"[^A-Za-z0-9_.-]+", "_", disproof_ident)
    log_path = f"{ws}/logs/disproof-{safe_ident_slug}.log"
    receipt_text = (
        f"mode: disproof\n"
        f"project_id: {project_id}\n"
        f"target_theorem: {target_ident}\n"
        f"disproof_theorem: {disproof_ident}\n"
        f"module_path: {rel_path}\n"
        f"challenge_sha256: {integrity['expected_sha256']}\n"
        f"disproof_sha256: {disproof_sha}\n"
        f"axioms: {json.dumps(axioms)}\n"
        f"bridge_exit_code: 0\n"
        f"--- bridge output ---\n"
        f"{combined_ax}\n"
    )
    try:
        r.run_bash('mkdir -p "$1/logs"', args=[ws], timeout=15)
        r.write_text(log_path, receipt_text)
    except Exception:
        pass

    verif = store.create_verification(
        project_id=project_id,
        mode="disproof",
        challenge_sha256=integrity["expected_sha256"],
        solution_sha256=disproof_sha,
        log_path=log_path,
        db_path=db_path,
    )
    verif = store.finish_verification(
        verification_id=verif["id"],
        status="accepted",
        exit_code=0,
        kernels=["lean-default (contradiction bridge)"],
        output_tail=receipt_text[-4000:],
        db_path=db_path,
    )

    get_lsp_pool().reset_workspace(ws)
    detail = store.mark_project_disproved(
        project_id=project_id,
        disproof_theorem=disproof_ident,
        target_theorem=target_ident,
        module_path=rel_path,
        witness_summary=witness_summary,
        axioms=axioms,
        code=code.rstrip() + "\n",
        worker_id=worker_id,
        db_path=db_path,
    )
    emit_event(
        "project.disproved",
        {
            "project_id": project_id,
            "disproof_theorem": disproof_ident,
            "target_theorem": target_ident,
            "axioms": axioms,
            "verification_id": verif["id"],
        },
    )
    return {
        "accepted": True,
        "stage": "disproved",
        "project": detail,
        "verification": verif,
        "module": module_name,
        "disproof_theorem": disproof_ident,
        "target_theorem": target_ident,
        "axioms": axioms,
        "elapsed_ms": elapsed_ms,
        # The verdict is unaffected, but a temporary bridge module that could not be removed is reported, not hidden.
        **({"cleanup_warning": bridge_cleanup_warning} if bridge_cleanup_warning else {}),
    }


def _comparator_checker_section(output: str) -> str:
    """Text after the last line starting with ``Exporting #[`` (the comparator's own checker output), else ``""``.

    A real ``lake comparator`` run emits two ``Exporting #[`` headers (Challenge, then Main) before any checker output
    begins. With fewer, the Main export never happened (e.g. Main failed to build after printing kernel-like lines),
    so there is no checker section and ``""`` is returned.
    """
    matches = list(_COMPARATOR_EXPORT_RE.finditer(output or ""))
    if len(matches) < 2:
        return ""
    return output[matches[-1].end() :]


def _comparator_solution_ok(output: str) -> bool:
    """The comparator's verdict line, at column 0, inside its checker section."""
    return any(line.rstrip() == _COMPARATOR_OK_LINE for line in _comparator_checker_section(output).splitlines())


def _parse_accepted_kernels(output: str, mode: str) -> list[str]:
    """Kernels whose receipt line appears in the checker section of ``output``, limited to those ``mode`` runs.

    The single derivation of kernel receipts, recorded only on ``accepted`` rows (reconcile); every non-accepted
    finalization (rejected, orphan ``error``, timeout) records ``[]``.
    """
    allowed = _MODE_KERNELS.get(str(mode or ""), frozenset())
    section = _comparator_checker_section(output)
    return [name for name, pat in _KERNEL_PATTERNS if name in allowed and pat.search(section)]


def _is_comparator_alive(runner: LeanRunner, log_path: str) -> Optional[bool]:
    """Return True if the detached comparator for ``log_path`` is still alive, False if gone, None if unknown.

    Ownership comes from the pid file the launcher writes as its very first action. The probe
    must not fall back to ``pgrep -f "$log_path"``: the probe's own shell carries the log path
    in its argv, so a crashed run is reported as alive, its verification row stays ``running``
    forever, and every later ``proof_verify`` for that project answers ``already_running``.
    The pid file is authoritative; an unreachable log directory reports ``None`` ("unknown")
    so reconciliation leaves the run alone unless the workspace itself is provably gone.
    """
    if not log_path:
        return None
    script = r"""
log="$1"
pidfile="${log}.pid"
logdir="$(dirname "$log")"
# "Cannot examine" is not "gone": reporting DEAD for a directory this process may not search
# would let reconciliation retire a comparator that is still running.
if [ ! -d "$logdir" ]; then
  echo "UNKNOWN"
  exit 0
fi
if [ ! -x "$logdir" ]; then
  echo "UNKNOWN"
  exit 0
fi
if [ ! -r "$pidfile" ]; then
  if [ -e "$pidfile" ]; then echo "UNKNOWN"; else echo "DEAD"; fi
  exit 0
fi
pid="$(tr -dc '0-9' < "$pidfile" 2>/dev/null)"
if [ -z "$pid" ]; then
  echo "UNKNOWN"
  exit 0
fi
if ! kill -0 "$pid" 2>/dev/null; then
  echo "DEAD"
  exit 0
fi
if ! args="$(ps -ww -p "$pid" -o args= 2>/dev/null)"; then
  echo "UNKNOWN"
  exit 0
fi
if [ -z "$args" ]; then
  echo "UNKNOWN"
  exit 0
fi
case "$args" in
  *"$log"*) echo "ALIVE"; exit 0 ;;
esac
echo "DEAD"
"""
    try:
        rc, out, _ = runner.run_bash(script, args=[log_path], timeout=10)
        if rc != 0:
            return None
        token = (out or "").strip().splitlines()[-1] if (out or "").strip() else ""
        if token == "ALIVE":
            return True
        if token == "DEAD":
            return False
    except Exception:
        return None
    return None


def _kill_comparator(runner: LeanRunner, log_path: str) -> None:
    """Terminate the detached comparator process tree for ``log_path`` so timed-out runs never orphan.

    Only the pid file is trusted. Killing every process whose argv mentions ``log_path`` would
    also match the caller that passed the path in its own command line (and this probe's own
    shell), i.e. a "cleanup" could terminate the process that asked for it.
    """
    if not log_path:
        return
    script = r"""
log="$1"
pidfile="${log}.pid"
kill_tree() {
  local p="$1"
  local sig="$2"
  for child in $(pgrep -P "$p" 2>/dev/null || true); do
    kill_tree "$child" "$sig"
  done
  kill "-$sig" "$p" 2>/dev/null || true
}
[ -f "$pidfile" ] || exit 0
p="$(tr -dc '0-9' < "$pidfile" 2>/dev/null)"
[ -n "$p" ] || exit 0
args="$(ps -ww -p "$p" -o args= 2>/dev/null || true)"
case "$args" in
  *"$log"*) ;;
  *) exit 0 ;;
esac
kill_tree "$p" TERM
sleep 1
kill_tree "$p" KILL
"""
    try:
        runner.run_bash(script, args=[log_path], timeout=15)
    except Exception:
        pass


RECONCILE_GRACE_SECONDS = 300.0


def _workspace_missing(runner: LeanRunner, workspace: str) -> bool:
    """True only when the workspace directory provably does not exist any more.

    A probed run can outlive a reconcile call; retiring it because a path was momentarily
    unreadable would throw away a verdict that the detached comparator still intends to write.
    """
    if not workspace:
        return False
    script = (
        'ws="$1"\n'
        'if [ -d "$ws" ]; then echo PRESENT; exit 0; fi\n'
        'parent="$(dirname "$ws")"\n'
        'if [ -d "$parent" ] && [ -x "$parent" ]; then echo MISSING; else echo UNKNOWN; fi\n'
    )
    try:
        rc, out, _ = runner.run_bash(script, args=[workspace], timeout=10)
    except Exception:
        return False
    return rc == 0 and (out or "").strip().splitlines()[-1:] == ["MISSING"]


def _effective_comparator_timeout(r: LeanRunner, mode: str) -> int:
    """The comparator run budget, shared by the launcher (``start_comparator``) and reconciliation."""
    raw = getattr(getattr(r, "config", None), "comparator_timeout_seconds", 7200)
    base_timeout = max(60, int(raw if raw is not None else 7200))
    return max(base_timeout, 14400) if mode == "paranoid" else base_timeout


def _finalize_orphan(
    running: dict[str, Any],
    *,
    project_id: str,
    reason: str,
    log_text: str = "",
    db_path: Optional[Path] = None,
) -> dict[str, Any]:
    """Close a ``running`` verification whose comparator is gone, so the project can verify again.

    An ``error`` row never carries kernel receipts: a failed build can print receipt-like lines (even fake export
    headers), so receipts are recorded only on ``accepted`` rows.
    """
    tail = f"{log_text[-5500:]}\n{reason}".strip() if log_text else reason
    finished = store.finish_verification(
        verification_id=running["id"],
        status="error",
        exit_code=None,
        kernels=[],
        output_tail=tail,
        db_path=db_path,
    )
    emit_event("verification.finished", {"project_id": project_id, "verification_id": running["id"]})
    return finished


def reconcile_running_verification(
    project_id: str,
    *,
    runner: Optional[LeanRunner] = None,
    db_path: Optional[Path] = None,
) -> Optional[dict[str, Any]]:
    """Recover a ``status='running'`` verification whose owning CLI worker exited while WSL finished.

    Inspects the comparator's ``.exit`` sentinel and log file in the workspace; if ``lake comparator``
    already finished (e.g. ``Your solution is okay!``) or the process died cleanly, finalizes the
    SQLite verification row and promotes the project to ``verified`` when accepted.
    """
    running = store.get_running_verification(project_id, db_path=db_path)
    if not running:
        return None
    log_path = str(running.get("log_path") or "").strip()
    if not log_path:
        # Without a log path the run can never be monitored: keeping the row ``running`` only
        # blocks every later proof_verify for this project.
        return _finalize_orphan(
            running,
            project_id=project_id,
            reason="[Verification row has no comparator log; marked errored so a fresh run can start.]",
            db_path=db_path,
        )

    try:
        r = runner or LeanRunner(load_runner_config())
    except Exception as exc:
        # A broken runner configuration says nothing about the comparator's state, and the
        # comparator may still be running for hours; every proof_verify path reports the failure.
        return {**running, "reconcile_note": f"runner unavailable: {exc}"}

    exit_path = f"{log_path}.exit"
    mode = str(running.get("mode") or "")

    def _sentinel_failure(kind: str, detail: Any) -> dict[str, Any]:
        # A failed probe or read of the exit sentinel is NOT a missing sentinel: treating it as one could close a
        # finished exit-0 run as an orphan. Within the comparator timeout, leave the row running so the next poll
        # retries; past it, stop a still-live comparator and close the row as ``error`` (never accepted), so a
        # permanently unreachable or unreadable sentinel cannot wedge the project.
        age_s = time.time() - float(running.get("started_at") or 0.0)
        if age_s <= _effective_comparator_timeout(r, mode):
            return {**running, "reconcile_note": f"comparator exit sentinel {kind}: {detail}"}
        if _is_comparator_alive(r, log_path) is True:
            _kill_comparator(r, log_path)
        return _finalize_orphan(
            running,
            project_id=project_id,
            reason=f"[Comparator exit sentinel {kind} after timeout: {detail}]",
            log_text="",
            db_path=db_path,
        )

    # At most two passes: a comparator can write its ``.exit`` sentinel and exit between the sentinel probe and the
    # liveness probe below, so a DEAD answer is only trusted after the sentinel is confirmed still absent.
    for attempt in range(2):
        exit_code: Optional[int] = None
        has_exit_file = False
        exit_exists = _probe_path_exists(r, exit_path)
        if exit_exists is None:
            return _sentinel_failure("unreachable", exit_path)
        if exit_exists:
            try:
                raw_bytes = _read_exit_sentinel_bytes(r, exit_path)
            except Exception as exc:
                return _sentinel_failure("unreadable", exc)
            # An empty file is a sentinel not written yet: the row stays running.
            if raw_bytes:
                has_exit_file = True
                # Only the exact raw bytes of a canonical ASCII decimal POSIX exit status (0..255), optionally followed
                # by one ``\n`` or ``\r\n``, count. No stripping: surrounding whitespace, extra newlines, NUL bytes,
                # ``+0``, ``0_0``, leading zeros or a value overflowing SQLite's 64-bit integers are malformed, never
                # 0, so the run is rejected below.
                m = re.fullmatch(rb"(0|[1-9][0-9]{0,2})(?:\r?\n)?", raw_bytes)
                exit_code = int(m.group(1)) if m and int(m.group(1)) <= 255 else None

        log_text = ""
        log_read_exc: Optional[Exception] = None
        try:
            # A failed existence probe is NOT a missing log: only a confirmed absence may reject below.
            log_exists = _probe_path_exists(r, log_path)
            if log_exists is None:
                log_read_exc = OSError(f"could not determine whether comparator log exists: {log_path}")
            elif log_exists:
                log_text = r.read_text(log_path)
        except Exception as exc:
            log_text = ""
            log_read_exc = exc

        solution_ok = _comparator_solution_ok(log_text)
        if has_exit_file and exit_code == 0 and log_read_exc is not None:
            # A finished, exit-0 run whose log could not be read: never judge it from an empty log. Within the
            # comparator timeout, leave the row running so the next poll retries (transient I/O); past it, close it as
            # ``error`` (never accepted) so a persistent read failure cannot wedge the row. A genuinely missing log
            # still rejects below.
            age_s = time.time() - float(running.get("started_at") or 0.0)
            effective_timeout = _effective_comparator_timeout(r, mode)
            if age_s <= effective_timeout:
                return {**running, "reconcile_note": f"comparator log unreadable: {log_read_exc}"}
            return _finalize_orphan(
                running,
                project_id=project_id,
                reason=f"[Comparator exited 0 but log remained unreadable after timeout: {log_read_exc}]",
                log_text="",
                db_path=db_path,
            )
        if has_exit_file:
            status = "accepted" if (exit_code == 0 and solution_ok) else "rejected"
            # Receipts only on an accepted row: a failed build can print receipt-like lines.
            kernels = _parse_accepted_kernels(log_text, mode) if status == "accepted" else []
            finished = store.finish_verification(
                verification_id=running["id"],
                status=status,
                exit_code=exit_code,
                kernels=kernels,
                output_tail=log_text[-6000:],
                db_path=db_path,
            )
            emit_event("verification.finished", {"project_id": project_id, "verification_id": running["id"]})
            return finished

        # If the record has been running past the grace window with no exit marker and no live
        # owner, mark it errored so a fresh verification can be started cleanly.
        age_s = time.time() - float(running.get("started_at") or 0.0)
        if age_s > RECONCILE_GRACE_SECONDS:
            alive = _is_comparator_alive(r, log_path)
            if alive is False:
                if attempt == 0 and _probe_path_exists(r, exit_path) is not False:
                    # The sentinel appeared (or cannot be probed) after the first look: re-read it on the second
                    # pass instead of discarding a run that just finished.
                    continue
                return _finalize_orphan(
                    running,
                    project_id=project_id,
                    reason="[Comparator worker process exited without writing a final verdict; retry proof_verify.]",
                    log_text=log_text,
                    db_path=db_path,
                )
            if alive is None:
                workspace = str((store.get_project(project_id, db_path=db_path) or {}).get("workspace_path") or "")
                if _workspace_missing(r, workspace):
                    return _finalize_orphan(
                        running,
                        project_id=project_id,
                        reason="[Comparator workspace directory no longer exists; retry proof_verify once it is recreated.]",
                        log_text=log_text,
                        db_path=db_path,
                    )
                return {**running, "reconcile_note": "comparator ownership unknown; left running"}
        return running
    return running


def start_comparator(
    *,
    project_id: str,
    mode: str = "plain",
    wait_seconds: int = 0,
    runner: Optional[LeanRunner] = None,
    db_path: Optional[Path] = None,
) -> dict[str, Any]:
    """Launch ``lake comparator`` asynchronously (never blocking HTTP routes beyond wait_seconds)."""
    if mode not in store.VALID_VERIFICATION_MODES:
        raise ValueError(f"mode must be 'plain' or 'paranoid' (got {mode!r}).")
    proj = store.get_project(project_id, db_path=db_path)
    if not proj:
        raise KeyError(f"Project {project_id!r} not found.")

    reconcile_running_verification(project_id, runner=runner, db_path=db_path)
    running = store.get_running_verification(project_id, db_path=db_path)
    if running:
        return {"verification": running, "already_running": True}

    r = runner or LeanRunner(load_runner_config())
    ws = proj["workspace_path"].rstrip("/")

    # Never spawn a second comparator in the same workspace: if an earlier verification still owns
    # a live comparator process - even one already marked error - report it instead of starting a
    # duplicate. (The old form probed a truncated ``comparator-`` prefix first, which no real run's
    # pid file is ever named after; the per-verification probe below is the real check.)
    for prev in (store.get_project_detail(project_id, db_path=db_path) or {}).get("verifications") or []:
        if str(prev.get("status") or "") in ("accepted", "rejected"):
            continue
        prev_log = str(prev.get("log_path") or "").strip()
        if prev_log and _is_comparator_alive(r, prev_log) is True:
            return {"verification": prev, "already_running": True}

    integrity = check_challenge_integrity(proj, runner=r)
    if not integrity["intact"]:
        raise ValueError(
            "Challenge.lean hash mismatch: the statement file changed since project creation "
            f"(expected {integrity['expected_sha256'][:12]}, got {integrity.get('current_sha256', '')[:12]})."
        )

    solution_sha = r.file_sha256(f"{ws}/src/Main.lean") if r.path_exists(f"{ws}/src/Main.lean") else ""
    ts = int(time.time())
    # A per-launch random nonce: two launches in the same second must never share a log / ``.exit`` file, or the new
    # verification could be reconciled from the previous run's verdict.
    log_path = f"{ws}/logs/comparator-{mode}-{ts}-{secrets.token_hex(8)}.log"

    verif = store.create_verification(
        project_id=project_id,
        mode=mode,
        challenge_sha256=integrity["current_sha256"],
        solution_sha256=solution_sha,
        log_path=log_path,
        db_path=db_path,
    )
    vid = verif["id"]
    emit_event("verification.started", {"project_id": project_id, "verification_id": vid, "mode": mode})

    done_evt = threading.Event()

    # Launch `lake comparator` as a truly detached OS process (Windows DETACHED_PROCESS / POSIX setsid)
    # so a short-lived Kanban CLI worker exiting after `wait_seconds` NEVER kills a long plain/paranoid run.
    flag = "--paranoid" if mode == "paranoid" else ""
    comparator_script = r"""
set -o pipefail
export PATH="$(lean --print-prefix 2>/dev/null)/bin:$PATH"
export RUST_MIN_STACK=134217728
ulimit -s unlimited 2>/dev/null || true
mkdir -p logs
log="$1"
flag="$2"
echo "$$" > "${log}.pid"
rc=0
if [ -n "$flag" ]; then
  lake comparator "$flag" > "$log" 2>&1 || rc=$?
else
  lake comparator > "$log" 2>&1 || rc=$?
fi
printf '%s\n' "$rc" > "${log}.exit.tmp" && mv -f "${log}.exit.tmp" "${log}.exit"
exit "$rc"
"""
    try:
        r.spawn_detached_bash(comparator_script, args=[log_path, flag], cwd=ws)
    except Exception as exc:
        store.finish_verification(
            verification_id=vid,
            status="error",
            exit_code=None,
            kernels=[],
            output_tail=f"Comparator launch error: {exc}",
            db_path=db_path,
        )
        emit_event("verification.finished", {"project_id": project_id, "verification_id": vid})
        latest = store.get_verification(vid, db_path=db_path) or verif
        return {"verification": latest, "already_running": False}

    effective_timeout = _effective_comparator_timeout(r, mode)

    def _poller() -> None:
        deadline = time.time() + float(effective_timeout)
        try:
            while time.time() < deadline:
                rec = reconcile_running_verification(project_id, runner=r, db_path=db_path)
                if not rec or rec.get("status") != "running":
                    return
                time.sleep(3.0)
            # Timed out waiting; check once more right on the boundary before stopping the process tree.
            rec = reconcile_running_verification(project_id, runner=r, db_path=db_path)
            if rec and rec.get("status") == "running":
                _kill_comparator(r, log_path)
                log_text = ""
                try:
                    if r.path_exists(log_path):
                        log_text = r.read_text(log_path)
                except Exception:
                    log_text = ""
                tail = (
                    (log_text[-5000:] + "\n" if log_text else "")
                    + f"[Comparator timed out after {effective_timeout}s and was stopped.]"
                ).strip()
                store.finish_verification(
                    verification_id=vid,
                    status="error",
                    exit_code=None,
                    kernels=[],  # a timed-out run is never accepted, so it carries no kernel receipts
                    output_tail=tail,
                    db_path=db_path,
                )
                emit_event("verification.finished", {"project_id": project_id, "verification_id": vid})
        except Exception as exc:
            logger.debug("Comparator poller stopped for %s: %s", project_id, exc)
        finally:
            done_evt.set()

    t = threading.Thread(target=_poller, name=f"proof-comparator-{vid}", daemon=True)
    t.start()

    clamped_wait = max(0, min(int(wait_seconds or 0), 45))
    if clamped_wait > 0:
        done_evt.wait(timeout=clamped_wait)

    latest = store.get_verification(vid, db_path=db_path) or verif
    return {"verification": latest, "already_running": False}
