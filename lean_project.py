"""Lean 4 workspace initialization, axiom-checked lemma submission, and async lake comparator gate."""

from __future__ import annotations

import errno
import hashlib
import json
import logging
import os
import re
import secrets
import threading
import time
from pathlib import Path
from typing import Any, Optional

from .events import emit_event
from .lean_lsp import get_lsp_pool
from .runner import SANDBOX_FAIL_EXIT, SANDBOX_REAP_FAIL_EXIT, LeanRunner, load_runner_config, sandbox_shell_prelude
from . import store

logger = logging.getLogger(__name__)

_AXIOMS_BODY = r"'([^\r\n]+)'\s+(?:(does not depend on any axioms)|depends on axioms:\s*\[([^\]]*)\])\s*$"
_AXIOMS_LINE_RE = re.compile(r"^\s*" + _AXIOMS_BODY, re.MULTILINE)
_SAFE_LEAN_IDENT_RE = re.compile(r"^[A-Za-z_][A-Za-z0-9_'.]*$")
# Kernel receipts in the comparator log. Layout of a real ``lake comparator`` log: ``Building Challenge``, build
# output, ``Build completed successfully``, ``Exporting #[...]``, ``Building Main``, build output, ``Build completed
# successfully``, ``Exporting #[...]``, then only the comparator's own checker output (``Running <kernel> kernel on
# solution``, optional checker detail lines, ``<kernel> kernel accepts the solution`` or ``... rejected the
# solution``), then ``Your solution is okay!``. Everything a submission prints while it is built lands in the
# ``Building Main`` block, including continuation lines of a multi-line message, which start at column 0.
# Receipt lines are therefore counted ONLY in the checker section: the text after the LAST line that starts with
# ``Exporting #[`` (no such line => no receipts). Patterns are anchored at column 0, and the list is capped by the
# mode the gate itself launched (``_MODE_KERNELS``). In an accepted run the comparator writes its last
# ``Exporting #[`` line after the solution's build has finished, so the list does not depend on anything printed
# during the build. What is still possible:
# * A run that is NOT accepted (rejected, error, timeout, orphan) may stop before the comparator's last export
#   line: a ``Main`` build that fails or is stopped after printing leaves either Challenge's export line or one the
#   build printed itself as the last one, so lines of the submission's choosing follow it. Within the launched mode
#   such a run's list can name a kernel that never ran; it is informational only.
# * A checker that echoes declaration names in its own section: lean4lean prints ``[anonymous]:thmDecl <decl>:
#   lean4lean took <ms>`` for slow declarations and ``uncaught exception: at <decl>: ...`` when it fails (published
#   rejected paranoid log). Those lines start with fixed text and never match on their own. But a declaration name
#   CAN contain line breaks: on Lean 4.35.0 ``theorem «a<LF>nanoda kernel accepts the solution<LF>b» : True :=
#   trivial`` (real line breaks inside the guillemets) elaborates, and the name prints as three raw lines, the
#   middle one starting at column 0. So a checker that echoes a declaration name inside its own section (lean4lean
#   does, for slow and for failing declarations) can be made to print a receipt line there. Such a line can only
#   name a kernel of the launched mode (``_MODE_KERNELS`` cap), and in an accepted run every checker the comparator
#   ran has accepted, so it can only add a kernel the comparator did not run.
# Acceptance never depends on this list (exit file, exit code 0 and the exact okay line decide).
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
_COMPARATOR_EXPORT_RE = re.compile(r"^Exporting #\[[^\r\n]*(?:\r?\n|$)", re.MULTILINE)
# Kernels each launched comparator mode runs (``start_comparator``: plain = nanoda + the Lean default kernel,
# ``--paranoid`` = all bundled checkers). Any other mode records no comparator kernel.
_MODE_KERNELS: dict[str, frozenset[str]] = {
    "plain": frozenset({"nanoda", "lean-default"}),
    "paranoid": frozenset(name for name, _ in _KERNEL_PATTERNS),
}


_WORKSPACE_LOCKS_GUARD = threading.Lock()
_SUBMIT_LOCK_NAME = ".pf-submit.lock"
_SUBMIT_LOCK_TIMEOUT_S = 900.0


class _WorkspaceLock:
    """Re-entrant per-workspace lock: an in-process ``RLock`` plus, on POSIX hosts that can see the workspace, a
    cross-process ``fcntl.flock`` on ``<ws>/.lake/.pf-submit.lock`` held for as long as the OUTERMOST holder in this
    process holds the lock. A whole submission (snapshot, gate-private Challenge compilation, Challenge build,
    submission build, re-verification, audit, cleanup) therefore runs under ONE lock that other gate processes on the
    same host respect too, on Linux and macOS alike (no ``flock`` CLI needed). On such a host the lock FAILS CLOSED:
    if the lock file cannot be opened (e.g. planted as a symlink, refused by ``O_NOFOLLOW``) or ``flock`` itself fails
    (``ENOLCK`` on NFS without lockd, some FUSE filesystems), ``__enter__`` raises ``OSError`` instead of running the
    submission unlocked. Where this process cannot see the workspace (Windows host driving WSL; test doubles) only the
    in-process lock is taken; there the shell snippets' per-run ``.lake/.pf-build.lock`` is the only cross-process
    serialization (it is released between runs). Disproof soundness does not rest on either lock:
    ``submit_disproof`` compiles ``Challenge`` directly into a gate-private directory no other process writes, so
    Challenge provenance is independent of ``.lake/build`` exclusivity on the Linux backends (host IPC confined and
    every descendant reaped); best-effort backends (macOS ``sandbox-exec``, bwrap without its seccomp filter) fail
    closed unless the operator sets ``PROOF_FINDER_ALLOW_BEST_EFFORT_SANDBOX=1`` (also implied by
    ``PROOF_FINDER_ALLOW_UNSANDBOXED_BUILD=1``). A ``.lake`` symlink is refused
    before anything is created or opened through it. The shell snippets take
    ``.lake/.pf-build.lock`` (a distinct file, so no self-deadlock) around each Lake run, which also serializes
    against processes such as the ``lake serve`` manifest step that do not go through this lock."""

    def __init__(self, ws: str) -> None:
        self.ws = ws
        self._rlock = threading.RLock()
        self._depth = 0
        self._fd: Optional[int] = None

    @property
    def holds_file_lock(self) -> bool:
        """True while this process holds the cross-process ``flock`` (not just the in-process lock)."""
        return self._fd is not None

    def _acquire_file_lock(self) -> None:
        if os.name != "posix" or not os.path.isdir(self.ws):  # WSL paths / test doubles: in-process lock only
            return
        import fcntl  # always present on POSIX

        lake = os.path.join(self.ws, ".lake")
        path = os.path.join(lake, _SUBMIT_LOCK_NAME)
        # A planted ``.lake`` symlink is refused BEFORE anything is created: ``makedirs`` and the lock-file open would
        # follow it (``O_NOFOLLOW`` guards only the last component).
        if os.path.islink(lake):
            raise OSError(errno.ELOOP, f"cannot open the cross-process submit lock {path}: {lake} is a symlink")
        try:
            os.makedirs(lake, exist_ok=True)
            fd = os.open(path, os.O_RDWR | os.O_CREAT | os.O_NOFOLLOW | os.O_CLOEXEC, 0o644)
        except OSError as exc:
            raise OSError(exc.errno, f"cannot open the cross-process submit lock {path}: {exc.strerror or exc}") from exc
        deadline = time.monotonic() + _SUBMIT_LOCK_TIMEOUT_S
        while True:
            try:
                fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
                break
            except BlockingIOError:
                if time.monotonic() > deadline:
                    os.close(fd)
                    raise TimeoutError(f"could not acquire {path} within {_SUBMIT_LOCK_TIMEOUT_S}s")
                time.sleep(0.05)
            except OSError as exc:
                os.close(fd)
                raise OSError(exc.errno, f"cannot flock the cross-process submit lock {path}: {exc.strerror or exc}") from exc
        self._fd = fd

    def __enter__(self) -> "_WorkspaceLock":
        self._rlock.acquire()
        if self._depth == 0:
            try:
                self._acquire_file_lock()
            except BaseException:
                self._rlock.release()
                raise
        self._depth += 1
        return self

    def __exit__(self, *exc: Any) -> None:
        self._depth -= 1
        try:
            if self._depth == 0 and self._fd is not None:
                fd, self._fd = self._fd, None
                os.close(fd)  # releases the flock
        finally:
            self._rlock.release()


_WORKSPACE_LOCKS: dict[str, _WorkspaceLock] = {}


def _workspace_build_lock(ws: str) -> _WorkspaceLock:
    key = ws.rstrip("/")
    with _WORKSPACE_LOCKS_GUARD:
        lk = _WORKSPACE_LOCKS.get(key)
        if lk is None:
            lk = _WorkspaceLock(key)
            _WORKSPACE_LOCKS[key] = lk
        return lk


_CHALLENGE_OLEAN = ".lake/build/lib/lean/Challenge.olean"


def _run_locked_lake_build(
    r: LeanRunner,
    ws: str,
    modules: list[str],
    *,
    timeout: int = 240,
    protect_challenge: bool = False,
) -> tuple[int, str, str]:
    """Run ``lake build`` confined, under an in-process RLock and cross-process ``flock`` on ``.lake/.pf-build.lock``.

    The lock is taken by the outer wrapper shell BEFORE entering the OS sandbox (``runner._SANDBOX_SHELL_LIB``), so
    ``<ws>/.lake`` itself stays read-only inside it: the build (and any ``#eval``/``initialize`` code it elaborates)
    can write ONLY ``<ws>/.lake/build`` (granted only when it is a real directory inside the workspace, never a
    symlink; checked before anything is created), a fresh scratch ``$TMPDIR`` and ``/dev/null``. What else is confined
    depends on the backend (``runner._sandbox_metadata``): on Linux (bwrap with its seccomp filter, or Landlock) there
    is no network and no host IPC (``socket(2)`` denied for every family, plus empty net/IPC namespaces and masked
    ``/run`` under bwrap), and every process the build starts is killed and reaped before this call returns (bwrap PID
    namespace; Landlock supervisor group-killing the build's process group, which no descendant can leave), or the
    run fails with exit 124 (``runner.SANDBOX_REAP_FAIL_EXIT``: the Landlock supervisor could not reap every
    descendant within its bound). macOS ``sandbox-exec`` and bwrap without its seccomp filter are best effort
    (``host_ipc_confined`` False) and are used only on explicit operator opt-in
    (``PROOF_FINDER_ALLOW_BEST_EFFORT_SANDBOX=1``); otherwise the build fails closed (exit 125). Under
    ``sandbox-exec`` there is no network and no writes outside the listed paths, but ``mach-lookup`` stays reachable
    and descendants are NOT reaped. The workspace sources, ``Challenge.lean``, the lakefile and manifest,
    ``<ws>/.lake/packages``, the toolchain, ``$HOME`` and the ledger database are all read-only (file content: no
    writes, truncation, creation, removal or renames; Landlock, which requires ABI >= 3 for truncation, does not
    restrict metadata syscalls such as ``chmod``/``utimensat``). Lake's artifact cache is
    disabled (``LAKE_NO_CACHE``) and pointed at scratch (``LAKE_CACHE_DIR``), so a read-only ``~/.cache/lake`` never
    fails the build. With ``protect_challenge`` and bwrap, ``.lake/build``'s ``Challenge.olean`` (and its parts) are
    additionally bound read-only; ``submit_disproof`` re-verifies their digests after the build, but the disproof audit
    never reads them (it reads ``Challenge`` compiled directly into a gate-private directory). With no working backend
    the build fails closed (exit 125) unless ``PROOF_FINDER_ALLOW_UNSANDBOXED_BUILD=1``. Prevents parallel worker
    processes from colliding on Lake's ``.olean`` files while keeping read-only ``lean_check`` LSP checks and
    ``math_python`` runs fully parallel.
    """
    protect = "1" if protect_challenge else "0"
    script = sandbox_shell_prelude() + (
        "pf_lean_env || exit $?\n"
        "pf_check_build_dir || exit $?\n"
        "pf_check_lake_dir pf-build || exit $?\n"
        "if command -v flock >/dev/null 2>&1; then\n"
        "  exec 9>.lake/.pf-build.lock || exit 1\n"
        "  flock -w 300 9 || { echo 'pf-build: could not acquire .lake/.pf-build.lock' >&2; exit 75; }\n"
        "fi\n"
        "pf_ensure_manifest || exit $?\n"
        "pf_ensure_lake_config || exit $?\n"
        'mkdir -p "$PF_SCRATCH/lake-cache" || exit 1\n'
        'PF_RW=("$ws/.lake/build" "$PF_SCRATCH" /dev/null)\n'
        "PF_RO_FILES=()\n"
        f"if [ {protect} = 1 ]; then\n"
        f'  for f in "$ws/{_CHALLENGE_OLEAN}"*; do [ -f "$f" ] && PF_RO_FILES+=("$f"); done\n'
        "fi\n"
        'TMPDIR="$PF_SCRATCH" LAKE_NO_CACHE=true LAKE_CACHE_DIR="$PF_SCRATCH/lake-cache" '
        "pf_sandbox_run lake build \"$@\" </dev/null 9>&-\n"
    )
    with _workspace_build_lock(ws):
        get_lsp_pool().close_workspace_documents(ws)
        return r.run_bash(script, args=modules, cwd=ws, timeout=timeout)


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


def _validate_src_rel_path(rel_path: str) -> str:
    norm = (rel_path or "src/Main.lean").replace("\\", "/").strip().lstrip("/")
    parts = [p for p in norm.split("/") if p]
    if len(parts) < 2 or parts[0] != "src" or not parts[-1].endswith(".lean"):
        raise ValueError(f"Writable Lean files must live under src/*.lean (got {rel_path!r}).")
    if any(p in (".", "..") for p in parts):
        raise ValueError(f"Path traversal not allowed: {rel_path!r}")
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
    is given, only lines carrying that audit invocation's token are read at all.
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


def _no_report_note(decl_name: str, rc: int) -> str:
    return (
        f"pf-gate: no authenticated audit report for '{decl_name}' (rc={rc}); the audit must print exactly one "
        "report line carrying this invocation's token as its last stdout line"
    )


def new_audit_token() -> str:
    """Fresh unguessable token for ONE audit invocation (see ``parse_audit_report``)."""
    return secrets.token_hex(16)


def parse_audit_report(stdout: str, token: str, decl_name: str) -> tuple[bool, list[str]]:
    """Read an audit's verdict from the one report line carrying THIS invocation's token.

    Why a token at all: anything that executes inside the audit process can write to stdout and
    can call ``IO.Process.exit``. Code of the submission's own modules never runs there (they are
    never imported), but the ``initialize`` blocks of the pinned toolchain/package objects do run
    when the trusted base's extension state is loaded, and elaborating the replayed types can run
    tactic syntax that travels inside a type (an ``autoParam`` binder). Such code could print a
    clean-looking report line and exit 0 before any kernel check. It does not hold the token the
    Python gate freshly generated for this invocation and injected into the script, so requiring
    the token is what makes the verdict channel unforgeable.
    Accepted only if there is EXACTLY ONE token-carrying report line and nothing but whitespace
    follows it on stdout (i.e. it is the last non-empty stdout line, which the audit's ``main``
    prints as its final act), for the expected declaration. The caller additionally requires exit
    code 0, which only ``main`` returning normally produces.
    """
    matches = list(_audit_report_re(token).finditer(stdout or ""))
    if len(matches) != 1:
        return False, []
    m = matches[0]
    if (stdout or "")[m.end() :].strip():
        return False, []
    return parse_print_axioms(m.group(0), decl_name=decl_name, token=token)


# --- Kernel-replay audit -----------------------------------------------------------------------------------
# Execution model: the audit script defines ``main`` and is run as ``$sysroot/bin/lean --stdin --run`` with a clean,
# trusted-only environment inside the read-only, networkless OS sandbox (never via ``lake env lean``; see
# ``_run_locked_lean_audit``). Lean's driver
# (``Lean/Shell.lean`` in v4.35.0) first elaborates the whole script (``runFrontend``) and only after the frontend
# has returned calls ``main`` (``runMain``); no command is elaborated and no linter runs after ``main`` starts. An
# elaboration error exits 1 without running ``main``; an uncaught exception from ``main`` prints
# ``uncaught exception: <msg>`` and exits 1. This matters because importing the trusted base WITH extension state
# (disproof audit) runs the ``initialize`` blocks of those modules, which may register linters in the
# process-global ``lintersRef``. Inside a live frontend (``#eval``) the frontend would afterwards run those linters
# against its own environment, which never imported the packages, and Lean PANICs ("invalid environment extension
# has been accessed"); with ``--run`` the process ends when ``main`` returns.
# What the audit process executes: the audit script itself (it only ``import Lean``), and the ``initialize``
# blocks of toolchain and pinned-package modules that Lean runs when it loads their extension state (the
# disproof audit's ``importModules (loadExts := true)``; the lemma audit loads no extension state). The submitted
# module and every other workspace module are never imported or elaborated, so their syntax, macros, elaborators
# and ``initialize`` blocks never run (``#print axioms`` hijacks and deprecation-text spoofs are inert). The audit
# reads the compiled module data of the submission and of every worker-controlled module it depends on (objects
# read from ``<workspace>/.lake/build/lib/lean`` explicitly, including ``Challenge``), and re-checks the needed
# declarations with ``Lean.Kernel.Environment.replay`` on top of a base that contains ONLY modules resolved from the
# pinned toolchain sysroot or ``<workspace>/.lake/packages`` (pinned external packages); the search path holds only
# those directories, and a workspace object that shadows a trusted-base module is rejected (``pfCollect``). Unsafe,
# partial, missing or skipped declarations and any replay failure are rejected; axioms are collected from the
# re-checked environment. Trust that remains: the toolchain and external package objects (including their
# ``initialize`` code, which the disproof audit runs; builds cannot modify them because every build is OS-confined to
# ``<workspace>/.lake/build``), and the frozen ``Challenge.lean`` itself: ``submit_disproof`` copies it (SHA-256
# checked) into a fresh gate-private ``<workspace>/.lake/.pf-ch-<token>/``, compiles it THERE with the toolchain's
# ``lean`` against the trusted-only search path (``.lake/build`` read-only and not on ``LEAN_PATH``), digests the
# objects in that directory, and the disproof audit reads ``Challenge`` only from it -- a directory no confined build,
# no surviving process and no concurrent gate is ever granted write access to.
_AUDIT_PRELUDE = r"""import Lean
open Lean Meta

-- Fail by throwing out of ``main`` (run by ``lean --run``): Lean prints ``uncaught exception: pf-audit: <msg>``
-- and exits 1, after everything already written to stdout.
def pfFail {α : Type} (msg : String) : IO α :=
  throw (IO.userError s!"pf-audit: {msg}")

-- Verdict channel. ``pfTok`` is a random token the Python gate generates for THIS invocation and injects as a Lean
-- string literal; the gate reads the verdict only from a report line carrying it (see ``parse_audit_report``), and
-- requires exactly one such line, last on stdout, with exit code 0. Why: any code that runs inside the audit process
-- can print and can call ``IO.Process.exit`` -- the ``initialize`` blocks of the pinned toolchain/package objects run
-- here, and tactic syntax can travel inside a replayed type (``autoParam``). Only a token such code does not hold
-- makes the line the gate reads unforgeable. ``pfReport`` is the audit's last stdout write on the accepting path.
def pfTok : String := __TOKEN__

def pfReport (decl : Name) (axs : Array Name) : IO Unit := do
  if axs.isEmpty then
    IO.println s!"pf-audit-{pfTok}: '{decl}' does not depend on any axioms"
  else
    IO.println s!"pf-audit-{pfTok}: '{decl}' depends on axioms: {(axs.qsort Name.lt).toList}"
  (← IO.getStdout).flush
  (← IO.getStderr).flush

structure PfClosure where
  localMods : Array Name := #[]
  trusted : Array Import := #[]
  consts : Std.HashMap Name ConstantInfo := {}
  owners : Std.HashMap Name (Array Name) := {}

-- Lean lets several modules export the SAME theorem: equation theorems (``f.eq_1``, ``f.eq_def``) are realized on
-- demand in every module that unfolds/simps ``f``, and importing two such modules is legal because
-- ``importModules`` merges them when one subsumes the other (``subsumesInfo``, Lean/Environment.lean in v4.35.0:
-- same name, type, levelParams and ``all``). Do NOT re-tighten this to "one owner per name". We are stricter than
-- Lean: both must be ``thmInfo`` with identical values too; every other duplicate (definitions, axioms,
-- inductives, constructors, recursors, differing theorems) is rejected.
def pfSameRealizedThm : ConstantInfo → ConstantInfo → Bool
  | .thmInfo a, .thmInfo b =>
    a.name == b.name && a.levelParams == b.levelParams && a.type == b.type && a.value == b.value && a.all == b.all
  | _, _ => false

-- Compiled data of a worker-controlled module (all ``module``-system parts, so private proofs are replayed too).
def pfReadLocal (f : System.FilePath) : IO ModuleData := do
  let (main, _) ← readModuleData f
  if !main.isModule then return main
  let parts ← readModuleDataParts #[f, ⟨f.toString ++ ".server"⟩, ⟨f.toString ++ ".private"⟩]
  let some (d, _) := parts.back? | pfFail s!"cannot read module parts of {f}"
  return d

-- Audit roots, fixed by the Python gate OUTSIDE the worker's reach: ``LEAN_SYSROOT`` is the toolchain prefix (realpath)
-- and ``PF_AUDIT_WS`` the workspace realpath; the gate starts THIS binary (``$sysroot/bin/lean``) directly with a
-- clean environment. ``LEAN_PATH`` holds only trusted directories (toolchain and ``<ws>/.lake/packages``); the
-- workspace build directory is never on it, so ``searchPathRef`` (hence ``import Lean`` and ``importModules`` of the
-- trusted base, with every transitive import of ``Init``/``Std``/``Lean``/packages) can never resolve into
-- ``<ws>/.lake/build``. Worker-built objects are read only from the explicit ``pfBuildLib`` path.
def pfRoots : IO (String × String) := do
  let some sr ← IO.getEnv "LEAN_SYSROOT" | pfFail "LEAN_SYSROOT is not set by the gate"
  let some w ← IO.getEnv "PF_AUDIT_WS" | pfFail "PF_AUDIT_WS is not set by the gate"
  let sysroot := (← IO.FS.realPath sr).toString
  let ws := (← IO.FS.realPath w).toString
  let app := (← IO.FS.realPath (← IO.appPath)).toString
  unless app == sysroot ++ "/bin/lean" || app == sysroot ++ "/bin/lean.exe" do
    pfFail s!"audit binary {app} is not the toolchain's lean under {sysroot}"
  return (sysroot, ws)

def pfBuildLib (ws : String) : System.FilePath := ⟨ws ++ "/.lake/build/lib/lean"⟩

def pfTrustedDir (sysroot ws p : String) : Bool :=
  p == sysroot || p.startsWith (sysroot ++ "/") || p.startsWith (ws ++ "/.lake/packages/")

-- Every directory on the search path must be the toolchain's or a pinned package's (by realpath).
def pfCheckSearchPath (sysroot ws : String) : IO Unit := do
  for d in (← searchPathRef.get) do
    let p ← try pure (← IO.FS.realPath d).toString catch _ => pfFail s!"search path entry {d} cannot be resolved"
    unless pfTrustedDir sysroot ws p do
      pfFail s!"search path entry {d} resolves outside the toolchain and pinned packages: {p}"

-- Record the constants of collected workspace module ``m`` (data ``d``) for replay.
def pfAddConsts (m : Name) (d : ModuleData) : StateT PfClosure IO Unit := do
  for c in d.constants do
    match (← get).consts[c.name]? with
    | some prev =>
      -- One entry is kept for replay; the identical duplicate only records ``m`` as a further owner.
      unless pfSameRealizedThm prev c do pfFail s!"constant {c.name} is declared by two workspace modules"
      modify fun s => { s with owners := s.owners.insert c.name ((s.owners.getD c.name #[]).push m) }
    | none => modify fun s => { s with consts := s.consts.insert c.name c, owners := s.owners.insert c.name #[m] }

-- Provenance by resolved object location, never by name. ``m`` is looked up BOTH in the workspace build directory
-- (``pfBuildLib``) and on the trusted-only search path:
-- * in both: fail closed (a workspace object shadowing a trusted-base module);
-- * only in the workspace build: must resolve (realpath) inside ``<ws>/.lake/build/`` (no symlink escaping it); it is
--   read with ``pfReadLocal`` and kernel-replayed with the rest of the closure;
-- * otherwise on the search path only: must resolve inside the toolchain or ``<ws>/.lake/packages/``; trusted base.
-- ``ch?`` (disproof audit): the frozen ``Challenge`` object, read ONCE by the caller from the gate-private directory
-- (``PF_AUDIT_CHALLENGE_DIR``). ``Challenge`` then never resolves through the writable ``.lake/build`` (its data is
-- this value, replayed like any workspace module), it may not shadow a trusted module, and EVERY direct import of it
-- must resolve to the trusted base and not exist in the workspace build: the target statement is only as frozen as
-- what ``Challenge`` imports, so this turns that assumption into a checked invariant.
partial def pfCollect (sysroot ws : String) (ch? : Option ModuleData) (m : Name) : StateT PfClosure IO Unit := do
  if (← get).localMods.contains m || (← get).trusted.any (·.module == m) then return
  let localF := modToFilePath (pfBuildLib ws) m "olean"
  let trustedF? ← SearchPath.findModuleWithExt (← searchPathRef.get) "olean" m
  if m == `Challenge then
    if let some d := ch? then
      if let some t := trustedF? then pfFail s!"module {m} shadows trusted-base module {t}"
      for i in d.imports do
        if (← (modToFilePath (pfBuildLib ws) i.module "olean").pathExists) then
          pfFail s!"Challenge imports {i.module}, a workspace module; Challenge may import only the trusted base"
        let some t ← SearchPath.findModuleWithExt (← searchPathRef.get) "olean" i.module
          | pfFail s!"Challenge import {i.module} is not in the trusted base"
        let p := (← IO.FS.realPath t).toString
        unless pfTrustedDir sysroot ws p do
          pfFail s!"Challenge import {i.module} resolves outside the toolchain and pinned packages: {p}"
      modify fun s => { s with localMods := s.localMods.push m }
      pfAddConsts m d
      for i in d.imports do pfCollect sysroot ws ch? i.module
      return
  let isLocal ← localF.pathExists
  if isLocal then
    if let some t := trustedF? then pfFail s!"module {m} shadows trusted-base module {t}"
    let p := (← IO.FS.realPath localF).toString
    unless p.startsWith (ws ++ "/.lake/build/") do
      pfFail s!"workspace module {m} resolves outside the workspace build directory: {p}"
    modify fun s => { s with localMods := s.localMods.push m }
    let d ← pfReadLocal localF
    pfAddConsts m d
    for i in d.imports do pfCollect sysroot ws ch? i.module
  else
    let some t := trustedF? | pfFail s!"module {m} not found in the workspace build or the trusted search path"
    let p := (← IO.FS.realPath t).toString
    unless pfTrustedDir sysroot ws p do
      pfFail s!"module {m} resolves outside the toolchain, external packages and workspace build: {p}"
    modify fun s => { s with trusted := s.trusted.push { module := m } }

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

-- Kernel-replay ``roots`` (each paired with the module that must declare it) and their worker-controlled
-- dependency closure onto a trusted base. Returns the re-checked environment (with trusted extension state
-- only when ``loadExts``), the replayed constants, the axioms DECLARED in that replayed closure, and every
-- constant of the collected workspace modules (NOT replayed; see ``pfReplayExtra``). Every legitimate
-- standard axiom lives in the trusted base, so callers reject any workspace axiom (see ``pfRejectWorkspaceAxioms``)
-- regardless of its name: with an empty (``prelude``) base a workspace ``axiom propext`` would replay cleanly.
def pfReplay (mods : Array Name) (roots : Array (Name × Name)) (loadExts : Bool) (ch? : Option ModuleData := none) :
    IO (Environment × Kernel.Environment × Std.HashMap Name ConstantInfo × Array Name ×
      Std.HashMap Name ConstantInfo) := do
  let (sysroot, ws) ← pfRoots
  pfCheckSearchPath sysroot ws
  let ((), cl) ← (mods.forM (pfCollect sysroot ws ch?)).run ({} : PfClosure)
  for m in mods do
    unless cl.localMods.contains m do pfFail s!"module {m} is not a workspace-built module"
  for (r, m) in roots do
    let some ci := cl.consts[r]? | pfFail s!"declaration {r} not found in workspace module {m}"
    -- ``m`` must be among the modules declaring ``r`` (several only for identical realized theorems, see above).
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
  -- Extension state (and hence initializers) is loaded only for trusted-base modules; workspace modules are
  -- never imported, so their extension entries and ``initialize`` blocks are never loaded or run. The trusted
  -- blocks run here, inside ``main`` after the frontend has finished (``lean --run``), so anything they register
  -- (e.g. linters in ``lintersRef``) is never applied to a frontend environment.
  if loadExts then unsafe enableInitializersExecution
  let base ← importModules cl.trusted {} (loadExts := loadExts)
  for (r, _) in roots do
    if base.contains r then pfFail s!"declaration {r} already exists in the trusted base"
  let kenv ← try
      base.toKernelEnv.replay todo
    catch e => pfFail s!"kernel replay rejected the submission: {e}"
  for (r, _) in roots do
    match kenv.find? r with
    | some ci => unless ci.type == cl.consts[r]!.type do pfFail s!"kernel replay produced a different {r}"
    | none => pfFail s!"kernel replay skipped declaration {r}"
  return (base, kenv, todo, wsAxioms, cl.consts)

-- Kernel-replay the workspace closure of ``uses`` that is not yet in ``kenv`` (``done`` = already replayed), with the
-- same unsafe/partial rules as ``pfReplay``. (Workspace axioms are audited by the caller over the bridge closure.)
def pfReplayExtra (kenv : Kernel.Environment) (consts : Std.HashMap Name ConstantInfo) (done : NameSet)
    (uses : Array Name) : IO Kernel.Environment := do
  let ((), needed) ← (uses.forM fun c => pfNeeded consts c).run done
  let mut extra : Std.HashMap Name ConstantInfo := {}
  for n in needed do
    if done.contains n then continue
    let ci := consts[n]!
    if ci.isUnsafe || ci.isPartial then pfFail s!"dependency {n} is unsafe or partial and cannot be kernel-checked"
    extra := extra.insert n ci
  if extra.isEmpty then return kenv
  try kenv.replay extra
  catch e => pfFail s!"kernel replay rejected the submission: {e}"

-- Called after ``pfReport`` (so the reported axiom list stays accurate): a non-empty result fails the audit.
def pfRejectWorkspaceAxioms (wsAxioms : Array Name) : IO Unit := do
  unless wsAxioms.isEmpty do
    pfFail s!"workspace modules declare axioms {(wsAxioms.qsort Name.lt).toList}; only trusted-base axioms are allowed"

-- Elaboration-only copy of the replayed constants on the imported trusted base (keeps its realization context
-- and trusted extension state). Never used for acceptance: terms built here are re-checked against the
-- kernel-replayed environment.
partial def pfAddElab (consts : Std.HashMap Name ConstantInfo) (n : Name) :
    StateT (Environment × NameSet) IO Unit := do
  if (← get).2.contains n then return
  let some ci := consts[n]? | return
  modify fun (e, s) => (e, s.insert n)
  match ci with
  | .ctorInfo v => pfAddElab consts v.induct; return
  | .recInfo v => for x in v.all do pfAddElab consts x
                  return
  | _ => pure ()
  if (← get).1.contains n then return
  let (decl, chk) ← match ci with
    | .defnInfo v => pure (Declaration.defnDecl v, false)
    | .thmInfo v => pure (Declaration.thmDecl v, false)
    | .opaqueInfo v => pure (Declaration.opaqueDecl v, false)
    | .axiomInfo v => pure (Declaration.axiomDecl v, false)
    | .inductInfo v => do
      for o in v.all do modify fun (e, s) => (e, s.insert o)
      let mut types : List InductiveType := []
      for o in v.all do
        let some oi := consts[o]? | pfFail s!"missing inductive {o}"
        for d in oi.getUsedConstantsAsSet do pfAddElab consts d
        let mut ctors : List Constructor := []
        for c in oi.inductiveVal!.ctors do
          let some cc := consts[c]? | pfFail s!"missing constructor {c}"
          for d in cc.getUsedConstantsAsSet do pfAddElab consts d
          ctors := ctors ++ [{ name := c, type := cc.type }]
        types := types ++ [{ name := o, type := oi.type, ctors }]
      pure (Declaration.inductDecl v.levelParams v.numParams types false, true)
    | _ => pfFail s!"unexpected replayed constant {n}"
  for d in ci.getUsedConstantsAsSet do pfAddElab consts d
  match (← get).1.addDeclCore 0 0 decl none (doCheck := chk) with
  | .ok e => modify fun (_, s) => (e, s)
  | .error _ => pfFail s!"cannot load replayed constant {n} for elaboration"
"""

_LEMMA_AUDIT_BODY = r"""
def main : IO Unit := do
  let (sysroot, ws) ← pfRoots
  initSearchPath sysroot
  pfCheckSearchPath sysroot ws
  let decl : Name := __DECL__.toName
  let mod : Name := __MODULE__.toName
  let (_, kenv, _, wsAxioms, _) ← pfReplay #[mod] #[(decl, mod)] false
  let env := Environment.ofKernelEnv kenv
  let ctx : Core.Context := { fileName := "<pf-audit>", fileMap := default }
  let (axs, _) ← (collectAxioms decl : CoreM (Array Name)).toIO ctx { env }
  pfReport decl axs
  pfRejectWorkspaceAxioms wsAxioms
"""

# Disproof audit. The target statement is only as frozen as everything ``Challenge.lean`` imports, so the audit reads
# ``Challenge`` from the gate-private directory and rejects any direct import of it that is not trusted-base
# (``pfCollect``; the gate-private compilation already fails for such a Challenge, since only the trusted base is on
# its search path).
_DISPROOF_AUDIT_BODY = r"""
def pfOpenImplicit (e : Expr) : MetaM Expr := do
  let mut e := e
  repeat
    let ty ← whnf (← inferType e)
    match ty with
    | .forallE _ dom _ bi =>
      if bi.isExplicit then break
      e := mkApp e (← mkFreshExprMVar dom)
    | _ => break
  return e

-- Closed witnesses for generic non-class leftovers.
def pfDefault? (ty : Expr) : Option Expr :=
  if ty.isConstOf ``Nat then some (mkNatLit 0)
  else if ty.isConstOf ``Bool then some (mkConst ``Bool.false)
  else if ty.isConstOf ``Unit then some (mkConst ``Unit.unit)
  else if ty.isConstOf ``Int then some (mkApp (mkConst ``Int.ofNat) (mkRawNatLit 0))
  else if ty == mkSort Level.zero then some (mkConst ``True)
  else none

-- Workspace classes and instances, derived from the replayed workspace CONSTANTS (never from the extension entries
-- of the untrusted objects, and without importing them, so no workspace ``initialize`` block or attribute handler
-- runs): every workspace inductive is offered to ``addClass`` and every workspace constant whose result type is a
-- class application to ``addInstance``; whatever Lean refuses to register is skipped. This only changes the
-- elaboration-only environment used to SEARCH for a bridge, so over-approximating (e.g. treating a plain workspace
-- structure as a class) is sound: the bridge found is accepted only after the workspace constants it uses are
-- kernel-replayed (``pfReplayExtra``), the bridge itself is kernel-checked in that replayed environment, and its
-- axioms are audited (workspace axioms rejected; only frozen Challenge statement axioms are exempt, see the audit).
-- Reducibility first: an ``abbrev`` lives in extension state, which is never loaded for workspace modules, but its
-- ``ReducibilityHints.abbrev`` is part of the replayed constant itself. Restoring ``@[reducible]`` for exactly those
-- definitions lets instance search see through them (``Inhabited Idx`` for ``abbrev Idx := Nat``) as Lean did when
-- the submission was built; it is done before any instance is registered, so instance keys are computed with it.
-- Each candidate is then examined under its OWN heartbeat budget (``withCurrHeartbeats``), and a runtime exception
-- (heartbeat or recursion limit, which a plain ``try ... catch`` in ``CoreM``-based monads rethrows) only skips that
-- candidate (``tryCatchRuntimeEx``): one workspace constant whose type is expensive to reduce, e.g. one in
-- ``Challenge`` that has nothing to do with the disproof, must not abort the whole bridge search.
def pfRegisterWorkspaceCandidates (cands : Array ConstantInfo) : MetaM Unit := do
  for ci in cands do
    if let .defnInfo v := ci then
      if v.hints matches .abbrev then setReducibilityStatus ci.name .reducible
  for ci in cands do
    if ci matches .inductInfo _ then
      if let .ok e := addClass (← getEnv) ci.name then setEnv e
  for ci in cands do
    unless ci matches .defnInfo _ | .thmInfo _ | .opaqueInfo _ | .axiomInfo _ do continue
    let saved ← saveState
    tryCatchRuntimeEx
      (withCurrHeartbeats do
        let isInst ← forallTelescopeReducing ci.type fun _ r => return (← isClass? r).isSome
        if isInst then
          if ci matches .defnInfo _ then setReducibilityStatus ci.name .instanceReducible
          addInstance ci.name .global 1000)
      (fun _ => saved.restore)

-- First attempt: Lean's own application elaborator, as upstream's elaborated bridge (disproof applied to target) used it
-- (postponement, default instances such as numeric literals, out-parameters resolved before dependent instances),
-- in the same elaboration-only environment. Error-to-sorry recovery is OFF (``withoutErrToSorry``): with it on, the
-- elaborator would return a term containing ``sorryAx``, which kernel-checks as a proof of ``False`` and would then
-- be rejected by the axiom audit instead of falling through. Any exception, any logged error, any remaining
-- metavariable and any ``sorryAx`` in the result make this attempt fail; the caller then runs the original
-- attempts unchanged. A term found here gets exactly the same acceptance treatment as any other bridge.
def pfErrorCount (log : MessageLog) : Nat :=
  log.toList.foldl (fun n m => if m.severity matches .error then n + 1 else n) 0

def pfElabAttempt (target dis : Name) : MetaM (Array Name × Expr) := do
  let errs0 := pfErrorCount (← getThe Core.State).messages
  let v ← Elab.Term.TermElabM.run' <| Elab.Term.withoutErrToSorry do
    let f ← mkConstWithFreshMVarLevels dis
    let t ← mkConstWithFreshMVarLevels target
    let e ← Elab.Term.elabAppArgs f #[] #[.expr t] (some (mkConst ``False)) (explicit := false) (ellipsis := false)
    Elab.Term.synthesizeSyntheticMVarsNoPostponing
    instantiateMVars e
  if pfErrorCount (← getThe Core.State).messages > errs0 then throwError "elaborator logged an error"
  if v.hasSorry || v.getUsedConstants.contains ``sorryAx then throwError "elaborated bridge contains sorryAx"
  if v.hasExprMVar then throwError "elaborated bridge has unresolved metavariables"
  let ab ← abstractMVars v
  unless ab.numMVars == 0 do throwError "elaborated bridge has unresolved metavariables"
  unless ← isDefEq (← inferType ab.expr) (mkConst ``False) do throwError "elaborated bridge is not a proof of False"
  check ab.expr
  return (ab.paramNames, ab.expr)

def pfAttempt (rawTarget : Bool) (target dis : Name) : MetaM (Array Name × Expr) := do
  let t0 ← mkConstWithFreshMVarLevels target
  let t ← if rawTarget then pure t0 else pfOpenImplicit t0
  let d ← pfOpenImplicit (← mkConstWithFreshMVarLevels dis)
  let dty ← whnf (← inferType d)
  let .forallE _ dom body _ := dty | throwError "disproof is not a function type"
  unless (← whnf body).isConstOf ``False do throwError "disproof does not return False"
  unless (← isDefEq dom (← inferType t)) do
    throwError "disproof argument type does not match target type"
  let mut val ← instantiateMVars (mkApp d t)
  for m in ← getMVars val do
    unless (← m.isAssigned) do
      let ty ← instantiateMVars (← m.getType)
      -- ``ppExpr ... |>.pretty`` keeps the type on one line, so the diagnostic is greppable.
      let tyStr := (← ppExpr ty).pretty 10000
      if (← isClass? ty).isSome then
        -- Candidates: trusted-base instances plus the registered workspace candidates (``pfRegisterWorkspaceCandidates``).
        let inst ← try synthInstance ty catch e =>
          throwError "cannot synthesize {tyStr}: no instance in the trusted base or the workspace modules: {e.toMessageData}"
        m.assign inst
      else match pfDefault? ty with
        | some w => m.assign w
        | none => throwError "unresolved implicit argument of type {tyStr}: not a class and no default witness"
  val ← instantiateMVars val
  let ab ← abstractMVars val
  unless ab.numMVars == 0 do throwError "contradiction term has unresolved metavariables"
  check ab.expr
  return (ab.paramNames, ab.expr)

-- The elaborator attempt has its own heartbeat budget and any failure of it (runtime limits included) falls through;
-- the original two attempts then share a fresh budget of their own, and their diagnostics are reported as before.
def pfBridge (target dis : Name) : MetaM (Array Name × Expr) := do
  let saved ← saveState
  let elab? ← tryCatchRuntimeEx (some <$> withCurrHeartbeats (pfElabAttempt target dis)) (fun _ => pure none)
  if let some r := elab? then return r
  saved.restore
  withCurrHeartbeats do
    try pfAttempt true target dis
    catch e1 =>
      saved.restore
      try pfAttempt false target dis
      catch e2 => throwError "{e1.toMessageData}; then: {e2.toMessageData}"

def main : IO Unit := do
  let (sysroot, ws) ← pfRoots
  initSearchPath sysroot
  pfCheckSearchPath sysroot ws
  let challenge : Name := "Challenge".toName
  let target : Name := __TARGET__.toName
  let dis : Name := __DECL__.toName
  let mod : Name := __MODULE__.toName
  if mod == challenge then pfFail s!"disproof {dis} must not come from Challenge"
  -- The frozen Challenge object is read ONCE, from the gate-private directory where the gate compiled the
  -- SHA-checked ``Challenge.lean`` directly and digested the result (``PF_AUDIT_CHALLENGE_DIR`` =
  -- ``<ws>/.lake/.pf-ch-*``, never writable to any confined process after that compilation), NEVER from the writable
  -- ``.lake/build``; ``pfCollect`` reuses this data for ``Challenge`` and checks that each of its direct imports is
  -- trusted-base.
  let some chDir ← IO.getEnv "PF_AUDIT_CHALLENGE_DIR" | pfFail "PF_AUDIT_CHALLENGE_DIR is not set by the gate"
  let chDir := (← IO.FS.realPath chDir).toString
  unless chDir.startsWith (ws ++ "/.lake/.pf-ch-") do
    pfFail s!"gate-private Challenge directory {chDir} is not inside {ws}/.lake/"
  let chF : System.FilePath := ⟨chDir ++ "/Challenge.olean"⟩
  unless (← IO.FS.realPath chF).toString == chF.toString do pfFail s!"{chF} is not a regular file in {chDir}"
  let chData ← pfReadLocal chF
  if chData.constNames.contains dis then pfFail s!"disproof {dis} must not come from Challenge"
  -- Target must be declared by the frozen Challenge and the disproof by the submission (owner checked in replay).
  let (base, kenv, todo, _, wsConsts) ←
    pfReplay #[mod, challenge] #[(target, challenge), (dis, mod)] true (some chData)
  -- Elaboration-only environment: the replayed closure (strict), then every other safe workspace constant as a
  -- class/instance candidate (skipped if it cannot be loaded). Nothing loaded here is trusted; see below.
  let safe := wsConsts.filter fun _ ci => !ci.isUnsafe && !ci.isPartial
  let ((), (env, _)) ← (do
      for (n, _) in todo.toList do pfAddElab todo n
      for (n, _) in safe.toList do
        unless todo.contains n do
          try pfAddElab safe n catch _ => pure ()).run (base, ({} : NameSet))
  let cands := safe.toArray.filterMap fun (n, ci) => if env.contains n then some ci else none
  let ctx : Core.Context := { fileName := "<pf-audit>", fileMap := default }
  let st : Core.State := { env }
  let bridge : Name := `_pf_audit_bridge
  if env.contains bridge || (kenv.find? bridge).isSome then pfFail "bridge name collision"
  let (ps, v) ← try
      let (r, _, _) ← (do pfRegisterWorkspaceCandidates cands; pfBridge target dis).toIO ctx st
      pure r
    catch e => pfFail s!"contradiction bridge construction failed: {e}"
  let decl := Declaration.thmDecl
    { name := bridge, levelParams := ps.toList, type := mkConst ``False, value := v, all := [bridge] }
  -- Workspace constants the bridge uses beyond the replayed closure (e.g. workspace instances) are kernel-replayed
  -- now, under the same rules; their axioms are audited below with the rest of the bridge closure.
  let done := todo.fold (fun s n _ => s.insert n) ({} : NameSet)
  let kenv ← pfReplayExtra kenv wsConsts done v.getUsedConstants
  -- Acceptance check: the bridge is kernel-checked in the kernel-REPLAYED environment.
  let kenv ← match kenv.addDeclCore 0 0 decl none with
    | .error _ => pfFail "kernel rejected the contradiction bridge"
    | .ok k => pure k
  -- Workspace axioms. The target's proof (a ``sorry`` placeholder in the frozen Challenge) is never audited. An axiom
  -- that the frozen Challenge declares and the target STATEMENT depends on is part of the question, so the bridge
  -- may use it outside the disproof's own closure (e.g. ``m := chN`` when disproving ``∀ n, n ≠ chN`` with a
  -- generic ``{m} : ¬ ∀ n, n ≠ m``; also accepted before the replay audit, which audited the disproof only).
  -- Every other workspace axiom the checked bridge reaches is rejected, and so is any workspace axiom in the
  -- disproof's own closure (statement axioms included, as before).
  let isWsAxiom (n : Name) : Bool := wsConsts[n]? matches some (.axiomInfo _)
  let ((), stmtNeeded) ← (todo[target]!.type.getUsedConstants.forM fun c => pfNeeded wsConsts c).run ({} : NameSet)
  let ((), disNeeded) ← (pfNeeded wsConsts dis).run ({} : NameSet)
  let mut stmtAxioms : NameSet := {}
  for n in stmtNeeded do
    if isWsAxiom n && chData.constNames.contains n && !disNeeded.contains n then stmtAxioms := stmtAxioms.insert n
  let bridgeUses := v.getUsedConstants.filter (· != target)
  let ((), bridgeNeeded) ← (bridgeUses.forM fun c => pfNeeded wsConsts c).run ({} : NameSet)
  let mut wsAxioms : Array Name := #[]
  for n in bridgeNeeded do
    if isWsAxiom n && !stmtAxioms.contains n then wsAxioms := wsAxioms.push n
  -- Reported axioms: everything the checked bridge uses except the target, minus the allowed statement axioms.
  let st2 : Core.State := { env := Environment.ofKernelEnv kenv }
  let mut axs : Array Name := #[]
  let mut stmtUsed : Array Name := #[]
  for c in bridgeUses do
    let (a, _) ← (collectAxioms c : CoreM (Array Name)).toIO ctx st2
    for x in a do
      if stmtAxioms.contains x then
        unless stmtUsed.contains x do stmtUsed := stmtUsed.push x
      else unless axs.contains x do axs := axs.push x
  unless stmtUsed.isEmpty do
    IO.println s!"pf-audit-note: frozen Challenge statement axioms used by the bridge: {(stmtUsed.qsort Name.lt).toList}"
  pfReport dis axs
  pfRejectWorkspaceAxioms wsAxioms
"""


def _lean_str(value: str) -> str:
    return json.dumps(value)


def _audit_prelude(token: str) -> str:
    return _AUDIT_PRELUDE.replace("__TOKEN__", _lean_str(token))


def _lemma_audit_script(module_name: str, decl_name: str, token: str) -> str:
    body = _LEMMA_AUDIT_BODY.replace("__DECL__", _lean_str(_strip_root(decl_name))).replace(
        "__MODULE__", _lean_str(module_name)
    )
    return _audit_prelude(token) + body


def _disproof_audit_script(module_name: str, disproof_ident: str, target_ident: str, token: str) -> str:
    body = (
        _DISPROOF_AUDIT_BODY.replace("__DECL__", _lean_str(_strip_root(disproof_ident)))
        .replace("__TARGET__", _lean_str(_strip_root(target_ident)))
        .replace("__MODULE__", _lean_str(module_name))
    )
    return _audit_prelude(token) + body


# Trusted-only environment for running the toolchain's ``lean`` directly (audit and gate-private Challenge compilation).
# ``lake env`` with NO command (prints its variables, spawns nothing) runs confined -- only scratch and ``/dev/null``
# writable -- to discover the pinned packages' paths; ``LEAN_PATH``, ``LD_LIBRARY_PATH`` and ``DYLD_LIBRARY_PATH`` then
# keep ONLY directories whose realpath is inside the toolchain sysroot or ``<ws>/.lake/packages/`` (never
# ``.lake/build``). Defines the array ``envv`` for ``/usr/bin/env -i``. Needs ``pf_lean_env``; ``$1`` names the caller.
_TRUSTED_LEAN_ENV_SH = r"""
PF_RW=("$PF_SCRATCH" /dev/null)
PF_RO_FILES=()
if ! envout="$(TMPDIR="$PF_SCRATCH" pf_sandbox_run "$sysroot/bin/lake" env </dev/null 9>&-)"; then
  echo "__PF_WHO__: lake env (variable discovery) failed" >&2
  exit 1
fi
pf_keep_trusted() {
  local out="" d rp parts=()
  IFS=: read -r -a parts <<< "$1"
  for d in ${parts[@]+"${parts[@]}"}; do
    [ -n "$d" ] || continue
    rp="$(cd "$d" 2>/dev/null && pwd -P)" || continue
    case "$rp/" in
      "$sysroot"/*|"$ws/.lake/packages/"*) out="${out:+$out:}$rp" ;;
    esac
  done
  printf '%s' "$out"
}
pf_var() { printf '%s\n' "$envout" | sed -n "s/^$1=//p" | head -n 1; }
lean_path="$(pf_keep_trusted "$(pf_var LEAN_PATH)")"
ld_path="$(pf_keep_trusted "$(pf_var LD_LIBRARY_PATH)")"
dyld_path="$(pf_keep_trusted "$(pf_var DYLD_LIBRARY_PATH)")"
envv=("HOME=$PF_SCRATCH" "TMPDIR=$PF_SCRATCH" "PATH=$sysroot/bin:/usr/bin:/bin" "LEAN_SYSROOT=$sysroot" "PF_AUDIT_WS=$ws")
[ -n "$lean_path" ] && envv+=("LEAN_PATH=$lean_path")
[ -n "$ld_path" ] && envv+=("LD_LIBRARY_PATH=$ld_path")
[ -n "$dyld_path" ] && envv+=("DYLD_LIBRARY_PATH=$dyld_path")
[ -n "${LEAN_NUM_THREADS:-}" ] && envv+=("LEAN_NUM_THREADS=$LEAN_NUM_THREADS")
"""


def _trusted_lean_env_sh(who: str) -> str:
    return _TRUSTED_LEAN_ENV_SH.strip("\n").replace("__PF_WHO__", who)


def _run_locked_lean_audit(
    r: LeanRunner,
    ws: str,
    script_text: str,
    *,
    timeout: int = 120,
    challenge_dir: Optional[str] = None,
) -> tuple[int, str, str]:
    """Run an audit script (read from stdin) confined, under the cross-process ``.pf-build.lock``.

    ``challenge_dir`` (disproof audits): the gate-private directory where ``submit_disproof`` compiled the frozen
    ``Challenge.lean`` directly (``_compile_private_challenge``). It must resolve (realpath, not a symlink) to
    ``<ws>/.lake/.pf-ch-*`` -- inside the workspace, which every confined process sees read-only, and outside the
    writable ``<ws>/.lake/build`` -- and is passed to the audit as ``PF_AUDIT_CHALLENGE_DIR``; the disproof audit reads
    ``Challenge`` only from there.

    Never ``lake env lean``: ``lake env`` puts ``<ws>/.lake/build/bin`` first on ``PATH``, ``<ws>/.lake/build/lib`` on
    ``LD_LIBRARY_PATH`` and ``<ws>/.lake/build/lib/lean`` ahead of the toolchain on ``LEAN_PATH``, so a planted
    ``.lake/build/bin/lean`` would run instead of Lean (reading the token on stdin) and planted objects would shadow
    trusted modules. Instead:
      1. ``lake env`` with NO command (prints its variables, spawns nothing) runs inside the read-only sandbox to
         discover the pinned packages' ``LEAN_PATH`` / library dirs (``_TRUSTED_LEAN_ENV_SH``);
      2. ``LEAN_PATH``, ``LD_LIBRARY_PATH`` and ``DYLD_LIBRARY_PATH`` keep ONLY directories whose realpath is inside
         the toolchain sysroot or ``<ws>/.lake/packages/`` (no ``.lake/build`` entry anywhere);
      3. ``$sysroot/bin/lean --stdin --run`` is started directly via ``env -i`` with ``PATH=$sysroot/bin:/usr/bin:/bin``,
         ``LEAN_SYSROOT``, the filtered paths and ``PF_AUDIT_WS`` (workspace realpath; the audit reads worker-built
         objects only from ``$PF_AUDIT_WS/.lake/build/lib/lean`` explicitly, see ``pfCollect``), inside the sandbox
         with only a fresh scratch ``$TMPDIR`` and ``/dev/null`` writable.
    ``lean --stdin --run`` elaborates the script, which only ``import Lean``, and then runs its ``main``; nothing is
    elaborated or linted after ``main`` starts (see the execution-model note above ``_AUDIT_PRELUDE``). The process
    executes the script and, when ``main`` loads trusted-base extension state, the ``initialize`` blocks of toolchain
    and pinned-package modules; workspace modules are never imported. Exit 0 only if ``main`` returned normally.
    """
    script = sandbox_shell_prelude() + r"""
pf_lean_env || exit $?
pf_check_lake_dir pf-audit || exit $?
if command -v flock >/dev/null 2>&1; then
  exec 9>.lake/.pf-build.lock || exit 1
  flock -w 300 9 || { echo 'pf-audit: could not acquire .lake/.pf-build.lock' >&2; exit 75; }
fi
pf_ensure_lake_config || exit $?
chdir=""
if [ -n "${1:-}" ]; then
  if [ -L "$1" ] || [ ! -d "$1" ] || ! chdir="$(cd "$1" 2>/dev/null && pwd -P)"; then
    echo "pf-audit: gate-private Challenge directory $1 is not a real directory" >&2
    exit 1
  fi
  case "$chdir" in
    "$ws/.lake/.pf-ch-"*) case "$chdir/" in "$ws/.lake/.pf-ch-"*/*/) chdir="" ;; esac ;;
    *) chdir="" ;;
  esac
  if [ -z "$chdir" ]; then
    echo "pf-audit: gate-private Challenge directory $1 does not resolve to $ws/.lake/.pf-ch-*" >&2
    exit 1
  fi
fi
__PF_TRUSTED_ENV__
[ -n "$chdir" ] && envv+=("PF_AUDIT_CHALLENGE_DIR=$chdir")
pf_sandbox_run /usr/bin/env -i "${envv[@]}" "$sysroot/bin/lean" --stdin --run 9>&-
""".replace("__PF_TRUSTED_ENV__", _trusted_lean_env_sh("pf-audit"))
    with _workspace_build_lock(ws):
        return r.run_bash(script, args=[challenge_dir] if challenge_dir else None, cwd=ws, stdin_text=script_text, timeout=timeout)


def _strip_root(name: str) -> str:
    return name[len("_root_.") :] if name.startswith("_root_.") else name


def _snapshot_file(r: LeanRunner, full_path: str) -> tuple[bool, Optional[str]]:
    """Capture prior file existence and contents so rejected submissions can roll back cleanly."""
    try:
        exists = r.path_exists(full_path) if hasattr(r, "path_exists") else Path(full_path).exists()
    except Exception:
        return False, None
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


def _restore_file(
    r: LeanRunner,
    ws: str,
    full_path: str,
    module_name: str,
    prev_existed: bool,
    prev_content: Optional[str],
    *,
    rebuild_olean: bool,
) -> None:
    """Restore a workspace source file (and rebuild/remove its .olean) after a rejected submission."""
    try:
        if prev_existed:
            if prev_content is not None:
                r.write_text(full_path, prev_content)
                if rebuild_olean:
                    _run_locked_lake_build(
                        r,
                        ws,
                        [module_name],
                        timeout=max(r.config.default_timeout_seconds, 180),
                    )
        else:
            if getattr(r, "mode", "local") == "local":
                Path(full_path).unlink(missing_ok=True)
            else:
                r.run_bash('rm -f -- "$1"', args=[full_path], timeout=15)
            if rebuild_olean:
                m = module_name.replace(".", "/")
                objs = [
                    f".lake/build/lib/lean/{m}{ext}"
                    for ext in (".olean", ".olean.hash", ".olean.server", ".olean.private", ".ilean", ".ilean.hash", ".trace")
                ]
                objs += [f".lake/build/ir/{m}{ext}" for ext in (".c", ".c.hash", ".setup.json")]
                objs += [f".lake/build/lib/{m}.olean", f".lake/build/lib/{m}.ilean"]
                # Confined to ``.lake/build`` and refusing symlinked parents: never deletes outside the build tree.
                _remove_build_paths(r, ws, "entries", objs, timeout=30)
    except Exception:
        logger.debug("Rollback cleanup failed for %s", full_path, exc_info=True)


# --- Build-artifact and workspace-config integrity ------------------------------------------------------------------
# A worker's ``#eval`` runs during ``lake build`` with ``<ws>/.lake/build`` writable (it must be: Lake writes the
# objects there), and on some backends a process it starts, or another gate process building concurrently, may write
# ``.lake/build`` at any time. ``.lake/build``'s ``Challenge`` objects are therefore never what the disproof audit
# trusts: ``submit_disproof`` compiles the SHA-checked ``Challenge.lean`` directly into a gate-private directory
# (``_compile_private_challenge``) and the audit reads ``Challenge`` only from there. ``.lake/build``'s ``Challenge``
# is still (re)built ALONE from the frozen source when its objects do not match the digests this process recorded for
# ``(workspace realpath, challenge_sha256)`` -- it is what the submission compiles against -- and its digests, the
# gate-private digests and the workspace config files (toolchain pin, lakefile, manifest) are re-verified right after
# the submission build.
_CONFIG_FILES = ("lean-toolchain", "lakefile.toml", "lakefile.lean", "lake-manifest.json")
_CHALLENGE_PARTS = (_CHALLENGE_OLEAN, _CHALLENGE_OLEAN + ".server", _CHALLENGE_OLEAN + ".private")
_VERIFIED_CHALLENGE_GUARD = threading.Lock()
_VERIFIED_CHALLENGE: dict[tuple[str, str], dict[str, str]] = {}

# Names are hex-encoded (like ``_TREE_SCRIPT``), so an entry whose name contains a tab or newline cannot break parsing.
_DIGEST_SCRIPT = r"""
cd "$1" || exit 1
shift
pf_digest() {
  if [ -L "$1" ]; then printf 'symlink'
  elif [ -f "$1" ]; then
    if command -v sha256sum >/dev/null 2>&1; then sha256sum < "$1" | cut -d' ' -f1; else shasum -a 256 < "$1" | cut -d' ' -f1; fi
  elif [ -e "$1" ]; then printf 'notfile'
  else printf 'absent'; fi
}
pf_hex() { printf '%s' "$1" | od -An -v -tx1 | tr -d ' \n'; }
printf 'pf-digests-v2\t%s\n' "$(pwd -P | od -An -v -tx1 | tr -d ' \n')"
for f in "$@"; do printf 'F\t%s\t%s\n' "$(pf_hex "$f")" "$(pf_digest "$f")"; done
for f in .lake/build/lib/lean/Challenge.olean*; do
  { [ -e "$f" ] || [ -L "$f" ]; } || continue
  printf 'F\t%s\t%s\n' "$(pf_hex "$f")" "$(pf_digest "$f")"
done
"""

_TREE_SCRIPT = r"""
cd "$1" || exit 1
printf 'pf-tree-v1\n'
[ -d .lake/build ] || exit 0
for t in l d f; do
  printf '%s:' "$t"
  case "$t" in
    l) find .lake/build -mindepth 1 -type l -print0 ;;
    d) find .lake/build -mindepth 1 -type d -print0 ;;
    f) find .lake/build -mindepth 1 ! -type d ! -type l -print0 ;;
  esac | od -An -v -tx1 | tr -d ' \n'
  printf '\n'
done
"""

# Cleanup of ``.lake/build`` runs INSIDE the OS sandbox with only ``<ws>/.lake/build`` writable (so even a component
# swapped for a symlink after the listing cannot make it delete anything outside), and additionally refuses any path
# with a symlinked or non-directory parent component below ``.lake/build`` (defence in depth for the operator opt-out).
# Modes: ``entries`` (remove the given files/symlinks with ``rm -f``, then the given directories if empty) and
# ``challenge`` (``rm -rf`` every Challenge build artifact, so a planted DIRECTORY such as ``Challenge.olean.x`` cannot
# wedge the workspace; exit 1 if any ``Challenge.olean*`` entry survives). Paths are relative to the workspace.
_REMOVE_SH = r"""
mode="$1"; shift
pf_safe() {
  case "$1" in .lake/build/*) ;; *) return 1 ;; esac
  case "/$1/" in */../*|*/./*) return 1 ;; esac
  d="${1%/*}"
  while [ "$d" != .lake/build ]; do
    if [ -L "$d" ]; then rm -f -- "$d"; return 1; fi
    [ -d "$d" ] || return 1
    d="${d%/*}"
  done
  return 0
}
case "$mode" in
  entries)
    for p in "$@"; do
      pf_safe "$p" || continue
      if [ -d "$p" ] && [ ! -L "$p" ]; then continue; fi
      rm -f -- "$p"
    done
    for p in "$@"; do
      pf_safe "$p" || continue
      if [ -d "$p" ] && [ ! -L "$p" ]; then rmdir -- "$p" 2>/dev/null; fi
    done
    exit 0
    ;;
  challenge)
    for d in .lake/build/lib .lake/build/lib/lean .lake/build/ir; do [ -L "$d" ] && rm -f -- "$d"; done
    for p in .lake/build/lib/lean/Challenge.olean* .lake/build/lib/lean/Challenge.ilean* .lake/build/lib/lean/Challenge.trace \
      .lake/build/lib/lean/Challenge.*.json .lake/build/lib/lean/Challenge.*.hash .lake/build/ir/Challenge.*; do
      { [ -e "$p" ] || [ -L "$p" ]; } || continue
      pf_safe "$p" && rm -rf -- "$p"
    done
    for f in .lake/build/lib/lean/Challenge.olean*; do { [ -e "$f" ] || [ -L "$f" ]; } && exit 1; done
    exit 0
    ;;
esac
exit 2
"""

_CONFINED_REMOVE_BODY = r"""
ws="$(pwd -P)" || exit 1
{ [ -e .lake/build ] || [ -L .lake/build ]; } || exit 0
pf_check_build_dir || exit $?
if ! pf_sandbox_select; then
  echo "pf-cleanup: refusing to clean .lake/build without OS confinement ($PF_SANDBOX_ERROR)" >&2
  exit __PF_FAIL__
fi
PF_RW=("$ws/.lake/build" /dev/null)
PF_RO_FILES=()
pf_sandbox_run /bin/sh -c "$PF_REMOVE_SH" pf-remove "$@" </dev/null
"""


def _remove_build_paths(r: LeanRunner, ws: str, mode: str, paths: list[str], *, timeout: int = 60) -> bool:
    """Run ``_REMOVE_SH`` (``mode`` ``entries`` or ``challenge``) confined to ``<ws>/.lake/build``; True on exit 0."""
    script = (
        sandbox_shell_prelude()
        + "IFS= read -r -d '' PF_REMOVE_SH <<'PF_REMOVE_EOF'\n"
        + _REMOVE_SH.strip("\n")
        + "\nPF_REMOVE_EOF\n"
        + _CONFINED_REMOVE_BODY.replace("__PF_FAIL__", str(SANDBOX_FAIL_EXIT))
    )
    try:
        rc, _, _ = r.run_bash(script, args=[mode, *paths], cwd=ws, timeout=timeout)
        return rc == 0
    except Exception:
        logger.debug("Confined .lake/build cleanup (%s) failed for %s", mode, ws, exc_info=True)
        return False


def _runner_compiles(r: Any) -> bool:
    """True for runners that really compile ``.olean`` files (every ``LeanRunner``); see ``compiles_oleans``."""
    return getattr(r, "compiles_oleans", False) is True


def _integrity_snapshot(r: LeanRunner, ws: str) -> Optional[dict[str, Any]]:
    """Digests of ``Challenge.lean``, the workspace config files and every ``Challenge.olean*`` part.

    Each value is a SHA-256, ``absent``, ``symlink`` or ``notfile``. ``None`` if the workspace could not be read.
    """
    try:
        rc, out, _ = r.run_bash(_DIGEST_SCRIPT, args=[ws, "Challenge.lean", *_CONFIG_FILES, *_CHALLENGE_PARTS], timeout=60)
    except Exception:
        return None
    lines = (out or "").splitlines()
    if rc != 0 or not lines or not lines[0].startswith("pf-digests-v2\t"):
        return None
    files: dict[str, str] = {}
    try:
        ws_real = bytes.fromhex(lines[0].split("\t", 1)[1]).decode("utf-8", "surrogateescape").rstrip("\n")
        for line in lines[1:]:
            parts = line.split("\t")
            if len(parts) != 3 or parts[0] != "F":
                return None
            files[bytes.fromhex(parts[1]).decode("utf-8", "surrogateescape")] = parts[2]
    except ValueError:
        return None
    return {
        "ws": ws_real,
        "challenge_lean": files.get("Challenge.lean", ""),
        "config": {f: files.get(f, "") for f in _CONFIG_FILES},
        "challenge": {k: v for k, v in files.items() if k.startswith(_CHALLENGE_OLEAN)},
    }


# Lake writes ``.hash`` next to ``Challenge.olean`` and, for Lean 4 ``module`` files, next to ``.server``/``.private``.
_CHALLENGE_OPTIONAL_HASHES = frozenset(p + ".hash" for p in _CHALLENGE_PARTS)


def _challenge_artifacts_valid(parts: dict[str, str]) -> bool:
    """``Challenge.olean`` is a regular file, its optional parts (``.server``, ``.private``, and Lake's ``.hash``
    sidecars) are regular files or absent, and no other ``Challenge.olean*`` entry exists."""
    if not set(_CHALLENGE_PARTS) <= set(parts) <= set(_CHALLENGE_PARTS) | _CHALLENGE_OPTIONAL_HASHES:
        return False
    if not re.fullmatch(r"[0-9a-f]{64}", parts.get(_CHALLENGE_OLEAN, "")):
        return False
    return all(v == "absent" or re.fullmatch(r"[0-9a-f]{64}", v) for v in parts.values())


def _challenge_parts(parts: dict[str, str]) -> dict[str, str]:
    """The digests of the three object parts (``.olean``, ``.server``, ``.private``), ignoring Lake's ``.hash``
    sidecars: a sidecar Lake creates lazily during a later build is not a change of the objects (Compat #5)."""
    return {p: parts.get(p, "absent") for p in _CHALLENGE_PARTS}


# Gate-private ``Challenge`` for the disproof audit: ``<ws>/.lake/.pf-ch-<token>/``. It lives inside the workspace,
# which every confined process sees read-only, and OUTSIDE the writable ``.lake/build``. The gate creates it fresh
# (mode 0700, ``.lake`` not a symlink), copies the frozen ``Challenge.lean`` into it and checks the copy's SHA-256,
# then compiles that copy DIRECTLY with the toolchain's ``lean`` inside the OS sandbox -- writable: only this
# directory, scratch and ``/dev/null``; ``.lake/build`` read-only and not on the trusted-only ``LEAN_PATH``
# (``_TRUSTED_LEAN_ENV_SH``) -- with ``-R <dir>``, the workspace's ``[leanOptions]`` (``_challenge_lean_options``) and
# ``-o <dir>/Challenge.olean`` (for a ``module`` file Lean also writes ``.olean.server``/``.olean.private`` and the
# ``Challenge.ir``/``Challenge.ir.sig`` IR files, which nothing reads). The objects are then made read-only and digested
# in that same step. A missing ``lake-manifest.json`` is resolved first exactly as before a build
# (``pf_ensure_manifest``), and ``pf_ensure_lake_config`` runs once per workspace (gated by read-only
# ``.lake/.pf-deps-warmed``; remove that sentinel after updating dependencies or the toolchain) to compile any
# ``lakefile.lean`` (root or pinned package such as Mathlib) into ``.lake/config`` via confined ``lake env`` and
# populate any missing ``.hash`` sidecars in ``.lake/packages`` via confined ``lake build --no-build`` (clean
# ``LEAN_PATH``, zero worker code). No confined build, no process surviving one and no concurrent builder is ever
# granted write access to this directory, so what the audit reads as the frozen statement is independent of
# ``.lake/build`` exclusivity on the Linux backends (see Scope below). (The only confined runs ever granted paths
# outside ``.lake/build`` are ``pf_ensure_manifest``'s one-time ``lake resolve-deps`` -- the toolchain's Lake on a
# TOML lakefile, when ``lake-manifest.json`` is missing -- and ``pf_ensure_lake_config``'s one-time per-workspace
# ``lake env`` on ``.lake/config`` and ``lake build --no-build`` on ``.lake/packages``; all run under the build lock
# from trusted lakefiles/manifests only, and the digests are re-checked after the submission build.)
# Scope: this holds on the Linux backends (bwrap with its seccomp filter, Landlock), where host IPC is confined and
# every descendant of a confined run is reaped, so no unconfined same-uid process can be started that would rewrite
# this directory (or the toolchain) between checks. Best-effort backends (macOS ``sandbox-exec``, bwrap without its
# seccomp filter; ``host_ipc_confined`` False) admit such an escape, so they fail closed (exit 125) unless the
# operator explicitly sets ``PROOF_FINDER_ALLOW_BEST_EFFORT_SANDBOX=1`` (also implied by
# ``PROOF_FINDER_ALLOW_UNSANDBOXED_BUILD=1``).
# Exit codes: 2 setup (including a failing manifest/config step), 3 ``Challenge.lean`` digest mismatch, 4 compilation failed,
# 5 unexpected output, 124 ``SANDBOX_REAP_FAIL_EXIT``, 125 sandbox unavailable. 124 is mapped to a sandbox/integrity
# failure, never to a Lean compile error: it is the Landlock supervisor's reap-failure status, but any other source of
# exit 124 (e.g. a GNU ``timeout`` wrapper, or Lean code that exits 124) is treated the same way and also fails closed.
_PRIVATE_CHALLENGE_BODY = r"""
pf_lean_env || exit $?
pf_check_lake_dir pf-challenge || exit 2
if command -v flock >/dev/null 2>&1; then
  exec 9>.lake/.pf-build.lock || exit 2
  flock -w 300 9 || { echo 'pf-challenge: could not acquire .lake/.pf-build.lock' >&2; exit 75; }
fi
# Failing manifest/config pre-steps are setup failures (2), never 3 (digest) or 4 (compile); sandbox statuses pass through.
pf_ensure_manifest
rc=$?
case "$rc" in
  0) ;;
  __PF_FAIL__|__PF_REAP_FAIL__) exit "$rc" ;;
  *) echo "pf-challenge: resolving lake-manifest.json failed (exit $rc)" >&2; exit 2 ;;
esac
pf_ensure_lake_config
rc=$?
case "$rc" in
  0) ;;
  __PF_FAIL__|__PF_REAP_FAIL__) exit "$rc" ;;
  *) echo "pf-challenge: compiling .lake/config failed (exit $rc)" >&2; exit 2 ;;
esac
pf_sha() {
  if command -v sha256sum >/dev/null 2>&1; then sha256sum < "$1" | cut -d' ' -f1; else shasum -a 256 < "$1" | cut -d' ' -f1; fi
}
rel="$1"; want="$2"; shift 2
case "$rel" in .lake/.pf-ch-*/*|.lake/.pf-ch-*/) rel="" ;; .lake/.pf-ch-*) ;; *) rel="" ;; esac
if [ -z "$rel" ] || [ -L "$ws/.lake" ] || [ ! -d "$ws/.lake" ]; then
  echo "pf-challenge: invalid gate-private directory or symlinked $ws/.lake" >&2
  exit 2
fi
ch="$ws/$rel"
mkdir -m 700 -- "$ch" || exit 2
if [ -L "$ch" ] || [ "$(cd "$ch" 2>/dev/null && pwd -P)" != "$ch" ]; then
  echo "pf-challenge: $ch is not a fresh real directory" >&2
  exit 2
fi
cp -- "$ws/Challenge.lean" "$ch/Challenge.lean" && chmod 0444 "$ch/Challenge.lean" || exit 2
got="$(pf_sha "$ch/Challenge.lean")"
if [ "$got" != "$want" ]; then
  echo "pf-challenge: the copied Challenge.lean does not match the frozen SHA-256 (got $got)" >&2
  exit 3
fi
__PF_TRUSTED_ENV__
PF_RW=("$ch" "$PF_SCRATCH" /dev/null)
PF_RO_FILES=()
pf_sandbox_run /usr/bin/env -i "${envv[@]}" "$sysroot/bin/lean" -R "$ch" "$@" -o "$ch/Challenge.olean" "$ch/Challenge.lean" </dev/null 9>&-
rc=$?
[ "$rc" = __PF_FAIL__ ] && exit __PF_FAIL__
[ "$rc" = __PF_REAP_FAIL__ ] && exit __PF_REAP_FAIL__  # sandbox/integrity failure (reap, or any other 124): never "compile failed"
if [ "$rc" -ne 0 ]; then
  echo "pf-challenge: compiling the frozen Challenge.lean against the trusted base failed (exit $rc)" >&2
  exit 4
fi
for f in "$ch"/* "$ch"/.[!.]* "$ch"/..?*; do
  { [ -e "$f" ] || [ -L "$f" ]; } || continue
  case "${f##*/}" in
    Challenge.lean) ;;
    Challenge.olean|Challenge.olean.server|Challenge.olean.private|Challenge.ir|Challenge.ir.sig)
      if [ -L "$f" ] || [ ! -f "$f" ]; then echo "pf-challenge: ${f##*/} is not a regular file" >&2; exit 5; fi
      chmod 0444 "$f" || exit 5
      ;;
    *) echo "pf-challenge: unexpected entry ${f##*/} after compiling Challenge" >&2; exit 5 ;;
  esac
done
if [ -L "$ch/Challenge.olean" ] || [ ! -f "$ch/Challenge.olean" ]; then
  echo "pf-challenge: no regular Challenge.olean was produced" >&2
  exit 5
fi
chmod 0500 "$ch" || exit 5
printf 'pf-ch-digests-v1\n'
for part in Challenge.olean Challenge.olean.server Challenge.olean.private; do
  if [ -L "$ch/$part" ]; then d=symlink; elif [ -f "$ch/$part" ]; then d="$(pf_sha "$ch/$part")"; elif [ -e "$ch/$part" ]; then d=notfile; else d=absent; fi
  printf '%s\t%s\n' "$part" "$d"
done
"""

_CHALLENGE_COPY_REMOVE_SCRIPT = r"""
cd "$1" || exit 1
case "$2" in .lake/.pf-ch-*/*|.lake/.pf-ch-*/) exit 1 ;; .lake/.pf-ch-*) ;; *) exit 1 ;; esac
[ -L .lake ] && exit 1
[ -e "$2" ] || [ -L "$2" ] || exit 0
[ -d "$2" ] && [ ! -L "$2" ] && chmod -R u+w -- "$2" 2>/dev/null
rm -rf -- "$2"
"""

# Stale ``.lake/.pf-ch-*`` directories left by a gate process that crashed. ``all``: every one (the caller holds the
# cross-process submit lock, so no other gate can be using one); otherwise only those untouched for a day.
_SWEEP_PRIVATE_SCRIPT = r"""
cd "$1" || exit 1
[ -L .lake ] && exit 1
[ -d .lake ] || exit 0
for d in .lake/.pf-ch-*; do
  { [ -e "$d" ] || [ -L "$d" ]; } || continue
  if [ "$2" != all ] && [ -z "$(find "$d" -maxdepth 0 -mmin +1440 2>/dev/null)" ]; then continue; fi
  [ -d "$d" ] && [ ! -L "$d" ] && chmod -R u+w -- "$d" 2>/dev/null
  rm -rf -- "$d"
done
exit 0
"""

_LEAN_OPTION_NAME_RE = re.compile(r"^[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*$")


def _lib_owns_challenge(lib: Any) -> bool:
    """Lake's ``LeanLibConfig.isLocalModule`` for the module ``Challenge``: a root that is a prefix of it (only
    ``Challenge`` itself; ``roots`` defaults to ``[name]``) or a glob that matches it -- ``"Challenge"`` (``.one``) or
    ``"Challenge.*"`` (``.andSubmodules``); ``"Challenge.+"`` (``.submodules``) excludes the module itself, and Lake
    decodes only string globs (``globs`` defaults to the roots)."""
    if not isinstance(lib, dict):
        return False
    roots = lib.get("roots")
    if roots is None:
        roots = [lib.get("name")]
    if not isinstance(roots, list):
        return False
    if "Challenge" in roots:
        return True
    globs = lib.get("globs")
    if globs is None:
        return False  # the default globs are the roots, already checked
    return isinstance(globs, list) and any(g in ("Challenge", "Challenge.*") for g in globs)


def _challenge_lean_options(lakefile_toml: str) -> list[str]:
    """``-D<name>=<value>`` flags Lake would pass when compiling ``Challenge``: the package's ``[leanOptions]``, then
    the ``leanOptions`` of the ``[[lean_lib]]`` that owns ``Challenge`` the way Lake resolves it (the first library, in
    declaration order, whose ``roots`` -- default ``[name]`` -- or string ``globs`` cover the module, see
    ``_lib_owns_challenge``), then the safe scalar ``-D<name>=<value>`` items of the package's and that library's
    ``moreLeanArgs`` (Lake passes those on the command line after the options; a later value wins). Nested tables
    flatten to dotted names (Lake's ``decodeLeanOptions``); only strings, booleans and nonnegative integers are
    options (what Lake accepts). Unsafe names, values with control characters, every other ``moreLeanArgs`` item and
    unparsable files are ignored (a ``lakefile.lean`` project gets no options)."""
    try:
        import tomllib
    except ImportError:  # Python < 3.11
        return []
    try:
        data = tomllib.loads(lakefile_toml or "")
    except (tomllib.TOMLDecodeError, TypeError, ValueError):
        return []
    out: list[str] = []

    def walk(table: Any, prefix: str) -> None:
        if not isinstance(table, dict):
            return
        for key, val in table.items():
            name = f"{prefix}.{key}" if prefix else str(key)
            if isinstance(val, dict):
                walk(val, name)
                continue
            if not _LEAN_OPTION_NAME_RE.fullmatch(name):
                continue
            if isinstance(val, bool):
                text = "true" if val else "false"
            elif isinstance(val, int) and val >= 0:
                text = str(val)
            elif isinstance(val, str) and not any(ord(c) < 32 or ord(c) == 127 for c in val):
                text = val
            else:
                continue
            out.append(f"-D{name}={text}")

    def more_args(args: Any) -> None:
        if not isinstance(args, list):
            return
        for item in args:
            if not isinstance(item, str) or not item.startswith("-D"):
                continue
            name, sep, value = item[2:].partition("=")
            if not sep or not _LEAN_OPTION_NAME_RE.fullmatch(name):
                continue
            if any(ord(c) < 32 or ord(c) == 127 for c in value):
                continue
            out.append(f"-D{name}={value}")

    libs = data.get("lean_lib")
    owner = next((lib for lib in libs if _lib_owns_challenge(lib)), None) if isinstance(libs, list) else None
    walk(data.get("leanOptions"), "")
    if owner is not None:
        walk(owner.get("leanOptions"), "")
    more_args(data.get("moreLeanArgs"))
    if owner is not None:
        more_args(owner.get("moreLeanArgs"))
    return out


_IMPORT_RE = re.compile(r"^\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?([A-Za-z_][A-Za-z0-9_'.]*)\s*$", re.MULTILINE)


def _challenge_workspace_import(r: LeanRunner, ws: str) -> Optional[str]:
    """Diagnostic only: the first module ``Challenge.lean`` imports that is a workspace module (source under ``src/`` or
    the workspace root, or an object in ``.lake/build``), else ``None``."""
    try:
        text = r.read_text(f"{ws}/Challenge.lean")
    except Exception:
        return None
    for mod in _IMPORT_RE.findall(text or ""):
        if mod == "Challenge" or not _SAFE_LEAN_IDENT_RE.fullmatch(mod):
            continue
        rel = mod.replace(".", "/")
        try:
            rc, _, _ = r.run_bash(
                'cd "$1" && { [ -e "src/$2.lean" ] || [ -e "$2.lean" ] || [ -e ".lake/build/lib/lean/$2.olean" ]; }',
                args=[ws, rel],
                timeout=15,
            )
        except Exception:
            continue
        if rc == 0:
            return mod
    return None


def _compile_private_challenge(
    r: LeanRunner, ws: str, challenge_sha256: str, timeout: int
) -> tuple[str, str, Optional[str], Optional[dict[str, str]]]:
    """Compile the frozen ``Challenge.lean`` directly into a fresh gate-private ``.lake/.pf-ch-<token>`` (see
    ``_PRIVATE_CHALLENGE_BODY``). Returns ``(status, diagnostic, relative dir, parts)``: status ``ok`` (parts keyed like
    ``_CHALLENGE_PARTS``), ``build_failed`` (Lean rejected the statement against the trusted base) or ``integrity``.
    The directory is removed on any failure."""
    rel_dir = f".lake/.pf-ch-{secrets.token_hex(12)}"
    # Lake's precedence: ``lakefile.lean`` wins over ``lakefile.toml``, so a TOML file next to it is never consulted
    # (its options would not be the ones Lake uses; a ``lakefile.lean`` project gets no options).
    lakefile = ""
    try:
        has_lean_lakefile = r.path_exists(f"{ws}/lakefile.lean")
    except Exception:
        has_lean_lakefile = True  # unknown: never apply options Lake might ignore
    if not has_lean_lakefile:
        try:
            lakefile = r.read_text(f"{ws}/lakefile.toml")
        except Exception:
            lakefile = ""
    script = sandbox_shell_prelude() + _PRIVATE_CHALLENGE_BODY.replace(
        "__PF_TRUSTED_ENV__", _trusted_lean_env_sh("pf-challenge")
    ).replace("__PF_FAIL__", str(SANDBOX_FAIL_EXIT)).replace("__PF_REAP_FAIL__", str(SANDBOX_REAP_FAIL_EXIT))
    try:
        rc, out, err = r.run_bash(
            script, args=[rel_dir, challenge_sha256, *_challenge_lean_options(lakefile)], cwd=ws, timeout=timeout
        )
    except Exception as exc:
        rc, out, err = 1, "", str(exc)
    parts: Optional[dict[str, str]] = None
    if rc == 0:
        lines = (out or "").splitlines()
        marks = [i for i, line in enumerate(lines) if line == "pf-ch-digests-v1"]
        got: dict[str, str] = {}
        if marks:
            for line in lines[marks[-1] + 1 :]:
                name, _, digest = line.partition("\t")
                got[f".lake/build/lib/lean/{name}"] = digest
        if set(got) == set(_CHALLENGE_PARTS) and _challenge_artifacts_valid(got):
            parts = _challenge_parts(got)
    if parts is not None:
        return "ok", "", rel_dir, parts
    _remove_private_challenge_copy(r, ws, rel_dir)
    if rc == 0:
        return "integrity", "the gate-private Challenge compilation produced unexpected objects", None, None
    if rc == 3:
        return "integrity", "Challenge.lean hash mismatch (changed before the build)", None, None
    if rc == SANDBOX_REAP_FAIL_EXIT:
        return (
            "integrity",
            "the OS sandbox failed to reap every process of the gate-private Challenge compilation "
            f"(exit {rc}): {(err or out).strip()[-300:]}",
            None,
            None,
        )
    if rc == 4:
        mod = _challenge_workspace_import(r, ws)
        if mod is not None:
            return (
                "integrity",
                f"Challenge imports {mod}, a workspace module; Challenge may import only the trusted base (the "
                "toolchain and pinned packages), so the frozen statement cannot depend on worker-built objects",
                None,
                None,
            )
        return "build_failed", (out + "\n" + err).strip(), None, None
    return (
        "integrity",
        f"could not compile Challenge into a gate-private directory (exit {rc}): {(err or out).strip()[-300:]}",
        None,
        None,
    )


def _private_copy_digests(r: LeanRunner, ws: str, rel_dir: str) -> Optional[dict[str, str]]:
    """Digests of the gate-private objects, keyed like ``_CHALLENGE_PARTS`` (``.lake/build/lib/lean/Challenge.olean*``)."""
    names = {f"{rel_dir}/{p.rsplit('/', 1)[1]}": p for p in _CHALLENGE_PARTS}
    try:
        rc, out, _ = r.run_bash(_DIGEST_SCRIPT, args=[ws, *names], timeout=60)
    except Exception:
        return None
    lines = (out or "").splitlines()
    if rc != 0 or not lines or not lines[0].startswith("pf-digests-v2\t"):
        return None
    got: dict[str, str] = {}
    try:
        for line in lines[1:]:
            parts = line.split("\t")
            if len(parts) == 3 and parts[0] == "F":
                name = bytes.fromhex(parts[1]).decode("utf-8", "surrogateescape")
                if name in names:
                    got[names[name]] = parts[2]
    except ValueError:
        return None
    return got if set(got) == set(_CHALLENGE_PARTS) else None


def _remove_private_challenge_copy(r: LeanRunner, ws: str, rel_dir: Optional[str]) -> None:
    if not rel_dir:
        return
    try:
        r.run_bash(_CHALLENGE_COPY_REMOVE_SCRIPT, args=[ws, rel_dir], timeout=60)
    except Exception:
        logger.debug("Could not remove the gate-private Challenge directory %s/%s", ws, rel_dir, exc_info=True)


def _sweep_stale_private_dirs(r: LeanRunner, ws: str, *, all_dirs: bool) -> None:
    try:
        r.run_bash(_SWEEP_PRIVATE_SCRIPT, args=[ws, "all" if all_dirs else "old"], timeout=60)
    except Exception:
        logger.debug("Could not sweep stale gate-private Challenge directories in %s", ws, exc_info=True)


def _invalidate_verified_challenge(key: Optional[tuple[str, str]]) -> None:
    if key is None:
        return
    with _VERIFIED_CHALLENGE_GUARD:
        _VERIFIED_CHALLENGE.pop(key, None)


def _remove_challenge_artifacts(r: LeanRunner, ws: str) -> bool:
    return _remove_build_paths(r, ws, "challenge", [])


def _ensure_verified_challenge(
    r: LeanRunner, ws: str, challenge_sha256: str, timeout: int
) -> tuple[str, str, Optional[dict[str, Any]]]:
    """Keep ``.lake/build``'s ``Challenge`` objects (the submission's build input) ones built from the SHA-checked
    ``Challenge.lean``, as far as this process can tell.

    Returns ``(status, diagnostic, snapshot)`` with status ``ok``, ``build_failed`` or ``integrity``. Reuses the
    objects only if their digests equal the cache entry for ``(workspace realpath, challenge_sha256)``; otherwise
    removes every ``Challenge`` build artifact and builds ONLY the module ``+Challenge`` (module-target syntax, so a
    library or package target named ``Challenge`` cannot change what is built). Callers run this BEFORE writing any
    submission. The digests recorded here are only as trustworthy as ``.lake/build``'s exclusivity between Lake's
    write and the snapshot, which no backend guarantees against surviving or concurrent writers -- so the disproof
    audit never relies on them: it reads ``Challenge`` from ``_compile_private_challenge``'s directory.
    """
    snap = _integrity_snapshot(r, ws)
    if snap is None:
        return "integrity", "cannot read the workspace to verify Challenge artifacts", None
    if snap["challenge_lean"] != challenge_sha256:
        return "integrity", "Challenge.lean hash mismatch (changed before the build)", None
    key = (snap["ws"], challenge_sha256)
    with _VERIFIED_CHALLENGE_GUARD:
        cached = _VERIFIED_CHALLENGE.get(key)
    if cached is not None and _challenge_artifacts_valid(snap["challenge"]) and _challenge_parts(snap["challenge"]) == _challenge_parts(cached):
        return "ok", "", snap
    _invalidate_verified_challenge(key)
    if not _remove_challenge_artifacts(r, ws):
        return "integrity", "could not remove stale Challenge build artifacts", None
    rc, out, err = _run_locked_lake_build(r, ws, ["+Challenge"], timeout=timeout)
    if rc != 0:
        return "build_failed", (out + "\n" + err).strip(), None
    snap2 = _integrity_snapshot(r, ws)
    if snap2 is None or snap2["challenge_lean"] != challenge_sha256 or _changed_config(snap, snap2):
        return "integrity", "Challenge.lean or workspace config changed while building Challenge", None
    if not _challenge_artifacts_valid(snap2["challenge"]):
        return "integrity", f"Challenge build produced unexpected artifacts: {sorted(snap2['challenge'].items())}", None
    with _VERIFIED_CHALLENGE_GUARD:
        _VERIFIED_CHALLENGE[key] = dict(snap2["challenge"])
    return "ok", "", snap2


def _changed_config(before: dict[str, Any], after: Optional[dict[str, Any]]) -> list[str]:
    """Config files whose digest changed. The one allowed transition is a MISSING ``lake-manifest.json`` becoming a
    regular file: the build wrapper itself resolves it before the confined build (``pf_ensure_manifest``), and the
    confined build cannot write the workspace root."""
    if after is None:
        return ["<workspace unreadable>"]
    changed = []
    for f in _CONFIG_FILES:
        old, new = before["config"].get(f), after["config"].get(f)
        if old == new:
            continue
        if f == "lake-manifest.json" and old == "absent" and re.fullmatch(r"[0-9a-f]{64}", new or ""):
            continue
        changed.append(f)
    return changed


def _build_tree_entries(r: LeanRunner, ws: str) -> Optional[dict[str, set[str]]]:
    """``.lake/build`` entries by kind (``l`` symlinks, ``d`` directories, ``f`` other files), NUL-safe."""
    try:
        rc, out, _ = r.run_bash(_TREE_SCRIPT, args=[ws], timeout=60)
    except Exception:
        return None
    lines = (out or "").splitlines()
    if rc != 0 or not lines or lines[0] != "pf-tree-v1":
        return None
    kinds: dict[str, set[str]] = {"l": set(), "d": set(), "f": set()}
    for line in lines[1:]:
        kind, _, hexdata = line.partition(":")
        if kind not in kinds:
            return None
        try:
            raw = bytes.fromhex(hexdata)
        except ValueError:
            return None
        kinds[kind] = {p.decode("utf-8", "surrogateescape") for p in raw.split(b"\0") if p}
    return kinds


def _module_has_source(stem: str, src_files: set[str]) -> bool:
    return stem == "Challenge" or f"src/{stem}.lean" in src_files


def _clean_new_build_entries(r: LeanRunner, ws: str, before: Optional[dict[str, set[str]]]) -> list[str]:
    """After a REJECTED build: remove what it newly created that no legitimate build of this workspace produces.

    Removed: every new symlink (Lake creates none), everything new under ``.lake/build/bin/``, and new objects under
    ``.lake/build/lib`` / ``.lake/build/ir`` whose module has no source (``src/<M>.lean`` or ``Challenge.lean``), then
    new directories left empty. Pre-existing entries and new objects of real modules are kept (another builder may
    own them; the submitted module itself is handled by ``_restore_file``, which callers run FIRST, so a rejected NEW
    module no longer has a source and its stray objects are removed here). ``.lake/build/lake.lock`` is never touched.
    Removal runs confined to ``.lake/build`` and refuses symlinked parents (``_remove_build_paths``).
    """
    if before is None:
        return []
    after = _build_tree_entries(r, ws)
    if after is None:
        return []
    try:
        rc, out, _ = r.run_bash('cd "$1" && find src -name "*.lean" -type f 2>/dev/null', args=[ws], timeout=30)
        src_files = set((out or "").splitlines()) if rc == 0 else set()
    except Exception:
        src_files = set()
    doomed: list[str] = []
    for kind in ("l", "f"):
        for p in sorted(after[kind] - before["l"] - before["f"]):
            rel = p[len(".lake/build/") :] if p.startswith(".lake/build/") else None
            if rel is None or (kind == "f" and rel == "lake.lock"):
                continue  # ``lake.lock`` may be another process's live build lock
            if kind == "l" or rel.startswith("bin/"):
                doomed.append(p)
                continue
            for prefix in ("lib/lean/", "ir/"):
                if rel.startswith(prefix):
                    tail = rel[len(prefix) :]
                    stem = tail.split("/")[-1].split(".", 1)[0]
                    mod = "/".join(tail.split("/")[:-1] + [stem])
                    if not _module_has_source(mod, src_files):
                        doomed.append(p)
                    break
            else:
                doomed.append(p)
    new_dirs = sorted(after["d"] - before["d"], key=lambda d: d.count("/"), reverse=True)
    if not doomed and not new_dirs:
        return []
    _remove_build_paths(r, ws, "entries", [*doomed, *new_dirs])
    return doomed


def _default_sublemma_module_path(name: str) -> str:
    parts = [p for p in re.split(r"[^A-Za-z0-9]+", name.strip()) if p]
    stem = "".join(p[:1].upper() + p[1:] for p in parts) or "Helper"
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
    real = _runner_compiles(r)
    integrity_problem = ""
    with _workspace_build_lock(ws):
        # Real runners: snapshot the workspace config / Challenge digests and the ``.lake/build`` listing first, so a
        # build that changes them is rejected and a rejected build's stray outputs are removed.
        before = _integrity_snapshot(r, ws) if real else None
        tree_before = _build_tree_entries(r, ws) if real else None
        if real and (before is None or tree_before is None):
            return {
                "accepted": False,
                "stage": "workspace_integrity",
                "lemma_id": lemma["id"],
                "module": module_name,
                "error": "Could not snapshot the workspace before the build; refusing to build.",
            }
        prev_existed, prev_content = _snapshot_file(r, full_path)
        built_ok = False
        try:
            r.write_text(full_path, code.rstrip() + "\n")
            rc_build, out_build, err_build = _run_locked_lake_build(
                r,
                ws,
                [module_name],
                timeout=max(r.config.default_timeout_seconds, 180),
            )
            built_ok = rc_build == 0
            if real:
                after = _integrity_snapshot(r, ws)
                changed = _changed_config(before, after)
                if after is not None and after["challenge_lean"] != before["challenge_lean"]:
                    changed.append("Challenge.lean")
                if after is None or after["challenge"] != before["challenge"]:
                    # Lake legitimately rewrites Challenge objects whose trace was stale (toolchain/package/option
                    # change, a Challenge that imports the edited module, a lazily created ``.hash`` sidecar), so a
                    # change alone is no reason to reject this lemma: lemma audits never trust Challenge objects, they
                    # kernel-replay them. The verified-object cache no longer describes these files, so drop it (the
                    # next disproof rebuilds Challenge from the SHA-checked source); objects that are not even
                    # well-formed (a symlink, a directory, a stray entry) are removed outright.
                    _invalidate_verified_challenge((before["ws"], before["challenge_lean"]))
                    if after is not None and not _challenge_artifacts_valid(after["challenge"]):
                        _remove_challenge_artifacts(r, ws)
                if changed:
                    integrity_problem = f"workspace files changed during the build: {', '.join(changed)}"
            if integrity_problem or rc_build != 0:
                # Restore first: a rejected NEW module then has no source, so its stray objects are cleaned too.
                _restore_file(r, ws, full_path, module_name, prev_existed, prev_content, rebuild_olean=built_ok)
                if real:
                    _clean_new_build_entries(r, ws, tree_before)
            else:
                # ``import Lean`` audit run by ``lean --run``: kernel-replays the lemma and its workspace closure.
                # The verdict is read only from the report line carrying this invocation's token (unforgeable
                # channel, see ``parse_audit_report``) on stdout, plus exit code 0.
                audit_token = new_audit_token()
                rc_ax, out_ax, err_ax = _run_locked_lean_audit(
                    r,
                    ws,
                    _lemma_audit_script(module_name, fq_decl, audit_token),
                    timeout=max(r.config.default_timeout_seconds, 120),
                )
                combined_ax = (out_ax + "\n" + err_ax).strip()
                recognized, axioms = parse_audit_report(out_ax, audit_token, fq_decl)
                disallowed = [a for a in axioms if a not in store.STANDARD_AXIOMS]
                if rc_ax != 0 or not recognized or disallowed:
                    _restore_file(r, ws, full_path, module_name, prev_existed, prev_content, rebuild_olean=True)
                    if real:
                        _clean_new_build_entries(r, ws, tree_before)
        except BaseException:
            _restore_file(r, ws, full_path, module_name, prev_existed, prev_content, rebuild_olean=built_ok)
            raise
    elapsed_ms = int((time.monotonic() - t0) * 1000)
    combined_build = (out_build + "\n" + err_build).strip()
    if integrity_problem:
        store.record_attempt(
            project_id=project_id,
            lemma_ref=lemma["id"],
            strategy="submit_lemma (workspace integrity check failed)",
            outcome="failed",
            lesson=integrity_problem,
            worker_id=worker_id,
            error_count=1,
            duration_ms=elapsed_ms,
            code=code,
            db_path=db_path,
        )
        emit_event("lemma.updated", {"project_id": project_id, "lemma_id": lemma["id"]})
        return {
            "accepted": False,
            "stage": "workspace_integrity",
            "lemma_id": lemma["id"],
            "module": module_name,
            "error": integrity_problem,
            "output": combined_build[-3000:],
            "elapsed_ms": elapsed_ms,
        }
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
    """Verify a Lean 4 disproof (negation) of frozen ``Challenge.lean`` via a kernel-checked contradiction bridge.

      1. Confirms frozen ``Challenge.lean`` SHA-256 is unchanged (again under the workspace build lock).
      2. Under that lock (in-process, plus cross-process ``<ws>/.lake/.pf-submit.lock`` held for the whole sequence
         wherever this process can see the workspace -- failing closed if it cannot be taken; see ``_WorkspaceLock``),
         with every Lean run OS-confined (``runner._SANDBOX_SHELL_LIB``; what each backend guarantees is reported by
         ``LeanRunner.probe_build_sandbox``): sweeps stale ``.lake/.pf-ch-*`` directories of crashed gates; BEFORE
         the submission is written, copies ``Challenge.lean`` into a fresh gate-private ``<ws>/.lake/.pf-ch-<token>/``
         (SHA-256 checked) and compiles it THERE directly with the toolchain's ``lean`` against the trusted-only search
         path (``.lake/build`` read-only and not on it; only that directory, scratch and ``/dev/null`` writable), then
         digests the objects in place (``_compile_private_challenge``; a ``Challenge.lean`` that imports a workspace
         module is rejected here). Because no confined build, no surviving process and no concurrent builder can write
         that directory, the statement the audit reads is independent of ``.lake/build`` exclusivity on the Linux
         backends (bwrap with its seccomp filter, Landlock), where host IPC is confined and every descendant is
         reaped. Best-effort backends (macOS ``sandbox-exec``, bwrap without its seccomp filter;
         ``host_ipc_confined`` False) could let a confined run start an unconfined same-uid process, so every Lean
         run fails closed there (exit 125, nothing accepted) unless the operator explicitly sets
         ``PROOF_FINDER_ALLOW_BEST_EFFORT_SANDBOX=1`` (also implied by ``PROOF_FINDER_ALLOW_UNSANDBOXED_BUILD=1``).
         Then makes sure ``.lake/build``'s ``Challenge`` (the submission's build input) is built from source
         (``_ensure_verified_challenge``), writes and builds ONLY the submitted module (``.lake/build``'s
         ``Challenge.olean`` bound read-only under bwrap) and, before the audit, re-verifies ``Challenge.lean``, the
         gate-private digests, ``.lake/build``'s three ``Challenge.olean`` object parts (none a symlink, nothing
         extra; Lake's ``.hash`` sidecars ignored) and the workspace config files. Any mismatch drops the cached entry
         and the ``.lake/build`` Challenge artifacts, rolls the submission back, rebuilds Challenge from source and
         rejects with ``stage="challenge_integrity"``. The gate-private directory is removed when the call ends.
      3. Audits from an ``import Lean`` script run with ``lean --stdin --run`` (no syntax, macro, elaborator or
         ``initialize`` block of the submission or any other workspace module runs; toolchain and pinned-package
         ``initialize`` blocks run when their extension state is loaded): reads ``Challenge`` once from the
         gate-private directory and requires each of its direct imports to be trusted-base; kernel-replays the target
         (must be declared by ``Challenge``), the disproof (must be declared by the submitted module) and their
         workspace-built dependency closure onto a base of toolchain / pinned package modules only, builds
         ``(_root_.<disproof_theorem>) (_root_.<target_theorem>) : False`` (instances are synthesized from
         trusted-base extension state plus class/instance candidates derived from the replayed workspace
         constants), kernel-replays the workspace constants the bridge uses, kernel-checks the bridge in the
         replayed environment and requires every constant it uses (except the target's own proof) to depend ONLY
         on ``STANDARD_AXIOMS`` (frozen Challenge statement axioms excepted, see the audit script).
      4. On acceptance, writes a verification receipt, marks the project ``disproved``, closes active
         campaigns, and emits ``project.disproved``.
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
    real = _runner_compiles(r)
    build_timeout = max(r.config.default_timeout_seconds, 180)
    integrity_error = ""
    rc_build, out_build, err_build = 1, "", ""

    def _integrity_rejection(msg: str) -> dict[str, Any]:
        return {
            "accepted": False,
            "stage": "challenge_integrity",
            "module": module_name,
            "error": msg,
            "output": (out_build + "\n" + err_build).strip()[-3000:],
            "elapsed_ms": int((time.monotonic() - t0) * 1000),
        }

    lock = _workspace_build_lock(ws)
    with lock:
        # Re-check under the lock: the check above ran before another builder could have changed the file.
        integrity = check_challenge_integrity(proj, runner=r)
        if not integrity["intact"]:
            return _integrity_rejection(
                "Challenge.lean hash mismatch: cannot accept disproof when statement file changed "
                f"(expected {integrity['expected_sha256'][:12]}, got {integrity.get('current_sha256', '')[:12]})."
            )
        if real:
            # Gate-private directories of crashed gates: every one while the cross-process lock is held (no other gate
            # can be using one then), otherwise only day-old ones. Never the one this call creates below.
            _sweep_stale_private_dirs(r, ws, all_dirs=lock.holds_file_lock)
        tree_before = _build_tree_entries(r, ws) if real else None
        if real and tree_before is None:
            return _integrity_rejection("Could not snapshot the workspace build directory; refusing to build.")
        prev_existed, prev_content = _snapshot_file(r, full_path)
        built_ok = False
        wrote = False
        verified: Optional[dict[str, Any]] = None
        private_dir: Optional[str] = None
        private_parts: Optional[dict[str, str]] = None
        precheck_failed = False
        try:
            if real:
                # 1. The frozen statement, compiled directly into a fresh gate-private ``.lake/.pf-ch-<token>`` from a
                #    SHA-checked copy of ``Challenge.lean``, BEFORE anything worker-controlled runs for this request.
                #    The audit reads Challenge ONLY from here.
                status, diag, private_dir, private_parts = _compile_private_challenge(
                    r, ws, proj["challenge_sha256"], build_timeout
                )
                if status == "build_failed":
                    rc_build, out_build, err_build = 1, diag, ""
                elif status != "ok" or private_dir is None or private_parts is None:
                    integrity_error = diag or "the frozen Challenge could not be compiled into a gate-private directory"
                    precheck_failed = True
                else:
                    # 2. ``.lake/build``'s Challenge (what the submission compiles against), from the SHA-checked
                    #    source alone, unless its objects are the ones this process recorded.
                    status, diag, verified = _ensure_verified_challenge(r, ws, proj["challenge_sha256"], build_timeout)
                    if status == "build_failed":
                        rc_build, out_build, err_build = 1, diag, ""
                    elif status != "ok" or verified is None:
                        integrity_error = diag or "Challenge objects could not be verified"
                    else:
                        rc_build = 0
            else:
                rc_build, out_build, err_build = _run_locked_lake_build(r, ws, ["Challenge"], timeout=build_timeout)
            # 3. Only now the submission is written and built alone (``Challenge.olean`` bound read-only under bwrap).
            if rc_build == 0 and not integrity_error:
                wrote = True
                r.write_text(full_path, code.rstrip() + "\n")
                rc_build, out_build, err_build = _run_locked_lake_build(
                    r, ws, [module_name], timeout=build_timeout, protect_challenge=True
                )
                built_ok = rc_build == 0
                # 4. Immediately after the build, before the audit: the frozen source, ``.lake/build``'s Challenge
                #    objects (the three object parts; a ``.hash`` sidecar Lake created meanwhile is ignored), the
                #    gate-private objects and the workspace config must be unchanged.
                if real and verified is not None:
                    after = _integrity_snapshot(r, ws)
                    problems: list[str] = []
                    if after is None:
                        problems.append("workspace unreadable after the build")
                    else:
                        if after["challenge_lean"] != proj["challenge_sha256"]:
                            problems.append("Challenge.lean changed during the build")
                        if not _challenge_artifacts_valid(after["challenge"]) or _challenge_parts(
                            after["challenge"]
                        ) != _challenge_parts(verified["challenge"]):
                            problems.append("Challenge build artifacts changed during the build")
                        changed = _changed_config(verified, after)
                        if changed:
                            problems.append(f"workspace config changed during the build: {', '.join(changed)}")
                    if private_dir is None or private_parts is None or _private_copy_digests(
                        r, ws, private_dir
                    ) != _challenge_parts(private_parts):
                        problems.append("the gate-private Challenge objects changed during the build")
                    if problems:
                        integrity_error = "; ".join(problems)
            if integrity_error and precheck_failed:
                pass  # nothing was built or written for this request; the frozen statement itself is unusable
            elif integrity_error:
                # Nothing about these objects is trusted any more: drop the cache entry and the artifacts, roll the
                # submission back, clean its stray outputs, then rebuild Challenge from the frozen source.
                _invalidate_verified_challenge(
                    (verified["ws"], proj["challenge_sha256"]) if verified is not None else None
                )
                _remove_challenge_artifacts(r, ws)
                if wrote:
                    _restore_file(r, ws, full_path, module_name, prev_existed, prev_content, rebuild_olean=built_ok)
                if real:
                    _clean_new_build_entries(r, ws, tree_before)
                    _ensure_verified_challenge(r, ws, proj["challenge_sha256"], build_timeout)
            elif rc_build != 0:
                if wrote:
                    _restore_file(r, ws, full_path, module_name, prev_existed, prev_content, rebuild_olean=False)
                if real:
                    _clean_new_build_entries(r, ws, tree_before)
            else:
                # Kernel contradiction bridge + strict axiom audit: an ``import Lean`` script run by ``lean --run``
                # that kernel-replays Challenge's target (read from the gate-private directory) and the disproof (plus
                # workspace closure) on a trusted base. The verdict is read only from the report line carrying this
                # invocation's token (unforgeable channel, see ``parse_audit_report``) on stdout, plus exit code 0.
                audit_token = new_audit_token()
                rc_ax, out_ax, err_ax = _run_locked_lean_audit(
                    r,
                    ws,
                    _disproof_audit_script(module_name, fq_disproof, fq_target, audit_token),
                    timeout=max(r.config.default_timeout_seconds, 120),
                    challenge_dir=f"{ws}/{private_dir}" if private_dir else None,
                )
                combined_ax = (out_ax + "\n" + err_ax).strip()
                recognized, axioms = parse_audit_report(out_ax, audit_token, fq_disproof)
                disallowed = [a for a in axioms if a not in store.STANDARD_AXIOMS]
                if rc_ax != 0 or not recognized or disallowed:
                    _restore_file(r, ws, full_path, module_name, prev_existed, prev_content, rebuild_olean=True)
                    if real:
                        _clean_new_build_entries(r, ws, tree_before)
        except BaseException:
            if wrote:
                _restore_file(r, ws, full_path, module_name, prev_existed, prev_content, rebuild_olean=built_ok)
            raise
        finally:
            _remove_private_challenge_copy(r, ws, private_dir)
    elapsed_ms = int((time.monotonic() - t0) * 1000)
    if integrity_error:
        return _integrity_rejection(f"Challenge integrity check failed: {integrity_error}")
    combined_build = (out_build + "\n" + err_build).strip()
    if rc_build != 0:
        return {
            "accepted": False,
            "stage": "lake_build",
            "module": module_name,
            "output": combined_build[-3000:],
            "elapsed_ms": elapsed_ms,
        }

    combined_ax = (out_ax + "\n" + err_ax).strip()
    if not recognized:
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
    }


def _comparator_checker_section(output: str) -> str:
    """Text after the last line that starts with ``Exporting #[`` (the comparator's checker output), else ``""``."""
    last = None
    for last in _COMPARATOR_EXPORT_RE.finditer(output or ""):
        pass
    return "" if last is None else output[last.end() :]


def _parse_accepted_kernels(output: str, mode: str) -> list[str]:
    """Kernels whose receipt line appears in the comparator's checker section of ``output`` (see the note above
    ``_KERNEL_PATTERNS``), restricted to those the launched ``mode`` runs.

    The single derivation used by every comparator finalization path (reconcile, orphan, timeout).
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


def _finalize_orphan(
    running: dict[str, Any],
    *,
    project_id: str,
    reason: str,
    log_text: str = "",
    db_path: Optional[Path] = None,
) -> dict[str, Any]:
    """Close a ``running`` verification whose comparator is gone, so the project can verify again."""
    tail = f"{log_text[-5500:]}\n{reason}".strip() if log_text else reason
    finished = store.finish_verification(
        verification_id=running["id"],
        status="error",
        exit_code=None,
        kernels=_parse_accepted_kernels(log_text, str(running.get("mode") or "")),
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
    exit_code: Optional[int] = None
    has_exit_file = False
    try:
        if r.path_exists(exit_path):
            raw_rc = r.read_text(exit_path).strip()
            if raw_rc:
                has_exit_file = True
                exit_code = int(raw_rc) if raw_rc.lstrip("-").isdigit() else None
    except Exception:
        pass

    log_text = ""
    try:
        if r.path_exists(log_path):
            log_text = r.read_text(log_path)
    except Exception:
        log_text = ""

    solution_ok = any(line.strip() == "Your solution is okay!" for line in log_text.splitlines())
    if has_exit_file:
        kernels = _parse_accepted_kernels(log_text, str(running.get("mode") or ""))
        status = "accepted" if (exit_code == 0 and solution_ok) else "rejected"
        tail = log_text[-6000:]
        if status == "accepted":
            # The comparator built and checked whatever ``Challenge.lean`` said while it ran: accept only if that is
            # still the frozen statement (a run against a modified Challenge proves nothing about the question).
            proj = store.get_project(project_id, db_path=db_path)
            if proj is not None:
                integrity = check_challenge_integrity(proj, runner=r)
                if not integrity["intact"]:
                    status = "rejected"
                    tail = (
                        f"{log_text[-5500:]}\n[Challenge.lean no longer matches the frozen SHA-256 "
                        f"(expected {integrity['expected_sha256'][:12]}, got "
                        f"{str(integrity.get('current_sha256') or '')[:12] or 'unreadable'}); "
                        "the comparator verdict is not accepted.]"
                    ).strip()
        finished = store.finish_verification(
            verification_id=running["id"],
            status=status,
            exit_code=exit_code,
            kernels=kernels,
            output_tail=tail,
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
    log_path = f"{ws}/logs/comparator-{mode}-{ts}.log"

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

    base_timeout = max(60, int(r.config.comparator_timeout_seconds))
    effective_timeout = max(base_timeout, 14400) if mode == "paranoid" else base_timeout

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
                kernels = _parse_accepted_kernels(log_text, mode)
                tail = (
                    (log_text[-5000:] + "\n" if log_text else "")
                    + f"[Comparator timed out after {effective_timeout}s and was stopped.]"
                ).strip()
                store.finish_verification(
                    verification_id=vid,
                    status="error",
                    exit_code=None,
                    kernels=kernels,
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
