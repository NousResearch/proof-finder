"""Lean 4 workspace initialization, axiom-checked lemma submission, and async lake comparator gate."""

from __future__ import annotations

import hashlib
import json
import logging
import re
import threading
import time
from pathlib import Path, PurePosixPath
from typing import Any, Optional
from urllib.parse import urlsplit

from .events import emit_event
from .lean_lsp import get_lsp_pool
from .runner import _MATHLIB_SEED_PACKAGES, LeanRunner, load_runner_config
from . import store

logger = logging.getLogger(__name__)

_AXIOMS_LINE_RE = re.compile(
    r"^\s*'([^\r\n]+)'\s+(?:(does not depend on any axioms)|depends on axioms:\s*\[([^\]]*)\])\s*$",
    re.MULTILINE,
)
_SAFE_LEAN_IDENT_RE = re.compile(r"^[A-Za-z_][A-Za-z0-9_'.]*$")
_KERNEL_PATTERNS = [
    ("nanoda", re.compile(r"nanoda kernel accepts", re.IGNORECASE)),
    ("lean-default", re.compile(r"Lean default kernel accepts", re.IGNORECASE)),
    ("leanchecker-paranoid", re.compile(r"leanchecker-paranoid.*accepts|paranoid kernel accepts", re.IGNORECASE)),
    ("lean4lean", re.compile(r"lean4lean.*accepts", re.IGNORECASE)),
    ("con-leche", re.compile(r"con-leche.*accepts", re.IGNORECASE)),
    ("con-ron", re.compile(r"con-ron.*accepts", re.IGNORECASE)),
]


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


def _run_locked_lake_build(
    r: LeanRunner,
    ws: str,
    modules: list[str],
    *,
    timeout: int = 240,
) -> tuple[int, str, str]:
    """Run ``lake build`` under both an in-process RLock and cross-process ``flock`` on ``.lake/.pf-build.lock``.

    Prevents 10 parallel worker processes from colliding on Lake's ``.olean`` / lock files while
    keeping read-only ``lean_check`` LSP checks and ``math_python`` runs fully parallel.
    """
    script = (
        'export PATH="$(lean --print-prefix 2>/dev/null)/bin:$PATH"\n'
        'mkdir -p .lake\n'
        'if command -v flock >/dev/null 2>&1; then\n'
        '  flock -w 300 .lake/.pf-build.lock lake build "$@"\n'
        'else\n'
        '  lake build "$@"\n'
        'fi\n'
    )
    build_args = list(getattr(getattr(r, "config", None), "lake_build_args", ()) or ())
    full_args = build_args + list(modules)
    with _workspace_build_lock(ws):
        get_lsp_pool().close_workspace_documents(ws)
        return r.run_bash(script, args=full_args, cwd=ws, timeout=timeout)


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


_SAFE_PKG_NAME_RE = re.compile(r"^[A-Za-z_][A-Za-z0-9_-]*$")
_ALLOWED_EXTRA_REQUIRE_KEYS = frozenset({"name", "path", "git", "rev"})
_RESERVED_SEED_PACKAGES_LOWER = frozenset(pkg.lower() for pkg in _MATHLIB_SEED_PACKAGES)


def _has_control_chars(value: str) -> bool:
    return any(ord(ch) < 0x20 or ord(ch) == 0x7F for ch in value)


def _has_whitespace_or_control(value: str) -> bool:
    return any(ch.isspace() or ord(ch) < 0x20 or ord(ch) == 0x7F for ch in value)


def validate_extra_require(raw: Any) -> dict[str, str]:
    """Strictly validate and normalize a single operator-configured Lake ``[[require]]`` entry."""
    if not isinstance(raw, dict):
        raise ValueError(f"extra_requires entries must be dicts (got {type(raw).__name__}).")
    unknown_keys = sorted(str(k) for k in raw.keys() if str(k) not in _ALLOWED_EXTRA_REQUIRE_KEYS)
    if unknown_keys:
        raise ValueError(f"extra_requires entry contains unsupported keys: {', '.join(unknown_keys)}")

    raw_name = raw.get("name")
    if raw_name is None or not isinstance(raw_name, str):
        raise ValueError(f"Invalid Lean package name in extra_requires: {raw_name!r}")
    if _has_control_chars(raw_name):
        raise ValueError(f"Invalid Lean package name in extra_requires: {raw_name!r}")
    name = raw_name.strip()
    if not name or not _SAFE_PKG_NAME_RE.fullmatch(name):
        raise ValueError(f"Invalid Lean package name in extra_requires: {name!r}")
    if name.lower() in _RESERVED_SEED_PACKAGES_LOWER:
        raise ValueError(
            f"extra_requires cannot override seeded Mathlib package {name!r} "
            f"(reserved: {', '.join(sorted(_MATHLIB_SEED_PACKAGES))})."
        )

    def _clean_opt_str(field: str) -> str:
        val = raw.get(field)
        if val is None:
            return ""
        if not isinstance(val, str):
            raise ValueError(f"extra_requires entry {name!r} field {field!r} must be a string.")
        if "\x00" in val:
            raise ValueError(f"extra_requires entry {name!r} field {field!r} contains NUL byte.")
        if "\n" in val or "\r" in val:
            raise ValueError(f"extra_requires entry {name!r} contains illegal newline characters.")
        if _has_control_chars(val):
            raise ValueError(f"extra_requires entry {name!r} field {field!r} contains illegal control characters.")
        return val.strip()

    path_val = _clean_opt_str("path")
    git_val = _clean_opt_str("git")
    rev_val = _clean_opt_str("rev")

    if not path_val and not git_val:
        raise ValueError(f"extra_requires entry {name!r} must specify 'path' or 'git'.")
    if path_val and git_val:
        raise ValueError(f"extra_requires entry {name!r} cannot specify both 'path' and 'git'.")

    if path_val:
        if rev_val:
            raise ValueError(f"extra_requires entry {name!r} cannot specify 'rev' together with 'path'.")
        if not path_val.startswith("/"):
            raise ValueError(f"extra_requires entry {name!r} 'path' must be an absolute path (got {path_val!r}).")
        posix_parts = PurePosixPath(path_val).parts
        native_parts = Path(path_val).parts
        raw_segments = re.split(r"[/\\]", path_val)
        if ".." in posix_parts or ".." in native_parts or ".." in raw_segments:
            raise ValueError(f"extra_requires entry {name!r} 'path' cannot contain '..' traversal segments.")
        return {"name": name, "path": path_val}

    if git_val.startswith("-"):
        raise ValueError(f"extra_requires entry {name!r} 'git' cannot start with '-'.")
    parsed_url = urlsplit(git_val)
    if parsed_url.scheme != "https" or not parsed_url.hostname or not git_val.startswith("https://"):
        raise ValueError(
            f"extra_requires entry {name!r} 'git' must be an https:// URL (got {git_val!r})."
        )
    if _has_whitespace_or_control(git_val):
        raise ValueError(f"extra_requires entry {name!r} 'git' cannot contain whitespace or control characters.")
    if rev_val:
        if rev_val.startswith("-"):
            raise ValueError(f"extra_requires entry {name!r} 'rev' cannot start with '-'.")
        if _has_whitespace_or_control(rev_val):
            raise ValueError(f"extra_requires entry {name!r} 'rev' cannot contain whitespace or control characters.")
        return {"name": name, "git": git_val, "rev": rev_val}
    return {"name": name, "git": git_val}


def validate_extra_requires(extra_requires: Any) -> list[dict[str, str]]:
    """Validate an optional sequence of ``[[require]]`` entries, rejecting any malformed or seeded item."""
    if extra_requires is None:
        return []
    if not isinstance(extra_requires, (list, tuple)):
        raise ValueError(f"extra_requires must be a list of dicts (got {type(extra_requires).__name__}).")
    return [validate_extra_require(entry) for entry in extra_requires]


def _format_extra_requires(extra_requires: Optional[list[dict[str, str]]]) -> str:
    """Validate and format optional extra ``[[require]]`` TOML stanzas for ``lakefile.toml``."""
    validated = validate_extra_requires(extra_requires)
    if not validated:
        return ""
    blocks: list[str] = []
    seen: set[str] = set()
    for entry in validated:
        name = entry["name"]
        key = name.lower()
        if key in seen:
            continue
        seen.add(key)
        lines = ["[[require]]", f"name = {json.dumps(name, ensure_ascii=False)}"]
        if "path" in entry:
            lines.append(f"path = {json.dumps(entry['path'], ensure_ascii=False)}")
        else:
            lines.append(f"git = {json.dumps(entry['git'], ensure_ascii=False)}")
            if entry.get("rev"):
                lines.append(f"rev = {json.dumps(entry['rev'], ensure_ascii=False)}")
        blocks.append("\n".join(lines))
    return ("\n\n" + "\n\n".join(blocks)) if blocks else ""


def _merge_extra_requires(
    base: Optional[tuple[dict[str, str], ...] | list[dict[str, str]]],
    override: Optional[list[dict[str, str]]],
) -> list[dict[str, str]]:
    by_name: dict[str, dict[str, str]] = {}
    for source in (base, override):
        for entry in validate_extra_requires(source):
            by_name[entry["name"].lower()] = dict(entry)
    return list(by_name.values())


def _build_lakefile(
    project_slug: str,
    mathlib_rev: str,
    *,
    extra_requires: Optional[list[dict[str, str]]] = None,
) -> str:
    safe_name = _lake_package_name(project_slug)
    extra_block = _format_extra_requires(extra_requires)
    return f'''name = "{safe_name}"
srcDir = "src"
defaultTargets = ["Lemmas", "Main"]

[leanOptions]
autoImplicit = false
relaxedAutoImplicit = false

[[require]]
name = "mathlib"
git = "https://github.com/leanprover-community/mathlib4"
rev = "{mathlib_rev}"{extra_block}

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
    extra_requires: Optional[list[dict[str, str]]] = None,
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
    merged_requires = _merge_extra_requires(getattr(r.config, "extra_requires", ()), extra_requires)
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

    lakefile_toml = _build_lakefile(pid, mathlib_rev, extra_requires=merged_requires)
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

    extra_names = [entry["name"] for entry in merged_requires]
    if extra_names:
        with _workspace_build_lock(workspace):
            rc_upd, out_upd, err_upd = r.run_bash(
                'lake update "$@"',
                args=extra_names,
                cwd=workspace,
                timeout=max(r.config.default_timeout_seconds, 300),
            )
        if rc_upd != 0:
            try:
                r.run_bash('rm -rf -- "$1"', args=[workspace], timeout=30)
            except Exception:
                pass
            diag = (out_upd + "\n" + err_upd).strip()[-2500:]
            raise RuntimeError(
                f"Failed to register extra_requires ({', '.join(extra_names)}) in lake-manifest.json:\n{diag}"
            )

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


def parse_print_axioms(output: str, decl_name: Optional[str] = None) -> tuple[bool, list[str]]:
    """Parse Lean's ``#print axioms`` output anchored to exact Lean report lines.

    When ``decl_name`` is given, only lines reporting that exact declaration (stripping any
    leading ``_root_.`` prefix, which Lean omits when printing) are accepted. If multiple
    matching lines appear, their axiom sets are unioned so an earlier stray or spoofed
    ``does not depend on any axioms`` line can never mask a disallowed axiom.
    """
    expected = decl_name.strip().removeprefix("_root_.") if decl_name else None
    matched = False
    axioms: list[str] = []
    seen: set[str] = set()
    for m in _AXIOMS_LINE_RE.finditer(output or ""):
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
                mod_rel = module_name.replace(".", "/")
                r.run_bash(
                    'rm -f -- '
                    '"$1/.lake/build/lib/lean/${2}.olean" "$1/.lake/build/lib/lean/${2}.olean.hash" '
                    '"$1/.lake/build/lib/lean/${2}.olean.server" "$1/.lake/build/lib/lean/${2}.olean.private" '
                    '"$1/.lake/build/lib/lean/${2}.ilean" "$1/.lake/build/lib/lean/${2}.ilean.hash" '
                    '"$1/.lake/build/lib/lean/${2}.trace" '
                    '"$1/.lake/build/ir/${2}.c" "$1/.lake/build/ir/${2}.c.hash" "$1/.lake/build/ir/${2}.setup.json" '
                    '"$1/.lake/build/lib/${2}.olean" "$1/.lake/build/lib/${2}.ilean"',
                    args=[ws, mod_rel],
                    timeout=15,
                )
    except Exception:
        logger.debug("Rollback cleanup failed for %s", full_path, exc_info=True)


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
    """Write a lemma under src/, run ``lake build`` and ``#print axioms``, and promote only if clean."""
    proj = store.get_project(project_id, db_path=db_path)
    if not proj:
        raise KeyError(f"Project {project_id!r} not found.")
    lemma = store.resolve_lemma(project_id, lemma_ref, db_path=db_path)
    rel_path = _validate_src_rel_path(module_path or lemma["module_path"])
    module_name = _src_rel_to_module(rel_path)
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
    with _workspace_build_lock(ws):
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
            if rc_build != 0:
                _restore_file(r, ws, full_path, module_name, prev_existed, prev_content, rebuild_olean=False)
            else:
                built_ok = True
                audit_src = f"import {module_name}\n#print axioms _root_.{fq_decl}\n"
                rc_ax, out_ax, err_ax = r.run_bash(
                    'export PATH="$(lean --print-prefix 2>/dev/null)/bin:$PATH"\nlake env lean --stdin',
                    cwd=ws,
                    stdin_text=audit_src,
                    timeout=max(r.config.default_timeout_seconds, 120),
                )
                combined_ax = (out_ax + "\n" + err_ax).strip()
                recognized, axioms = parse_print_axioms(combined_ax, decl_name=fq_decl)
                disallowed = [a for a in axioms if a not in store.STANDARD_AXIOMS]
                if rc_ax != 0 or not recognized or disallowed:
                    _restore_file(r, ws, full_path, module_name, prev_existed, prev_content, rebuild_olean=True)
        except BaseException:
            _restore_file(r, ws, full_path, module_name, prev_existed, prev_content, rebuild_olean=built_ok)
            raise
    elapsed_ms = int((time.monotonic() - t0) * 1000)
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
        }

    combined_ax = (out_ax + "\n" + err_ax).strip()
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
    """Verify a Lean 4 disproof (negation) of frozen ``Challenge.lean`` via kernel contradiction bridge + axiom audit.

    Verification is zero-trust against the worker:
      1. Confirms frozen ``Challenge.lean`` SHA-256 is unchanged.
      2. Builds ``src/Lemmas/Disproof.lean`` under workspace build lock.
      3. Runs a Lean kernel contradiction bridge checking ``(_root_.<disproof_theorem>) (_root_.<target_theorem>) : False``
         together with ``#print axioms _root_.<disproof_theorem>`` (requiring ONLY ``STANDARD_AXIOMS``, zero ``sorryAx``,
         zero ``native_decide`` / ``Lean.ofReduceBool``).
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
    with _workspace_build_lock(ws):
        prev_existed, prev_content = _snapshot_file(r, full_path)
        built_ok = False
        try:
            r.write_text(full_path, code.rstrip() + "\n")
            rc_build, out_build, err_build = _run_locked_lake_build(
                r,
                ws,
                ["Challenge", module_name],
                timeout=max(r.config.default_timeout_seconds, 180),
            )
            if rc_build != 0:
                _restore_file(r, ws, full_path, module_name, prev_existed, prev_content, rebuild_olean=False)
            else:
                built_ok = True
                # Kernel contradiction bridge + strict axiom audit on the disproof theorem itself.
                bridge_code = (
                    f"import Challenge\n"
                    f"import {module_name}\n"
                    f"example : False := (_root_.{fq_disproof}) (_root_.{fq_target})\n"
                    f"#print axioms _root_.{fq_disproof}\n"
                )
                rc_ax, out_ax, err_ax = r.run_bash(
                    'printf "%s" "$1" | lake env lean --stdin',
                    args=[bridge_code],
                    cwd=ws,
                    timeout=max(r.config.default_timeout_seconds, 120),
                )
                combined_ax = (out_ax + "\n" + err_ax).strip()
                recognized, axioms = parse_print_axioms(combined_ax, decl_name=fq_disproof)
                disallowed = [a for a in axioms if a not in store.STANDARD_AXIOMS]
                if rc_ax != 0 or not recognized or disallowed:
                    _restore_file(r, ws, full_path, module_name, prev_existed, prev_content, rebuild_olean=True)
        except BaseException:
            _restore_file(r, ws, full_path, module_name, prev_existed, prev_content, rebuild_olean=built_ok)
            raise
    elapsed_ms = int((time.monotonic() - t0) * 1000)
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


def _parse_accepted_kernels(output: str) -> list[str]:
    found: list[str] = []
    for name, pat in _KERNEL_PATTERNS:
        if pat.search(output):
            found.append(name)
    return found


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
        kernels=_parse_accepted_kernels(log_text),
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
        kernels = _parse_accepted_kernels(log_text)
        status = "accepted" if (exit_code == 0 and solution_ok) else "rejected"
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
                kernels = _parse_accepted_kernels(log_text)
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
