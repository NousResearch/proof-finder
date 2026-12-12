"""Command and file bridge for Lean 4 / Lake execution (native Linux/macOS or Windows WSL).

All dynamic arguments pass as argv or stdin, never interpolated into shell strings.
"""

from __future__ import annotations

import hashlib
import os
import platform
import shutil
import subprocess
import threading
import time
from dataclasses import dataclass
from pathlib import Path
from typing import Any, Optional

_NO_WINDOW = getattr(subprocess, "CREATE_NO_WINDOW", 0)
_DEFAULT_LEAN_TOOLCHAIN = "leanprover/lean4:v4.35.0"
_MATHLIB_SEED_PACKAGES = frozenset(
    {
        "mathlib",
        "batteries",
        "aesop",
        "Qq",
        "proofwidgets",
        "importGraph",
        "Cli",
        "LeanSearchClient",
        "plausible",
    }
)

_SETUP_LOCK = threading.Lock()
_SETUP_STATE: dict[str, Any] = {
    "running": False,
    "started_at": 0.0,
    "finished_at": 0.0,
    "ok": None,
    "message": "",
    "log_tail": "",
}


def get_setup_state() -> dict[str, Any]:
    with _SETUP_LOCK:
        return dict(_SETUP_STATE)


@dataclass(frozen=True)
class RunnerConfig:
    mode: str = "auto"  # "auto" | "local" | "wsl"
    wsl_distro: str = "Ubuntu"
    workspaces_root: str = "~/proof-finder-workspaces"
    mathlib_template_dir: str = ""
    lean_toolchain: str = _DEFAULT_LEAN_TOOLCHAIN
    default_timeout_seconds: int = 90
    comparator_timeout_seconds: int = 7200
    max_open_docs: int = 4

    @property
    def effective_mode(self) -> str:
        m = (self.mode or "auto").strip().lower()
        if m in ("local", "wsl"):
            return m
        return "wsl" if platform.system().lower() == "windows" else "local"


def load_runner_config() -> RunnerConfig:
    """Read plugin settings from Hermes config (public API) with safe defaults."""
    settings: dict[str, Any] = {}
    try:
        from hermes_cli.config import load_config

        cfg = load_config() or {}
        entries = (cfg.get("plugins") or {}).get("entries") or {}
        pf = entries.get("proof-finder") or {}
        if isinstance(pf, dict) and isinstance(pf.get("settings"), dict):
            settings = pf["settings"]
    except Exception:
        pass

    env_distro = os.environ.get("PROOF_FINDER_WSL_DISTRO")
    if env_distro is not None:
        wsl_distro = str(env_distro).strip()
    elif "wsl_distro" in settings:
        wsl_distro = str(settings.get("wsl_distro") or "").strip()
    else:
        wsl_distro = "Ubuntu"

    raw_max_open = os.environ.get("PROOF_FINDER_MAX_OPEN_DOCS")
    if raw_max_open is None:
        raw_max_open = settings.get("max_open_docs")
    try:
        max_open_docs = max(1, int(raw_max_open)) if raw_max_open is not None and str(raw_max_open).strip() else 4
    except (TypeError, ValueError):
        max_open_docs = 4

    return RunnerConfig(
        mode=str(os.environ.get("PROOF_FINDER_RUNNER_MODE") or settings.get("runner_mode") or "auto"),
        wsl_distro=wsl_distro,
        workspaces_root=str(
            os.environ.get("PROOF_FINDER_WORKSPACES_ROOT")
            or settings.get("workspaces_root")
            or "~/proof-finder-workspaces"
        ),
        mathlib_template_dir=str(
            os.environ.get("PROOF_FINDER_MATHLIB_TEMPLATE")
            or settings.get("mathlib_template_dir")
            or ""
        ),
        lean_toolchain=str(
            os.environ.get("PROOF_FINDER_LEAN_TOOLCHAIN")
            or settings.get("lean_toolchain")
            or _DEFAULT_LEAN_TOOLCHAIN
        ).strip(),
        default_timeout_seconds=int(settings.get("default_timeout_seconds") or 90),
        comparator_timeout_seconds=int(settings.get("comparator_timeout_seconds") or 7200),
        max_open_docs=max_open_docs,
    )


class LeanRunner:
    """Runs commands and manipulates files inside the Lean execution environment."""

    def __init__(self, config: Optional[RunnerConfig] = None):
        self.config = config or load_runner_config()
        self.mode = self.config.effective_mode

    def _base_cmd(self, script: str, args: list[str]) -> list[str]:
        if self.mode == "wsl":
            cmd = ["wsl.exe"]
            if self.config.wsl_distro:
                cmd.extend(["-d", self.config.wsl_distro])
            cmd.extend(["--exec", "bash", "-c", script, "_"])
            return cmd + args
        return ["bash", "-c", script, "_"] + args

    def run_bash(
        self,
        script: str,
        *,
        args: Optional[list[str]] = None,
        cwd: Optional[str] = None,
        stdin_text: Optional[str] = None,
        timeout: int = 120,
    ) -> tuple[int, str, str]:
        """Run a fixed bash snippet with positional args ($1, $2, ...) and optional cwd."""
        preamble = 'export PATH="$HOME/.elan/bin:$PATH"\n'
        if cwd:
            preamble += 'cd "$1" || exit 127\nshift\n'
            full_args = [cwd] + list(args or [])
        else:
            full_args = list(args or [])
        cmd = self._base_cmd(preamble + script, full_args)
        env = dict(os.environ)
        if self.mode == "wsl":
            env["MSYS_NO_PATHCONV"] = "1"
        proc = subprocess.run(
            cmd,
            input=stdin_text.encode("utf-8") if stdin_text is not None else None,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            timeout=timeout,
            env=env,
            creationflags=_NO_WINDOW if platform.system().lower() == "windows" else 0,
        )
        out = proc.stdout.replace(b"\x00", b"").decode("utf-8", errors="replace")
        err = proc.stderr.replace(b"\x00", b"").decode("utf-8", errors="replace")
        return proc.returncode, out, err

    def spawn_detached_bash(
        self,
        script: str,
        *,
        args: Optional[list[str]] = None,
        cwd: Optional[str] = None,
    ) -> int:
        """Spawn a detached background bash process that survives parent CLI exit (Windows+WSL & POSIX)."""
        preamble = 'export PATH="$HOME/.elan/bin:$PATH"\n'
        if cwd:
            preamble += 'cd "$1" || exit 127\nshift\n'
            full_args = [cwd] + list(args or [])
        else:
            full_args = list(args or [])
        cmd = self._base_cmd(preamble + script, full_args)
        env = dict(os.environ)
        if self.mode == "wsl":
            env["MSYS_NO_PATHCONV"] = "1"
        popen_kwargs: dict[str, Any] = {
            "stdin": subprocess.DEVNULL,
            "stdout": subprocess.DEVNULL,
            "stderr": subprocess.DEVNULL,
            "env": env,
            "close_fds": True,
        }
        if platform.system().lower() == "windows":
            popen_kwargs["creationflags"] = (
                getattr(subprocess, "CREATE_NEW_PROCESS_GROUP", 0x00000200)
                | getattr(subprocess, "DETACHED_PROCESS", 0x00000008)
                | _NO_WINDOW
            )
        else:
            popen_kwargs["start_new_session"] = True
        proc = subprocess.Popen(cmd, **popen_kwargs)
        return int(proc.pid)

    def spawn_bash(
        self,
        script: str,
        *,
        args: Optional[list[str]] = None,
        cwd: Optional[str] = None,
    ) -> subprocess.Popen[bytes]:
        """Spawn a long-lived process (such as ``lake env lean --server``) with binary pipes."""
        preamble = 'export PATH="$HOME/.elan/bin:$PATH"\n'
        if cwd:
            preamble += 'cd "$1" || exit 127\nshift\n'
            full_args = [cwd] + list(args or [])
        else:
            full_args = list(args or [])
        cmd = self._base_cmd(preamble + script, full_args)
        env = dict(os.environ)
        if self.mode == "wsl":
            env["MSYS_NO_PATHCONV"] = "1"
        return subprocess.Popen(
            cmd,
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            env=env,
            creationflags=_NO_WINDOW if platform.system().lower() == "windows" else 0,
        )

    def expand_path(self, raw_path: str) -> str:
        """Resolve `~` inside the runner environment."""
        if not raw_path.startswith("~"):
            return raw_path
        rc, out, _ = self.run_bash('printf "%s" "$HOME"', timeout=15)
        if rc != 0 or not out.strip():
            raise RuntimeError("Could not resolve $HOME inside Lean runner.")
        home = out.strip().rstrip("/")
        if raw_path == "~":
            return home
        if raw_path.startswith("~/"):
            return f"{home}/{raw_path[2:]}"
        return raw_path

    def path_exists(self, path: str) -> bool:
        rc, _, _ = self.run_bash('test -e "$1"', args=[path], timeout=15)
        return rc == 0

    def read_text(self, path: str) -> str:
        if self.mode == "local":
            return Path(path).read_text(encoding="utf-8")
        rc, out, err = self.run_bash('cat "$1"', args=[path], timeout=30)
        if rc != 0:
            raise FileNotFoundError(f"Could not read {path}: {err.strip()}")
        return out

    def write_text(self, path: str, content: str) -> None:
        if self.mode == "local":
            p = Path(path)
            p.parent.mkdir(parents=True, exist_ok=True)
            p.write_text(content, encoding="utf-8", newline="\n")
            return
        script = 'mkdir -p "$(dirname "$1")" && cat > "$1"'
        rc, _, err = self.run_bash(script, args=[path], stdin_text=content, timeout=30)
        if rc != 0:
            raise OSError(f"Could not write {path}: {err.strip()}")

    def file_sha256(self, path: str) -> str:
        if self.mode == "local":
            return hashlib.sha256(Path(path).read_bytes()).hexdigest()
        rc, out, err = self.run_bash('sha256sum "$1" | awk \'{print $1}\'', args=[path], timeout=30)
        if rc != 0 or len(out.strip()) != 64:
            raise FileNotFoundError(f"Could not hash {path}: {err.strip()}")
        return out.strip()

    def base_template_path(self) -> str:
        """Path to the plugin's own standalone Mathlib base template inside workspaces_root."""
        ws_root = self.expand_path(self.config.workspaces_root).rstrip("/")
        return f"{ws_root}/_base"

    def detect_mathlib_template(self) -> Optional[str]:
        candidates: list[str] = []
        if self.config.mathlib_template_dir:
            candidates.append(self.config.mathlib_template_dir)
        candidates.extend(
            [
                f"{self.config.workspaces_root.rstrip('/')}/_base",
                "~/proof-finder-template",
            ]
        )
        for cand in candidates:
            try:
                resolved = self.expand_path(cand)
            except Exception:
                continue
            rc, _, _ = self.run_bash(
                'test -f "$1/lean-toolchain" && test -f "$1/lake-manifest.json" && '
                '(test -f "$1/lakefile.toml" || test -f "$1/lakefile.lean") && '
                'test -d "$1/.lake/packages/mathlib"',
                args=[resolved],
                timeout=15,
            )
            if rc == 0:
                return resolved
        return None

    def bootstrap_base_template(
        self,
        *,
        seed_from: Optional[str] = None,
        lean_toolchain: Optional[str] = None,
    ) -> dict[str, Any]:
        """Create the plugin's standalone Mathlib base workspace under ``<workspaces_root>/_base``.

        When ``seed_from`` points to a prebuilt local Lean/Mathlib checkout, only ``lean-toolchain``
        and the standard Mathlib dependency packages are hardlinked (zero custom project files copied).
        Otherwise bootstraps Mathlib directly via ``lake update && lake exe cache get``.
        """
        toolchain = (lean_toolchain or self.config.lean_toolchain or _DEFAULT_LEAN_TOOLCHAIN).strip()
        base = self.base_template_path()
        seed = (seed_from or "").strip()
        if seed:
            seed_resolved = self.expand_path(seed)
            pkg_allow = " ".join(sorted(_MATHLIB_SEED_PACKAGES))
            script = r"""
set -euo pipefail
seed="$1"
base="$2"
allow_list="$3"
test -f "$seed/lean-toolchain"
test -f "$seed/lake-manifest.json"
test -d "$seed/.lake/packages/mathlib"
mkdir -p "$base/src" "$base/.lake/packages"
cp "$seed/lean-toolchain" "$base/lean-toolchain"
python3 - "$seed/lake-manifest.json" "$base/lake-manifest.json" "$allow_list" << 'PY'
import json, sys
src_m = json.load(open(sys.argv[1], encoding="utf-8"))
allow = set(sys.argv[3].split())
keep = []
mathlib_rev = ""
for pkg in src_m.get("packages", []):
    name = pkg.get("name", "")
    if name in allow:
        keep.append(pkg)
        if name == "mathlib":
            mathlib_rev = pkg.get("rev", "")
if not mathlib_rev:
    raise SystemExit("seed lake-manifest.json does not contain a mathlib revision")
src_m["packages"] = keep
src_m["name"] = "ProofFinderBase"
json.dump(src_m, open(sys.argv[2], "w", encoding="utf-8"), indent=2)
print(mathlib_rev)
PY
for pkg in $allow_list; do
  if [ -d "$seed/.lake/packages/$pkg" ] && [ ! -e "$base/.lake/packages/$pkg" ]; then
    cp -al "$seed/.lake/packages/$pkg" "$base/.lake/packages/$pkg"
  fi
done
"""
            rc, out, err = self.run_bash(script, args=[seed_resolved, base, pkg_allow], timeout=180)
            if rc != 0:
                raise RuntimeError(f"Failed to seed base Mathlib template: {err.strip() or out.strip()}")
            mathlib_rev = (out.strip().splitlines() or [""])[-1].strip()
            lakefile = (
                'name = "ProofFinderBase"\n'
                'srcDir = "src"\n'
                'defaultTargets = ["Scratch"]\n\n'
                "[leanOptions]\n"
                "autoImplicit = false\n"
                "relaxedAutoImplicit = false\n\n"
                "[[require]]\n"
                'name = "mathlib"\n'
                'git = "https://github.com/leanprover-community/mathlib4"\n'
                f'rev = "{mathlib_rev}"\n\n'
                "[[lean_lib]]\n"
                'name = "Scratch"\n'
            )
            self.write_text(f"{base}/lakefile.toml", lakefile)
            self.write_text(f"{base}/src/Scratch.lean", "import Mathlib\n")
            return {"ok": True, "template_ready": True, "mode": "seeded", "mathlib_rev": mathlib_rev}

        tag = toolchain.split(":")[-1].strip() or _DEFAULT_LEAN_TOOLCHAIN.split(":")[-1]
        lakefile = (
            'name = "ProofFinderBase"\n'
            'srcDir = "src"\n'
            'defaultTargets = ["Scratch"]\n\n'
            "[leanOptions]\n"
            "autoImplicit = false\n"
            "relaxedAutoImplicit = false\n\n"
            "[[require]]\n"
            'name = "mathlib"\n'
            'git = "https://github.com/leanprover-community/mathlib4"\n'
            f'rev = "{tag}"\n\n'
            "[[lean_lib]]\n"
            'name = "Scratch"\n'
        )
        self.write_text(f"{base}/lean-toolchain", toolchain + "\n")
        self.write_text(f"{base}/lakefile.toml", lakefile)
        self.write_text(f"{base}/src/Scratch.lean", "import Mathlib\n")
        rc, out, err = self.run_bash(
            'set -euo pipefail\nlake update\nlake exe cache get\n',
            cwd=base,
            timeout=1200,
        )
        if rc != 0:
            raise RuntimeError(f"Mathlib bootstrap failed (exit {rc}): {(err or out).strip()[-1200:]}")
        return {"ok": True, "template_ready": True, "mode": "downloaded", "toolchain": toolchain}

    def start_base_setup(self, *, seed_from: Optional[str] = None, lean_toolchain: Optional[str] = None) -> dict[str, Any]:
        """Start standalone Mathlib base template setup asynchronously."""
        from .events import emit_event

        with _SETUP_LOCK:
            if _SETUP_STATE["running"]:
                return {"started": False, "already_running": True, "setup": dict(_SETUP_STATE)}
            _SETUP_STATE.update(
                {
                    "running": True,
                    "started_at": time.time(),
                    "finished_at": 0.0,
                    "ok": None,
                    "message": "Bootstrapping standalone Mathlib base workspace...",
                    "log_tail": "",
                }
            )
        emit_event("setup.started", {})

        def _worker() -> None:
            try:
                res = self.bootstrap_base_template(seed_from=seed_from, lean_toolchain=lean_toolchain)
                with _SETUP_LOCK:
                    _SETUP_STATE.update(
                        {
                            "running": False,
                            "finished_at": time.time(),
                            "ok": True,
                            "message": f"Mathlib base workspace ready ({res.get('mode', 'ready')}).",
                            "log_tail": "",
                        }
                    )
                emit_event("setup.finished", {"ok": True})
            except Exception as exc:
                with _SETUP_LOCK:
                    _SETUP_STATE.update(
                        {
                            "running": False,
                            "finished_at": time.time(),
                            "ok": False,
                            "message": str(exc),
                            "log_tail": str(exc)[-1200:],
                        }
                    )
                emit_event("setup.finished", {"ok": False})

        threading.Thread(target=_worker, name="proof-finder-setup", daemon=True).start()
        return {"started": True, "already_running": False, "setup": get_setup_state()}

    def probe_environment(self, *, include_paths: bool = False) -> dict[str, Any]:
        """Inspect runner health: Lean, Lake, comparator, bwrap, nanoda, rg, Mathlib template."""
        setup = get_setup_state()
        if self.mode == "wsl" and not shutil.which("wsl.exe"):
            return {
                "ready": False,
                "template_ready": False,
                "runner_mode": self.mode,
                "wsl_distro": self.config.wsl_distro,
                "setup": setup,
                "error": "wsl.exe not found on PATH",
            }
        script = r"""
lean_v="$(lean --version 2>/dev/null | head -1 || true)"
lake_v="$(lake --version 2>/dev/null | head -1 || true)"
bwrap_p="$(command -v bwrap 2>/dev/null || true)"
bwrap_ok="0"
bwrap_err=""
if [ -n "$bwrap_p" ]; then
  if bwrap_out="$(bwrap --ro-bind / / --dev /dev --proc /proc --tmpfs /tmp --unshare-net --die-with-parent --chdir /tmp -- /bin/sh -c : </dev/null 2>&1)"; then
    bwrap_ok="1"
  else
    bwrap_err="$(printf '%s' "$bwrap_out" | tr '\r\n' '  ' | sed 's/  */ /g; s/^ //; s/ $//' | head -c 240)"
  fi
fi
rg_p="$(command -v rg 2>/dev/null || true)"
tc="$(lean --print-prefix 2>/dev/null || true)"
nanoda_ok="0"
[ -n "$tc" ] && [ -x "$tc/bin/nanoda_bin" ] && nanoda_ok="1"
printf 'lean=%s\nlake=%s\nbwrap=%s\nbwrap_ok=%s\nbwrap_err=%s\nrg=%s\nnanoda=%s\nhome=%s\n' "$lean_v" "$lake_v" "$bwrap_p" "$bwrap_ok" "$bwrap_err" "$rg_p" "$nanoda_ok" "$HOME"
"""
        try:
            rc, out, err = self.run_bash(script, timeout=30)
        except Exception as exc:
            return {
                "ready": False,
                "template_ready": False,
                "runner_mode": self.mode,
                "wsl_distro": self.config.wsl_distro,
                "setup": setup,
                "error": str(exc),
            }
        info: dict[str, str] = {}
        for line in out.splitlines():
            if "=" in line:
                k, v = line.split("=", 1)
                info[k.strip()] = v.strip()
        template = self.detect_mathlib_template()
        if template:
            rc2, out2, _ = self.run_bash(
                'cd "$1" && tc="$(lean --print-prefix 2>/dev/null || true)" && '
                'printf "tpl_lean=%s\\ntpl_nanoda=%s\\n" "$(lean --version 2>/dev/null | head -1)" '
                '"$([ -n "$tc" ] && [ -x "$tc/bin/nanoda_bin" ] && echo 1 || echo 0)"',
                args=[template],
                timeout=20,
            )
            if rc2 == 0:
                for line in out2.splitlines():
                    if "=" in line:
                        k, v = line.split("=", 1)
                        info[k.strip()] = v.strip()

        lean_ver = info.get("tpl_lean") or info.get("lean") or ""
        nanoda_ok = (info.get("tpl_nanoda") == "1") or (info.get("nanoda") == "1")
        toolchain_ok = rc == 0 and bool(lean_ver) and bool(info.get("lake"))
        template_ready = bool(template)
        ready = toolchain_ok and template_ready
        err_msg = ""
        if not toolchain_ok:
            err_msg = err.strip() or "Lean/Lake toolchain not found."
        elif not template_ready:
            err_msg = "Mathlib base template not initialized yet. Run Setup Mathlib in Proofs."

        bwrap_usable = (info.get("bwrap_ok") == "1") if "bwrap_ok" in info else bool(info.get("bwrap"))
        bwrap_error = "" if bwrap_usable else info.get("bwrap_err", "")

        payload: dict[str, Any] = {
            "ready": ready,
            "toolchain_ready": toolchain_ok,
            "template_ready": template_ready,
            "runner_mode": self.mode,
            "wsl_distro": self.config.wsl_distro if self.mode == "wsl" else "",
            "lean_version": lean_ver,
            "lake_version": info.get("lake", ""),
            "bwrap": bwrap_usable,
            "bwrap_error": bwrap_error,
            "nanoda": nanoda_ok,
            "ripgrep": bool(info.get("rg")),
            "setup": setup,
            "error": err_msg,
        }
        if include_paths:
            payload["mathlib_template"] = template or ""
            payload["workspaces_root"] = self.expand_path(self.config.workspaces_root) if toolchain_ok else self.config.workspaces_root
        return payload

    def run_math_python(
        self,
        code: str,
        *,
        timeout: float = 30.0,
        max_output_chars: int = 16384,
    ) -> dict[str, Any]:
        """Run a pure-Python math experiment inside a read-only, networkless bwrap sandbox."""
        t0 = time.monotonic()
        clamped_timeout = max(1.0, min(float(timeout or 30.0), 120.0))
        ws_root = self.config.workspaces_root.rstrip("/")
        # Expand leading ~/ inside bash so it works cleanly in WSL and Linux/macOS.
        script = r"""
set -u
ws_root="$1"
case "$ws_root" in
  "~"*) ws_root="$HOME${ws_root#\~}" ;;
esac
home_real="${HOME:-/root}"
# Refuse a workspace that contains $HOME: masking the home directory would hide the workspace
# itself, and re-exposing it would hand back every credential the mask exists to protect.
if [ "$ws_root" = "/" ] || [ "$ws_root" = "$home_real" ]; then
  printf '__PF_SANDBOX=refused\n' >&2
  echo "refusing to sandbox: workspaces_root ($ws_root) contains HOME ($home_real); point it at a dedicated directory such as \$HOME/proof-finder-workspaces" >&2
  exit 2
fi
case "$home_real/" in
  "$ws_root"/*)
    printf '__PF_SANDBOX=refused\n' >&2
    echo "refusing to sandbox: workspaces_root ($ws_root) is an ancestor of HOME ($home_real); point it at a dedicated directory inside HOME" >&2
    exit 2
    ;;
esac
# Isolate the sandbox from the host interpreter's import environment. An inherited PYTHONPATH
# would put a foreign site-packages ahead of the venv's own packages, breaking compiled
# extensions (wrong ABI) and making pip treat host packages as already installed.
unset PYTHONPATH PYTHONHOME
# Pick an interpreter that survives the home mask. A pyenv/venv shim under $HOME passes `-x`
# here and then vanishes inside the sandbox, which used to downgrade the run to no isolation
# at all; resolve the real path and skip anything that only exists inside the masked home
# unless it lives in the workspace root that gets re-exposed.
pick_py() {
  for cand in "$ws_root/.pyvenv/bin/python" "$(command -v python3 2>/dev/null)" "$(command -v python 2>/dev/null)" /usr/bin/python3 /usr/local/bin/python3; do
    [ -n "$cand" ] && [ -x "$cand" ] || continue
    real="$(readlink -f "$cand" 2>/dev/null || printf '%s' "$cand")"
    case "$real" in
      "$home_real"/*)
        case "$real" in "$ws_root"/*) ;; *) continue ;; esac
        ;;
    esac
    printf '%s' "$cand"
    return 0
  done
  return 1
}
if ! py="$(pick_py)"; then
  printf '__PF_SANDBOX=refused\n' >&2
  echo "refusing to sandbox: no python interpreter is reachable outside the masked home directory (looked at $ws_root/.pyvenv/bin/python, python3 on PATH, /usr/bin/python3, /usr/local/bin/python3)" >&2
  exit 2
fi
# Harden the namespace before the probe: the probe below must exercise the exact flag
# set the real run uses, otherwise a kernel that rejects one of the masks would make the
# tool fall back to an unsandboxed subprocess without anyone noticing.
SBX=(
  --ro-bind / /
  --dev /dev
  --tmpfs /tmp
)
# Read-only is not confidential: a bare `--ro-bind / /` still exposes the invoking user's
# SSH keys, cloud credentials, .netrc/.git-credentials and agent auth stores to any snippet
# a model writes. Mask the home directory wholesale, then re-expose only the workspace root
# the sandbox legitimately needs (the venv interpreter and its site-packages live there).
if [ -d "$home_real" ]; then
  SBX+=(--tmpfs "$home_real")
  if [ -d "$ws_root" ]; then
    SBX+=(--ro-bind "$ws_root" "$ws_root")
  fi
fi
if [ -d /root ] && [ "$home_real" != "/root" ]; then
  SBX+=(--tmpfs /root)
fi
# $XDG_RUNTIME_DIR (/run/user/<uid>) carries the rootless Docker and Podman sockets, the session
# dbus and the login keyring. Pathname sockets stay connectable across a network namespace, so the
# whole directory is masked instead of the rootful socket paths alone.
if [ -d /run/user ]; then
  SBX+=(--tmpfs /run/user)
fi
for sock in /run/docker.sock /run/podman/podman.sock /var/run/docker.sock; do
  if [ -e "$sock" ]; then
    SBX+=(--ro-bind /dev/null "$sock")
  fi
done
# Credentials do not always live under $HOME: container images with a shared /opt/data, mounted
# agent state and CI caches keep them elsewhere. PF_SANDBOX_MASK lists those directories
# (colon-separated) and each is masked exactly like the home directory.
if [ -n "${PF_SANDBOX_MASK:-}" ]; then
  old_ifs="$IFS"
  IFS=':'
  for extra in $PF_SANDBOX_MASK; do
    [ -n "$extra" ] || continue
    # Resolve symlinks: bwrap cannot mount over a symlink destination, and a link usually
    # points at the directory whose contents actually need hiding.
    real="$(readlink -f "$extra" 2>/dev/null || true)"
    [ -n "$real" ] || continue
    case "$real" in
      "/"|"$ws_root"|"$ws_root"/*) continue ;;
    esac
    case "$ws_root" in
      "$real"/*) continue ;;
    esac
    if [ -d "$real" ]; then
      SBX+=(--tmpfs "$real")
    elif [ -f "$real" ]; then
      SBX+=(--ro-bind /dev/null "$real")
    fi
  done
  IFS="$old_ifs"
fi
SBX+=(--unshare-net --die-with-parent --chdir /tmp)
# PID isolation is mandatory. Without it a snippet keeps the host PID space, and
# /proc/<host-pid>/root hands back the very home directory the masks above hide. Mounting a fresh
# procfs inside the nested namespace is refused on some kernels/AppArmor profiles, so the sandbox
# takes a pid namespace with an empty /proc instead: numpy and sympy do not need procfs, and
# os.cpu_count() falls back to sched_getaffinity.
SBX_PID=("${SBX[@]}" --unshare-user --unshare-pid --tmpfs /proc)
SBX_PID_NOUSER=("${SBX[@]}" --unshare-pid --tmpfs /proc)
# Cap what a generated snippet can do to the host: no multi-gigabyte allocations, no CPU
# monopolising, no growing files. RLIMIT_NPROC is skipped under a real uid 0 because the kernel
# does not enforce it there (CAP_SYS_RESOURCE bypasses the per-user task count) - a root runner
# needs a cgroup pids limit instead. It counts tasks, threads included, so the headroom is
# derived from the live task count of this account; a fixed number makes the sandbox unable to fork.
tasks_now="$(ps -u "$(id -u)" -L --no-headers 2>/dev/null | wc -l)"
ulimit -t 120 2>/dev/null || true
ulimit -v 4000000 2>/dev/null || true
ulimit -f 131072 2>/dev/null || true
if [ "$(id -u)" -ne 0 ] && [ "${tasks_now:-0}" -gt 0 ] 2>/dev/null; then
  ulimit -u "$((tasks_now + 512))" 2>/dev/null || true
fi
# Probe with exactly the flags the real run will use. An unavailable sandbox fails closed: turning
# a rejected flag into unsandboxed execution is the silent failure this whole block prevents.
sandbox_state="bubblewrap not installed"
use_bwrap=0
SBX_RUN=()
if command -v bwrap >/dev/null 2>&1; then
  sandbox_state="bubblewrap rejected the required namespaces"
  if bwrap "${SBX_PID[@]}" --setenv PF_PY "$py" -- /bin/sh -c 'test -x "$PF_PY"' \
      </dev/null >/dev/null 2>&1; then
    SBX_RUN=("${SBX_PID[@]}")
    use_bwrap=1
  elif bwrap "${SBX_PID_NOUSER[@]}" --setenv PF_PY "$py" -- /bin/sh -c 'test -x "$PF_PY"' \
      </dev/null >/dev/null 2>&1; then
    SBX_RUN=("${SBX_PID_NOUSER[@]}")
    use_bwrap=1
  fi
fi
if [ "$use_bwrap" -eq 1 ]; then
  printf '__PF_SANDBOX=bwrap\n' >&2
  exec bwrap "${SBX_RUN[@]}" \
    --setenv HOME /tmp \
    --setenv PYTHONDONTWRITEBYTECODE 1 \
    -- "$py" -
fi
if [ "${PF_ALLOW_UNSANDBOXED:-0}" = "1" ]; then
  printf '__PF_SANDBOX=subprocess\n' >&2
  tmpd="$(mktemp -d)"
  trap 'rm -rf "$tmpd"' EXIT
  cd "$tmpd"
  HOME="$tmpd" PYTHONDONTWRITEBYTECODE=1 "$py" -
  exit $?
fi
printf '__PF_SANDBOX=refused\n' >&2
echo "refusing to run math_python without isolation: $sandbox_state (set PF_ALLOW_UNSANDBOXED=1 to override deliberately)" >&2
exit 2
"""
        try:
            rc, out, err = self.run_bash(
                script,
                args=[ws_root],
                timeout=clamped_timeout,
                stdin_text=code,
            )
            timed_out = False
        except subprocess.TimeoutExpired as exc:
            rc = 124
            out = (exc.stdout or "") if isinstance(exc.stdout, str) else (exc.stdout or b"").decode("utf-8", errors="replace")
            err = (exc.stderr or "") if isinstance(exc.stderr, str) else (exc.stderr or b"").decode("utf-8", errors="replace")
            timed_out = True

        sandbox_mode = "unknown"
        err_lines: list[str] = []
        for line in err.splitlines():
            if line.startswith("__PF_SANDBOX="):
                sandbox_mode = line.split("=", 1)[1].strip()
            else:
                err_lines.append(line)
        clean_err = "\n".join(err_lines)

        truncated = False
        if len(out) > max_output_chars:
            out = out[:max_output_chars] + f"\n... [stdout truncated at {max_output_chars} chars]"
            truncated = True
        if len(clean_err) > max_output_chars // 2:
            clean_err = clean_err[: max_output_chars // 2] + "\n... [stderr truncated]"
            truncated = True

        return {
            "ok": rc == 0 and not timed_out,
            "exit_code": rc,
            "timed_out": timed_out,
            "stdout": out,
            "stderr": clean_err,
            "elapsed_ms": int((time.monotonic() - t0) * 1000),
            "sandbox": sandbox_mode,
            "truncated": truncated,
        }
