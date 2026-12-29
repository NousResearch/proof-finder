"""Command and file bridge for Lean 4 / Lake execution (native Linux/macOS or Windows WSL).

All dynamic arguments pass as argv or stdin, never interpolated into shell strings.
"""

from __future__ import annotations

import hashlib
import os
import platform
import shutil
import signal
import subprocess
import tempfile
import threading
import time
from dataclasses import dataclass
from pathlib import Path
from typing import Any, Optional

_NO_WINDOW = getattr(subprocess, "CREATE_NO_WINDOW", 0)
_DEFAULT_LEAN_TOOLCHAIN = "leanprover/lean4:v4.35.0"
_SANDBOX_EXEC_PROFILE = (
    "(version 1)\n"
    "(allow default)\n"
    "(deny network*)\n"
    "(deny lsopen)\n"
    "(deny mach-lookup)\n"
    "(deny appleevent-send)\n"
    "(deny job-creation)\n"
    "(deny file-mount)\n"
    "(deny file-unmount)\n"
    "(deny signal)\n"
    "(allow signal (target same-sandbox))\n"
    '(deny process-exec (literal "/bin/launchctl"))\n'
    "(deny file-write*)\n"
    '(allow file-write* (subpath (param "TMPDIR")))\n'
    "(deny file-write-flags)\n"
    '(allow file-write* (literal "/dev/null") (literal "/dev/zero") (literal "/dev/dtracehelper"))\n'
)


def _rmtree_force(path: str) -> None:
    """Remove a temp directory even if sandboxed code left chmod 000 entries inside."""
    if not os.path.exists(path):
        return
    try:
        shutil.rmtree(path)
        return
    except OSError:
        pass
    try:
        os.chmod(path, 0o700)
    except OSError:
        pass
    for root, dirs, files in os.walk(path, topdown=True):
        try:
            os.chmod(root, 0o700)
        except OSError:
            pass
        kept_dirs: list[str] = []
        for name in dirs:
            p = os.path.join(root, name)
            if os.path.ismount(p):
                continue
            kept_dirs.append(name)
            if not os.path.islink(p):
                try:
                    os.chmod(p, 0o700)
                except OSError:
                    pass
        dirs[:] = kept_dirs
        for name in files:
            p = os.path.join(root, name)
            if not os.path.islink(p):
                try:
                    os.chmod(p, 0o600)
                except OSError:
                    pass
    shutil.rmtree(path, ignore_errors=True)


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
        kill_process_group: bool = False,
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
        stdin_bytes = stdin_text.encode("utf-8") if stdin_text is not None else None
        is_windows = platform.system().lower() == "windows"
        if kill_process_group and not is_windows:
            proc = subprocess.Popen(
                cmd,
                stdin=subprocess.PIPE if stdin_bytes is not None else None,
                stdout=subprocess.PIPE,
                stderr=subprocess.PIPE,
                env=env,
                start_new_session=True,
            )
            try:
                raw_out, raw_err = proc.communicate(input=stdin_bytes, timeout=timeout)
            except subprocess.TimeoutExpired as exc:
                try:
                    os.killpg(proc.pid, signal.SIGKILL)
                except (ProcessLookupError, PermissionError):
                    pass
                try:
                    proc.kill()
                except ProcessLookupError:
                    pass
                try:
                    raw_out, raw_err = proc.communicate(timeout=2)
                except subprocess.TimeoutExpired:
                    for pipe in (proc.stdin, proc.stdout, proc.stderr):
                        if pipe is not None:
                            try:
                                pipe.close()
                            except OSError:
                                pass
                    try:
                        proc.wait(timeout=1)
                    except subprocess.TimeoutExpired:
                        pass
                    raw_out = exc.output or b""
                    raw_err = exc.stderr or b""
                raise subprocess.TimeoutExpired(
                    cmd=cmd,
                    timeout=timeout,
                    output=raw_out,
                    stderr=raw_err,
                ) from exc
            out = raw_out.replace(b"\x00", b"").decode("utf-8", errors="replace")
            err = raw_err.replace(b"\x00", b"").decode("utf-8", errors="replace")
            return proc.returncode, out, err

        proc = subprocess.run(
            cmd,
            input=stdin_bytes,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            timeout=timeout,
            env=env,
            creationflags=_NO_WINDOW if is_windows else 0,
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
        """Inspect runner health: Lean, Lake, comparator, bwrap, sandbox-exec, nanoda, rg, Mathlib template."""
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
sb_profile="$1"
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
sb_p="$(command -v sandbox-exec 2>/dev/null || true)"
sb_ok="0"
sb_err=""
if [ -n "$sb_p" ]; then
  tmp_base="${TMPDIR:-/tmp}"
  tmp_base="${tmp_base%/}"
  [ -n "$tmp_base" ] && [ -d "$tmp_base" ] && [ -w "$tmp_base" ] || tmp_base="/tmp"
  if sb_tmp="$(mktemp -d "$tmp_base/pf-sb.XXXXXXXXXX" 2>/dev/null)"; then
    sb_tmp_real="$(cd "$sb_tmp" && pwd -P)"
    if sb_out="$(sandbox-exec -D TMPDIR="$sb_tmp_real" -p "$sb_profile" /bin/sh -c : </dev/null 2>&1)"; then
      sb_ok="1"
    else
      sb_err="$(printf '%s' "$sb_out" | tr '\r\n' '  ' | sed 's/  */ /g; s/^ //; s/ $//' | head -c 240)"
    fi
    rm -rf "$sb_tmp"
  else
    sb_err="mktemp failed for sandbox-exec probe"
  fi
fi
rg_p="$(command -v rg 2>/dev/null || true)"
tc="$(lean --print-prefix 2>/dev/null || true)"
nanoda_ok="0"
[ -n "$tc" ] && [ -x "$tc/bin/nanoda_bin" ] && nanoda_ok="1"
printf 'lean=%s\nlake=%s\nbwrap=%s\nbwrap_ok=%s\nbwrap_err=%s\nsandbox_exec=%s\nsandbox_exec_ok=%s\nsandbox_exec_err=%s\nrg=%s\nnanoda=%s\nhome=%s\n' \
  "$lean_v" "$lake_v" "$bwrap_p" "$bwrap_ok" "$bwrap_err" "$sb_p" "$sb_ok" "$sb_err" "$rg_p" "$nanoda_ok" "$HOME"
"""
        try:
            rc, out, err = self.run_bash(script, args=[_SANDBOX_EXEC_PROFILE], timeout=30)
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
        sandbox_exec_usable = (
            (info.get("sandbox_exec_ok") == "1")
            if "sandbox_exec_ok" in info
            else bool(info.get("sandbox_exec"))
        )
        sandbox_exec_error = "" if sandbox_exec_usable else info.get("sandbox_exec_err", "")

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
            "sandbox_exec": sandbox_exec_usable,
            "sandbox_exec_error": sandbox_exec_error,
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
        """Run a pure-Python math experiment inside a read-only, networkless sandbox.

        Uses bwrap on Linux/WSL when namespaces are available, macOS sandbox-exec
        (Seatbelt) when bwrap is absent or unusable, and falls back to a temporary
        working directory subprocess otherwise.
        """
        t0 = time.monotonic()
        clamped_timeout = max(1.0, min(float(timeout or 30.0), 120.0))
        ws_root = self.config.workspaces_root.rstrip("/")
        # Expand leading ~/ inside bash so it works cleanly in WSL and Linux/macOS.
        script = r"""
set -u
ws_root="$1"
sb_profile="$2"
host_tmpd="$3"
case "$ws_root" in
  "~"*) ws_root="$HOME${ws_root#\~}" ;;
esac
py="$ws_root/.pyvenv/bin/python"
if [ ! -x "$py" ]; then
  py="$(command -v python3 || command -v python)"
fi
if [ -z "$py" ]; then
  echo "python3 not found in runner environment" >&2
  exit 127
fi
# Isolate the sandbox from the host interpreter's import environment. An
# inherited PYTHONPATH would put a foreign site-packages ahead of the venv's
# own packages, breaking compiled extensions (wrong ABI) and making pip treat
# host packages as already installed.
unset PYTHONPATH PYTHONHOME
use_bwrap=0
if command -v bwrap >/dev/null 2>&1; then
  if bwrap \
    --ro-bind / / \
    --dev /dev \
    --proc /proc \
    --tmpfs /tmp \
    --unshare-net \
    --die-with-parent \
    --chdir /tmp \
    -- /bin/sh -c : </dev/null >/dev/null 2>&1; then
    use_bwrap=1
  fi
fi
if [ "$use_bwrap" -eq 1 ]; then
  printf '__PF_SANDBOX=bwrap\n' >&2
  exec bwrap \
    --ro-bind / / \
    --dev /dev \
    --proc /proc \
    --tmpfs /tmp \
    --unshare-net \
    --die-with-parent \
    --chdir /tmp \
    --setenv HOME /tmp \
    --setenv PYTHONDONTWRITEBYTECODE 1 \
    -- "$py" -
fi
if [ -n "$host_tmpd" ]; then
  tmpd_real="$(cd "$host_tmpd" && pwd -P)"
else
  tmp_base="${TMPDIR:-/tmp}"
  tmp_base="${tmp_base%/}"
  [ -n "$tmp_base" ] && [ -d "$tmp_base" ] && [ -w "$tmp_base" ] || tmp_base="/tmp"
  if ! tmpd="$(mktemp -d "$tmp_base/pf-math.XXXXXXXXXX")"; then
    echo "failed to create temporary directory in $tmp_base" >&2
    exit 1
  fi
  tmpd_real="$(cd "$tmpd" && pwd -P)"
  trap 'cd / && chmod -R u+rwx "$tmpd_real" 2>/dev/null || true; rm -rf "$tmpd_real" 2>/dev/null || true' EXIT
fi
use_sandbox_exec=0
if command -v sandbox-exec >/dev/null 2>&1; then
  if sandbox-exec \
    -D TMPDIR="$tmpd_real" \
    -p "$sb_profile" \
    /bin/sh -c : </dev/null >/dev/null 2>&1; then
    use_sandbox_exec=1
  fi
fi
if [ "$use_sandbox_exec" -eq 1 ]; then
  printf '__PF_SANDBOX=sandbox-exec\n' >&2
  cd "$tmpd_real"
  HOME="$tmpd_real" TMPDIR="$tmpd_real" PYTHONDONTWRITEBYTECODE=1 \
    sandbox-exec -D TMPDIR="$tmpd_real" -p "$sb_profile" "$py" -
else
  printf '__PF_SANDBOX=subprocess\n' >&2
  cd "$tmpd_real"
  HOME="$tmpd_real" TMPDIR="$tmpd_real" PYTHONDONTWRITEBYTECODE=1 "$py" -
fi
"""
        local_tmpd = ""
        if self.mode == "local":
            raw_tmp = os.environ.get("TMPDIR", "").rstrip("/")
            if raw_tmp and os.path.isdir(raw_tmp) and os.access(raw_tmp, os.W_OK):
                tmp_base = os.path.abspath(raw_tmp)
            else:
                tmp_base = "/tmp" if os.path.isdir("/tmp") else tempfile.gettempdir()
            local_tmpd = os.path.realpath(tempfile.mkdtemp(prefix="pf-math.", dir=tmp_base))
        try:
            rc, out, err = self.run_bash(
                script,
                args=[ws_root, _SANDBOX_EXEC_PROFILE, local_tmpd],
                timeout=clamped_timeout,
                stdin_text=code,
                kill_process_group=True,
            )
            timed_out = False
        except subprocess.TimeoutExpired as exc:
            rc = 124
            out = (exc.stdout or "") if isinstance(exc.stdout, str) else (exc.stdout or b"").decode("utf-8", errors="replace")
            err = (exc.stderr or "") if isinstance(exc.stderr, str) else (exc.stderr or b"").decode("utf-8", errors="replace")
            timed_out = True
        finally:
            if local_tmpd:
                _rmtree_force(local_tmpd)

        sandbox_mode = "unknown"
        err_lines: list[str] = []
        for line in err.splitlines():
            if sandbox_mode == "unknown" and line.startswith("__PF_SANDBOX="):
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
