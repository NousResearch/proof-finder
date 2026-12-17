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
    # math_python containment. Opting out of the sandbox is a plugin setting (config_schema),
    # not a host environment variable: on macOS bubblewrap does not exist at all, and WSL does
    # not forward Windows environment variables without WSLENV.
    sandbox_allow_unsandboxed: bool = False
    sandbox_mask: str = ""
    sandbox_sockets: str = ""
    sandbox_python: str = ""
    sandbox_threads: int = 4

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
    def as_bool(value: object) -> bool:
        if isinstance(value, bool):
            return value
        return str(value).strip().lower() in {"1", "true", "yes", "on"}

    def flag(name: str, env_name: str) -> bool:
        """Environment override first (the convention of every other setting), plugin setting
        second, fail-closed default. WSL does not forward Windows variables without WSLENV, so the
        plugin setting has to work on its own - the environment is only an override."""
        raw = os.environ.get(env_name)
        if raw is not None and str(raw).strip() != "":
            return as_bool(raw)
        if name in settings and settings.get(name) is not None:
            return as_bool(settings.get(name))
        return False

    def text(name: str, env_name: str) -> str:
        raw = os.environ.get(env_name)
        if raw is not None and str(raw).strip() != "":
            return str(raw).strip()
        if name in settings and settings.get(name) is not None:
            return str(settings.get(name) or "").strip()
        return ""

    try:
        sandbox_threads = int(os.environ.get("PF_SANDBOX_THREADS") or settings.get("sandbox_threads") or 4)
    except (TypeError, ValueError):
        sandbox_threads = 4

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

        sandbox_allow_unsandboxed=flag("sandbox_allow_unsandboxed", "PF_ALLOW_UNSANDBOXED"),
        sandbox_mask=text("sandbox_mask", "PF_SANDBOX_MASK"),
        sandbox_sockets=text("sandbox_sockets", "PF_SANDBOX_SOCKETS"),
        sandbox_python=text("sandbox_python", "PF_PYTHON"),
        sandbox_threads=max(1, min(sandbox_threads, 64)),
    )


_SANDBOX_PRELUDE = r"""
set -u
ws_root="$1"
case "$ws_root" in
  "~"*) ws_root="$HOME${ws_root#\~}" ;;
esac
# Canonicalize before any containment test: "$HOME/proof-finder-workspaces/.." passes a raw
# string comparison and then re-exposes the whole home directory through the bind below.
# `pwd -P` is POSIX; `readlink -f` does not exist on macOS.
canon() {
  if [ -d "$1" ]; then
    (cd "$1" 2>/dev/null && pwd -P) || printf '%s' "$1"
  else
    _d="$(dirname "$1" 2>/dev/null || printf '.')"
    _b="$(basename "$1" 2>/dev/null || printf '%s' "$1")"
    (cd "$_d" 2>/dev/null && printf '%s/%s' "$(pwd -P)" "$_b") || printf '%s' "$1"
  fi
}
ws_root="$(canon "$ws_root")"
home_real="$(canon "${HOME:-/root}")"
pf_refused=""
pf_refuse() { pf_refused="$1"; }
if [ "$ws_root" = "/" ] || [ "$ws_root" = "$home_real" ]; then
  pf_refuse "refusing to sandbox: workspaces_root ($ws_root) contains HOME ($home_real); point it at a dedicated directory such as \$HOME/proof-finder-workspaces"
fi
case "$home_real/" in
  "$ws_root"/*) pf_refuse "refusing to sandbox: workspaces_root ($ws_root) is an ancestor of HOME ($home_real); point it at a dedicated directory inside HOME" ;;
esac
# Isolate the sandbox from the host interpreter's import environment. An inherited PYTHONPATH
# would put a foreign site-packages ahead of the venv's own packages, breaking compiled
# extensions (wrong ABI) and making pip treat host packages as already installed.
unset PYTHONPATH PYTHONHOME
SBX=(
  --ro-bind / /
  --dev /dev
  --tmpfs /tmp
)
# Read-only is not confidential: a bare `--ro-bind / /` still exposes the invoking user's
# SSH keys, cloud credentials, .netrc/.git-credentials and agent auth stores to any snippet
# a model writes. Mask the home directory wholesale; the workspace root is re-exposed after
# every mask below (it holds the venv interpreter and its site-packages).
if [ -d "$home_real" ]; then
  SBX+=(--tmpfs "$home_real")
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
# /var/run is a symlink to /run on Ubuntu, Debian, Fedora, Arch and WSL2, and bwrap refuses to
# create a mount point at a path whose parent is a symlink ("Can't create file at
# /var/run/docker.sock"). Resolve each candidate to its real path first and bind each real
# socket exactly once; masking /run/docker.sock masks /var/run/docker.sock through the symlink.
pf_sockets=()
mask_socket() {
  _real="$(canon "$1")"
  [ -n "$_real" ] || return 0
  for _seen in ${pf_sockets[@]+"${pf_sockets[@]}"}; do
    [ "$_seen" = "$_real" ] && return 0
  done
  pf_sockets+=("$_real")
  SBX+=(--ro-bind /dev/null "$_real")
  return 0
}
for sock in /run/docker.sock /var/run/docker.sock /run/podman/podman.sock /var/run/podman/podman.sock; do
  if [ -e "$sock" ]; then
    mask_socket "$sock"
  fi
done
if [ -n "${PF_SANDBOX_SOCKETS:-}" ]; then
  IFS=':' read -r -a pf_extra_sockets <<< "$PF_SANDBOX_SOCKETS"
  for sock in "${pf_extra_sockets[@]}"; do
    if [ -n "$sock" ] && [ -e "$sock" ]; then
      mask_socket "$sock"
    fi
  done
fi
# Credentials do not always live under $HOME: container images with a shared /opt/data, mounted
# agent state and CI caches keep them elsewhere. PF_SANDBOX_MASK lists those directories
# (colon-separated) and each is masked exactly like the home directory. `read -a` splits without
# pathname expansion, so an entry containing * or ? cannot turn into an arbitrary glob.
if [ -n "${PF_SANDBOX_MASK:-}" ]; then
  IFS=':' read -r -a pf_mask_entries <<< "$PF_SANDBOX_MASK"
  for extra in "${pf_mask_entries[@]}"; do
    [ -n "$extra" ] || continue
    real="$(canon "$extra")"
    [ -n "$real" ] || continue
    # A mask that covers the workspace root itself (or lies inside it) cannot be honoured:
    # the workspace has to stay visible, so refusing beats reporting "bwrap" while the entry
    # is silently ignored. An ancestor of the workspace is fine - its tmpfs hides the sibling
    # secrets, and the workspace root is bound back on top after the loop.
    case "$real" in
      "/")
        pf_refuse "refusing to sandbox: sandbox_mask entry / would hide the whole filesystem"
        continue
        ;;
      "$ws_root"|"$ws_root"/*)
        pf_refuse "refusing to sandbox: sandbox_mask entry $real is inside the workspace root $ws_root"
        continue
        ;;
    esac
    if [ -d "$real" ]; then
      SBX+=(--tmpfs "$real")
    elif [ -f "$real" ]; then
      SBX+=(--ro-bind /dev/null "$real")
    fi
  done
fi
# A configured interpreter is operator intent: mount its venv - and its real prefix when that
# lives under the masked home - read-only, instead of silently falling back to a bare python that
# lacks sympy/numpy/z3.
if [ -n "${PF_PYTHON:-}" ]; then
  if [ ! -x "$PF_PYTHON" ]; then
    pf_refuse "refusing to sandbox: sandbox_python ($PF_PYTHON) is not executable"
  else
    for _dir in "$(dirname "$(dirname "$PF_PYTHON")")" "$(dirname "$(dirname "$(canon "$PF_PYTHON")")")"; do
      [ -d "$_dir" ] || continue
      _dir="$(canon "$_dir")"
      case "$_dir" in
        "/"|"$home_real")
          pf_refuse "refusing to sandbox: sandbox_python needs $_dir, which would re-expose HOME"
          continue ;;
      esac
      case "$_dir" in
        "$home_real"/*) SBX+=(--ro-bind "$_dir" "$_dir") ;;
      esac
    done
  fi
fi
# Pick an interpreter that survives the home mask. A pyenv/venv shim under $HOME passes `-x`
# here and then vanishes inside the sandbox, which used to downgrade the run to no isolation at
# all; anything inside the workspace root is covered by the bind above, everything else has to
# resolve outside the masked home.
pick_py() {
  for cand in "${PF_PYTHON:-}" "$ws_root/.pyvenv/bin/python" "$(command -v python3 2>/dev/null)" "$(command -v python 2>/dev/null)" /usr/bin/python3 /usr/local/bin/python3; do
    [ -n "$cand" ] && [ -x "$cand" ] || continue
    case "$cand" in "$ws_root"/*) printf '%s' "$cand"; return 0 ;; esac
    real="$(canon "$cand")"
    case "$real" in "$home_real"/*) continue ;; esac
    printf '%s' "$cand"
    return 0
  done
  return 1
}
# The unsandboxed fallback does not mask anything, so any working interpreter will do there:
# refusing because the only python lives under $HOME would make the opt-out unreachable.
fallback_py() {
  for cand in "${PF_PYTHON:-}" "$ws_root/.pyvenv/bin/python" "$(command -v python3 2>/dev/null)" "$(command -v python 2>/dev/null)" /usr/bin/python3 /usr/local/bin/python3; do
    if [ -n "$cand" ] && [ -x "$cand" ]; then
      printf '%s' "$cand"
      return 0
    fi
  done
  return 1
}
py=""
if [ -z "$pf_refused" ]; then
  py="$(pick_py || true)"
fi
# Re-expose the workspace root last: it holds the venv interpreter and site-packages, and binding
# it after every mask lets an ancestor mask (a directory above the workspace) hide its siblings
# instead of being skipped.
if [ -d "$ws_root" ]; then
  SBX+=(--ro-bind "$ws_root" "$ws_root")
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
# bash counts -f in 1024-byte blocks: 65536 blocks = 64 MiB.
ulimit -f 65536 2>/dev/null || true
if [ "$(id -u)" -ne 0 ] && [ "${tasks_now:-0}" -gt 0 ] 2>/dev/null; then
  ulimit -u "$((tasks_now + 512))" 2>/dev/null || true
fi
# Probe with exactly the flags the real run will use, and keep the real error: a probe that
# passes while the run refuses (or the other way round) is the silent degradation this block
# exists to prevent.
pf_sandbox_error=""
use_bwrap=0
SBX_RUN=()
if ! command -v bwrap >/dev/null 2>&1; then
  pf_sandbox_error="bubblewrap is not installed (it is Linux-only)"
elif [ -z "$py" ]; then
  pf_sandbox_error="no python interpreter is reachable outside the masked home directory; set sandbox_python in the plugin settings"
else
  if _err_one="$(env -i PATH="$PATH" LANG="${LANG:-C.UTF-8}" bwrap "${SBX_PID[@]}" --setenv PF_PY "$py" -- /bin/sh -c 'test -x "$PF_PY"' </dev/null 2>&1)"; then
    SBX_RUN=("${SBX_PID[@]}")
    use_bwrap=1
  elif _err_two="$(env -i PATH="$PATH" LANG="${LANG:-C.UTF-8}" bwrap "${SBX_PID_NOUSER[@]}" --setenv PF_PY "$py" -- /bin/sh -c 'test -x "$PF_PY"' </dev/null 2>&1)"; then
    SBX_RUN=("${SBX_PID_NOUSER[@]}")
    use_bwrap=1
  else
    pf_sandbox_error="$(printf '%s' "${_err_two:-$_err_one}" | tr '\r\n' '  ' | sed 's/  */ /g; s/^ //; s/ $//' | head -c 240)"
  fi
fi
"""

_SANDBOX_PROBE_TAIL = r"""
if [ -n "$pf_refused" ]; then
  printf 'bwrap_ok=0\nbwrap_err=%s\n' "$(printf '%s' "$pf_refused" | tr '\r\n' '  ')"
elif [ "$use_bwrap" -eq 1 ]; then
  printf 'bwrap_ok=1\nbwrap_err=\npython=%s\n' "$py"
else
  printf 'bwrap_ok=0\nbwrap_err=%s\n' "$pf_sandbox_error"
fi
exit 0
"""

_SANDBOX_RUN_TAIL = r"""
if [ -n "$pf_refused" ]; then
  printf '__PF_SANDBOX=refused\n' >&2
  printf '%s\n' "$pf_refused" >&2
  exit 2
fi
if [ "$use_bwrap" -eq 1 ]; then
  printf '__PF_SANDBOX=bwrap\n' >&2
  printf '__PF_PYTHON=%s\n' "$py" >&2
  # Start bubblewrap with an allowlisted environment. The host process carries .env secrets
  # (API keys, tokens) in its environment, and bwrap passes the environment through by
  # default; clearing it here means `os.environ` inside the snippet sees only what the
  # --setenv lines below provide.
  exec env -i PATH="$PATH" LANG="${LANG:-C.UTF-8}" bwrap "${SBX_RUN[@]}" \
    --setenv HOME /tmp \
    --setenv PYTHONDONTWRITEBYTECODE 1 \
    --setenv OPENBLAS_NUM_THREADS "${PF_SANDBOX_THREADS:-4}" \
    --setenv OMP_NUM_THREADS "${PF_SANDBOX_THREADS:-4}" \
    -- "$py" -
fi
if [ "${PF_ALLOW_UNSANDBOXED:-0}" = "1" ]; then
  # An explicitly configured interpreter wins: without isolation nothing is masked, so there is no
  # reason to run a bare system python that lacks sympy/numpy/z3.
  if [ -n "${PF_PYTHON:-}" ] && [ -x "${PF_PYTHON:-}" ]; then
    py="$PF_PYTHON"
  fi
  if [ -z "$py" ]; then
    py="$(fallback_py || true)"
  fi
  if [ -z "$py" ]; then
    printf '__PF_SANDBOX=refused\n' >&2
    printf '%s\n' "$pf_sandbox_error" >&2
    exit 2
  fi
  printf '__PF_SANDBOX=subprocess\n' >&2
  printf '__PF_PYTHON=%s\n' "$py" >&2
  tmpd="$(mktemp -d)"
  trap 'rm -rf "$tmpd"' EXIT
  cd "$tmpd"
  # The opt-out drops isolation, not the environment allowlist: host secrets stay out of the
  # snippet unless the operator explicitly exports them.
  env -i PATH="$PATH" LANG="${LANG:-C.UTF-8}" HOME="$tmpd" PYTHONDONTWRITEBYTECODE=1 \
    OPENBLAS_NUM_THREADS="${PF_SANDBOX_THREADS:-4}" OMP_NUM_THREADS="${PF_SANDBOX_THREADS:-4}" \
    "$py" -
  exit $?
fi
printf '__PF_SANDBOX=refused\n' >&2
printf '%s\n' "refusing to run math_python without isolation: ${pf_sandbox_error:-sandbox unavailable}. Enable sandbox_allow_unsandboxed in the proof-finder plugin settings (or set PF_ALLOW_UNSANDBOXED=1) to override deliberately." >&2
exit 2
"""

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
        env_extra: Optional[dict[str, str]] = None,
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
        if env_extra:
            env.update(env_extra)
            if self.mode == "wsl":
                # Values are Linux paths already. Preserve unrelated WSLENV entries,
                # but replace conflicting conversion flags for our own variables.
                shared = [
                    item for item in env.get("WSLENV", "").split(":")
                    if item and item.partition("/")[0].upper() not in env_extra
                ]
                env["WSLENV"] = ":".join(shared + [f"{key}/u" for key in env_extra])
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

    def probe_sandbox(self) -> dict[str, Any]:
        """Probe the exact sandbox math_python will use, and keep the real bubblewrap error."""
        try:
            rc, out, err = self.run_bash(
                _SANDBOX_PRELUDE + _SANDBOX_PROBE_TAIL,
                args=[self.config.workspaces_root.rstrip("/")],
                timeout=30,
                env_extra={
                    "PF_ALLOW_UNSANDBOXED": "1" if self.config.sandbox_allow_unsandboxed else "0",
                    "PF_SANDBOX_MASK": self.config.sandbox_mask or "",
                    "PF_SANDBOX_SOCKETS": self.config.sandbox_sockets or "",
                    "PF_PYTHON": self.config.sandbox_python or "",
                    "PF_SANDBOX_THREADS": str(self.config.sandbox_threads or 4),
                },
            )
        except Exception as exc:  # the runner itself failed: no sandbox, and no silent fallback
            return {"usable": False, "error": str(exc), "python": ""}
        info: dict[str, str] = {}
        for line in out.splitlines():
            if "=" in line:
                key, value = line.split("=", 1)
                info[key.strip()] = value.strip()
        return {
            "usable": info.get("bwrap_ok") == "1",
            "error": info.get("bwrap_err", "") or ("" if info.get("bwrap_ok") == "1" else err.strip()[:240]),
            "python": info.get("python", ""),
        }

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

rg_p="$(command -v rg 2>/dev/null || true)"
tc="$(lean --print-prefix 2>/dev/null || true)"
nanoda_ok="0"
[ -n "$tc" ] && [ -x "$tc/bin/nanoda_bin" ] && nanoda_ok="1"
printf 'lean=%s\nlake=%s\nrg=%s\nnanoda=%s\nhome=%s\n' "$lean_v" "$lake_v" "$rg_p" "$nanoda_ok" "$HOME"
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

        # The health check has to answer for the sandbox that math_python actually builds: probing
        # a different flag set reported bwrap=true on hosts where every run then refused.
        sandbox = self.probe_sandbox()
        bwrap_usable = bool(sandbox["usable"])
        bwrap_error = "" if bwrap_usable else sandbox["error"]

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
            "sandbox_python": sandbox["python"],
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
        script = _SANDBOX_PRELUDE + _SANDBOX_RUN_TAIL
        # Containment is configured through plugin settings; the environment only carries the
        # resolved values into the shell, so a WSL run sees the same policy as a local one.
        env_extra = {
            "PF_ALLOW_UNSANDBOXED": "1" if self.config.sandbox_allow_unsandboxed else "0",
            "PF_SANDBOX_MASK": self.config.sandbox_mask or "",
            "PF_SANDBOX_SOCKETS": self.config.sandbox_sockets or "",
            "PF_PYTHON": self.config.sandbox_python or "",
            "PF_SANDBOX_THREADS": str(self.config.sandbox_threads or 4),
        }
        try:
            rc, out, err = self.run_bash(
                script,
                args=[ws_root],
                timeout=clamped_timeout,
                stdin_text=code,
                env_extra=env_extra,
            )
            timed_out = False
        except subprocess.TimeoutExpired as exc:
            rc = 124
            out = (exc.stdout or "") if isinstance(exc.stdout, str) else (exc.stdout or b"").decode("utf-8", errors="replace")
            err = (exc.stderr or "") if isinstance(exc.stderr, str) else (exc.stderr or b"").decode("utf-8", errors="replace")
            timed_out = True

        sandbox_mode = "unknown"
        sandbox_python = ""
        err_lines: list[str] = []
        for line in err.splitlines():
            if line.startswith("__PF_SANDBOX="):
                sandbox_mode = line.split("=", 1)[1].strip()
            elif line.startswith("__PF_PYTHON="):
                # Which interpreter actually ran: a silent downgrade to a bare system python
                # drops sympy/numpy/z3, so it must be visible to the caller and the transcript.
                sandbox_python = line.split("=", 1)[1].strip()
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
            "python": sandbox_python,
            "truncated": truncated,
        }
