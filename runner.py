"""Command and file bridge for Lean 4 / Lake execution (native Linux/macOS, Windows WSL, or remote SSH).

All dynamic arguments pass as argv or stdin, never interpolated into shell strings.
"""

from __future__ import annotations

import hashlib
import logging
import math
import os
import platform
import shlex
import shutil
import stat
import subprocess
import tempfile
import threading
import time
from dataclasses import dataclass
from pathlib import Path
from typing import Any, Optional

logger = logging.getLogger(__name__)

_SSH_CONTROL_DIR_LOCK = threading.Lock()
_SSH_CONTROL_FALLBACK_DIRS: dict[tuple[str, int], Path] = {}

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
    mode: str = "auto"  # "auto" | "local" | "wsl" | "ssh"
    wsl_distro: str = "Ubuntu"
    ssh_target: str = ""
    ssh_control_persist: int = 600
    ssh_extra_args: tuple[str, ...] = ()
    workspaces_root: str = "~/proof-finder-workspaces"
    mathlib_template_dir: str = ""
    lean_toolchain: str = _DEFAULT_LEAN_TOOLCHAIN
    default_timeout_seconds: int = 90
    comparator_timeout_seconds: int = 7200
    max_open_docs: int = 4

    @property
    def effective_mode(self) -> str:
        m = (self.mode or "auto").strip().lower()
        if m in ("local", "wsl", "ssh"):
            return m
        return "wsl" if platform.system().lower() == "windows" else "local"


def _parse_extra_args(raw: Any) -> tuple[str, ...]:
    if raw is None:
        return ()
    if isinstance(raw, (list, tuple)):
        return tuple(str(x).strip() for x in raw if str(x).strip())
    text = str(raw).strip()
    if not text:
        return ()
    posix = os.name != "nt"
    try:
        tokens = shlex.split(text, posix=posix)
    except ValueError as exc:
        logger.warning("Ignoring malformed ssh_extra_args %r: %s", text, exc)
        return ()
    if not posix:
        tokens = [
            tok[1:-1] if len(tok) >= 2 and tok[0] == tok[-1] and tok[0] in ("'", '"') else tok
            for tok in tokens
        ]
    return tuple(tokens)


def _verify_private_dir(path: Path, uid: int) -> bool:
    """Return True iff ``path`` is a non-symlink directory owned by ``uid`` with 0700 perms."""
    try:
        st = os.lstat(path)
    except OSError:
        return False
    if not stat.S_ISDIR(st.st_mode):
        return False
    if hasattr(os, "getuid") and st.st_uid != uid:
        return False
    if hasattr(os, "O_NOFOLLOW") and hasattr(os, "fchmod"):
        flags = os.O_RDONLY | os.O_NOFOLLOW | getattr(os, "O_DIRECTORY", 0)
        try:
            fd = os.open(path, flags)
        except OSError:
            return False
        try:
            fst = os.fstat(fd)
            if not stat.S_ISDIR(fst.st_mode):
                return False
            if hasattr(os, "getuid") and fst.st_uid != uid:
                return False
            if stat.S_IMODE(fst.st_mode) != 0o700:
                os.fchmod(fd, 0o700)
        except OSError:
            return False
        finally:
            os.close(fd)
    elif hasattr(os, "chmod") and stat.S_IMODE(st.st_mode) != 0o700:
        try:
            os.chmod(path, 0o700)
        except OSError:
            return False
    return True


_MAX_SSH_CONTROL_PATH_LEN = 86


def _ssh_control_path_unsafe(base: Path, sample_path: str) -> bool:
    """Return True if *sample_path* exceeds macOS sun_path safety or *base* contains
    whitespace or '%' (which OpenSSH splits or token-expands inside ControlPath=...)."""
    s = str(base)
    return len(sample_path) >= _MAX_SSH_CONTROL_PATH_LEN or any(ch.isspace() or ch == "%" for ch in s)


def _ssh_control_dir() -> Path:
    """Return a user-private 0700 directory for OpenSSH ControlMaster sockets."""
    uid = getattr(os, "getuid", lambda: 0)()
    tmp_base = Path(tempfile.gettempdir())
    # Keep total socket path comfortably under macOS's 104-byte Unix domain socket sun_path limit
    # (OpenSSH appends a ~17-byte temporary suffix when creating ControlMaster sockets: 86 + 17 = 103 < 104)
    # and free of spaces or '%' tokens that break OpenSSH's ControlPath parsing.
    candidate = tmp_base / f"pf-ssh-{uid}"
    if _ssh_control_path_unsafe(tmp_base, str(candidate / ("0" * 12 + ".sock"))) and Path("/tmp").is_dir():
        tmp_base = Path("/tmp")
        candidate = tmp_base / f"pf-ssh-{uid}"
    with _SSH_CONTROL_DIR_LOCK:
        try:
            os.mkdir(candidate, 0o700)
        except OSError:
            pass
        if _verify_private_dir(candidate, uid):
            return candidate
        cache_key = (str(tmp_base), uid)
        cached = _SSH_CONTROL_FALLBACK_DIRS.get(cache_key)
        if cached is not None and _verify_private_dir(cached, uid):
            return cached
        fallback_base = tmp_base
        if (
            _ssh_control_path_unsafe(
                fallback_base,
                str(fallback_base / f"pf-ssh-{uid}-xxxxxxxx" / ("0" * 12 + ".sock")),
            )
            and Path("/tmp").is_dir()
        ):
            fallback_base = Path("/tmp")
        fallback = Path(tempfile.mkdtemp(prefix=f"pf-ssh-{uid}-", dir=str(fallback_base)))
        _SSH_CONTROL_FALLBACK_DIRS[cache_key] = fallback
        return fallback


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

    ssh_target = str(
        os.environ.get("PROOF_FINDER_SSH_TARGET")
        or settings.get("ssh_target")
        or ""
    ).strip()

    raw_persist = os.environ.get("PROOF_FINDER_SSH_CONTROL_PERSIST")
    if raw_persist is None:
        raw_persist = settings.get("ssh_control_persist")
    try:
        ssh_control_persist = max(0, int(raw_persist)) if raw_persist is not None and str(raw_persist).strip() else 600
    except (TypeError, ValueError):
        ssh_control_persist = 600

    raw_ssh_extra = os.environ.get("PROOF_FINDER_SSH_EXTRA_ARGS")
    if raw_ssh_extra is None:
        raw_ssh_extra = settings.get("ssh_extra_args")
    ssh_extra_args = _parse_extra_args(raw_ssh_extra)

    return RunnerConfig(
        mode=str(os.environ.get("PROOF_FINDER_RUNNER_MODE") or settings.get("runner_mode") or "auto"),
        wsl_distro=wsl_distro,
        ssh_target=ssh_target,
        ssh_control_persist=ssh_control_persist,
        ssh_extra_args=ssh_extra_args,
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
        self._ssh_probe_lock = threading.Lock()
        self._ssh_has_configured_control_path: Optional[bool] = None

    def _ssh_config_has_control_path(self, target: str) -> bool:
        """Return True when OpenSSH's effective config (``ssh -G``) already sets a non-``none`` ControlPath.

        Honoring an existing ``ControlPath`` from ``~/.ssh/config`` (or ``ssh_extra_args``) prevents
        ``proof-finder`` from overriding user-configured multiplexing with a private socket, which
        would open a second ``ProxyCommand`` tunnel (e.g. triggering HTTP 429 on single-session
        ``colab ssh --proxy-mode`` runtimes shared with external shells or agents).
        """
        with self._ssh_probe_lock:
            if self._ssh_has_configured_control_path is not None:
                return self._ssh_has_configured_control_path
            configured = False
            try:
                proc = subprocess.run(
                    ["ssh", "-T", *self.config.ssh_extra_args, "-G", "--", target],
                    stdin=subprocess.DEVNULL,
                    stdout=subprocess.PIPE,
                    stderr=subprocess.PIPE,
                    timeout=5,
                    check=False,
                    creationflags=_NO_WINDOW if platform.system().lower() == "windows" else 0,
                )
                if proc.returncode == 0:
                    for raw_line in proc.stdout.decode("utf-8", errors="replace").splitlines():
                        key, sep, val = raw_line.strip().partition(" ")
                        if sep and key.lower() == "controlpath":
                            val_clean = val.strip()
                            if val_clean and val_clean.lower() != "none":
                                configured = True
                            break
            except (OSError, subprocess.TimeoutExpired):
                configured = False
            self._ssh_has_configured_control_path = configured
            return configured

    def _ssh_control_path(self) -> str:
        """Return a short (<86 byte) OpenSSH ControlMaster socket path inside a 0700 per-UID directory."""
        key = f"{self.config.ssh_target}|{' '.join(self.config.ssh_extra_args)}"
        digest = hashlib.sha256(key.encode("utf-8")).hexdigest()[:12]
        sock_dir = _ssh_control_dir()
        return str(sock_dir / f"{digest}.sock")

    def _base_cmd(self, script: str, args: list[str]) -> list[str]:
        if self.mode == "wsl":
            cmd = ["wsl.exe"]
            if self.config.wsl_distro:
                cmd.extend(["-d", self.config.wsl_distro])
            cmd.extend(["--exec", "bash", "-c", script, "_"])
            return cmd + args
        if self.mode == "ssh":
            target = (self.config.ssh_target or "").strip()
            if not target:
                raise ValueError(
                    "runner_mode='ssh' requires ssh_target (set plugins.entries.proof-finder.settings.ssh_target "
                    "or PROOF_FINDER_SSH_TARGET to an SSH host alias or user@host)."
                )
            cmd = [
                "ssh",
                "-T",
                "-o",
                "BatchMode=yes",
            ]
            # OpenSSH options are first-match-wins and CLI -o flags override ~/.ssh/config;
            # place operator ssh_extra_args before default ServerAlive*/Control* options so
            # operators can override keepalive timers via ssh_extra_args.
            if self.config.ssh_extra_args:
                cmd.extend(self.config.ssh_extra_args)
            cmd.extend(
                [
                    "-o",
                    "ServerAliveInterval=30",
                    "-o",
                    "ServerAliveCountMax=3",
                ]
            )
            if (
                self.config.ssh_control_persist > 0
                and platform.system().lower() != "windows"
                and not self._ssh_config_has_control_path(target)
            ):
                cmd.extend(
                    [
                        "-o",
                        "ControlMaster=auto",
                        "-o",
                        f"ControlPath={self._ssh_control_path()}",
                        "-o",
                        f"ControlPersist={self.config.ssh_control_persist}",
                    ]
                )
            remote_parts = ["bash", "-c", shlex.quote(script), "_"] + [shlex.quote(a) for a in args]
            cmd.extend(["--", target, " ".join(remote_parts)])
            return cmd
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
        """Spawn a detached background bash process that survives parent CLI exit (Windows+WSL, SSH & POSIX)."""
        preamble = 'export PATH="$HOME/.elan/bin:$PATH"\n'
        if cwd:
            preamble += 'cd "$1" || exit 127\nshift\n'
            full_args = [cwd] + list(args or [])
        else:
            full_args = list(args or [])
        if self.mode == "ssh":
            detached_wrapper = (
                'if command -v setsid >/dev/null 2>&1; then\n'
                '  nohup setsid bash -c "$1" _ "${@:2}" </dev/null >/dev/null 2>&1 &\n'
                'else\n'
                '  nohup bash -c "$1" _ "${@:2}" </dev/null >/dev/null 2>&1 &\n'
                'fi\n'
                'echo "$!"\n'
            )
            rc, out, err = self.run_bash(detached_wrapper, args=[preamble + script] + full_args, timeout=30)
            if rc != 0:
                raise RuntimeError(f"SSH detached launch failed (rc={rc}): {(err or out).strip()}")
            last = (out.strip().splitlines() or ["0"])[-1].strip()
            return int(last) if last.isdigit() else 0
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
        script = (
            'if command -v sha256sum >/dev/null 2>&1; then\n'
            '  sha256sum "$1" | awk \'{print $1}\'\n'
            'else\n'
            '  shasum -a 256 "$1" | awk \'{print $1}\'\n'
            'fi\n'
        )
        rc, out, err = self.run_bash(script, args=[path], timeout=30)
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
    cp -al "$seed/.lake/packages/$pkg" "$base/.lake/packages/$pkg" 2>/dev/null || {
      rm -rf "$base/.lake/packages/$pkg"
      cp -ca "$seed/.lake/packages/$pkg" "$base/.lake/packages/$pkg" 2>/dev/null || {
        rm -rf "$base/.lake/packages/$pkg"
        cp -a "$seed/.lake/packages/$pkg" "$base/.lake/packages/$pkg"
      }
    }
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
                "ssh_target": "",
                "setup": setup,
                "error": "wsl.exe not found on PATH",
            }
        if self.mode == "ssh":
            if not (self.config.ssh_target or "").strip():
                return {
                    "ready": False,
                    "template_ready": False,
                    "runner_mode": self.mode,
                    "wsl_distro": "",
                    "ssh_target": "",
                    "setup": setup,
                    "error": "runner_mode='ssh' requires ssh_target to be configured.",
                }
            if not shutil.which("ssh"):
                return {
                    "ready": False,
                    "template_ready": False,
                    "runner_mode": self.mode,
                    "wsl_distro": "",
                    "ssh_target": self.config.ssh_target,
                    "setup": setup,
                    "error": "ssh client not found on PATH",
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
                "wsl_distro": self.config.wsl_distro if self.mode == "wsl" else "",
                "ssh_target": self.config.ssh_target if self.mode == "ssh" else "",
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
            "ssh_target": self.config.ssh_target if self.mode == "ssh" else "",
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
        # Expand leading ~/ inside bash so it works cleanly in local Linux/macOS, WSL, and SSH.
        script = r"""
set -u
ws_root="$1"
remote_timeout="${2:-}"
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
timeout_prefix=()
if [ -n "$remote_timeout" ] && command -v timeout >/dev/null 2>&1; then
  if timeout -k 5 1 true </dev/null >/dev/null 2>&1; then
    timeout_prefix=(timeout -k 5 "$remote_timeout")
  elif timeout 1 true </dev/null >/dev/null 2>&1; then
    timeout_prefix=(timeout "$remote_timeout")
  fi
fi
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
pf_mark_timeout() {
  local rc="$1" elapsed=$((SECONDS - pf_start))
  if [ "$rc" -eq 137 ] && [ "$elapsed" -ge "$remote_timeout" ]; then
    printf '\n__PF_TIMED_OUT=1\n' >&2
  elif [ "$rc" -eq 124 ] && [ "$elapsed" -ge "$((remote_timeout > 1 ? remote_timeout - 1 : 1))" ]; then
    printf '\n__PF_TIMED_OUT=1\n' >&2
  fi
}
if [ "$use_bwrap" -eq 1 ]; then
  printf '__PF_SANDBOX=bwrap\n' >&2
  if [ "${#timeout_prefix[@]}" -gt 0 ]; then
    rc=0
    pf_start=$SECONDS
    "${timeout_prefix[@]}" bwrap \
      --ro-bind / / \
      --dev /dev \
      --proc /proc \
      --tmpfs /tmp \
      --unshare-net \
      --die-with-parent \
      --chdir /tmp \
      --setenv HOME /tmp \
      --setenv PYTHONDONTWRITEBYTECODE 1 \
      -- "$py" - || rc=$?
    pf_mark_timeout "$rc"
    exit "$rc"
  fi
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
else
  printf '__PF_SANDBOX=subprocess\n' >&2
  tmpd="$(mktemp -d)"
  trap 'rm -rf "$tmpd"' EXIT
  cd "$tmpd"
  if [ "${#timeout_prefix[@]}" -gt 0 ]; then
    rc=0
    pf_start=$SECONDS
    HOME="$tmpd" PYTHONDONTWRITEBYTECODE=1 "${timeout_prefix[@]}" "$py" - || rc=$?
    pf_mark_timeout "$rc"
    exit "$rc"
  fi
  HOME="$tmpd" PYTHONDONTWRITEBYTECODE=1 "$py" -
fi
"""
        run_args = [ws_root]
        local_timeout = clamped_timeout
        if self.mode == "ssh":
            run_args.append(str(int(math.ceil(clamped_timeout))))
            local_timeout = clamped_timeout + 10.0
        try:
            rc, out, err = self.run_bash(
                script,
                args=run_args,
                timeout=local_timeout,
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
            elif line.strip() == "__PF_TIMED_OUT=1":
                timed_out = True
                rc = 124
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
