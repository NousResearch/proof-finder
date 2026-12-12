"""Command and file bridge for Lean 4 / Lake execution (native Linux/macOS or Windows WSL).

All dynamic arguments pass as argv or stdin, never interpolated into shell strings.
"""

from __future__ import annotations

import hashlib
import json
import logging
import os
import platform
import shlex
import shutil
import subprocess
import threading
import time
from dataclasses import dataclass
from pathlib import Path
from typing import Any, Optional

logger = logging.getLogger(__name__)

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
    lean_num_threads: int = 0
    lake_build_args: tuple[str, ...] = ()
    extra_requires: tuple[dict[str, str], ...] = ()
    allow_tool_extra_requires: bool = False
    comparator_command: str = ""

    @property
    def effective_mode(self) -> str:
        m = (self.mode or "auto").strip().lower()
        if m in ("local", "wsl"):
            return m
        return "wsl" if platform.system().lower() == "windows" else "local"


def _parse_bool(raw: Any, *, default: bool = False) -> bool:
    if raw is None:
        return default
    if isinstance(raw, bool):
        return raw
    s = str(raw).strip().lower()
    if not s:
        return default
    if s in ("1", "true", "yes", "on"):
        return True
    if s in ("0", "false", "no", "off"):
        return False
    logger.warning("Ignoring unrecognized boolean setting value %r; using default %s.", raw, default)
    return default


def _parse_arg_tuple(raw: Any) -> tuple[str, ...]:
    if raw is None:
        return ()
    if isinstance(raw, (list, tuple)):
        return tuple(str(x).strip() for x in raw if str(x).strip())
    text = str(raw).strip()
    if not text:
        return ()
    try:
        return tuple(shlex.split(text))
    except ValueError as exc:
        logger.warning("Ignoring malformed lake_build_args %r: %s", text, exc)
        return ()


def _parse_extra_requires(raw: Any) -> tuple[dict[str, str], ...]:
    if raw is None or raw == "":
        return ()
    items = raw
    if isinstance(raw, str):
        try:
            items = json.loads(raw)
        except json.JSONDecodeError as exc:
            logger.warning("Ignoring malformed extra_requires JSON: %s", exc)
            return ()
    if not isinstance(items, (list, tuple)):
        logger.warning("Ignoring non-list extra_requires setting (got %s).", type(items).__name__)
        return ()
    parsed: list[dict[str, str]] = []
    for entry in items:
        if not isinstance(entry, dict):
            logger.warning("Ignoring non-dict entry in extra_requires setting (got %s).", type(entry).__name__)
            continue
        clean = {str(k).strip(): str(v).strip() for k, v in entry.items() if v is not None and str(v).strip()}
        if clean.get("name") and (clean.get("path") or clean.get("git")):
            parsed.append(clean)
        else:
            logger.warning("Ignoring incomplete entry in extra_requires setting: %r", entry)
    return tuple(parsed)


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

    raw_threads = os.environ.get("PROOF_FINDER_LEAN_NUM_THREADS")
    if raw_threads is None:
        raw_threads = settings.get("lean_num_threads")
    try:
        lean_num_threads = max(0, int(raw_threads)) if raw_threads is not None and str(raw_threads).strip() else 0
    except (TypeError, ValueError):
        lean_num_threads = 0

    raw_build_args = os.environ.get("PROOF_FINDER_LAKE_BUILD_ARGS")
    if raw_build_args is None:
        raw_build_args = settings.get("lake_build_args")
    lake_build_args = _parse_arg_tuple(raw_build_args)

    raw_extra_reqs = os.environ.get("PROOF_FINDER_EXTRA_REQUIRES")
    if raw_extra_reqs is None:
        raw_extra_reqs = settings.get("extra_requires")
    extra_requires = _parse_extra_requires(raw_extra_reqs)

    raw_allow_tool_reqs = os.environ.get("PROOF_FINDER_ALLOW_TOOL_EXTRA_REQUIRES")
    if raw_allow_tool_reqs is None:
        raw_allow_tool_reqs = settings.get("allow_tool_extra_requires")
    allow_tool_extra_requires = _parse_bool(raw_allow_tool_reqs, default=False)

    comparator_command = str(
        os.environ.get("PROOF_FINDER_COMPARATOR_COMMAND")
        or settings.get("comparator_command")
        or ""
    ).strip()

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
        lean_num_threads=lean_num_threads,
        lake_build_args=lake_build_args,
        extra_requires=extra_requires,
        allow_tool_extra_requires=allow_tool_extra_requires,
        comparator_command=comparator_command,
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

    def _env_preamble(self) -> str:
        lines = ['export PATH="$HOME/.elan/bin:$PATH"']
        if int(getattr(self.config, "lean_num_threads", 0) or 0) > 0:
            lines.append(f"export LEAN_NUM_THREADS={int(self.config.lean_num_threads)}")
        return "\n".join(lines) + "\n"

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
        preamble = self._env_preamble()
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
        preamble = self._env_preamble()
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
        preamble = self._env_preamble()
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
else
  printf '__PF_SANDBOX=subprocess\n' >&2
  tmpd="$(mktemp -d)"
  trap 'rm -rf "$tmpd"' EXIT
  cd "$tmpd"
  HOME="$tmpd" PYTHONDONTWRITEBYTECODE=1 "$py" -
fi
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
