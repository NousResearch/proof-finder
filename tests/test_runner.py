"""Unit tests for the math_python sandbox bridge (no Lean required)."""

from __future__ import annotations

import importlib
import os
import shlex
import stat
import sys
import types

import pytest

# These tests drive the bash sandbox script directly. On Windows the runner reaches bash through
# wsl.exe and only in mode="wsl"; forcing mode="local" there just fails to spawn bash.
local_bash = pytest.mark.skipif(
    sys.platform == "win32",
    reason="requires native POSIX bash and executable shims",
)


def _write_fake_bwrap(bin_dir, body: str) -> None:
    bin_dir.mkdir(parents=True, exist_ok=True)
    p = bin_dir / "bwrap"
    p.write_text("#!/bin/sh\n" + body + "\n", encoding="utf-8")
    p.chmod(p.stat().st_mode | stat.S_IXUSR | stat.S_IXGRP | stat.S_IXOTH)


@local_bash
def test_math_python_ignores_host_pythonpath(tmp_path, monkeypatch, pf_pkg):
    """The sandbox must run with a clean import environment.

    Hosts that export PYTHONPATH (Hermes itself does) leaked a foreign
    site-packages into the venv interpreter, so a venv built for a different
    Python minor version failed to import its own compiled extensions.
    """
    runner_mod = importlib.import_module(f"{pf_pkg}.runner")

    shadow = tmp_path / "shadow"
    shadow.mkdir()
    (shadow / "pf_host_shadow.py").write_text("VALUE = 'leaked'\n", encoding="utf-8")
    monkeypatch.setenv("PYTHONPATH", str(shadow))

    # The contract under test is the sanitised environment, not namespace isolation: shim bwrap so
    # the generated script reaches its exec path on hosts (CI runners included) that deny namespaces.
    fake_bin = tmp_path / "bin"
    _write_fake_bwrap(
        fake_bin,
        'while [ "$#" -gt 0 ]; do\n'
        '  case "$1" in\n'
        '    --) shift; exec "$@" ;;\n'
        '    --setenv) export "$2=$3"; shift 3 ;;\n'
        "    *) shift ;;\n"
        "  esac\n"
        "done\nexit 2",
    )
    monkeypatch.setenv("PATH", f"{fake_bin}{os.pathsep}{os.environ.get('PATH', '')}")

    runner = runner_mod.LeanRunner(runner_mod.RunnerConfig(mode="local", workspaces_root=str(tmp_path / "ws")))
    code = (
        "import os\n"
        "print('pythonpath=' + repr(os.environ.get('PYTHONPATH')))\n"
        "try:\n"
        "    import pf_host_shadow\n"
        "except ImportError:\n"
        "    print('shadow=blocked')\n"
        "else:\n"
        "    print('shadow=leaked')\n"
    )

    result = runner.run_math_python(code, timeout=30)

    assert result["sandbox"] == "bwrap", result
    assert result["ok"] is True, result
    assert "pythonpath=None" in result["stdout"]
    assert "shadow=blocked" in result["stdout"]


@local_bash
def test_probe_environment_detects_unusable_bwrap(tmp_path, monkeypatch, pf_pkg):
    """probe_environment must report bwrap=False and surface bwrap_error when userns fails."""
    runner_mod = importlib.import_module(f"{pf_pkg}.runner")

    fake_bin = tmp_path / "bin"
    _write_fake_bwrap(
        fake_bin,
        'echo "bwrap: loopback: Failed RTM_NEWADDR: Operation not permitted" >&2\nexit 1',
    )
    monkeypatch.setenv("PATH", f"{fake_bin}{os.pathsep}{os.environ.get('PATH', '')}")

    runner = runner_mod.LeanRunner(
        runner_mod.RunnerConfig(mode="local", workspaces_root=str(tmp_path / "ws"))
    )
    env = runner.probe_environment()

    assert env["bwrap"] is False
    assert "RTM_NEWADDR" in env["bwrap_error"]


@local_bash
def test_probe_environment_reports_working_bwrap(tmp_path, monkeypatch, pf_pkg):
    """probe_environment reports bwrap=True with empty bwrap_error when namespace probe passes."""
    runner_mod = importlib.import_module(f"{pf_pkg}.runner")

    fake_bin = tmp_path / "bin"
    calls = tmp_path / "calls"
    _write_fake_bwrap(fake_bin, f"echo probe >> {shlex.quote(str(calls))}; exit 0")
    monkeypatch.setenv("PATH", f"{fake_bin}{os.pathsep}{os.environ.get('PATH', '')}")

    runner = runner_mod.LeanRunner(
        runner_mod.RunnerConfig(mode="local", workspaces_root=str(tmp_path / "ws"))
    )
    env = runner.probe_environment()

    assert env["bwrap"] is True
    assert env["bwrap_error"] == ""
    assert calls.read_text().splitlines() == ["probe"]


@local_bash
def test_math_python_refuses_to_run_when_bwrap_cannot_create_namespace(tmp_path, monkeypatch, pf_pkg):
    """A blocked sandbox must fail closed: running the snippet anyway is the silent leak."""
    runner_mod = importlib.import_module(f"{pf_pkg}.runner")

    fake_bin = tmp_path / "bin"
    _write_fake_bwrap(
        fake_bin,
        'echo "bwrap: No permissions to create new namespace" >&2\nexit 1',
    )
    monkeypatch.setenv("PATH", f"{fake_bin}{os.pathsep}{os.environ.get('PATH', '')}")

    runner = runner_mod.LeanRunner(
        runner_mod.RunnerConfig(mode="local", workspaces_root=str(tmp_path / "ws"))
    )
    result = runner.run_math_python("print('answer=' + str(6 * 7))\n", timeout=30)

    assert result["ok"] is False, result
    assert result["sandbox"] == "refused"
    assert "answer=42" not in result["stdout"]
    assert "sandbox_allow_unsandboxed" in result["stderr"], result["stderr"]
    assert "PF_ALLOW_UNSANDBOXED" in result["stderr"], result["stderr"]


def _arg_log_shim(log_path) -> str:
    # The sandbox starts bwrap with an allowlisted environment, so the shim cannot read the log
    # path from an env var; bake it into the script instead.
    return "\n".join(
        [
            f"LOG={shlex.quote(str(log_path))}",
            """printf '%s\\n' "$@" > "$LOG" """.strip(),
            'while [ "$#" -gt 0 ]; do',
            '  case "$1" in',
            '    --setenv) export "$2=$3"; shift 3 ;;',
            '    --ro-bind|--bind|--dev-bind|--symlink) shift 3 ;;',
            '    --) shift; break ;;',
            '    *) shift ;;',
            '  esac',
            'done',
            'exec "$@"',
        ]
    )


def _masked_destinations(argv: list[str]) -> list[str]:
    return [argv[i + 2] for i, arg in enumerate(argv) if arg == "--ro-bind" and argv[i + 1] == "/dev/null"]


@local_bash
def test_socket_masking_resolves_symlinked_paths_once(tmp_path, monkeypatch, pf_pkg):
    """A socket reached through a symlinked parent must be bound at its real path, once.

    /var/run is a symlink to /run on Ubuntu, Debian, Fedora, Arch and WSL2, and bwrap refuses to
    create a mount point below a symlinked parent, so every run on those hosts reported
    sandbox="refused" with a working bubblewrap.
    """
    runner_mod = importlib.import_module(f"{pf_pkg}.runner")
    real_dir = tmp_path / "real"
    real_dir.mkdir()
    (real_dir / "docker.sock").write_text("socket\n", encoding="utf-8")
    link = tmp_path / "link"
    link.symlink_to(real_dir, target_is_directory=True)
    log = tmp_path / "argv.log"

    fake_bin = tmp_path / "bin"
    _write_fake_bwrap(fake_bin, _arg_log_shim(log))
    monkeypatch.setenv("PATH", f"{fake_bin}{os.pathsep}{os.environ.get('PATH', '')}")

    runner = runner_mod.LeanRunner(
        runner_mod.RunnerConfig(
            mode="local",
            workspaces_root=str(tmp_path / "ws"),
            sandbox_sockets=f"{link / 'docker.sock'}{os.pathsep}{real_dir / 'docker.sock'}",
        )
    )
    result = runner.run_math_python("print('ran')\n", timeout=30)

    assert result["ok"] is True, result
    argv = log.read_text(encoding="utf-8").splitlines()
    dest = _masked_destinations(argv)
    target = str(real_dir / "docker.sock")
    # The host may also carry a real /run/docker.sock (GitHub runners do), so only assert on
    # the socket under test: its real path is masked exactly once and the symlinked path never.
    assert dest.count(target) == 1, dest
    assert str(link / "docker.sock") not in dest, dest


@local_bash
def test_probe_environment_agrees_with_the_run(tmp_path, monkeypatch, pf_pkg):
    """The health check must not pass on a host where the real run refuses.

    probe_environment() used to probe a different flag set (no user/pid namespace, no home mask)
    than run_math_python(): on WSL it reported bwrap=true, error="" and every run then refused.
    """
    runner_mod = importlib.import_module(f"{pf_pkg}.runner")
    fake_bin = tmp_path / "bin"
    _write_fake_bwrap(
        fake_bin,
        "\n".join(
            [
                'echo "bwrap: Can\'t create file /var/run/docker.sock: No such file or directory" >&2',
                "exit 1",
            ]
        ),
    )
    monkeypatch.setenv("PATH", f"{fake_bin}{os.pathsep}{os.environ.get('PATH', '')}")

    runner = runner_mod.LeanRunner(
        runner_mod.RunnerConfig(mode="local", workspaces_root=str(tmp_path / "ws"))
    )
    env = runner.probe_environment()
    result = runner.run_math_python("print('SHOULD NOT RUN')\n", timeout=30)

    assert env["bwrap"] is False, env
    assert "docker.sock" in env["bwrap_error"], env
    assert result["sandbox"] == "refused", result
    assert "docker.sock" in result["stderr"], result["stderr"]


def _strict_flags_shim(home_path) -> str:
    # bwrap runs with an allowlisted environment (no HOME), so the expected home path is
    # baked into the shim instead of read from $HOME.
    return "\n".join(
        [
            "# Succeed only when the invocation masks $HOME and unshares the pid namespace.",
            "home_mask=0",
            "pid_ns=0",
            'prev=""',
            'expected_home=' + shlex.quote(str(home_path)),
            'for arg in "$@"; do',
            '  [ "$arg" = "--unshare-pid" ] && pid_ns=1',
            '  [ "$prev" = "--tmpfs" ] && [ "$arg" = "$expected_home" ] && home_mask=1',
            '  prev="$arg"',
            "done",
            'if [ "$home_mask" != 1 ] || [ "$pid_ns" != 1 ]; then',
            '  echo "shim: flags missing (home_mask=$home_mask pid_ns=$pid_ns)" >&2',
            "  exit 1",
            "fi",
            'while [ "$#" -gt 0 ]; do',
            '  case "$1" in',
            '    --setenv) export "$2=$3"; shift 3 ;;',
            '    --ro-bind|--bind|--dev-bind|--symlink) shift 3 ;;',
            '    --) shift; break ;;',
            '    *) shift ;;',
            "  esac",
            "done",
            'exec "$@"',
        ]
    )


@local_bash
def test_probe_and_run_probe_the_same_flags(tmp_path, monkeypatch, pf_pkg):
    """probe_environment() must answer for the sandbox run_math_python() builds.

    The old probe used --ro-bind/--dev/--proc without the home mask or a pid namespace, so on WSL
    it reported bwrap=true, error="" while every run immediately returned sandbox="refused".
    """
    runner_mod = importlib.import_module(f"{pf_pkg}.runner")
    fake_bin = tmp_path / "bin"
    _write_fake_bwrap(fake_bin, _strict_flags_shim(os.path.realpath(os.environ.get("HOME", "/root"))))
    monkeypatch.setenv("PATH", f"{fake_bin}{os.pathsep}{os.environ.get('PATH', '')}")

    runner = runner_mod.LeanRunner(
        runner_mod.RunnerConfig(mode="local", workspaces_root=str(tmp_path / "ws"))
    )
    env = runner.probe_environment()
    result = runner.run_math_python("print('ran')\n", timeout=30)

    assert env["bwrap"] is True, env
    assert result["sandbox"] == "bwrap", result
    assert result["ok"] is True, result


@local_bash
def test_fallback_without_a_sandbox_interpreter(tmp_path, monkeypatch, pf_pkg):
    mod = importlib.import_module(f"{pf_pkg}.runner")
    # Simulate a host with no usable sandbox interpreter, even on systems with
    # /usr/bin/python3. Keep real fallback discovery and execution intact.
    marker = '  py="$(pick_py || true)"'
    assert mod._SANDBOX_PRELUDE.count(marker) == 1
    monkeypatch.setattr(mod, "_SANDBOX_PRELUDE", mod._SANDBOX_PRELUDE.replace(marker, '  py=""'))
    bin_dir = tmp_path / "bin"
    bin_dir.mkdir()
    python = bin_dir / "python3"
    python.symlink_to(sys.executable)
    monkeypatch.setenv("PATH", f"{bin_dir}:{os.environ['PATH']}")
    monkeypatch.setenv("HOME", str(tmp_path / "home"))
    runner = mod.LeanRunner(mod.RunnerConfig(
        mode="local", workspaces_root=str(tmp_path / "ws"), sandbox_allow_unsandboxed=True,
    ))
    result = runner.run_math_python("print(6 * 7)")
    assert result["sandbox"] == "subprocess"
    assert result["python"] == str(python)
    assert result["stdout"].strip() == "42"


def _install_config(monkeypatch, settings: dict) -> None:
    fake = types.ModuleType("hermes_cli.config")
    fake.load_config = lambda: {"plugins": {"entries": {"proof-finder": {"settings": settings}}}}
    package = types.ModuleType("hermes_cli")
    package.__path__ = []
    monkeypatch.setitem(sys.modules, "hermes_cli", package)
    monkeypatch.setitem(sys.modules, "hermes_cli.config", fake)


def test_load_runner_config_reads_the_sandbox_settings(monkeypatch, pf_pkg):
    """Every sandbox control must be reachable from plugin.yaml settings, not just from the host env.

    On Windows the runner shells out to wsl.exe, which does not forward PF_* variables without
    WSLENV: env-only controls left macOS and Windows users with a sandbox they could not configure.
    """
    runner_mod = importlib.import_module(f"{pf_pkg}.runner")
    for var in ("PF_ALLOW_UNSANDBOXED", "PF_SANDBOX_MASK", "PF_SANDBOX_SOCKETS", "PF_PYTHON", "PF_SANDBOX_THREADS"):
        monkeypatch.delenv(var, raising=False)
    _install_config(
        monkeypatch,
        {
            "sandbox_allow_unsandboxed": True,
            "sandbox_mask": "/opt/agent-state:/srv/cache",
            "sandbox_sockets": "/run/podman/podman.sock",
            "sandbox_python": "/usr/bin/python3",
            "sandbox_threads": 8,
        },
    )

    config = runner_mod.load_runner_config()

    assert config.sandbox_allow_unsandboxed is True
    assert config.sandbox_mask == "/opt/agent-state:/srv/cache"
    assert config.sandbox_sockets == "/run/podman/podman.sock"
    assert config.sandbox_python == "/usr/bin/python3"
    assert config.sandbox_threads == 8


def test_sandbox_opt_out_defaults_to_closed(monkeypatch, pf_pkg):
    """An unconfigured install must refuse rather than run model code unisolated."""
    runner_mod = importlib.import_module(f"{pf_pkg}.runner")
    monkeypatch.delenv("PF_ALLOW_UNSANDBOXED", raising=False)
    monkeypatch.delenv("PF_SANDBOX_THREADS", raising=False)
    monkeypatch.delenv("PF_SANDBOX_MASK", raising=False)
    _install_config(monkeypatch, {})

    config = runner_mod.load_runner_config()

    assert config.sandbox_allow_unsandboxed is False
    assert config.sandbox_mask == ""
    assert config.sandbox_threads == 4


def test_sandbox_threads_are_clamped(monkeypatch, pf_pkg):
    """A 48-core host must not inherit 48 OpenBLAS threads into a 4 GB address space."""
    runner_mod = importlib.import_module(f"{pf_pkg}.runner")
    monkeypatch.delenv("PF_SANDBOX_THREADS", raising=False)
    _install_config(monkeypatch, {"sandbox_threads": 4096})

    assert runner_mod.load_runner_config().sandbox_threads == 64
    _install_config(monkeypatch, {"sandbox_threads": -1})
    assert runner_mod.load_runner_config().sandbox_threads == 1
    monkeypatch.setenv("PF_SANDBOX_THREADS", "6")
    assert runner_mod.load_runner_config().sandbox_threads == 6


def test_wsl_forwards_sandbox_settings(monkeypatch, pf_pkg):
    mod = importlib.import_module(f"{pf_pkg}.runner")
    runner = mod.LeanRunner(mod.RunnerConfig(
        mode="wsl", wsl_distro="Test", sandbox_mask="/a b:/c", sandbox_threads=6,
        sandbox_python="/bin/python3", sandbox_sockets="/run/test.sock",
    ))
    monkeypatch.setenv("WSLENV", "OTHER/p:PF_PYTHON/p:PF_SANDBOX_THREADS/w")
    calls = []

    def capture(cmd, **kwargs):
        calls.append((cmd[:5], kwargs["env"]))
        return mod.subprocess.CompletedProcess(cmd, 0, b"", b"")

    monkeypatch.setattr(mod.subprocess, "run", capture)
    runner.probe_sandbox()
    runner.run_math_python("print(42)")
    assert len(calls) == 2
    expected = {"PF_PYTHON": "/bin/python3", "PF_SANDBOX_MASK": "/a b:/c",
                "PF_SANDBOX_SOCKETS": "/run/test.sock", "PF_SANDBOX_THREADS": "6",
                "PF_ALLOW_UNSANDBOXED": "0"}
    for cmd, env in calls:
        assert cmd == ["wsl.exe", "-d", "Test", "--exec", "bash"]
        assert sorted(env["WSLENV"].split(":")) == sorted(["OTHER/p", *(k + "/u" for k in expected)])
        assert {k: env[k] for k in expected} == expected


@pytest.mark.skipif(os.environ.get("PF_TEST_WSL") != "1", reason="requires opt-in Windows/WSL host")
def test_live_wsl_sandbox(pf_pkg, monkeypatch):
    """Require a real Windows-to-Linux round trip, not just a captured command."""
    assert sys.platform == "win32", "PF_TEST_WSL=1 requires Windows Python and WSL"
    mod = importlib.import_module(f"{pf_pkg}.runner")
    monkeypatch.setenv("WSLENV", "PF_SANDBOX_THREADS/w:PF_PYTHON/p")
    runner = mod.LeanRunner(mod.RunnerConfig(
        mode="wsl", wsl_distro=os.environ.get("PROOF_FINDER_WSL_DISTRO", ""),
        sandbox_python="/usr/bin/python3", sandbox_threads=6,
    ))
    probe = runner.probe_sandbox()
    assert probe["usable"], probe["error"]
    result = runner.run_math_python(
        "import os; print(os.environ['OMP_NUM_THREADS'], os.environ['OPENBLAS_NUM_THREADS'])"
    )
    assert result["ok"], result["stderr"]
    assert result["sandbox"] == "bwrap"
    assert result["python"] == probe["python"] == "/usr/bin/python3"
    assert result["stdout"].strip() == "6 6"
