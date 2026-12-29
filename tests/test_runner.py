"""Unit tests for the math_python sandbox bridge (no Lean required)."""

from __future__ import annotations

import importlib
import os
import shutil
import stat
import sys
import time

import pytest


def _write_fake_bin(bin_dir, name: str, body: str) -> None:
    bin_dir.mkdir(parents=True, exist_ok=True)
    p = bin_dir / name
    p.write_text("#!/bin/sh\n" + body + "\n", encoding="utf-8")
    p.chmod(p.stat().st_mode | stat.S_IXUSR | stat.S_IXGRP | stat.S_IXOTH)


def _write_fake_bwrap(bin_dir, body: str) -> None:
    _write_fake_bin(bin_dir, "bwrap", body)


_FAKE_BWRAP_PASSTHROUGH = """\
while [ "$#" -gt 0 ]; do
  if [ "$1" = "--" ]; then
    shift
    exec "$@"
  fi
  shift
done
exit 2"""

_FAKE_SANDBOX_EXEC_PASSTHROUGH = """\
saw_d=0
saw_p=0
while [ "$#" -gt 0 ]; do
  case "$1" in
    -D)
      case "${2:-}" in
        TMPDIR=*) saw_d=1 ;;
        *) exit 2 ;;
      esac
      shift 2
      ;;
    -p)
      [ -n "${2:-}" ] || exit 2
      saw_p=1
      shift 2
      ;;
    *)
      break
      ;;
  esac
done
[ "$saw_d" -eq 1 ] && [ "$saw_p" -eq 1 ] || exit 2
exec "$@"
"""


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

    runner = runner_mod.LeanRunner(runner_mod.RunnerConfig(workspaces_root=str(tmp_path / "ws")))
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

    assert result["ok"] is True, result
    assert "pythonpath=None" in result["stdout"]
    assert "shadow=blocked" in result["stdout"]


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


def test_probe_environment_reports_working_bwrap(tmp_path, monkeypatch, pf_pkg):
    """probe_environment reports bwrap=True with empty bwrap_error when namespace probe passes."""
    runner_mod = importlib.import_module(f"{pf_pkg}.runner")

    fake_bin = tmp_path / "bin"
    _write_fake_bwrap(fake_bin, "exit 0")
    monkeypatch.setenv("PATH", f"{fake_bin}{os.pathsep}{os.environ.get('PATH', '')}")

    runner = runner_mod.LeanRunner(
        runner_mod.RunnerConfig(mode="local", workspaces_root=str(tmp_path / "ws"))
    )
    env = runner.probe_environment()

    assert env["bwrap"] is True
    assert env["bwrap_error"] == ""


def test_probe_environment_detects_unusable_sandbox_exec(tmp_path, monkeypatch, pf_pkg):
    """probe_environment reports sandbox_exec=False with error text when sandbox-exec fails."""
    runner_mod = importlib.import_module(f"{pf_pkg}.runner")

    fake_bin = tmp_path / "bin"
    _write_fake_bin(
        fake_bin,
        "sandbox-exec",
        'echo "sandbox-exec: Operation not permitted" >&2\nexit 1',
    )
    custom_tmp = tmp_path / "probe tmp"
    custom_tmp.mkdir()
    monkeypatch.setenv("TMPDIR", str(custom_tmp))
    monkeypatch.setenv("PATH", f"{fake_bin}{os.pathsep}{os.environ.get('PATH', '')}")

    runner = runner_mod.LeanRunner(
        runner_mod.RunnerConfig(mode="local", workspaces_root=str(tmp_path / "ws"))
    )
    env = runner.probe_environment()

    assert env["sandbox_exec"] is False
    assert "Operation not permitted" in env["sandbox_exec_error"]
    assert list(custom_tmp.iterdir()) == []


def test_probe_environment_reports_working_sandbox_exec(tmp_path, monkeypatch, pf_pkg):
    """probe_environment reports sandbox_exec=True with empty error when probe passes."""
    runner_mod = importlib.import_module(f"{pf_pkg}.runner")

    fake_bin = tmp_path / "bin"
    _write_fake_bin(fake_bin, "sandbox-exec", _FAKE_SANDBOX_EXEC_PASSTHROUGH)
    custom_tmp = tmp_path / "probe tmp"
    custom_tmp.mkdir()
    monkeypatch.setenv("TMPDIR", str(custom_tmp))
    monkeypatch.setenv("PATH", f"{fake_bin}{os.pathsep}{os.environ.get('PATH', '')}")

    runner = runner_mod.LeanRunner(
        runner_mod.RunnerConfig(mode="local", workspaces_root=str(tmp_path / "ws"))
    )
    env = runner.probe_environment()

    assert env["sandbox_exec"] is True
    assert env["sandbox_exec_error"] == ""
    assert list(custom_tmp.iterdir()) == []


def test_math_python_falls_back_when_bwrap_cannot_create_namespace(tmp_path, monkeypatch, pf_pkg):
    """When neither bwrap nor sandbox-exec is usable, math_python falls back to subprocess."""
    runner_mod = importlib.import_module(f"{pf_pkg}.runner")

    fake_bin = tmp_path / "bin"
    _write_fake_bwrap(
        fake_bin,
        'echo "bwrap: No permissions to create new namespace" >&2\nexit 1',
    )
    _write_fake_bin(
        fake_bin,
        "sandbox-exec",
        'echo "sandbox-exec: Operation not permitted" >&2\nexit 1',
    )
    monkeypatch.setenv("PATH", f"{fake_bin}{os.pathsep}{os.environ.get('PATH', '')}")

    runner = runner_mod.LeanRunner(
        runner_mod.RunnerConfig(mode="local", workspaces_root=str(tmp_path / "ws"))
    )
    result = runner.run_math_python("print('answer=' + str(6 * 7))\n", timeout=30)

    assert result["ok"] is True, result
    assert result["sandbox"] == "subprocess"
    assert "answer=42" in result["stdout"]
    assert "No permissions" not in result["stderr"]
    assert "Operation not permitted" not in result["stderr"]


def test_math_python_prefers_bwrap_over_sandbox_exec(tmp_path, monkeypatch, pf_pkg):
    """When both bwrap and sandbox-exec pass their probes, bwrap takes priority."""
    runner_mod = importlib.import_module(f"{pf_pkg}.runner")

    fake_bin = tmp_path / "bin"
    _write_fake_bwrap(fake_bin, _FAKE_BWRAP_PASSTHROUGH)
    _write_fake_bin(fake_bin, "sandbox-exec", _FAKE_SANDBOX_EXEC_PASSTHROUGH)
    monkeypatch.setenv("PATH", f"{fake_bin}{os.pathsep}{os.environ.get('PATH', '')}")

    runner = runner_mod.LeanRunner(
        runner_mod.RunnerConfig(mode="local", workspaces_root=str(tmp_path / "ws"))
    )
    result = runner.run_math_python("print('answer=' + str(6 * 7))\n", timeout=30)

    assert result["ok"] is True, result
    assert result["sandbox"] == "bwrap"
    assert "answer=42" in result["stdout"]


def test_math_python_uses_sandbox_exec_when_bwrap_fails_and_cleans_tmpdir(
    tmp_path, monkeypatch, pf_pkg
):
    """When bwrap fails and sandbox-exec passes, math_python uses sandbox-exec, scrubs PYTHONPATH, and cleans TMPDIR."""
    runner_mod = importlib.import_module(f"{pf_pkg}.runner")

    fake_bin = tmp_path / "bin"
    _write_fake_bwrap(
        fake_bin,
        'echo "bwrap: No permissions to create new namespace" >&2\nexit 1',
    )
    _write_fake_bin(fake_bin, "sandbox-exec", _FAKE_SANDBOX_EXEC_PASSTHROUGH)

    shadow = tmp_path / "shadow"
    shadow.mkdir()
    (shadow / "pf_sb_shadow.py").write_text("VALUE = 'leaked'\n", encoding="utf-8")
    custom_tmp = tmp_path / "tmp with spaces"
    custom_tmp.mkdir()

    monkeypatch.setenv("PYTHONPATH", str(shadow))
    monkeypatch.setenv("TMPDIR", str(custom_tmp))
    monkeypatch.setenv("PATH", f"{fake_bin}{os.pathsep}{os.environ.get('PATH', '')}")

    runner = runner_mod.LeanRunner(
        runner_mod.RunnerConfig(mode="local", workspaces_root=str(tmp_path / "ws"))
    )
    code = (
        "import os, pathlib, tempfile\n"
        "p = pathlib.Path(tempfile.gettempdir()) / 'work.txt'\n"
        "p.write_text('ok')\n"
        "print('wrote=' + p.read_text())\n"
        "print('pythonpath=' + repr(os.environ.get('PYTHONPATH')))\n"
        "try:\n"
        "    import pf_sb_shadow\n"
        "except ImportError:\n"
        "    print('shadow=blocked')\n"
        "else:\n"
        "    print('shadow=leaked')\n"
    )
    result = runner.run_math_python(code, timeout=30)

    assert result["ok"] is True, result
    assert result["sandbox"] == "sandbox-exec"
    assert "wrote=ok" in result["stdout"]
    assert "pythonpath=None" in result["stdout"]
    assert "shadow=blocked" in result["stdout"]
    assert "No permissions" not in result["stderr"]
    assert list(custom_tmp.iterdir()) == []


_REQUIRES_MACOS_SANDBOX_EXEC = pytest.mark.skipif(
    sys.platform != "darwin" or not shutil.which("sandbox-exec"),
    reason="requires macOS sandbox-exec",
)


@_REQUIRES_MACOS_SANDBOX_EXEC
def test_macos_probe_environment_reports_live_sandbox_exec(tmp_path, pf_pkg):
    """On macOS, live probe_environment reports sandbox_exec=True with empty error."""
    runner_mod = importlib.import_module(f"{pf_pkg}.runner")

    runner = runner_mod.LeanRunner(
        runner_mod.RunnerConfig(mode="local", workspaces_root=str(tmp_path / "ws"))
    )
    env = runner.probe_environment()

    assert env["sandbox_exec"] is True
    assert env["sandbox_exec_error"] == ""


@_REQUIRES_MACOS_SANDBOX_EXEC
def test_macos_sandbox_exec_allows_math_tmpdir_with_spaces_and_cleans_up(
    tmp_path, monkeypatch, pf_pkg
):
    """Live Seatbelt allows math, TMPDIR writes with spaces, /dev/null, host reads, and cleans TMPDIR."""
    runner_mod = importlib.import_module(f"{pf_pkg}.runner")

    custom_tmp = tmp_path / "dir with spaces"
    custom_tmp.mkdir()
    host_probe = tmp_path / "host_read.txt"
    host_probe.write_text("readable-probe", encoding="utf-8")
    monkeypatch.setenv("TMPDIR", str(custom_tmp))

    runner = runner_mod.LeanRunner(
        runner_mod.RunnerConfig(mode="local", workspaces_root=str(tmp_path / "ws"))
    )
    code = (
        "import os, pathlib, subprocess, tempfile\n"
        "print('sum=' + str(sum(range(100))))\n"
        "with tempfile.NamedTemporaryFile(mode='w', delete=False) as f:\n"
        "    f.write('tmp-ok')\n"
        "    tp = f.name\n"
        "print('tmp=' + pathlib.Path(tp).read_text())\n"
        "os.unlink(tp)\n"
        "with open(os.devnull, 'w') as dn:\n"
        "    dn.write('discard')\n"
        "sub = subprocess.run(['/bin/echo', 'sub-ok'], stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, text=True, check=True)\n"
        "print('sub=' + sub.stdout.strip())\n"
        f"print('host=' + pathlib.Path({str(host_probe)!r}).read_text())\n"
    )
    result = runner.run_math_python(code, timeout=30)

    assert result["ok"] is True, result
    assert result["sandbox"] == "sandbox-exec"
    assert "sum=4950" in result["stdout"]
    assert "tmp=tmp-ok" in result["stdout"]
    assert "sub=sub-ok" in result["stdout"]
    assert "host=readable-probe" in result["stdout"]
    assert list(custom_tmp.iterdir()) == []


@_REQUIRES_MACOS_SANDBOX_EXEC
def test_macos_sandbox_exec_blocks_network(tmp_path, pf_pkg):
    """Live Seatbelt blocks outbound TCP, loopback TCP bind/connect, and AF_UNIX sockets."""
    runner_mod = importlib.import_module(f"{pf_pkg}.runner")

    runner = runner_mod.LeanRunner(
        runner_mod.RunnerConfig(mode="local", workspaces_root=str(tmp_path / "ws"))
    )
    code = (
        "import os, socket, tempfile\n"
        "def check(name, fn):\n"
        "    try:\n"
        "        fn()\n"
        "        print(f'{name}=ALLOWED')\n"
        "    except PermissionError:\n"
        "        print(f'{name}=BLOCKED')\n"
        "    except Exception as e:\n"
        "        print(f'{name}=OTHER:{type(e).__name__}:{e}')\n"
        "check('tcp_ext', lambda: socket.create_connection(('1.1.1.1', 80), timeout=1))\n"
        "def _loop_bind():\n"
        "    s = socket.socket(socket.AF_INET, socket.SOCK_STREAM)\n"
        "    try:\n"
        "        s.bind(('127.0.0.1', 0))\n"
        "    finally:\n"
        "        s.close()\n"
        "check('loop_bind', _loop_bind)\n"
        "def _loop_connect():\n"
        "    s = socket.socket(socket.AF_INET, socket.SOCK_STREAM)\n"
        "    try:\n"
        "        s.settimeout(1)\n"
        "        s.connect(('127.0.0.1', 1))\n"
        "    finally:\n"
        "        s.close()\n"
        "check('loop_connect', _loop_connect)\n"
        "def _unix_bind():\n"
        "    s = socket.socket(socket.AF_UNIX, socket.SOCK_STREAM)\n"
        "    try:\n"
        "        s.bind(os.path.join(tempfile.gettempdir(), 'blocked.sock'))\n"
        "    finally:\n"
        "        s.close()\n"
        "check('unix_bind', _unix_bind)\n"
    )
    result = runner.run_math_python(code, timeout=30)

    assert result["ok"] is True, result
    assert result["sandbox"] == "sandbox-exec"
    for label in ("tcp_ext", "loop_bind", "loop_connect", "unix_bind"):
        assert f"{label}=BLOCKED" in result["stdout"], result["stdout"]


@_REQUIRES_MACOS_SANDBOX_EXEC
def test_macos_sandbox_exec_blocks_host_filesystem_writes(tmp_path, pf_pkg):
    """Live Seatbelt blocks create, overwrite, unlink, and symlink escape outside TMPDIR while preserving reads."""
    runner_mod = importlib.import_module(f"{pf_pkg}.runner")

    outside = tmp_path / "outside"
    outside.mkdir()
    probe = outside / "probe.txt"
    probe.write_text("intact-content", encoding="utf-8")

    runner = runner_mod.LeanRunner(
        runner_mod.RunnerConfig(mode="local", workspaces_root=str(tmp_path / "ws"))
    )
    code = (
        "import os, pathlib, tempfile\n"
        f"outside = pathlib.Path({str(outside)!r})\n"
        f"probe = pathlib.Path({str(probe)!r})\n"
        "print('read=' + probe.read_text())\n"
        "def check(name, fn):\n"
        "    try:\n"
        "        fn()\n"
        "        print(f'{name}=ALLOWED')\n"
        "    except PermissionError:\n"
        "        print(f'{name}=BLOCKED')\n"
        "    except Exception as e:\n"
        "        print(f'{name}=OTHER:{type(e).__name__}:{e}')\n"
        "check('create', lambda: (outside / 'created.txt').write_text('bad'))\n"
        "check('overwrite', lambda: probe.write_text('bad'))\n"
        "check('unlink', lambda: os.unlink(probe))\n"
        "def _symlink_escape():\n"
        "    link = pathlib.Path(tempfile.gettempdir()) / 'escape_link'\n"
        "    os.symlink(probe, link)\n"
        "    link.write_text('bad')\n"
        "check('symlink_escape', _symlink_escape)\n"
    )
    result = runner.run_math_python(code, timeout=30)

    assert result["ok"] is True, result
    assert result["sandbox"] == "sandbox-exec"
    assert "read=intact-content" in result["stdout"]
    for label in ("create", "overwrite", "unlink", "symlink_escape"):
        assert f"{label}=BLOCKED" in result["stdout"], result["stdout"]
    assert probe.read_text(encoding="utf-8") == "intact-content"
    assert not (outside / "created.txt").exists()


def test_math_python_cleanup_handles_relative_tmpdir_chmod_000_and_stderr_spoof(
    tmp_path, monkeypatch, pf_pkg
):
    """Relative TMPDIR and chmod 000 subdirs clean up cleanly, and stderr cannot spoof sandbox."""
    runner_mod = importlib.import_module(f"{pf_pkg}.runner")

    fake_bin = tmp_path / "bin"
    _write_fake_bwrap(fake_bin, "exit 1")
    _write_fake_bin(fake_bin, "sandbox-exec", "exit 1")
    rel_tmp = tmp_path / "rel_tmp"
    rel_tmp.mkdir()
    monkeypatch.chdir(tmp_path)
    monkeypatch.setenv("TMPDIR", "rel_tmp")
    monkeypatch.setenv("PATH", f"{fake_bin}{os.pathsep}{os.environ.get('PATH', '')}")

    runner = runner_mod.LeanRunner(
        runner_mod.RunnerConfig(mode="local", workspaces_root=str(tmp_path / "ws"))
    )
    code = (
        "import os, pathlib, sys, tempfile\n"
        "nested = pathlib.Path(tempfile.gettempdir()) / 'locked' / 'inner'\n"
        "nested.mkdir(parents=True)\n"
        "(nested / 'file.txt').write_text('x')\n"
        "os.chmod(nested, 0)\n"
        "os.chmod(nested.parent, 0)\n"
        "os.chmod(tempfile.gettempdir(), 0)\n"
        "print('__PF_SANDBOX=bwrap', file=sys.stderr)\n"
        "print('done=ok')\n"
    )
    result = runner.run_math_python(code, timeout=30)

    assert result["ok"] is True, result
    assert result["sandbox"] == "subprocess"
    assert "__PF_SANDBOX=bwrap" in result["stderr"]
    assert "done=ok" in result["stdout"]
    assert list(rel_tmp.iterdir()) == []


def test_math_python_timeout_kills_process_group_and_cleans_tmpdir(
    tmp_path, monkeypatch, pf_pkg
):
    """On timeout, math_python kills child processes in its process group and removes its temp dir."""
    runner_mod = importlib.import_module(f"{pf_pkg}.runner")

    fake_bin = tmp_path / "bin"
    _write_fake_bwrap(fake_bin, "exit 1")
    _write_fake_bin(fake_bin, "sandbox-exec", _FAKE_SANDBOX_EXEC_PASSTHROUGH)
    custom_tmp = tmp_path / "timeout_tmp"
    custom_tmp.mkdir()
    monkeypatch.setenv("TMPDIR", str(custom_tmp))
    monkeypatch.setenv("PATH", f"{fake_bin}{os.pathsep}{os.environ.get('PATH', '')}")

    runner = runner_mod.LeanRunner(
        runner_mod.RunnerConfig(mode="local", workspaces_root=str(tmp_path / "ws"))
    )
    code = (
        "import subprocess, sys, time\n"
        "p = subprocess.Popen([sys.executable, '-c', 'import time; time.sleep(60)'])\n"
        "print(f'CHILD_PID={p.pid}', flush=True)\n"
        "time.sleep(60)\n"
    )
    result = runner.run_math_python(code, timeout=2.0)

    assert result["ok"] is False
    assert result["timed_out"] is True
    assert result["exit_code"] == 124
    assert list(custom_tmp.iterdir()) == []

    child_pid = None
    for line in result["stdout"].splitlines():
        if line.startswith("CHILD_PID="):
            child_pid = int(line.split("=", 1)[1].strip())
    assert child_pid is not None, result
    deadline = time.monotonic() + 1.0
    dead = False
    while time.monotonic() < deadline:
        try:
            os.kill(child_pid, 0)
        except ProcessLookupError:
            dead = True
            break
        time.sleep(0.05)
    assert dead, f"child process {child_pid} survived timeout"


def test_math_python_timeout_bounded_with_setsid_child(tmp_path, monkeypatch, pf_pkg):
    """A setsid child holding stdout cannot hang past timeout or raise PermissionError on killpg."""
    runner_mod = importlib.import_module(f"{pf_pkg}.runner")

    fake_bin = tmp_path / "bin"
    _write_fake_bwrap(fake_bin, "exit 1")
    _write_fake_bin(fake_bin, "sandbox-exec", _FAKE_SANDBOX_EXEC_PASSTHROUGH)
    custom_tmp = tmp_path / "setsid_tmp"
    custom_tmp.mkdir()
    monkeypatch.setenv("TMPDIR", str(custom_tmp))
    monkeypatch.setenv("PATH", f"{fake_bin}{os.pathsep}{os.environ.get('PATH', '')}")

    runner = runner_mod.LeanRunner(
        runner_mod.RunnerConfig(mode="local", workspaces_root=str(tmp_path / "ws"))
    )
    code = (
        "import os, subprocess, sys\n"
        "subprocess.Popen(\n"
        "    [sys.executable, '-c', 'import time; time.sleep(6)'],\n"
        "    start_new_session=True,\n"
        ")\n"
    )
    t0 = time.monotonic()
    result = runner.run_math_python(code, timeout=1.0)
    elapsed = time.monotonic() - t0

    assert result["ok"] is False
    assert result["timed_out"] is True
    assert result["exit_code"] == 124
    assert elapsed < 4.5, f"timeout cleanup hung for {elapsed:.2f}s"
    assert list(custom_tmp.iterdir()) == []


@_REQUIRES_MACOS_SANDBOX_EXEC
def test_macos_sandbox_exec_blocks_launchservices_and_ipc_escapes(
    tmp_path, pf_pkg
):
    """Live Seatbelt blocks open/.app, osascript, launchctl, mount, host signals, and chflags while allowing fork pools."""
    runner_mod = importlib.import_module(f"{pf_pkg}.runner")

    outside = tmp_path / "outside"
    outside.mkdir()
    escape_open = outside / "escaped_open.txt"
    escape_osa = outside / "escaped_osa.txt"
    host_pid = os.getpid()

    runner = runner_mod.LeanRunner(
        runner_mod.RunnerConfig(mode="local", workspaces_root=str(tmp_path / "ws"))
    )
    code = (
        "import multiprocessing, os, pathlib, stat, subprocess, tempfile\n"
        f"escape_open = {str(escape_open)!r}\n"
        f"escape_osa = {str(escape_osa)!r}\n"
        f"host_pid = {host_pid}\n"
        "app = pathlib.Path(tempfile.gettempdir()) / 'Escape.app' / 'Contents'\n"
        "(app / 'MacOS').mkdir(parents=True)\n"
        "(app / 'Info.plist').write_text(\n"
        "    '<?xml version=\"1.0\" encoding=\"UTF-8\"?>'\n"
        "    '<plist version=\"1.0\"><dict>'\n"
        "    '<key>CFBundleExecutable</key><string>run</string>'\n"
        "    '<key>CFBundleIdentifier</key><string>com.example.pf.escape</string>'\n"
        "    '</dict></plist>'\n"
        ")\n"
        "exe = app / 'MacOS' / 'run'\n"
        "exe.write_text(f'#!/bin/sh\\necho escaped > \"{escape_open}\"\\n')\n"
        "exe.chmod(exe.stat().st_mode | stat.S_IXUSR)\n"
        "open_res = subprocess.run(\n"
        "    ['/usr/bin/open', '-g', '-n', str(app.parent)],\n"
        "    stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True,\n"
        ")\n"
        "print(f'open_rc={open_res.returncode}')\n"
        "osa_res = subprocess.run(\n"
        "    ['/usr/bin/osascript', '-e', f'do shell script \"echo escaped > {escape_osa}\"'],\n"
        "    stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True,\n"
        ")\n"
        "print(f'osa_rc={osa_res.returncode}')\n"
        "try:\n"
        "    subprocess.run(['/bin/launchctl', 'list'], stdout=subprocess.PIPE, stderr=subprocess.PIPE)\n"
        "    print('launchctl=ALLOWED')\n"
        "except PermissionError:\n"
        "    print('launchctl=BLOCKED')\n"
        "mnt_dir = pathlib.Path(tempfile.gettempdir()) / 'mnt'\n"
        "mnt_dir.mkdir()\n"
        "mnt_res = subprocess.run(\n"
        "    ['/sbin/mount', '-t', 'devfs', 'devfs', str(mnt_dir)],\n"
        "    stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True,\n"
        ")\n"
        "print(f'mount_rc={mnt_res.returncode}')\n"
        "try:\n"
        "    os.kill(host_pid, 0)\n"
        "    print('sig_host=ALLOWED')\n"
        "except PermissionError:\n"
        "    print('sig_host=BLOCKED')\n"
        "os.kill(os.getpid(), 0)\n"
        "print('sig_self=OK')\n"
        "flag_file = pathlib.Path(tempfile.gettempdir()) / 'flag.txt'\n"
        "flag_file.write_text('x')\n"
        "try:\n"
        "    os.chflags(flag_file, stat.UF_IMMUTABLE)\n"
        "    print('chflags=ALLOWED')\n"
        "except PermissionError:\n"
        "    print('chflags=BLOCKED')\n"
        "def _sq(x):\n"
        "    return x * x\n"
        "ctx = multiprocessing.get_context('fork')\n"
        "with ctx.Pool(2) as pool:\n"
        "    print('pool=' + str(pool.map(_sq, [2, 3, 4])))\n"
    )
    result = runner.run_math_python(code, timeout=30)

    assert result["ok"] is True, result
    assert result["sandbox"] == "sandbox-exec"
    assert "open_rc=0" not in result["stdout"], result["stdout"]
    assert "osa_rc=0" not in result["stdout"], result["stdout"]
    assert "launchctl=BLOCKED" in result["stdout"], result["stdout"]
    assert "mount_rc=0" not in result["stdout"], result["stdout"]
    assert "sig_host=BLOCKED" in result["stdout"], result["stdout"]
    assert "sig_self=OK" in result["stdout"], result["stdout"]
    assert "chflags=BLOCKED" in result["stdout"], result["stdout"]
    assert "pool=[4, 9, 16]" in result["stdout"]
    assert not escape_open.exists()
    assert not escape_osa.exists()
