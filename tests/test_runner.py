"""Unit tests for the math_python sandbox bridge (no Lean required)."""

from __future__ import annotations

import importlib
import os
import stat

import pytest


def _write_fake_bwrap(bin_dir, body: str) -> None:
    bin_dir.mkdir(parents=True, exist_ok=True)
    p = bin_dir / "bwrap"
    p.write_text("#!/bin/sh\n" + body + "\n", encoding="utf-8")
    p.chmod(p.stat().st_mode | stat.S_IXUSR | stat.S_IXGRP | stat.S_IXOTH)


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


def test_math_python_falls_back_when_bwrap_cannot_create_namespace(tmp_path, monkeypatch, pf_pkg):
    """When bwrap is installed but blocked by AppArmor/seccomp, math_python falls back cleanly."""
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

    assert result["ok"] is True, result
    assert result["sandbox"] == "subprocess"
    assert "answer=42" in result["stdout"]
    assert "No permissions" not in result["stderr"]


# --- OS confinement for lake build / audit / lake serve (no Lean required) -----------------------------------------


def _write_exe(bin_dir, name: str, body: str) -> None:
    bin_dir.mkdir(parents=True, exist_ok=True)
    p = bin_dir / name
    p.write_text("#!/bin/sh\n" + body + "\n", encoding="utf-8")
    p.chmod(p.stat().st_mode | stat.S_IXUSR | stat.S_IXGRP | stat.S_IXOTH)


def _isolated_path(monkeypatch, tmp_path, fake_bin) -> None:
    # ``run_bash`` prepends $HOME/.elan/bin; a temp HOME keeps a host toolchain from shadowing the fakes.
    monkeypatch.setenv("HOME", str(tmp_path / "home"))
    monkeypatch.setenv("PATH", f"{fake_bin}{os.pathsep}/usr/bin{os.pathsep}/bin")
    monkeypatch.delenv("PROOF_FINDER_ALLOW_UNSANDBOXED_BUILD", raising=False)


def _fake_toolchain(tmp_path):
    """``lean --print-prefix`` -> a fake sysroot whose ``lake`` only records that it ran (it must not when confined
    launches fail closed)."""
    sysroot = tmp_path / "sysroot"
    marker = tmp_path / "lake-ran"
    _write_exe(sysroot / "bin", "lean", "exit 0")
    _write_exe(sysroot / "bin", "lake", f'echo "$@" > "{marker}"\necho lake-ran')
    return sysroot, marker


def _runner(runner_mod, tmp_path):
    return runner_mod.LeanRunner(runner_mod.RunnerConfig(mode="local", workspaces_root=str(tmp_path / "ws")))


def _landlock_works(runner_mod) -> bool:
    import platform
    import subprocess

    if platform.system() != "Linux":
        return False
    proc = subprocess.run(
        ["python3", "-I", "-c", runner_mod._LANDLOCK_LAUNCHER_PY, "1", "/dev/null", "--", "/bin/true"],
        capture_output=True,
    )
    return proc.returncode == 0


def test_build_sandbox_prefers_working_bwrap(tmp_path, monkeypatch, pf_pkg):
    import platform

    runner_mod = importlib.import_module(f"{pf_pkg}.runner")
    fake_bin = tmp_path / "bin"
    _write_fake_bwrap(fake_bin, "exit 0")
    _isolated_path(monkeypatch, tmp_path, fake_bin)
    probe = _runner(runner_mod, tmp_path).probe_build_sandbox()
    assert (probe["backend"], probe["error"]) == ("bwrap", "")  # existing keys unchanged
    assert probe["network_confined"] is True and probe["host_ipc_confined"] is True, probe
    assert probe["descendants_reaped"] is True and probe["landlock_abi"] is None, probe
    # bwrap now loads the same seccomp filter as the Landlock launcher (``--seccomp``), so ``socket(2)`` is denied
    # there too and host pathname sockets outside the tmpfs masks are unreachable.
    assert probe["seccomp"] == platform.machine() and probe["signal_scoped"] is True, probe


def test_bwrap_loads_seccomp_filter_and_reexposes_masked_path_dirs(tmp_path, monkeypatch, pf_pkg):
    """B2 + NixOS: the selection probe and the confined run both pass ``--seccomp 8`` with fd 8 open on the BPF
    program (the same deny list as the Landlock launcher, never stored in a sandbox-writable directory), and a ``PATH``
    directory hidden by a tmpfs mask (``/run/current-system/sw/bin``, ``/run/wrappers/bin`` on NixOS) is re-exposed
    read-only after the masks, so ``rm``/``rmdir`` stay reachable inside the cleanup sandbox."""
    import shutil
    import struct
    import tempfile

    runner_mod = importlib.import_module(f"{pf_pkg}.runner")
    fake_bin = tmp_path / "bin"
    log = tmp_path / "bwrap-calls"
    bpf_copy = tmp_path / "bpf-fd8"
    _write_fake_bwrap(
        fake_bin,
        f'{{ echo ---pf-call---; printf "%s\\n" "$@"; }} >> "{log}"\n'
        f'case " $* " in *" --seccomp 8 "*) cat <&8 > "{bpf_copy}" || exit 3 ;; esac\nexit 0',
    )
    _isolated_path(monkeypatch, tmp_path, fake_bin)
    masked_bin = os.path.realpath(tempfile.mkdtemp(prefix="pf-nix-bin-", dir="/tmp"))  # beneath the /tmp mask
    run_bin = None
    run_user = f"/run/user/{os.getuid()}"
    if os.path.isdir(run_user) and os.access(run_user, os.W_OK):
        run_bin = tempfile.mkdtemp(prefix="pf-nix-bin-", dir=run_user)  # beneath the /run mask, like NixOS
    path_dirs = [str(fake_bin), masked_bin] + ([run_bin] if run_bin else []) + ["/usr/bin", "/bin", "/tmp"]
    monkeypatch.setenv("PATH", os.pathsep.join(path_dirs))
    ws = tmp_path / "ws"
    (ws / ".lake" / "build").mkdir(parents=True)
    r = _runner(runner_mod, tmp_path)
    script = runner_mod.sandbox_shell_prelude() + (
        "pf_sandbox_select || exit 9\n"
        'ws="$(cd "$1" && pwd -P)"\n'
        'PF_RW=("$ws/.lake/build" /dev/null)\n'
        "pf_sandbox_run /bin/echo ok\n"
    )
    try:
        rc, out, err = r.run_bash(script, args=[str(ws)], timeout=30)
    finally:
        shutil.rmtree(masked_bin, ignore_errors=True)
        if run_bin:
            shutil.rmtree(run_bin, ignore_errors=True)
    assert rc == 0, (out, err)
    probe, run = _bwrap_calls(log)
    for args in (probe, run):
        assert ("--seccomp", "8") in list(zip(args, args[1:])), args
    # fd 8 carried a real classic-BPF program: whole 8-byte instructions, first one loads the arch word (offset 4).
    raw = bpf_copy.read_bytes()
    assert raw and len(raw) % 8 == 0, raw
    assert struct.unpack("=HBBI", raw[:8]) == (0x20, 0, 0, 4), raw[:8]
    pairs = list(zip(run, run[1:]))
    i_mask = pairs.index(("--tmpfs", "/tmp"))
    assert pairs.index(("--ro-bind", masked_bin)) > i_mask, run
    if run_bin:
        assert pairs.index(("--ro-bind", run_bin)) > pairs.index(("--tmpfs", "/run")), run
    # A mask itself on PATH is never re-exposed wholesale (that would undo it).
    assert ("--ro-bind", "/tmp") not in pairs, run


def test_bwrap_reexposes_symlinked_path_dir_at_its_realpath(tmp_path, monkeypatch, pf_pkg):
    """Review r9 compat #6: a ``PATH`` entry that is itself outside every mask but RESOLVES beneath one (``/foo/bin ->
    /tmp/real/bin``) is re-exposed at its realpath (``--ro-bind "$prd" "$prd"``); binding it at the symlink path would
    make bwrap follow the host symlink into the empty tmpfs mask."""
    runner_mod = importlib.import_module(f"{pf_pkg}.runner")
    if any(str(tmp_path.resolve()).startswith(m + "/") for m in ("/tmp", "/run", "/var/run")):
        pytest.skip("tmp_path lies beneath a bwrap mask; the symlink itself would be masked")
    fake_bin = tmp_path / "bin"
    log = tmp_path / "bwrap-calls"
    _write_fake_bwrap(fake_bin, f'{{ echo ---pf-call---; printf "%s\\n" "$@"; }} >> "{log}"\nexit 0')
    _isolated_path(monkeypatch, tmp_path, fake_bin)
    xdg = (tmp_path / "xdg-runtime").resolve()  # masked: an XDG_RUNTIME_DIR outside /run holding nothing we need
    real_bin = xdg / "real" / "bin"
    real_bin.mkdir(parents=True)
    link_bin = tmp_path / "link-bin"
    link_bin.symlink_to(real_bin)
    monkeypatch.setenv("XDG_RUNTIME_DIR", str(xdg))
    monkeypatch.setenv("PATH", os.pathsep.join([str(fake_bin), str(link_bin), "/usr/bin", "/bin"]))
    ws = tmp_path / "ws"
    (ws / ".lake" / "build").mkdir(parents=True)
    r = _runner(runner_mod, tmp_path)
    script = runner_mod.sandbox_shell_prelude() + (
        "pf_sandbox_select || exit 9\n"
        'ws="$(cd "$1" && pwd -P)"\n'
        'PF_RW=("$ws/.lake/build" /dev/null)\n'
        "pf_sandbox_run /bin/echo ok\n"
    )
    rc, out, err = r.run_bash(script, args=[str(ws)], timeout=30)
    assert rc == 0, (out, err)
    run = _bwrap_calls(log)[-1]
    pairs = list(zip(run, run[1:]))
    assert pairs.index(("--tmpfs", str(xdg))) < pairs.index(("--ro-bind", str(real_bin))), run
    assert run[run.index(str(real_bin)) + 1] == str(real_bin), run  # bound "$prd" "$prd"
    assert str(link_bin) not in run, run  # never the symlink path


def test_landlock_guard_denies_prlimit64_on_supervisor(pf_pkg):
    """Supervisor guard (review r9 nit): ``prlimit64`` aimed at the supervisor's pid gets EPERM in the Landlock
    filter (x86_64: 302, generic table: 261, checked against the uapi headers); on any other pid it is allowed."""
    import platform
    import struct
    import subprocess
    import sys

    runner_mod = importlib.import_module(f"{pf_pkg}.runner")
    machine = platform.machine()
    if machine not in ("x86_64", "aarch64", "arm64", "riscv64"):
        pytest.skip("no verified seccomp table for this architecture")
    nr = 302 if machine == "x86_64" else 261
    code = runner_mod._SECCOMP_PY + (
        "import sys\nsys.stdout.buffer.write(seccomp_program(os.uname().machine, lock_pgroup=True, guard_pid=4242))\n"
    )
    proc = subprocess.run([sys.executable, "-I", "-c", code], capture_output=True, timeout=30)
    assert proc.returncode == 0, proc.stderr
    prog = [struct.unpack("=HBBI", proc.stdout[i : i + 8]) for i in range(0, len(proc.stdout), 8)]
    arch = _seccomp_arch_table(runner_mod)[machine]

    def run(sys_nr: int, arg0: int) -> int:  # tiny classic-BPF interpreter (LD|W|ABS, JEQ|K, JGE|K, RET|K)
        data = {0: sys_nr, 4: arch, 16: arg0 & 0xFFFFFFFF, 24: 0}
        pc, acc = 0, 0
        while True:
            code_, jt, jf, k = prog[pc]
            if code_ == 0x20:
                acc, pc = data[k], pc + 1
            elif code_ == 0x15:
                pc += 1 + (jt if acc == k else jf)
            elif code_ == 0x35:
                pc += 1 + (jt if acc >= k else jf)
            elif code_ == 0x06:
                return k
            else:
                raise AssertionError(code_)

    deny, allow = 0x00050001, 0x7FFF0000
    assert run(nr, 4242) == deny
    assert run(nr, 0) == allow and run(nr, 1234) == allow
    assert run(62 if machine == "x86_64" else 129, 4242) == deny  # kill(supervisor) still denied


def _seccomp_arch_table(runner_mod) -> dict[str, int]:
    ns: dict = {}
    exec(runner_mod._SECCOMP_PY, ns)  # noqa: S102 -- the module's own constant program text
    return {m: t["arch"] for m, t in ns["SECCOMP_TABLES"].items()}


def test_seccomp_program_shared_with_bwrap_matches_landlock_deny_list(pf_pkg):
    """The bwrap filter and the Landlock filter are produced by ONE builder: every syscall the Landlock launcher
    denies for host-IPC reasons is denied in the bwrap program too (checked on the assembled bytecode)."""
    import platform
    import struct
    import subprocess
    import sys

    runner_mod = importlib.import_module(f"{pf_pkg}.runner")
    machine = platform.machine()
    if machine not in ("x86_64", "aarch64", "arm64", "riscv64"):
        pytest.skip("no verified seccomp table for this architecture")
    proc = subprocess.run(
        [sys.executable, "-I", "-c", runner_mod._SECCOMP_GEN_PY, "/dev/stdout"], capture_output=True, timeout=30
    )
    assert proc.returncode == 0, proc.stderr
    insns = [struct.unpack("=HBBI", proc.stdout[i : i + 8]) for i in range(0, len(proc.stdout), 8)]
    denied = {k for c, _jt, _jf, k in insns if c == 0x15}
    socket_nr, ptrace_nr = (41, 101) if machine == "x86_64" else (198, 117)
    assert {socket_nr, ptrace_nr} <= denied, insns
    assert insns[-1] == (0x06, 0, 0, 0x00050001) and (0x06, 0, 0, 0x7FFF0000) in insns, insns


def _bpf_run(prog, data: dict[int, int]) -> int:
    """Tiny classic-BPF interpreter (LD|W|ABS, JEQ|K, JGE|K, RET|K) over ``(code, jt, jf, k)`` tuples; every jump
    must stay inside the program."""
    pc, acc = 0, 0
    while True:
        assert 0 <= pc < len(prog), pc
        code_, jt, jf, k = prog[pc]
        if code_ == 0x20:
            acc, pc = data.get(k, 0), pc + 1
        elif code_ == 0x15:
            pc += 1 + (jt if acc == k else jf)
        elif code_ == 0x35:
            pc += 1 + (jt if acc >= k else jf)
        elif code_ == 0x06:
            return k
        else:
            raise AssertionError(code_)


def test_seccomp_program_denies_terminal_injection_ioctls_on_every_arch(pf_pkg):
    """C1 belt and braces (review r10): EVERY seccomp program -- bwrap's (no guard) and the Landlock launcher's
    (process-group lock + supervisor guard) -- denies ``ioctl`` ``TIOCSTI`` (0x5412) and ``TIOCLINUX`` (0x541C) with
    EPERM on every supported architecture, while ordinary terminal ioctls (``TCGETS``) stay allowed. Every jump is
    forward, lands inside the program and fits in the 8-bit offset; the last instruction is the shared DENY."""
    import struct

    runner_mod = importlib.import_module(f"{pf_pkg}.runner")
    ns: dict = {}
    exec(runner_mod._SECCOMP_PY, ns)  # noqa: S102 -- the module's own constant program text
    deny, allow = 0x00050001, 0x7FFF0000
    TIOCSTI, TIOCLINUX, TCGETS, FIOSETOWN = 0x5412, 0x541C, 0x5401, 0x8901
    assert set(ns["SECCOMP_TABLES"]) >= {"x86_64", "aarch64", "riscv64"}
    for machine, t in ns["SECCOMP_TABLES"].items():
        assert t["ioctl"] == (16 if machine == "x86_64" else 29), machine  # <asm/unistd_64.h>, asm-generic
        for kwargs in ({}, {"lock_pgroup": True, "guard_pid": 4242}):
            raw = ns["seccomp_program"](machine, **kwargs)
            assert raw and len(raw) % 8 == 0
            prog = [struct.unpack("=HBBI", raw[i : i + 8]) for i in range(0, len(raw), 8)]
            assert len(prog) <= 255, (machine, kwargs, len(prog))
            for i, (code_, jt, jf, _k) in enumerate(prog):
                if code_ in (0x15, 0x35):
                    assert i + 1 + max(jt, jf) < len(prog), (machine, kwargs, i)
            assert prog[-1] == (0x06, 0, 0, deny), (machine, kwargs)

            def run(nr: int, arg1: int) -> int:
                return _bpf_run(prog, {0: nr, 4: t["arch"], 16: 1, 24: arg1})

            assert run(t["ioctl"], TIOCSTI) == deny, (machine, kwargs)
            assert run(t["ioctl"], TIOCLINUX) == deny, (machine, kwargs)
            assert run(t["ioctl"], TCGETS) == allow, (machine, kwargs)
            # The SIGIO-owner commands stay a Landlock-guard-only denial (bwrap's PID namespace confines signals).
            assert run(t["ioctl"], FIOSETOWN) == (deny if kwargs else allow), (machine, kwargs)
            assert run(t["fcntl"], 1) == allow, (machine, kwargs)  # F_GETFD


@pytest.mark.parametrize("fake_abi", [1, 2])
def test_landlock_launcher_fails_closed_below_abi_3(pf_pkg, fake_abi):
    """C2 (review r10): Landlock ABI 1-2 (Linux 5.13-6.1) cannot restrict ``truncate(2)``/``O_TRUNC``
    (``LANDLOCK_ACCESS_FS_TRUNCATE`` is ABI 3), so the launcher must refuse (exit 126, diagnostic naming the ABI)
    instead of running the command. The kernel's ABI answer is simulated by wrapping ``libc.syscall``."""
    import platform
    import subprocess
    import sys

    runner_mod = importlib.import_module(f"{pf_pkg}.runner")
    if platform.system() != "Linux" or _seccomp_arch_table(runner_mod).get(platform.machine()) is None:
        pytest.skip("Landlock launcher needs Linux on an architecture with a verified seccomp table")
    shim = (
        "import ctypes as _c\n"
        "_RealCDLL = _c.CDLL\n"
        "class _AbiShim:\n"
        "    def __init__(self, *a, **k):\n"
        "        self._lib = _RealCDLL(*a, **k)\n"
        "        self._lib.syscall.restype = _c.c_long\n"
        "        def syscall(*args):\n"
        "            if len(args) == 4 and getattr(args[0], 'value', None) == 444 and args[3].value == 1:\n"
        f"                return {fake_abi}  # landlock_create_ruleset(NULL, 0, LANDLOCK_CREATE_RULESET_VERSION)\n"
        "            return self._lib.syscall(*args)\n"
        "        self.syscall = syscall\n"
        "    def __getattr__(self, name):\n"
        "        return getattr(self._lib, name)\n"
        "_c.CDLL = _AbiShim\n"
    )
    marker_code = "import sys; sys.stdout.write('command-ran')"
    proc = subprocess.run(
        [sys.executable, "-I", "-c", shim + runner_mod._LANDLOCK_LAUNCHER_PY, "1", "/dev/null", "--",
         sys.executable, "-I", "-c", marker_code],
        capture_output=True, text=True, timeout=60,
    )
    assert "command-ran" not in proc.stdout, (proc.returncode, proc.stdout, proc.stderr)
    assert proc.returncode == 126, (proc.returncode, proc.stderr)
    assert f"Landlock ABI {fake_abi} lacks file-truncation restriction" in proc.stderr, proc.stderr
    assert "ABI >= 3" in proc.stderr, proc.stderr


@pytest.mark.parametrize(
    "info, accepted",
    [
        ("abi=6 seccomp=x86_64 subreaper=1 pgroup=1", True),
        ("abi=6 seccomp=x86_64 subreaper=1", False),
        ("abi=6 seccomp= subreaper=1 pgroup=1", False),
        ("abi=6 subreaper=1 pgroup=1", False),
        ("abi=6 seccomp=x86_64 subreaper=0 pgroup=1", False),
        ("abi=6 seccomp=x86_64 subreaper=1 pgroup=10", False),
        ("", False),
    ],
)
def test_landlock_selected_only_when_launcher_reports_full_confinement(tmp_path, monkeypatch, pf_pkg, info, accepted):
    """Review r10 nit 1: ``pf_sandbox_select`` accepts ``PF_SANDBOX=landlock`` only when the launcher's info line
    reports a seccomp table, ``subreaper=1`` and ``pgroup=1`` (what ``_sandbox_metadata`` requires for
    ``host_ipc_confined``); otherwise Landlock counts as unavailable and selection fails closed. A fake ``python3``
    stands in for the launcher, so this runs on any host."""
    runner_mod = importlib.import_module(f"{pf_pkg}.runner")
    fake_bin = tmp_path / "bin"
    _write_fake_bwrap(fake_bin, 'echo "bwrap: No permissions to create new namespace" >&2\nexit 1')
    _write_exe(fake_bin, "uname", 'case "$1" in -m) echo x86_64 ;; *) echo Linux ;; esac')
    _write_exe(
        fake_bin,
        "python3",
        '[ "$PF_LANDLOCK_INFO" = 1 ] || { echo "fake python3: no seccomp generator" >&2; exit 1; }\n'
        + (f'echo "pf-landlock-info: {info}" >&2\n' if info else "")
        + "exit 0",
    )
    _isolated_path(monkeypatch, tmp_path, fake_bin)
    monkeypatch.delenv("PROOF_FINDER_ALLOW_BEST_EFFORT_SANDBOX", raising=False)
    probe = _runner(runner_mod, tmp_path).probe_build_sandbox()
    if accepted:
        assert probe["backend"] == "landlock" and probe["host_ipc_confined"] is True, probe
    else:
        assert probe["backend"] == "" and probe["available"] is False, probe
        assert "landlock: launcher did not report seccomp, subreaper=1 and pgroup=1" in probe["error"], probe


_TTY_OUTER_PY = r"""
import os, subprocess, sys
tty_name, mode, launcher, inner = sys.argv[1:5]
os.close(os.open(tty_name, os.O_RDWR))  # session leader without a terminal: opening it makes it our controlling tty
try:
    os.close(os.open("/dev/tty", os.O_RDONLY))
    print("outer-ctty=1", flush=True)
except OSError as exc:
    print("outer-ctty=0 errno=%d" % exc.errno, flush=True)
cmd = [sys.executable, "-I", "-c", launcher, "1", "/dev/null", "--", sys.executable, "-I", "-c", inner]
if mode == "session-leader":
    os.execv(cmd[0], cmd)  # the launcher itself leads the terminal's session: setsid fails, TIOCNOTTY must detach
kwargs = {"process_group": 0} if mode == "group-leader" else {}
print("launcher-rc=%d" % subprocess.call(cmd, **kwargs), flush=True)
"""

_TTY_INNER_PY = r"""
import errno, fcntl, os, sys
print("inner-isatty=%d" % os.isatty(1))
try:
    os.close(os.open("/dev/tty", os.O_RDONLY))
    print("inner-tty=open")
except OSError as exc:
    print("inner-tty=%s" % errno.errorcode.get(exc.errno, exc.errno))
for name, req, arg in (("TIOCSTI", 0x5412, b"x"), ("TIOCLINUX", 0x541C, b"\x00")):
    try:
        fcntl.ioctl(sys.stdout.fileno(), req, arg)
        print("%s=ok" % name)
    except OSError as exc:
        print("%s=%s" % (name, errno.errorcode.get(exc.errno, exc.errno)))
sys.stdout.flush()
"""


@pytest.mark.parametrize("mode", ["child", "group-leader", "session-leader"])
def test_landlock_command_cannot_reach_callers_controlling_terminal(pf_pkg, mode):
    """C1 (review r10): a gate started from a terminal must not hand that terminal to confined code. The launcher
    runs with a pty as its controlling terminal (``/dev/tty`` opens before confinement) -- as a plain child, as a
    process-group leader (``setsid`` fails: ``TIOCNOTTY`` path), and as the terminal's session leader itself. Inside
    the confined command ``/dev/tty`` fails with ENXIO (no controlling terminal), and ``TIOCSTI``/``TIOCLINUX`` on the
    inherited terminal fd (still a tty) get EPERM from the seccomp filter."""
    import errno
    import pty
    import select
    import subprocess
    import sys
    import time

    runner_mod = importlib.import_module(f"{pf_pkg}.runner")
    if not _landlock_works(runner_mod):
        pytest.skip("host kernel/Python has no usable Landlock")
    master, slave = pty.openpty()
    try:
        proc = subprocess.Popen(
            [sys.executable, "-I", "-c", _TTY_OUTER_PY, os.ttyname(slave), mode, runner_mod._LANDLOCK_LAUNCHER_PY,
             _TTY_INNER_PY],
            stdin=slave, stdout=slave, stderr=slave, start_new_session=True, close_fds=True,
        )
    finally:
        os.close(slave)
    chunks: list[bytes] = []
    deadline = time.monotonic() + 60
    try:
        while time.monotonic() < deadline:
            ready, _, _ = select.select([master], [], [], 0.5)
            if not ready:
                if proc.poll() is not None:
                    break
                continue
            try:
                data = os.read(master, 4096)
            except OSError as exc:  # EIO: every slave fd is closed
                if exc.errno != errno.EIO:
                    raise
                break
            if not data:
                break
            chunks.append(data)
        rc = proc.wait(timeout=30)
    finally:
        if proc.poll() is None:
            proc.kill()
            proc.wait()
        os.close(master)
    out = b"".join(chunks).decode(errors="replace").replace("\r", "")
    lines = set(out.splitlines())
    assert "outer-ctty=1" in lines, out  # the test is meaningful: the launcher's caller HAS a controlling tty
    if mode == "session-leader":
        assert rc == 0, (rc, out)
    else:
        assert rc == 0 and "launcher-rc=0" in lines, (rc, out)
    assert "inner-isatty=1" in lines, out  # the confined command still holds the terminal as an fd
    assert "inner-tty=ENXIO" in lines, out
    assert "TIOCSTI=EPERM" in lines and "TIOCLINUX=EPERM" in lines, out


def test_build_sandbox_bwrap_reexposes_tmp_workspace_before_writable_binds(tmp_path, monkeypatch, pf_pkg):
    """When a workspace lives under ``/tmp`` (e.g. pytest ``tmp_path``), ``--tmpfs /tmp`` would hide it unless
    bwrap re-binds ``$ws`` read-only before applying the narrower writable ``.lake/build`` bind and read-only
    ``Challenge.olean`` bind."""
    runner_mod = importlib.import_module(f"{pf_pkg}.runner")
    fake_bin = tmp_path / "bin"
    log = tmp_path / "bwrap-args"
    _write_fake_bwrap(fake_bin, f'printf "%s\\n" "$@" > "{log}"\nexit 0')
    _isolated_path(monkeypatch, tmp_path, fake_bin)
    import shutil
    import tempfile

    ws_tmp = os.path.realpath(tempfile.mkdtemp(prefix="pf-bwrap-ws-test-", dir="/tmp"))
    os.makedirs(f"{ws_tmp}/.lake/build")
    ch_file = tmp_path / "Challenge.olean"
    ch_file.write_bytes(b"x")
    r = _runner(runner_mod, tmp_path)
    script = runner_mod.sandbox_shell_prelude() + (
        "pf_sandbox_select || exit 9\n"
        f'ws="{ws_tmp}"\n'
        f'PF_RW=("{ws_tmp}/.lake/build" /dev/null)\n'
        f'PF_RO_FILES=("{ch_file}")\n'
        "pf_sandbox_run /bin/echo ok\n"
    )
    try:
        rc, out, err = r.run_bash(script, timeout=30)
    finally:
        shutil.rmtree(ws_tmp, ignore_errors=True)
    assert rc == 0, (out, err)
    args = log.read_text().splitlines()
    # Order matters in bwrap: --tmpfs /tmp -> --ro-bind $ws $ws -> --bind $ws/.lake/build -> --ro-bind Challenge.olean
    pairs = [(args[i], args[i + 1]) for i in range(len(args) - 1)]
    i_tmpfs = pairs.index(("--tmpfs", "/tmp"))
    i_ws_ro = pairs.index(("--ro-bind", ws_tmp))
    i_build_rw = pairs.index(("--bind", f"{ws_tmp}/.lake/build"))
    i_ch_ro = pairs.index(("--ro-bind", str(ch_file)))
    assert i_tmpfs < i_ws_ro < i_build_rw < i_ch_ro, args


def test_build_sandbox_uses_landlock_when_bwrap_is_blocked(tmp_path, monkeypatch, pf_pkg):
    runner_mod = importlib.import_module(f"{pf_pkg}.runner")
    if not _landlock_works(runner_mod):
        pytest.skip("host kernel/Python has no usable Landlock")
    fake_bin = tmp_path / "bin"
    _write_fake_bwrap(fake_bin, 'echo "bwrap: No permissions to create new namespace" >&2\nexit 1')
    _isolated_path(monkeypatch, tmp_path, fake_bin)
    r = _runner(runner_mod, tmp_path)
    assert r.probe_build_sandbox()["backend"] == "landlock"
    # Real confinement: writable only beneath the listed directory and /dev/null; everything else read-only.
    rw = tmp_path / "rw"
    rw.mkdir()
    outside = tmp_path / "outside.txt"
    script = runner_mod.sandbox_shell_prelude() + (
        'pf_sandbox_select || exit 9\n'
        'PF_RW=("$1" /dev/null)\n'
        'pf_sandbox_run /bin/sh -c \'echo ok > "$1/in.txt"; echo x > /dev/null && echo devnull-ok; '
        'echo bad > "$2" 2>/dev/null || echo outside-denied\' _ "$1" "$2"\n'
    )
    rc, out, err = r.run_bash(script, args=[str(rw), str(outside)], timeout=60)
    assert rc == 0, (out, err)
    assert (rw / "in.txt").read_text() == "ok\n"
    assert "devnull-ok" in out and "outside-denied" in out, out
    assert not outside.exists()


def test_build_sandbox_uses_sandbox_exec_on_darwin(tmp_path, monkeypatch, pf_pkg):
    runner_mod = importlib.import_module(f"{pf_pkg}.runner")
    fake_bin = tmp_path / "bin"
    log = tmp_path / "seatbelt-args"
    _write_fake_bwrap(fake_bin, "exit 1")
    _write_exe(fake_bin, "uname", "echo Darwin")
    _write_exe(fake_bin, "sandbox-exec", f'printf "%s\\n" "$@" >> "{log}"\nexit 0')
    _isolated_path(monkeypatch, tmp_path, fake_bin)
    # sandbox-exec is best effort (host_ipc_confined False): selected only on explicit operator opt-in.
    monkeypatch.setenv("PROOF_FINDER_ALLOW_BEST_EFFORT_SANDBOX", "1")
    r = _runner(runner_mod, tmp_path)
    assert r.probe_build_sandbox()["backend"] == "sandbox-exec"
    script = runner_mod.sandbox_shell_prelude() + (
        'pf_sandbox_select || exit 9\nPF_RW=("$1" /dev/null)\npf_sandbox_run /bin/echo hi\n'
    )
    (tmp_path / "w").mkdir()
    rc, out, err = r.run_bash(script, args=[str(tmp_path / "w")], timeout=30)
    assert rc == 0, (out, err)
    args = log.read_text().splitlines()
    last_p = len(args) - 1 - args[::-1].index("-p")  # the confined run (earlier entries are selection probes)
    profile = args[last_p + 1]
    assert "(deny network*)" in profile and "(deny file-write*)" in profile, args
    # Host IPC that makes launchd start unconfined processes: AppleEvents and the usual launcher binaries.
    assert "(deny appleevent-send)" in profile, profile
    assert (
        '(deny process-exec (literal "/bin/launchctl") (literal "/usr/bin/osascript") (literal "/usr/bin/open"))'
        in profile
    ), profile
    assert '(allow file-write* (literal "/dev/null") (subpath (param "PF_RW0")))' in profile, args
    # LaunchServices (``LSOpenCFURLRef`` on a ``.command`` file) is denied as defence in depth.
    assert "(deny lsopen)" in profile, profile
    # Nothing copied into a writable directory (``cp /bin/launchctl $TMPDIR/l``) may be executed from there.
    assert '(deny process-exec (subpath (param "PF_RW0")))' in profile, profile
    assert f"PF_RW0={tmp_path / 'w'}" in args and args[-2:] == ["/bin/echo", "hi"], args
    probe = r.probe_build_sandbox()
    # macOS is honest about its boundary: no host-IPC confinement, no descendant reaping, no signal scoping.
    assert probe["host_ipc_confined"] is False and probe["descendants_reaped"] is False, probe
    assert probe["signal_scoped"] is False, probe


def _best_effort_host(tmp_path, monkeypatch, kind: str):
    """A host where ONLY a best-effort backend works: ``darwin`` (sandbox-exec) or ``bwrap-noseccomp`` (bwrap that
    rejects ``--seccomp`` on Linux, Landlock unavailable). Returns ``(fake_bin, marker, seatbelt_log)``."""
    sysroot, marker = _fake_toolchain(tmp_path)
    fake_bin = tmp_path / "bin"
    log = tmp_path / "seatbelt-args"
    if kind == "darwin":
        _write_fake_bwrap(fake_bin, "exit 1")
        _write_exe(fake_bin, "uname", "echo Darwin")
        _write_exe(fake_bin, "sandbox-exec", f'printf "%s\\n" "$@" >> "{log}"\n[ "$1" = -p ] && exit 0\n'
                   'while [ "$#" -gt 0 ]; do case "$1" in -D) shift 2 ;; -p) shift 2; break ;; *) break ;; esac; done\n'
                   'exec "$@"')
    else:
        # bwrap works but its seccomp filter cannot be loaded; it runs the command itself otherwise.
        _write_fake_bwrap(
            fake_bin,
            'case " $* " in *" --seccomp "*) echo "bwrap: Unknown option --seccomp" >&2; exit 1 ;; esac\n'
            'while [ "$#" -gt 0 ] && [ "$1" != -- ]; do shift; done\nshift\nexec "$@"',
        )
        _write_exe(fake_bin, "uname", "echo Linux")
        # Real python3 (the seccomp generator needs it) except for the Landlock launcher, which "fails".
        _write_exe(
            fake_bin, "python3",
            'case "$*" in *SYS_CREATE*) echo "landlock: not supported by this kernel" >&2; exit 1 ;; esac\n'
            'exec /usr/bin/python3 "$@"',
        )
    _write_exe(fake_bin, "lean", f'echo "{sysroot}"')
    _isolated_path(monkeypatch, tmp_path, fake_bin)
    monkeypatch.delenv("PROOF_FINDER_ALLOW_BEST_EFFORT_SANDBOX", raising=False)
    return fake_bin, marker, log


@pytest.mark.parametrize("kind", ["darwin", "bwrap-noseccomp"])
def test_best_effort_backends_fail_closed_by_default(tmp_path, monkeypatch, pf_pkg, kind):
    """B1 (review r9): a backend with ``host_ipc_confined`` False (macOS sandbox-exec, bwrap without its seccomp
    filter) admits an unconfined same-uid escape (LaunchServices / launchd, a reachable docker or LXD socket), so it is
    NOT selected by default: confined runs fail closed (exit 125) naming PROOF_FINDER_ALLOW_BEST_EFFORT_SANDBOX, and
    Lean never runs."""
    if not os.path.exists("/usr/bin/python3"):
        pytest.skip("needs /usr/bin/python3")
    runner_mod = importlib.import_module(f"{pf_pkg}.runner")
    lp = importlib.import_module(f"{pf_pkg}.lean_project")
    _fake_bin, marker, _log = _best_effort_host(tmp_path, monkeypatch, kind)
    r = _runner(runner_mod, tmp_path)
    probe = r.probe_build_sandbox()
    assert probe["backend"] == "" and probe["available"] is False, probe
    assert probe["host_ipc_confined"] is False, probe
    assert "PROOF_FINDER_ALLOW_BEST_EFFORT_SANDBOX" in probe["error"], probe
    assert "host_ipc_confined=False" in probe["error"], probe
    assert ("sandbox-exec" if kind == "darwin" else "bwrap without seccomp") in probe["error"], probe
    ws = tmp_path / "ws-be"
    ws.mkdir()
    (ws / "lake-manifest.json").write_text("{}", encoding="utf-8")
    rc, out, err = lp._run_locked_lake_build(r, str(ws), ["Lemmas.X"], timeout=60)
    assert rc == runner_mod.SANDBOX_FAIL_EXIT, (rc, out, err)
    assert "PROOF_FINDER_ALLOW_BEST_EFFORT_SANDBOX" in err and "best-effort" in err, err
    assert not marker.exists()  # lake never ran
    rc, out, err = lp._run_locked_lean_audit(r, str(ws), "def main : IO Unit := pure ()\n", timeout=60)
    assert rc == runner_mod.SANDBOX_FAIL_EXIT and not marker.exists(), (rc, out, err)


@pytest.mark.parametrize("opt_in", ["PROOF_FINDER_ALLOW_BEST_EFFORT_SANDBOX", "PROOF_FINDER_ALLOW_UNSANDBOXED_BUILD"])
@pytest.mark.parametrize("kind", ["darwin", "bwrap-noseccomp"])
def test_best_effort_backends_selected_with_explicit_opt_in(tmp_path, monkeypatch, pf_pkg, kind, opt_in):
    """With an explicit opt-in the best-effort backend is selected (with a stderr warning naming
    ``host_ipc_confined=False``) and reported honestly. ``PROOF_FINDER_ALLOW_UNSANDBOXED_BUILD=1`` implies it: a
    best-effort sandbox is strictly better than none. The sandbox-exec profile denies LaunchServices (``lsopen``) and
    execution from every writable path."""
    if not os.path.exists("/usr/bin/python3"):
        pytest.skip("needs /usr/bin/python3")
    runner_mod = importlib.import_module(f"{pf_pkg}.runner")
    lp = importlib.import_module(f"{pf_pkg}.lean_project")
    _fake_bin, marker, log = _best_effort_host(tmp_path, monkeypatch, kind)
    monkeypatch.setenv(opt_in, "1")
    r = _runner(runner_mod, tmp_path)
    probe = r.probe_build_sandbox()
    want = "sandbox-exec" if kind == "darwin" else "bwrap"
    assert probe["backend"] == want and probe["available"] is True, probe
    assert probe["host_ipc_confined"] is False and probe["seccomp"] == "", probe
    ws = tmp_path / "ws-be"
    ws.mkdir()
    (ws / "lake-manifest.json").write_text("{}", encoding="utf-8")
    rc, out, err = lp._run_locked_lake_build(r, str(ws), ["Lemmas.X"], timeout=60)
    assert rc == 0 and "lake-ran" in out, (rc, out, err)
    assert "host_ipc_confined=False" in err and "WARNING" in err, err
    assert "WITHOUT OS confinement" not in err, err  # never fell all the way back to ``none``
    if kind == "darwin":
        args = log.read_text().splitlines()
        last_p = len(args) - 1 - args[::-1].index("-p")
        profile = args[last_p + 1]
        assert "(deny lsopen)" in profile, profile
        assert '(deny process-exec (subpath (param "PF_RW0")))' in profile, profile


def test_confined_build_fails_closed_without_backend(tmp_path, monkeypatch, pf_pkg):
    runner_mod = importlib.import_module(f"{pf_pkg}.runner")
    lp = importlib.import_module(f"{pf_pkg}.lean_project")
    sysroot, marker = _fake_toolchain(tmp_path)
    fake_bin = tmp_path / "bin"
    _write_fake_bwrap(fake_bin, 'echo "bwrap: setting up uid map: Permission denied" >&2\nexit 1')
    _write_exe(fake_bin, "python3", 'echo "landlock unavailable" >&2\nexit 1')
    _write_exe(fake_bin, "uname", "echo Linux")
    _write_exe(fake_bin, "lean", f'echo "{sysroot}"')
    _isolated_path(monkeypatch, tmp_path, fake_bin)
    r = _runner(runner_mod, tmp_path)
    probe = r.probe_build_sandbox()
    assert probe["backend"] == ""
    for name in ("bwrap: bwrap: setting up uid map", "landlock: landlock unavailable", "sandbox-exec"):
        assert name in probe["error"], probe
    ws = tmp_path / "ws1"
    ws.mkdir()
    rc, out, err = lp._run_locked_lake_build(r, str(ws), ["Lemmas.X"], timeout=60)
    assert rc == runner_mod.SANDBOX_FAIL_EXIT, (rc, out, err)
    assert "refusing to run untrusted Lean without OS confinement" in err and "PROOF_FINDER_ALLOW_UNSANDBOXED_BUILD" in err
    assert not marker.exists()  # lake never ran
    rc, out, err = lp._run_locked_lean_audit(r, str(ws), "def main : IO Unit := pure ()\n", timeout=60)
    assert rc == runner_mod.SANDBOX_FAIL_EXIT and not marker.exists(), (rc, out, err)
    env = r.probe_environment()
    assert env["build_sandbox"] == "" and "landlock" in env["build_sandbox_error"]
    assert env["bwrap"] is False and "uid map" in env["bwrap_error"]  # existing fields unchanged


def test_confined_build_operator_opt_out_runs_unconfined_with_warning(tmp_path, monkeypatch, pf_pkg):
    runner_mod = importlib.import_module(f"{pf_pkg}.runner")
    lp = importlib.import_module(f"{pf_pkg}.lean_project")
    sysroot, marker = _fake_toolchain(tmp_path)
    fake_bin = tmp_path / "bin"
    _write_fake_bwrap(fake_bin, "exit 1")
    _write_exe(fake_bin, "python3", "exit 1")
    _write_exe(fake_bin, "uname", "echo Linux")
    _write_exe(fake_bin, "lean", f'echo "{sysroot}"')
    _isolated_path(monkeypatch, tmp_path, fake_bin)
    monkeypatch.setenv("PROOF_FINDER_ALLOW_UNSANDBOXED_BUILD", "1")
    r = _runner(runner_mod, tmp_path)
    assert r.probe_build_sandbox()["backend"] == "none"
    ws = tmp_path / "ws2"
    ws.mkdir()
    (ws / "lake-manifest.json").write_text("{}", encoding="utf-8")
    rc, out, err = lp._run_locked_lake_build(r, str(ws), ["Lemmas.X"], timeout=60)
    assert rc == 0 and "lake-ran" in out, (rc, out, err)
    assert marker.read_text().split() == ["build", "Lemmas.X"]
    assert "WARNING: running Lean WITHOUT OS confinement" in err


# --- B1/B2/B3a: namespaces, host-IPC masks, seccomp, descendant reaping ------------------------------------------


def _bwrap_calls(log) -> list[list[str]]:
    calls, cur = [], None
    for line in log.read_text().splitlines():
        if line == "---pf-call---":
            cur = []
            calls.append(cur)
        else:
            cur.append(line)
    return calls


def test_bwrap_probe_and_run_unshare_pid_ipc_uts_net_and_mask_host_ipc(tmp_path, monkeypatch, pf_pkg):
    """B1/B2: both the selection probe and the confined run use a PID/IPC/UTS/net namespace, a new session,
    die-with-parent, and hide /run (session bus, systemd, docker) plus an XDG_RUNTIME_DIR outside /run."""
    runner_mod = importlib.import_module(f"{pf_pkg}.runner")
    fake_bin = tmp_path / "bin"
    log = tmp_path / "bwrap-calls"
    _write_fake_bwrap(fake_bin, f'{{ echo ---pf-call---; printf "%s\\n" "$@"; }} >> "{log}"\nexit 0')
    _isolated_path(monkeypatch, tmp_path, fake_bin)
    xdg = tmp_path / "xdg-runtime"
    xdg.mkdir()
    monkeypatch.setenv("XDG_RUNTIME_DIR", str(xdg))
    ws = tmp_path / "ws"
    (ws / ".lake" / "build").mkdir(parents=True)
    r = _runner(runner_mod, tmp_path)
    script = runner_mod.sandbox_shell_prelude() + (
        "pf_sandbox_select || exit 9\n"
        'ws="$(cd "$1" && pwd -P)"\n'
        'PF_RW=("$ws/.lake/build" /dev/null)\n'
        "pf_sandbox_run /bin/echo ok\n"
    )
    rc, out, err = r.run_bash(script, args=[str(ws)], timeout=30)
    assert rc == 0, (out, err)
    probe, run = _bwrap_calls(log)
    for args in (probe, run):
        for flag in ("--unshare-pid", "--unshare-ipc", "--unshare-uts", "--unshare-net", "--new-session",
                     "--die-with-parent"):
            assert flag in args, (flag, args)
        pairs = list(zip(args, args[1:]))
        assert ("--proc", "/proc") in pairs and ("--tmpfs", "/run") in pairs, args
    pairs = list(zip(run, run[1:]))
    assert ("--tmpfs", os.path.realpath(xdg)) in pairs, run
    if os.path.isdir("/var/run") and not os.path.islink("/var/run"):
        assert ("--tmpfs", "/var/run") in pairs, run
    # Masks come before the writable bind, which must still be there.
    assert pairs.index(("--tmpfs", "/run")) < pairs.index(("--bind", os.path.realpath(ws / ".lake" / "build")))
    # An XDG_RUNTIME_DIR that contains the workspace is never hidden.
    log.unlink()
    monkeypatch.setenv("XDG_RUNTIME_DIR", str(tmp_path))
    rc, out, err = r.run_bash(script, args=[str(ws)], timeout=30)
    assert rc == 0, (out, err)
    run = _bwrap_calls(log)[-1]
    assert ("--tmpfs", os.path.realpath(tmp_path)) not in list(zip(run, run[1:])), run


def test_confined_build_refuses_symlinked_lake_build(tmp_path, monkeypatch, pf_pkg):
    """B1: ``$ws/.lake/build`` must be a real directory inside the workspace before it is made writable."""
    runner_mod = importlib.import_module(f"{pf_pkg}.runner")
    lp = importlib.import_module(f"{pf_pkg}.lean_project")
    sysroot, marker = _fake_toolchain(tmp_path)
    fake_bin = tmp_path / "bin"
    _write_fake_bwrap(fake_bin, "exit 1")
    _write_exe(fake_bin, "python3", "exit 1")
    _write_exe(fake_bin, "uname", "echo Linux")
    _write_exe(fake_bin, "lean", f'echo "{sysroot}"')
    _isolated_path(monkeypatch, tmp_path, fake_bin)
    monkeypatch.setenv("PROOF_FINDER_ALLOW_UNSANDBOXED_BUILD", "1")
    r = _runner(runner_mod, tmp_path)
    ws = tmp_path / "ws3"
    (ws / ".lake").mkdir(parents=True)
    (ws / "lake-manifest.json").write_text("{}", encoding="utf-8")
    outside = tmp_path / "outside-build"
    outside.mkdir()
    (ws / ".lake" / "build").symlink_to(outside)
    rc, out, err = lp._run_locked_lake_build(r, str(ws), ["Lemmas.X"], timeout=60)
    assert rc == runner_mod.SANDBOX_FAIL_EXIT, (rc, out, err)
    assert "is not a real directory inside the workspace" in err, err
    assert not marker.exists()


def test_check_build_dir_refuses_symlinked_lake_before_mkdir(tmp_path, monkeypatch, pf_pkg):
    """Nit #6: a planted ``$ws/.lake`` symlink is refused BEFORE ``mkdir -p "$ws/.lake/build"`` runs, so nothing is
    ever created through it (the target directory stays untouched)."""
    runner_mod = importlib.import_module(f"{pf_pkg}.runner")
    fake_bin = tmp_path / "bin"
    _write_fake_bwrap(fake_bin, "exit 1")
    _isolated_path(monkeypatch, tmp_path, fake_bin)
    ws = tmp_path / "ws-lake-link"
    ws.mkdir()
    victim = tmp_path / "victim-lake"
    victim.mkdir()
    (ws / ".lake").symlink_to(victim)
    r = _runner(runner_mod, tmp_path)
    script = runner_mod.sandbox_shell_prelude() + 'ws="$(cd "$1" && pwd -P)"\npf_check_build_dir\necho "rc=$?"\n'
    rc, out, err = r.run_bash(script, args=[str(ws)], timeout=30)
    assert f"rc={runner_mod.SANDBOX_FAIL_EXIT}" in out, (rc, out, err)
    assert "is not a real directory inside the workspace" in err, err
    assert not (victim / "build").exists(), "mkdir -p followed the planted .lake symlink"
    # A symlinked ``.lake/build`` is refused too and nothing is created through it.
    ws2 = tmp_path / "ws-build-link"
    (ws2 / ".lake").mkdir(parents=True)
    victim2 = tmp_path / "victim-build"
    victim2.mkdir()
    (ws2 / ".lake" / "build").symlink_to(victim2 / "missing")
    rc, out, err = r.run_bash(script, args=[str(ws2)], timeout=30)
    assert f"rc={runner_mod.SANDBOX_FAIL_EXIT}" in out, (rc, out, err)
    assert not (victim2 / "missing").exists()
    # A real workspace still gets its build directory created.
    ws3 = tmp_path / "ws-ok"
    ws3.mkdir()
    rc, out, err = r.run_bash(script, args=[str(ws3)], timeout=30)
    assert "rc=0" in out and (ws3 / ".lake" / "build").is_dir(), (rc, out, err)


def test_sandbox_metadata_reports_signal_scoping(pf_pkg):
    runner_mod = importlib.import_module(f"{pf_pkg}.runner")
    meta = runner_mod._sandbox_metadata
    full = "abi=%d seccomp=x86_64 subreaper=1 pgroup=1"
    assert meta("landlock", full % 6)["signal_scoped"] is True
    assert meta("landlock", full % 5)["signal_scoped"] is False  # no LANDLOCK_SCOPE_SIGNAL before ABI 6
    assert meta("landlock", full % 4)["descendants_reaped"] is True
    assert meta("landlock", "abi=6 seccomp=x86_64 subreaper=1")["descendants_reaped"] is False  # pgroup lock missing
    assert meta("bwrap", "pid-namespace seccomp=x86_64")["signal_scoped"] is True
    assert meta("bwrap", "pid-namespace seccomp=x86_64")["host_ipc_confined"] is True
    assert meta("bwrap", "pid-namespace seccomp=")["host_ipc_confined"] is False  # no filter: pathname sockets
    for backend in ("sandbox-exec", "none", ""):
        m = meta(backend, "")
        assert m["signal_scoped"] is False and m["host_ipc_confined"] is False and m["descendants_reaped"] is False


def _landlock_runner(runner_mod, tmp_path, monkeypatch):
    if not _landlock_works(runner_mod):
        pytest.skip("host kernel/Python has no usable Landlock")
    fake_bin = tmp_path / "bin"
    _write_fake_bwrap(fake_bin, 'echo "bwrap: No permissions to create new namespace" >&2\nexit 1')
    _isolated_path(monkeypatch, tmp_path, fake_bin)
    r = _runner(runner_mod, tmp_path)
    assert r.probe_build_sandbox()["backend"] == "landlock"
    return r


def test_landlock_probe_reports_abi_seccomp_and_reaping(tmp_path, monkeypatch, pf_pkg):
    import platform

    runner_mod = importlib.import_module(f"{pf_pkg}.runner")
    r = _landlock_runner(runner_mod, tmp_path, monkeypatch)
    probe = r.probe_build_sandbox()
    assert probe["error"] == "" and isinstance(probe["landlock_abi"], int) and probe["landlock_abi"] >= 1, probe
    assert probe["seccomp"] == platform.machine(), probe
    assert probe["network_confined"] is True and probe["host_ipc_confined"] is True, probe
    assert probe["descendants_reaped"] is True, probe
    assert probe["signal_scoped"] is (probe["landlock_abi"] >= 6), probe


def test_landlock_seccomp_denies_unix_and_inet_sockets(tmp_path, monkeypatch, pf_pkg):
    """B2: under Landlock, NO socket can be created: pathname AF_UNIX (a live listening socket standing in for
    ``/run/user/$UID/bus`` / ``docker.sock``), AF_INET UDP and TCP, netlink -- all EPERM; socketpair still works."""
    import socket
    import sys

    runner_mod = importlib.import_module(f"{pf_pkg}.runner")
    r = _landlock_runner(runner_mod, tmp_path, monkeypatch)
    import shutil
    import tempfile

    sock_dir = tempfile.mkdtemp(prefix="pfs", dir="/tmp")  # AF_UNIX paths are limited to ~107 bytes
    path = os.path.join(sock_dir, "ipc.sock")
    srv = socket.socket(socket.AF_UNIX, socket.SOCK_STREAM)
    srv.bind(path)
    srv.listen(1)
    srv.settimeout(0.5)
    probe = (
        "import errno, socket, sys\n"
        "def t(name, fam, typ, addr=None):\n"
        "    try:\n"
        "        s = socket.socket(fam, typ)\n"
        "        if addr is not None: s.connect(addr)\n"
        "        print(name, 'OPEN')\n"
        "    except OSError as e:\n"
        "        print(name, errno.errorcode.get(e.errno, e.errno))\n"
        "t('unix', socket.AF_UNIX, socket.SOCK_STREAM, sys.argv[1])\n"
        "t('udp', socket.AF_INET, socket.SOCK_DGRAM)\n"
        "t('tcp', socket.AF_INET, socket.SOCK_STREAM)\n"
        "t('tcp6', socket.AF_INET6, socket.SOCK_STREAM)\n"
        "t('netlink', socket.AF_NETLINK, socket.SOCK_RAW)\n"
        "a, b = socket.socketpair(); a.sendall(b'x'); print('socketpair', b.recv(1).decode())\n"
    )
    script = runner_mod.sandbox_shell_prelude() + (
        "pf_sandbox_select || exit 9\n"
        "PF_RW=(/dev/null)\n"
        'pf_sandbox_run "$1" -I -c "$2" "$3"\n'
    )
    try:
        rc, out, err = r.run_bash(script, args=[sys.executable, probe, path], timeout=60)
        try:
            conn, _ = srv.accept()
            conn.close()
            accepted = True
        except (TimeoutError, OSError):
            accepted = False
    finally:
        srv.close()
        shutil.rmtree(sock_dir, ignore_errors=True)
    assert rc == 0, (out, err)
    res = dict(line.split(" ", 1) for line in out.splitlines() if " " in line)
    for name in ("unix", "udp", "tcp", "tcp6", "netlink"):
        assert res.get(name) == "EPERM", (name, out, err)
    assert res.get("socketpair") == "x", out
    assert not accepted, "the confined process reached the host unix socket"


def test_landlock_supervisor_reaps_double_forked_setsid_daemon(tmp_path, monkeypatch, pf_pkg):
    """B3a: a double-forked ``setsid`` background child of a confined command is killed and reaped before
    ``pf_sandbox_run`` returns, and the command's own exit status is preserved."""
    import time

    runner_mod = importlib.import_module(f"{pf_pkg}.runner")
    r = _landlock_runner(runner_mod, tmp_path, monkeypatch)
    rw = tmp_path / "rw"
    rw.mkdir()
    script = runner_mod.sandbox_shell_prelude() + (
        "pf_sandbox_select || exit 9\n"
        'PF_RW=("$1" /dev/null)\n'
        "pf_sandbox_run /bin/sh -c 'setsid sh -c \"sleep 300 & echo \\$! > $0/daemon.pid; "
        "setsid sleep 300 & echo \\$! > $0/daemon2.pid\" </dev/null >/dev/null 2>&1 & sleep 0.5; exit 7' \"$1\"\n"
        "echo \"rc=$?\"\n"
    )
    t0 = time.monotonic()
    rc, out, err = r.run_bash(script, args=[str(rw)], timeout=60)
    assert rc == 0 and "rc=7" in out, (rc, out, err)
    assert time.monotonic() - t0 < 30
    for name in ("daemon.pid", "daemon2.pid"):
        pid = int((rw / name).read_text().strip())
        alive = True
        try:
            os.kill(pid, 0)
            with open(f"/proc/{pid}/cmdline", "rb") as fh:
                alive = b"sleep" in fh.read()
        except (ProcessLookupError, FileNotFoundError):
            alive = False
        assert not alive, f"{name} ({pid}) survived the confined run"


def _procs_with_token(token: str) -> list[int]:
    found = []
    for d in os.listdir("/proc"):
        if d.isdigit():
            try:
                with open(f"/proc/{d}/cmdline", "rb") as fh:
                    if token.encode() in fh.read():
                        found.append(int(d))
            except OSError:
                pass
    return found


def _kill_token_groups(token: str) -> None:
    import signal
    import time

    for _ in range(200):
        pids = _procs_with_token(token)
        if not pids:
            return
        for pid in pids:
            try:
                with open(f"/proc/{pid}/stat", "rb") as fh:
                    data = fh.read()
                os.killpg(int(data[data.rindex(b")") + 2 :].split()[2]), signal.SIGKILL)
            except (OSError, ValueError, IndexError):
                pass
        time.sleep(0.05)


def test_landlock_locks_process_group_and_reaps_fork_walker(tmp_path, monkeypatch, pf_pkg):
    """B3a fork-walk: after the command's own ``setpgid(0, 0)`` the seccomp filter turns ``setsid`` and ``setpgid`` into
    no-ops returning 0, so every descendant stays in the command's process group (and session); a tight
    ``fork(); _exit()`` walker that outlives the command is then killed with the whole group and reaped within seconds,
    leaving zero survivors."""
    import sys
    import time
    import uuid

    runner_mod = importlib.import_module(f"{pf_pkg}.runner")
    r = _landlock_runner(runner_mod, tmp_path, monkeypatch)
    token = f"pf-walker-{uuid.uuid4().hex}"
    probe = (
        "import os, sys\n"
        "pg0, sid0 = os.getpgid(0), os.getsid(0)\n"
        "def t(name, fn):\n"
        "    try:\n"
        "        fn(); print(name, 'OK')\n"
        "    except OSError as e:\n"
        "        print(name, 'EPERM' if isinstance(e, PermissionError) else e.errno)\n"
        "t('setsid', os.setsid)\n"  # Lean's server asserts setsid() >= 0 for its workers: it must 'succeed'
        "t('setpgid_self', lambda: os.setpgid(0, 0))\n"
        "for name, fn in (('setpgid_child', lambda: os.setpgid(0, 0)), ('setsid_child', os.setsid)):\n"
        "    pid = os.fork()\n"  # a non-leader child: without the filter both calls would move it out
        "    if pid == 0:\n"
        "        try:\n"
        "            fn()\n"
        "        except OSError:\n"
        "            os._exit(2)\n"
        "        os._exit(0 if (os.getpgid(0), os.getsid(0)) == (pg0, sid0) else 1)\n"
        "    print(name, {0: 'STAYED', 1: 'ESCAPED', 2: 'ERROR'}[os.waitpid(pid, 0)[1] >> 8])\n"
        "print('pgid_is_own', pg0 == os.getpid())\n"
        "print('self_stayed', (os.getpgid(0), os.getsid(0)) == (pg0, sid0))\n"
        "sys.stdout.flush()\n"
    )
    walker = (
        "import os, sys, time\n"
        "deadline = time.time() + 25\n"  # bounded even if the sandbox under test fails to reap it
        "for _ in range(3):\n"  # three independent tight walkers
        "    if os.fork() == 0:\n"
        "        while time.time() < deadline:\n"
        "            if os.fork() != 0:\n"
        "                os._exit(0)\n"
        "        os._exit(0)\n"
        "time.sleep(0.3)\n"
        "sys.exit(7)\n"
    )
    script = runner_mod.sandbox_shell_prelude() + (
        "pf_sandbox_select || exit 9\n"
        "PF_RW=(/dev/null)\n"
        'pf_sandbox_run "$1" -I -c "$2"\n'
        'pf_sandbox_run "$1" -I -c "$3" "$4"\n'
        'echo "walker-rc=$?"\n'
    )
    try:
        t0 = time.monotonic()
        rc, out, err = r.run_bash(script, args=[sys.executable, probe, walker, token], timeout=90)
        elapsed = time.monotonic() - t0
        time.sleep(0.5)
        survivors = _procs_with_token(token)
    finally:
        _kill_token_groups(token)
    res = dict(line.split(" ", 1) for line in out.splitlines() if " " in line)
    # setsid/setpgid report success (Lean's language server aborts otherwise) but change nothing: every process stays
    # in the command's process group and session.
    assert res.get("setsid") == "OK" and res.get("setpgid_self") == "OK", (out, err)
    assert res.get("setpgid_child") == "STAYED" and res.get("setsid_child") == "STAYED", (out, err)
    assert res.get("pgid_is_own") == "True" and res.get("self_stayed") == "True", (out, err)
    assert "walker-rc=7" in out, (rc, out, err)  # the command's own status is preserved
    assert survivors == [], f"fork-walker survived the confined run: {survivors}"
    assert elapsed < 15, f"reaping the fork-walker took {elapsed:.1f}s"


def test_landlock_command_cannot_signal_its_supervisor(tmp_path, monkeypatch, pf_pkg):
    """B3a on Landlock ABI < 6 (no ``LANDLOCK_SCOPE_SIGNAL``): the seccomp filter itself refuses every signal aimed
    at the supervisor (its pid, its process group, ``-1``), ``pidfd_send_signal``, and the ``SIGIO`` owner routes
    (``F_SETOWN``/``F_SETOWN_EX``, ``FIOSETOWN``/``SIOCSPGRP``); signalling the command's own group still works."""
    import sys

    runner_mod = importlib.import_module(f"{pf_pkg}.runner")
    r = _landlock_runner(runner_mod, tmp_path, monkeypatch)
    probe = (
        "import ctypes, fcntl, os, signal, socket, sys\n"
        "libc = ctypes.CDLL(None, use_errno=True)\n"
        "sup = os.getppid()\n"
        "def t(name, fn):\n"
        "    try:\n"
        "        fn(); print(name, 'OK')\n"
        "    except OSError as e:\n"
        "        print(name, 'EPERM' if isinstance(e, PermissionError) else e.errno)\n"
        "def raw(nr, *a):\n"
        "    if libc.syscall(ctypes.c_long(nr), *[ctypes.c_long(x) for x in a]) != 0:\n"
        "        raise OSError(ctypes.get_errno(), 'x')\n"
        "x86 = os.uname().machine == 'x86_64'\n"
        "t('kill_sup', lambda: os.kill(sup, 0))\n"
        "t('kill_sup_group', lambda: os.kill(-sup, 0))\n"
        "t('kill_all', lambda: os.kill(-1, 0))\n"
        "t('tgkill_sup', lambda: raw(234 if x86 else 131, sup, sup, 0))\n"
        "t('tkill_sup', lambda: raw(200 if x86 else 130, sup, 0))\n"
        "t('pidfd_send_signal', lambda: raw(424, 0, 0, 0, 0))\n"
        "rd, wr = os.pipe()\n"
        "t('f_setown', lambda: fcntl.fcntl(rd, fcntl.F_SETOWN, sup))\n"
        "a, b = socket.socketpair()\n"
        "t('fiosetown', lambda: fcntl.ioctl(a, 0x8901, sup.to_bytes(4, sys.byteorder)))\n"
        "t('kill_self', lambda: os.kill(os.getpid(), 0))\n"
        "t('kill_own_group', lambda: os.kill(0, 0))\n"
        "t('fcntl_getfl', lambda: fcntl.fcntl(rd, fcntl.F_GETFL))\n"
    )
    script = runner_mod.sandbox_shell_prelude() + (
        "pf_sandbox_select || exit 9\nPF_RW=(/dev/null)\npf_sandbox_run \"$1\" -I -c \"$2\"\n"
    )
    rc, out, err = r.run_bash(script, args=[sys.executable, probe], timeout=60)
    assert rc == 0, (out, err)
    res = dict(line.split(" ", 1) for line in out.splitlines() if " " in line)
    for name in ("kill_sup", "kill_sup_group", "kill_all", "tgkill_sup", "tkill_sup", "pidfd_send_signal",
                 "f_setown", "fiosetown"):
        assert res.get(name) == "EPERM", (name, out, err)
    for name in ("kill_self", "kill_own_group", "fcntl_getfl"):
        assert res.get(name) == "OK", (name, out, err)


def test_confined_cleanup_removes_entries_and_never_follows_symlinked_parents(tmp_path, monkeypatch, pf_pkg):
    """Cleanup of ``.lake/build`` runs confined: it removes the listed files and the directories they leave empty, but
    a parent component swapped for a symlink cannot make it delete anything outside ``.lake/build``."""
    runner_mod = importlib.import_module(f"{pf_pkg}.runner")
    lp = importlib.import_module(f"{pf_pkg}.lean_project")
    r = _landlock_runner(runner_mod, tmp_path, monkeypatch)
    ws = tmp_path / "ws"
    build = ws / ".lake" / "build"
    (build / "stray").mkdir(parents=True)
    (build / "stray" / "Evil.lean").write_text("x", encoding="utf-8")
    outside = tmp_path / "victim"
    outside.mkdir()
    (outside / "Keep.olean").write_text("precious", encoding="utf-8")
    (build / "lib").symlink_to(outside)
    ok = lp._remove_build_paths(
        r, str(ws), "entries", [".lake/build/stray/Evil.lean", ".lake/build/lib/Keep.olean", ".lake/build/stray"]
    )
    assert ok is True
    assert not (build / "stray").exists()  # file removed, then its now-empty directory
    assert (outside / "Keep.olean").read_text(encoding="utf-8") == "precious"
    assert not (build / "lib").is_symlink()  # the planted symlink component itself is removed
    # ``challenge`` mode removes a planted directory too (rm -rf) instead of wedging.
    (build / "lib" / "lean" / "Challenge.olean.x").mkdir(parents=True)
    (build / "lib" / "lean" / "Challenge.olean.x" / "f").write_text("y", encoding="utf-8")
    assert lp._remove_challenge_artifacts(r, str(ws)) is True
    assert not (build / "lib" / "lean" / "Challenge.olean.x").exists()


def test_symlinked_lake_is_refused_before_any_lock_file_is_opened(tmp_path, monkeypatch, pf_pkg):
    """Review r9 nit: a planted ``$ws/.lake`` symlink is refused BEFORE ``.lake/.pf-submit.lock`` (Python) or
    ``.lake/.pf-build.lock`` (``exec 9>`` in the audit, build, gate-private Challenge and ``lake serve`` wrappers) is
    opened, so no lock file is ever created through it in the symlink's target."""
    runner_mod = importlib.import_module(f"{pf_pkg}.runner")
    lp = importlib.import_module(f"{pf_pkg}.lean_project")
    lsp = importlib.import_module(f"{pf_pkg}.lean_lsp")
    sysroot, marker = _fake_toolchain(tmp_path)
    fake_bin = tmp_path / "bin"
    _write_fake_bwrap(fake_bin, "exit 1")
    _write_exe(fake_bin, "python3", "exit 1")
    _write_exe(fake_bin, "uname", "echo Linux")
    _write_exe(fake_bin, "lean", f'echo "{sysroot}"')
    _isolated_path(monkeypatch, tmp_path, fake_bin)
    monkeypatch.setenv("PROOF_FINDER_ALLOW_UNSANDBOXED_BUILD", "1")
    r = _runner(runner_mod, tmp_path)
    ws = tmp_path / "ws-lake-symlink"
    ws.mkdir()
    (ws / "lake-manifest.json").write_text("{}", encoding="utf-8")
    (ws / "Challenge.lean").write_text("theorem t : True := trivial\n", encoding="utf-8")
    victim = tmp_path / "victim-lake"
    victim.mkdir()
    (ws / ".lake").symlink_to(victim)
    with pytest.raises(OSError, match="symlink"):
        lp._WorkspaceLock(str(ws)).__enter__()
    with pytest.raises(OSError, match="symlink"):  # the Python submit lock refuses first where it sees the workspace
        lp._run_locked_lake_build(r, str(ws), ["Lemmas.X"], timeout=60)
    assert sorted(p.name for p in victim.iterdir()) == []
    # Where only the in-process lock is taken (a Windows host driving WSL), each shell wrapper refuses on its own.
    import threading

    monkeypatch.setattr(lp, "_workspace_build_lock", lambda _ws: threading.RLock())
    rc, out, err = lp._run_locked_lake_build(r, str(ws), ["Lemmas.X"], timeout=60)
    assert rc == runner_mod.SANDBOX_FAIL_EXIT, (rc, out, err)
    rc, out, err = lp._run_locked_lean_audit(r, str(ws), "def main : IO Unit := pure ()\n", timeout=60)
    assert rc == runner_mod.SANDBOX_FAIL_EXIT and "symlink" in err, (rc, out, err)
    status, diag, rel, parts = lp._compile_private_challenge(r, str(ws), "0" * 64, timeout=60)
    assert status == "integrity" and rel is None and parts is None, (status, diag)
    script = runner_mod.sandbox_shell_prelude() + lsp.LeanLspSession._SERVE_SCRIPT
    rc, out, err = r.run_bash(script, cwd=str(ws), timeout=60)
    assert rc == runner_mod.SANDBOX_FAIL_EXIT and "symlink" in err, (rc, out, err)
    assert sorted(p.name for p in victim.iterdir()) == [], list(victim.iterdir())
    assert not marker.exists()


def test_private_challenge_exit_codes_never_collide(tmp_path, monkeypatch, pf_pkg):
    """Review r9 nits: a failing ``pf_ensure_manifest`` maps to the setup exit (2), never to 3 (digest mismatch) or 4
    (compile failure), and a Landlock reap failure (``SANDBOX_REAP_FAIL_EXIT``) of the private compile surfaces as an
    ``integrity`` (sandbox) failure, never as ``build_failed``."""
    runner_mod = importlib.import_module(f"{pf_pkg}.runner")
    lp = importlib.import_module(f"{pf_pkg}.lean_project")
    assert runner_mod.SANDBOX_REAP_FAIL_EXIT == 124
    # The launcher's reap-failure exit IS the constant (no duplicated literal).
    assert "os._exit(%d)" % runner_mod.SANDBOX_REAP_FAIL_EXIT in runner_mod.sandbox_shell_prelude()
    assert "__PF_REAP_FAIL__" not in runner_mod.sandbox_shell_prelude()
    body = lp._PRIVATE_CHALLENGE_BODY
    assert "pf_ensure_manifest || exit $?" not in body, body
    sysroot, marker = _fake_toolchain(tmp_path)
    fake_bin = tmp_path / "bin"
    _write_fake_bwrap(fake_bin, "exit 1")
    _write_exe(fake_bin, "python3", "exit 1")
    _write_exe(fake_bin, "uname", "echo Linux")
    _write_exe(fake_bin, "lean", f'echo "{sysroot}"')
    _isolated_path(monkeypatch, tmp_path, fake_bin)
    monkeypatch.setenv("PROOF_FINDER_ALLOW_UNSANDBOXED_BUILD", "1")
    # A Lake that "fails" resolve-deps with exit 3 must not read as a Challenge.lean digest mismatch.
    (sysroot / "bin" / "lake").write_text(f'#!/bin/sh\necho "$@" > "{marker}"\nexit 3\n', encoding="utf-8")
    r = _runner(runner_mod, tmp_path)
    ws = tmp_path / "ws-pch"
    ws.mkdir()
    (ws / "lakefile.toml").write_text('name = "X"\n', encoding="utf-8")
    (ws / "Challenge.lean").write_text("theorem t : True := trivial\n", encoding="utf-8")
    status, diag, _rel, _parts = lp._compile_private_challenge(r, str(ws), "0" * 64, timeout=60)
    assert marker.read_text().split() == ["resolve-deps"]
    assert status == "integrity" and "(exit 2)" in diag and "hash mismatch" not in diag, (status, diag)

    class _Reaped:
        compiles_oleans = True

        def __init__(self) -> None:
            self.calls = 0

        def read_text(self, path):
            return ""

        def run_bash(self, script, *, args=None, cwd=None, timeout=120, stdin_text=None):
            self.calls += 1
            if "pf-ch-digests-v1" in script:
                return runner_mod.SANDBOX_REAP_FAIL_EXIT, "", "pf-sandbox: landlock: failed to reap descendants\n"
            return 0, "", ""

    status, diag, rel, parts = lp._compile_private_challenge(_Reaped(), str(ws), "0" * 64, timeout=60)
    assert status == "integrity" and rel is None and parts is None, (status, diag)
    assert "reap" in diag, diag
