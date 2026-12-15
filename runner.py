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


# --- OS confinement for untrusted Lean execution ------------------------------------------------------------------
# Every process that elaborates or runs worker-controlled Lean (``lake build``, the gate-private ``Challenge``
# compilation, the kernel-replay audit, ``lake serve``) runs inside a read-only OS sandbox; only explicitly listed paths
# are writable. What each backend guarantees (reported per backend by ``LeanRunner.probe_build_sandbox``):
#   1. ``bwrap`` (when its namespace probe passes): ``--unshare-pid --unshare-ipc --unshare-uts --unshare-net
#      --new-session --die-with-parent --ro-bind / / --dev /dev --proc /proc --tmpfs /tmp --tmpfs /run`` (plus
#      ``--tmpfs /var/run`` when it is a real directory and ``--tmpfs $XDG_RUNTIME_DIR`` when that lies elsewhere and is
#      safe to hide; ``PATH`` directories beneath a mask, e.g. NixOS ``/run/current-system/sw/bin``, are re-exposed
#      read-only), then ``--bind p p`` for each writable path and ``--ro-bind f f`` for files that must stay read-only
#      inside a writable directory (``Challenge.olean`` during non-Challenge builds), and ``--seccomp 8`` with the SAME
#      classic-BPF deny list as the Landlock launcher (``_SECCOMP_PY``: ``socket(2)`` for every family, ``ptrace``,
#      ``process_vm_*``, ``io_uring_setup``, ``bpf``, ``userfaultfd``, ``perf_event_open``, ``keyctl``, x32 and foreign
#      ABIs). The PID namespace gives a private ``/proc`` (no host PIDs, so no ``/proc/<pid>/root`` route back into the
#      writable host mount tree, no ptrace or ``process_vm_writev`` of host processes, no signal to any host process)
#      and the kernel kills every process in it when its PID 1 exits. The network namespace has only a down loopback,
#      and with ``socket(2)`` denied no pathname ``AF_UNIX`` socket ANYWHERE on disk can be reached either
#      (``~/.docker/desktop/docker.sock``, ``/var/snap/lxd/...``, ``/nix/var/nix/daemon-socket``, ``/mnt/wslg/...``);
#      the tmpfs masks remain as defence in depth. The filter is generated once per wrapper into a fresh ``mktemp`` file
#      that is never inside a writable path (NOT the sandbox-writable scratch directory, where one confined run could
#      swap the filter the next run loads) and handed to bwrap on fd 8. When bwrap works but its filter cannot be
#      loaded (no ``python3``, or a bwrap without ``--seccomp``), Landlock is preferred when it works. bwrap WITHOUT
#      the filter is a best-effort backend (``seccomp`` empty, ``host_ipc_confined`` False: a pathname socket such as
#      ``~/.docker/desktop/docker.sock`` stays reachable): it is never selected silently (see below).
#   2. Linux Landlock (kernel >= 6.2, Landlock ABI >= 3; used when bwrap is absent or user namespaces are blocked; ABI
#      1-2 lack ``LANDLOCK_ACCESS_FS_TRUNCATE``, so truncation could not be restricted, and the launcher fails closed
#      there): the stdlib-only launcher below is a small ``PR_SET_CHILD_SUBREAPER`` supervisor in its own session and
#      process group with no controlling terminal (``setsid``, or ``TIOCNOTTY`` when it already leads a group; verified:
#      ``/dev/tty`` must fail with ENXIO, else it fails closed), so no confined process can open the caller's terminal
#      through ``/dev/tty`` or acquire it as its controlling terminal, and keystroke injection (``TIOCSTI``/
#      ``TIOCLINUX``) is denied even on a terminal fd it inherited.
#      Its forked child moves into a new process group, restricts itself (Landlock: read/execute everywhere; file
#      content writes, truncation, creation, removal and renames only beneath the listed paths -- Landlock does NOT
#      cover metadata syscalls such as ``chmod``/``chown``/``utimensat``/``setxattr``, so "read-only" elsewhere means
#      content, not metadata; TCP bind/connect denied on ABI >= 4, abstract-unix-socket and signal scoping on ABI >= 6)
#      and installs the
#      seccomp filter: the deny list above, PLUS ``setsid``/``setpgid`` turned into no-ops that return 0 (so no
#      descendant can ever leave the command's process group, while Lean's language server, which starts its file
#      workers with ``setsid`` and aborts if that fails, keeps working), PLUS a supervisor guard that does not depend
#      on the Landlock ABI: ``kill``/``tkill``/``tgkill``/``rt_sigqueueinfo``/``rt_tgsigqueueinfo`` aimed at the
#      supervisor's pid, its process group or ``-1``,
#      ``prlimit64`` on the supervisor's pid, ``pidfd_send_signal``, and the SIGIO-owner commands (``fcntl`` ``F_SETOWN``/``F_SETOWN_EX``, ``ioctl``
#      ``FIOSETOWN``/``SIOCSPGRP``) all get ``EPERM`` (terminal-injection ``ioctl``s ``TIOCSTI``/``TIOCLINUX`` are
#      denied in every program, bwrap's included); then it ``exec``s the command. When the command exits (or the
#      supervisor is signalled, or its parent dies), the supervisor SIGKILLs the command's process group -- which holds
#      every descendant at any fork depth, including a child a racing ``fork()`` is still creating, so a tight
#      ``fork(); _exit()`` walker cannot outrun it -- and reaps until the kernel reports no child. If descendants
#      somehow remain after 5 s it exits ``SANDBOX_REAP_FAIL_EXIT`` (124; ``pf-sandbox: landlock: failed to reap
#      descendants``), which every caller
#      treats as a failed run. Residual: on ABI < 6 the command can still signal OTHER same-uid host processes
#      (``signal_scoped`` False), and a process OUTSIDE the sandbox can still SIGKILL the supervisor. Architectures
#      without a verified seccomp table fail closed.
#   3. macOS ``sandbox-exec`` (best effort): ``(deny network*) (deny file-write*)`` plus ``file-write*`` only for the
#      listed paths, ``(deny process-exec (subpath ...))`` for every writable path (nothing copied there, e.g.
#      ``cp /bin/launchctl $TMPDIR/l``, can be executed), ``(deny appleevent-send)``, ``(deny lsopen)`` (no
#      LaunchServices open of a ``.command`` file or app, defence in depth) and ``process-exec`` denials for
#      ``launchctl``/``osascript``/``open``. Honest boundary: the profile keeps ``(allow default)``, so ``mach-lookup``
#      services stay reachable (launchd can still be asked, by any binary allowed to run, to start an unconfined job),
#      descendants are not reaped and signals are not scoped (``host_ipc_confined``, ``descendants_reaped`` and
#      ``signal_scoped`` are all False). An unconfined same-uid job could rewrite the gate-private ``Challenge`` objects
#      or the toolchain between checks, so Challenge provenance rests on host-IPC confinement and descendant reaping,
#      which only the Linux backends above provide.
# Best-effort backends (``host_ipc_confined`` False: macOS ``sandbox-exec``, bwrap without its seccomp filter) FAIL
# CLOSED by default (exit 125; the diagnostic says only best-effort confinement is available, why full confinement is
# not, and how to opt in): the operator must set ``PROOF_FINDER_ALLOW_BEST_EFFORT_SANDBOX=1`` (implied by
# ``PROOF_FINDER_ALLOW_UNSANDBOXED_BUILD=1``, since a best-effort sandbox is strictly better than none) to use them,
# and a warning naming ``host_ipc_confined=False`` is printed on every selection. With no working backend at all the
# wrapper FAILS CLOSED (exit 125, diagnostic naming every unavailable backend) unless the operator sets
# ``PROOF_FINDER_ALLOW_UNSANDBOXED_BUILD=1``. Everything runs inside the runner's bash snippet, so local and WSL modes
# select and apply the same backends.
_ALLOW_UNSANDBOXED_ENV = "PROOF_FINDER_ALLOW_UNSANDBOXED_BUILD"
_ALLOW_BEST_EFFORT_ENV = "PROOF_FINDER_ALLOW_BEST_EFFORT_SANDBOX"
SANDBOX_FAIL_EXIT = 125
# Exit status of the Landlock supervisor when descendants of the command survived its bounded reap loop (substituted
# into the launcher as ``__PF_REAP_FAIL__``). Callers treat every non-zero status of a confined run as a failure; the
# gate-private Challenge compilation reports it as a sandbox (integrity) failure, never as a Lean error.
SANDBOX_REAP_FAIL_EXIT = 124

# Classic-BPF seccomp program builder shared by the Landlock launcher and bwrap (``--seccomp``). Stdlib only.
_SECCOMP_PY = r"""
import os, struct

# Seccomp tables, checked against the uapi headers (<linux/audit.h>, <asm/unistd_64.h>, <asm-generic/unistd.h>,
# <asm-generic/fcntl.h>, <asm-generic/sockios.h>). AUDIT_ARCH_* = EM_* | __AUDIT_ARCH_64BIT | __AUDIT_ARCH_LE.
#   deny:    socket, ptrace, process_vm_readv, process_vm_writev, io_uring_setup, bpf, userfaultfd, perf_event_open,
#            keyctl
#   session: setpgid, setsid (Landlock launcher only, installed after the command's own setpgid): return 0 WITHOUT
#            effect (SECCOMP_RET_ERRNO with errno 0 skips the call). Not EPERM: Lean's language server spawns every file
#            worker with ``setsid`` and aborts when it fails (``lean_always_assert(setsid() >= 0)``); its later
#            ``kill(-worker)`` then fails with ESRCH, which the watchdog catches.
#   signal:  kill, tkill, tgkill, rt_sigqueueinfo, rt_tgsigqueueinfo (first argument checked by the supervisor guard)
#   pidfd_send_signal (denied outright by the guard), fcntl and ioctl (guard: SIGIO-owner commands only)
#   prlimit64 (guard: first argument checked like a signal target, so no RLIMIT_* can be imposed on the supervisor)
#   ioctl terminal injection (EVERY program, bwrap and Landlock alike): ``TIOCSTI`` (0x5412, push bytes into a tty's
#            input queue) and ``TIOCLINUX`` (0x541C, incl. its selection-paste subcommand) get EPERM on any fd, as
#            belt and braces behind the detached controlling terminal (bwrap ``--new-session``, the Landlock
#            supervisor's ``setsid``). Both values are from <asm-generic/ioctls.h>, used by all three architectures.
# aarch64 and riscv64 use the generic table (fcntl = __NR3264_fcntl = 25). x86_64 also denies every x32 syscall
# (nr >= __X32_SYSCALL_BIT) so nothing is reachable through x32; a foreign ABI (i386 int 0x80, AArch32) fails the arch
# check and gets EPERM for everything. All three architectures are little-endian, so the low 32 bits of a 64-bit
# argument (the ``int``/``unsigned int`` the kernel actually uses) sit at the argument's offset in ``seccomp_data``.
_GENERIC = {"deny": (198, 117, 270, 271, 425, 280, 282, 241, 219), "session": (154, 157),
            "signal": (129, 130, 131, 138, 240), "prlimit64": 261, "pidfd_send_signal": 424, "fcntl": 25,
            "ioctl": 29, "x32": 0}
SECCOMP_TABLES = {
    "x86_64": {"arch": 0xC000003E, "deny": (41, 101, 310, 311, 425, 321, 323, 298, 250), "session": (109, 112),
               "signal": (62, 200, 234, 129, 297), "prlimit64": 302, "pidfd_send_signal": 424, "fcntl": 72,
               "ioctl": 16, "x32": 0x40000000},
    "aarch64": dict(_GENERIC, arch=0xC00000B7),
    "arm64": dict(_GENERIC, arch=0xC00000B7),
    "riscv64": dict(_GENERIC, arch=0xC00000F3),
}
F_SETOWN, F_SETOWN_EX, FIOSETOWN, SIOCSPGRP = 8, 15, 0x8901, 0x8902
TIOCSTI, TIOCLINUX = 0x5412, 0x541C

def seccomp_program(machine, lock_pgroup=False, guard_pid=0):
    # Raw ``struct sock_filter[]`` bytes: SECCOMP_RET_ERRNO|EPERM for the denied syscalls, ALLOW otherwise.
    # ``lock_pgroup`` makes setsid/setpgid no-ops returning 0; ``guard_pid`` (> 0) adds the supervisor guard for that
    # pid, which is also its process-group id. ``ioctl`` ``TIOCSTI``/``TIOCLINUX`` are denied in every program.
    # Jumps are forward only, so the shared DENY is the LAST instruction.
    t = SECCOMP_TABLES[machine]
    LD_W_ABS, JEQ_K, JGE_K, RET_K = 0x20, 0x15, 0x35, 0x06
    ALLOW, DENY = 0x7FFF0000, 0x00050000 | 1  # SECCOMP_RET_ALLOW, SECCOMP_RET_ERRNO | EPERM
    NOOP = 0x00050000  # SECCOMP_RET_ERRNO | 0: the call is skipped and returns 0
    NR, ARCH, ARG0, ARG1 = 0, 4, 16, 24  # offsetof(struct seccomp_data, nr / arch / args[0] / args[1])
    prog, labels = [], {}

    def ins(code, k, jt=0, jf=0):
        prog.append((code, jt, jf, k))

    ins(LD_W_ABS, ARCH)
    ins(JEQ_K, t["arch"], 0, "deny")
    ins(LD_W_ABS, NR)
    if t["x32"]:
        ins(JGE_K, t["x32"], "deny")
    for nr in t["deny"]:
        ins(JEQ_K, nr, "deny")
    if lock_pgroup:
        for nr in t["session"]:
            ins(JEQ_K, nr, "noop")
    if guard_pid:
        ins(JEQ_K, t["pidfd_send_signal"], "deny")
        for nr in t["signal"] + (t["prlimit64"],):  # prlimit64(pid, ...): same first-argument check
            ins(JEQ_K, nr, "signal")
        ins(JEQ_K, t["fcntl"], "fcntl")
    ins(JEQ_K, t["ioctl"], "ioctl")
    ins(RET_K, ALLOW)
    if guard_pid:
        labels["signal"] = len(prog)
        ins(LD_W_ABS, ARG0)  # pid / tgid / tid (prlimit64: pid)
        for v in (guard_pid, (-guard_pid) & 0xFFFFFFFF, 0xFFFFFFFF):  # the supervisor, its group, everyone (-1)
            ins(JEQ_K, v, "deny")
        ins(RET_K, ALLOW)
        labels["fcntl"] = len(prog)
        ins(LD_W_ABS, ARG1)  # cmd
        for v in (F_SETOWN, F_SETOWN_EX):
            ins(JEQ_K, v, "deny")
        ins(RET_K, ALLOW)
    labels["ioctl"] = len(prog)
    ins(LD_W_ABS, ARG1)  # request (``unsigned int``: the low 32 bits)
    for v in (TIOCSTI, TIOCLINUX) + ((FIOSETOWN, SIOCSPGRP) if guard_pid else ()):
        ins(JEQ_K, v, "deny")
    ins(RET_K, ALLOW)
    if lock_pgroup:
        labels["noop"] = len(prog)
        ins(RET_K, NOOP)
    labels["deny"] = len(prog)
    ins(RET_K, DENY)
    out = []
    for i, (code, jt, jf, k) in enumerate(prog):
        offs = []
        for j in (jt, jf):
            d = 0 if j == 0 else labels[j] - i - 1
            if not 0 <= d <= 255:
                raise ValueError("seccomp jump out of range")
            offs.append(d)
        out.append(struct.pack("=HBBI", code, offs[0], offs[1], k))
    return b"".join(out)
"""

# bwrap's filter: ``python3 -I -c "$PF_SECCOMP_GEN_PY" <file> [--arch]`` writes the program (no supervisor guard and no
# process-group lock: bwrap's PID namespace already confines signals and kills every descendant).
_SECCOMP_GEN_PY = _SECCOMP_PY + r"""
import sys

machine = os.uname().machine
if machine not in SECCOMP_TABLES:
    sys.stderr.write("unsupported architecture %s (no verified seccomp syscall table)\n" % machine)
    sys.exit(1)
with open(sys.argv[1], "wb") as fh:
    fh.write(seccomp_program(machine))
if sys.argv[2:] == ["--arch"]:
    sys.stdout.write(machine + "\n")
"""

_LANDLOCK_LAUNCHER_PY = _SECCOMP_PY + r"""
import ctypes, errno, fcntl, signal, stat, sys, time

def fail(msg):
    sys.stderr.write("pf-sandbox: landlock: %s\n" % msg)
    sys.stderr.flush()
    os._exit(126)

argv = sys.argv[1:]
try:
    n = int(argv[0])
    rw = argv[1:1 + n]
    if argv[1 + n] != "--" or len(argv) < n + 3:
        raise ValueError
    cmd = argv[n + 2:]
except (IndexError, ValueError):
    fail("usage: <n> <writable paths...> -- <command...>")
machine = os.uname().machine
if machine not in SECCOMP_TABLES:
    fail("unsupported architecture %s (no verified seccomp syscall table)" % machine)

SYS_CREATE, SYS_ADD, SYS_RESTRICT = 444, 445, 446
libc = ctypes.CDLL(None, use_errno=True)
libc.syscall.restype = ctypes.c_long
libc.prctl.restype = ctypes.c_int

def prctl(op, a=0):
    return libc.prctl(ctypes.c_int(op), ctypes.c_ulong(a), ctypes.c_ulong(0), ctypes.c_ulong(0), ctypes.c_ulong(0))

abi = libc.syscall(ctypes.c_long(SYS_CREATE), None, ctypes.c_size_t(0), ctypes.c_uint32(1))
if abi < 1:
    fail("not supported by this kernel (errno %d)" % ctypes.get_errno())
# ABI 1-2 (Linux 5.13-6.1) do not handle LANDLOCK_ACCESS_FS_TRUNCATE: truncate(2) / O_TRUNC would stay allowed on
# every same-uid file outside the writable set (the ledger database, the toolchain, Challenge.lean). Fail closed.
if abi < 3:
    fail("Landlock ABI %d lacks file-truncation restriction (requires ABI >= 3 / Linux >= 6.2)" % abi)
EXECUTE, WRITE_FILE, READ_FILE, READ_DIR = 1 << 0, 1 << 1, 1 << 2, 1 << 3
DIR_ONLY_V1 = 0
for bit in range(4, 13):  # REMOVE_DIR, REMOVE_FILE, MAKE_CHAR, MAKE_DIR, MAKE_REG, MAKE_SOCK, MAKE_FIFO, MAKE_BLOCK, MAKE_SYM
    DIR_ONLY_V1 |= 1 << bit
REFER, TRUNCATE, IOCTL_DEV = 1 << 13, 1 << 14, 1 << 15
fs_all = EXECUTE | WRITE_FILE | READ_FILE | READ_DIR | DIR_ONLY_V1 | REFER | TRUNCATE  # ABI >= 3 is guaranteed above
file_rights = EXECUTE | WRITE_FILE | READ_FILE | TRUNCATE
if abi >= 5:
    fs_all |= IOCTL_DEV
    file_rights |= IOCTL_DEV
net_all = 3 if abi >= 4 else 0  # BIND_TCP | CONNECT_TCP; no net rule is added, so both are denied
scoped = 3 if abi >= 6 else 0  # SCOPE_ABSTRACT_UNIX_SOCKET | SCOPE_SIGNAL
if abi >= 6:
    attr = struct.pack("=QQQ", fs_all, net_all, scoped)
elif abi >= 4:
    attr = struct.pack("=QQ", fs_all, net_all)
else:
    attr = struct.pack("=Q", fs_all)
buf = ctypes.create_string_buffer(attr, len(attr))
ruleset = libc.syscall(ctypes.c_long(SYS_CREATE), buf, ctypes.c_size_t(len(attr)), ctypes.c_uint32(0))
if ruleset < 0:
    fail("landlock_create_ruleset failed (errno %d)" % ctypes.get_errno())

def allow(path, access):
    try:
        fd = os.open(path, os.O_PATH | os.O_CLOEXEC)
    except OSError as exc:
        fail("cannot open %s: %s" % (path, exc))
    try:
        rule = ctypes.create_string_buffer(struct.pack("=Qi", access, fd), 12)
        if libc.syscall(ctypes.c_long(SYS_ADD), ctypes.c_int(ruleset), ctypes.c_int(1), rule, ctypes.c_uint32(0)) != 0:
            fail("landlock_add_rule failed for %s (errno %d)" % (path, ctypes.get_errno()))
    finally:
        os.close(fd)

allow("/", EXECUTE | READ_FILE | READ_DIR)
for p in rw:
    try:
        st = os.stat(p)
    except OSError as exc:
        fail("writable path %s: %s" % (p, exc))
    # Directory-only rights (READ_DIR, REMOVE_*, MAKE_*, REFER) are invalid on files and devices (/dev/null).
    allow(p, fs_all if stat.S_ISDIR(st.st_mode) else file_rights)

# --- supervisor: PR_SET_CHILD_SUBREAPER, so every orphaned descendant of the command is re-parented HERE ---
PR_SET_PDEATHSIG, PR_SET_SECCOMP, PR_SET_NO_NEW_PRIVS, PR_SET_CHILD_SUBREAPER = 1, 22, 38, 36
STOP = (signal.SIGTERM, signal.SIGINT, signal.SIGHUP)
me = os.getpid()
parent = os.getppid()
child = 0
got_sig = 0
# Own session AND process group (pgid == me), with NO controlling terminal. The group: a group-wide kill aimed at the
# wrapper cannot SIGKILL the supervisor before it has reaped the command's tree (the wrapper's death still reaches it
# through PDEATHSIG below). The terminal: a command that could open the caller's tty (``/dev/tty``; Landlock allows
# reads everywhere) could push keystrokes into its input queue (``TIOCSTI``/``TIOCLINUX``) for whatever reads the
# terminal next -- the operator's shell or agent harness, unconfined. ``setsid`` drops the controlling terminal and
# the command, forked below, can never acquire one (only a session leader can, and the seccomp filter makes its
# ``setsid`` a no-op); the filter also denies both ioctls on every fd as belt and braces. A process that already
# leads a process group cannot ``setsid``: it detaches with ``TIOCNOTTY`` instead (a session leader doing so sends
# SIGHUP/SIGCONT to the terminal's foreground group, which may be our own, so SIGHUP is ignored meanwhile). Either way
# the result is verified, and the launch fails closed when the terminal is still reachable.
try:
    os.setsid()
except OSError:
    try:
        os.setpgid(0, 0)
    except OSError:
        pass
    try:
        tty_fd = os.open("/dev/tty", os.O_RDONLY | os.O_CLOEXEC)
    except OSError:
        tty_fd = -1
    if tty_fd >= 0:
        old_hup = signal.signal(signal.SIGHUP, signal.SIG_IGN)
        try:
            fcntl.ioctl(tty_fd, 0x5422)  # TIOCNOTTY (<asm-generic/ioctls.h>)
        except OSError:
            pass
        finally:
            os.close(tty_fd)
            signal.signal(signal.SIGHUP, old_hup)
if os.getpgid(0) != me:
    fail("cannot move the supervisor into its own process group")
try:
    os.close(os.open("/dev/tty", os.O_RDONLY | os.O_CLOEXEC))
    tty_err = 0
except OSError as exc:
    tty_err = exc.errno
if tty_err != errno.ENXIO:  # ENXIO: no controlling terminal; anything else (success, ENOENT, ...) is unverified
    fail("cannot detach controlling terminal (/dev/tty: %s)" % (os.strerror(tty_err) if tty_err else "still opens"))
raw = seccomp_program(machine, lock_pgroup=True, guard_pid=me)
filt = ctypes.create_string_buffer(raw, len(raw))

class SockFprog(ctypes.Structure):
    _fields_ = [("len", ctypes.c_ushort), ("filter", ctypes.c_void_p)]

fprog = SockFprog(len(raw) // 8, ctypes.addressof(filt))
if os.environ.get("PF_LANDLOCK_INFO") == "1":
    sys.stderr.write("pf-landlock-info: abi=%d seccomp=%s subreaper=1 pgroup=1\n" % (abi, machine))
    sys.stderr.flush()
if prctl(PR_SET_CHILD_SUBREAPER, 1) != 0:
    fail("prctl(PR_SET_CHILD_SUBREAPER) failed (errno %d)" % ctypes.get_errno())
# The wrapper shell may be SIGKILLed (run timeout); the supervisor then gets SIGTERM and still cleans up.
if prctl(PR_SET_PDEATHSIG, signal.SIGTERM) != 0:
    fail("prctl(PR_SET_PDEATHSIG) failed (errno %d)" % ctypes.get_errno())
if os.getppid() != parent:
    fail("parent exited before the command started")

def on_signal(sig, _frame):
    global got_sig
    got_sig = got_sig or sig
    if child > 0:
        for target in (-child, child):  # the child is not reaped yet, so neither id can have been reused
            try:
                os.kill(target, signal.SIGKILL)
            except OSError:
                pass

signal.pthread_sigmask(signal.SIG_BLOCK, STOP)
for s in STOP:
    signal.signal(s, on_signal)
child = os.fork()
if child == 0:
    try:
        for s in STOP + (signal.SIGPIPE, signal.SIGXFSZ):
            signal.signal(s, signal.SIG_DFL)  # Python ignores SIGPIPE/SIGXFSZ; exec must not inherit that
        os.setpgid(0, 0)  # the command's own group; the filter installed below makes setsid/setpgid no-ops from here on
        if prctl(PR_SET_PDEATHSIG, signal.SIGKILL) != 0 or os.getppid() != me:
            fail("cannot tie the command to its supervisor")
        signal.pthread_sigmask(signal.SIG_SETMASK, [])
        if prctl(PR_SET_NO_NEW_PRIVS, 1) != 0:
            fail("prctl(PR_SET_NO_NEW_PRIVS) failed (errno %d)" % ctypes.get_errno())
        if libc.syscall(ctypes.c_long(SYS_RESTRICT), ctypes.c_int(ruleset), ctypes.c_uint32(0)) != 0:
            fail("landlock_restrict_self failed (errno %d)" % ctypes.get_errno())
        os.close(ruleset)
        if libc.prctl(ctypes.c_int(PR_SET_SECCOMP), ctypes.c_ulong(2), ctypes.byref(fprog), ctypes.c_ulong(0),
                      ctypes.c_ulong(0)) != 0:
            fail("prctl(PR_SET_SECCOMP) failed (errno %d)" % ctypes.get_errno())
        os.execvp(cmd[0], cmd)
    except OSError as exc:
        fail("exec %s: %s" % (cmd[0], exc))
    except BaseException as exc:  # never return into the supervisor's code in the child
        fail("child setup: %r" % (exc,))
    os._exit(126)
os.close(ruleset)
group = child  # the command's process group: every descendant stays in it (setsid/setpgid are no-ops)
signal.pthread_sigmask(signal.SIG_UNBLOCK, STOP)
if got_sig:
    on_signal(got_sig, None)
try:
    os.waitid(os.P_PID, child, os.WEXITED | os.WNOWAIT)  # exited, not yet reaped: its pgid is still ours to kill
except ChildProcessError:
    pass
try:
    os.killpg(group, signal.SIGKILL)
except OSError:
    pass
try:
    _, status = os.waitpid(child, 0)
    code = 128 + os.WTERMSIG(status) if os.WIFSIGNALED(status) else os.WEXITSTATUS(status)
except ChildProcessError:
    code = 126
child = 0  # reaped: a late signal must never be forwarded to this (now reusable) pid

def my_children():
    found, readable = set(), False
    try:
        for tid in os.listdir("/proc/self/task"):
            try:
                with open("/proc/self/task/%s/children" % tid) as fh:
                    found.update(int(x) for x in fh.read().split())
                readable = True
            except (OSError, ValueError):
                pass
    except OSError:
        pass
    if readable:
        return found
    try:  # fallback only without CONFIG_PROC_CHILDREN: scan every process's parent pid
        for d in os.listdir("/proc"):
            if d.isdigit():
                try:
                    with open("/proc/%s/stat" % d, "rb") as fh:
                        data = fh.read()
                    if int(data[data.rindex(b")") + 2:].split()[1]) == me:
                        found.add(int(d))
                except (OSError, ValueError, IndexError):
                    pass
    except OSError:
        pass
    return found

# Reap every descendant. Each live descendant is in ``group`` and is either our child (re-parented here: we are the
# subreaper) or a descendant of a member, so while ``waitpid`` still reports a child, a member exists and the group id
# cannot have been reused; ``killpg`` then SIGKILLs every member at once, including a child a racing ``fork()`` is
# still creating. Bounded: descendants still present after 5 s yield a distinct failure exit.
deadline = time.monotonic() + 5.0
reaped_all = False
while True:
    try:
        while os.waitpid(-1, os.WNOHANG)[0] > 0:
            pass
    except ChildProcessError:
        reaped_all = True
        break
    if time.monotonic() > deadline:
        break
    try:
        os.killpg(group, signal.SIGKILL)
    except OSError:
        pass
    for pid in my_children():
        try:
            os.kill(pid, signal.SIGKILL)  # an unreaped child of ours: the pid cannot have been reused
        except OSError:
            pass
    time.sleep(0.005)
if not reaped_all:
    sys.stderr.write("pf-sandbox: landlock: failed to reap descendants\n")
    sys.stderr.flush()
    os._exit(__PF_REAP_FAIL__)
if got_sig:
    code = 128 + got_sig
os._exit(code)
"""

# Bash library shared by every confined Lean launch. Defines:
#   pf_sandbox_select   -> sets PF_SANDBOX (bwrap|landlock|sandbox-exec|none); returns 1 with PF_SANDBOX_ERROR naming
#                          every unavailable backend when none works and the operator did not opt out, or (with
#                          PF_SANDBOX_BEST_EFFORT set) when only a best-effort backend works and the operator did not opt
#                          in (PF_ALLOW_BEST_EFFORT / PF_ALLOW_UNSANDBOXED). For bwrap it
#                          first writes the shared seccomp program to a fresh ``mktemp`` file (PF_SECCOMP_BPF, removed
#                          on exit) and probes bwrap WITH ``--seccomp``.
#   pf_sandbox_argv CMD -> fills the array PF_ARGV with the confined command line WITHOUT running it (so a caller can
#                          start it as a plain background job, with no intermediate subshell); writable paths come from
#                          the array PF_RW (each must be an existing, non-symlink directory, or /dev/null; access is
#                          granted to its realpath) and bwrap read-only file binds from PF_RO_FILES.
#   pf_sandbox_run CMD  -> pf_sandbox_argv, then runs PF_ARGV.
#   pf_lean_env         -> resolves the toolchain (``sysroot``, realpath), the workspace realpath (``ws``), selects the
#                          sandbox (fail closed) and creates a fresh scratch dir ``PF_SCRATCH`` removed on exit.
#   pf_check_lake_dir   -> refuses (exit 125) unless ``$ws/.lake`` is a real directory (checked before any wrapper opens
#                          ``.lake/.pf-build.lock``).
#   pf_check_build_dir  -> refuses (exit 125) unless ``$ws/.lake/build`` is (or, below a real ``$ws/.lake``, can be
#                          created as) a real directory inside the workspace; checked BEFORE anything is created.
#   pf_ensure_manifest    -> ``lake resolve-deps`` once when ``lake-manifest.json`` is missing (TOML lakefile only), so
#                            Lake never needs to write the read-only workspace root inside the sandbox.
#   pf_ensure_lake_config -> one-time per-workspace pre-warm (gated by read-only ``$ws/.lake/.pf-deps-warmed``):
#                            compiles trusted ``lakefile.lean`` configs (e.g. Mathlib) into ``$ws/.lake/config`` via
#                            confined ``lake env`` and populates any missing ``.hash`` sidecars in prebuilt
#                            ``$ws/.lake/packages`` via confined ``lake build --no-build @<dep>`` (``--no-build``
#                            never compiles or elaborates Lean source; never touches worker code). Every untrusted
#                            build, private Challenge compile, audit and LSP session then runs with ``.lake/config``
#                            and ``.lake/packages`` read-only.
_SANDBOX_SHELL_LIB = r"""
IFS= read -r -d '' PF_LANDLOCK_PY <<'PF_LANDLOCK_EOF'
__PF_LANDLOCK_PY__
PF_LANDLOCK_EOF
IFS= read -r -d '' PF_SECCOMP_GEN_PY <<'PF_SECCOMP_EOF'
__PF_SECCOMP_GEN_PY__
PF_SECCOMP_EOF
PF_BWRAP_NS=(--unshare-pid --unshare-ipc --unshare-uts --unshare-net --new-session --die-with-parent)
PF_SECCOMP_BPF=""
PF_BWRAP_SECCOMP=0
pf_cleanup() {
  [ -n "${PF_SCRATCH:-}" ] && rm -rf -- "$PF_SCRATCH"
  [ -n "${PF_SECCOMP_BPF:-}" ] && rm -f -- "$PF_SECCOMP_BPF"
  return 0
}
# The bwrap seccomp program (``_SECCOMP_GEN_PY``), written once per wrapper to a fresh ``mktemp`` file that is never
# inside a writable path of any confined run, read-only from then on; bwrap gets it on fd 8 at every launch.
pf_seccomp_file() {
  local py out
  PF_SECCOMP_ERR=""
  if [ -n "$PF_SECCOMP_BPF" ] && [ -n "${PF_SECCOMP_ARCH:-}" ] && [ -s "$PF_SECCOMP_BPF" ] && [ ! -L "$PF_SECCOMP_BPF" ]; then
    return 0  # already written (read-only) by an earlier selection in this wrapper
  fi
  if ! py="$(command -v python3 2>/dev/null)" || [ -z "$py" ]; then PF_SECCOMP_ERR="python3 not found"; return 1; fi
  if [ -n "$PF_SECCOMP_BPF" ] && { [ -s "$PF_SECCOMP_BPF" ] || [ -L "$PF_SECCOMP_BPF" ] || [ ! -w "$PF_SECCOMP_BPF" ]; }; then
    # A previous (read-only, 0444) program that somehow needs rewriting: removed and regenerated into a FRESH
    # ``mktemp`` file (created exclusively), never rewritten in place.
    rm -f -- "$PF_SECCOMP_BPF"
    PF_SECCOMP_BPF=""
  fi
  if [ -z "$PF_SECCOMP_BPF" ]; then
    PF_SECCOMP_BPF="$(mktemp "${TMPDIR:-/tmp}/pf-seccomp.XXXXXX")" || { PF_SECCOMP_BPF=""; PF_SECCOMP_ERR="mktemp failed"; return 1; }
    trap pf_cleanup EXIT
  fi
  if ! out="$("$py" -I -c "$PF_SECCOMP_GEN_PY" "$PF_SECCOMP_BPF" --arch 2>&1 </dev/null)" || [ ! -s "$PF_SECCOMP_BPF" ]; then
    PF_SECCOMP_ERR="cannot generate the seccomp filter: $(pf_oneline "$out")"
    return 1
  fi
  chmod 0444 "$PF_SECCOMP_BPF" 2>/dev/null
  PF_SECCOMP_ARCH="$(printf '%s' "$out" | tail -n 1)"
  return 0
}
PF_SEATBELT='(version 1) (allow default) (deny network*) (deny appleevent-send) (deny lsopen) (deny process-exec (literal "/bin/launchctl") (literal "/usr/bin/osascript") (literal "/usr/bin/open")) (deny file-write*)'
pf_oneline() { printf '%s' "$1" | tr '\r\n' '  ' | sed 's/  */ /g; s/^ //; s/ $//' | head -c 240; }
pf_sandbox_select() {
  PF_SANDBOX=""
  PF_SANDBOX_ERROR=""
  PF_SANDBOX_INFO=""
  PF_SANDBOX_BEST_EFFORT=""
  local errs="" out="" py="" bw_plain=0 bw_why="" be="" be_why=""
  PF_BWRAP_SECCOMP=0
  if command -v bwrap >/dev/null 2>&1; then
    if pf_seccomp_file; then
      if out="$(bwrap "${PF_BWRAP_NS[@]}" --ro-bind / / --dev /dev --proc /proc --tmpfs /tmp --tmpfs /run --seccomp 8 -- /bin/sh -c : 8<"$PF_SECCOMP_BPF" </dev/null 2>&1)"; then
        PF_SANDBOX=bwrap
        PF_BWRAP_SECCOMP=1
        PF_SANDBOX_INFO="pid-namespace net-namespace ipc-namespace run-masked seccomp=$PF_SECCOMP_ARCH"
        return 0
      fi
      bw_why="--seccomp: $(pf_oneline "$out")"
    else
      bw_why="$PF_SECCOMP_ERR"
    fi
    # bwrap without its filter is best effort (host_ipc_confined=False): only after Landlock, and only on opt-in.
    if out="$(bwrap "${PF_BWRAP_NS[@]}" --ro-bind / / --dev /dev --proc /proc --tmpfs /tmp --tmpfs /run -- /bin/sh -c : </dev/null 2>&1)"; then
      bw_plain=1
      errs="bwrap: works without seccomp ($bw_why)"
    else
      errs="bwrap: $(pf_oneline "$out")"
    fi
  else
    errs="bwrap: not installed"
  fi
  case "$(uname -s 2>/dev/null)" in
    Linux)
      if py="$(command -v python3 2>/dev/null)" && [ -n "$py" ]; then
        if out="$(PF_LANDLOCK_INFO=1 "$py" -I -c "$PF_LANDLOCK_PY" 1 /dev/null -- /bin/sh -c : </dev/null 2>&1)"; then
          local ll_info
          ll_info="$(printf '%s\n' "$out" | sed -n 's/^pf-landlock-info: //p' | head -n 1)"
          # Backstop (the launcher refuses on its own when any is missing): accepted only when it reports its seccomp
          # table, the subreaper and the process-group lock -- what ``_sandbox_metadata`` requires of Landlock.
          case " $ll_info " in
            *" seccomp= "*) ;;
            *" seccomp="*)
              case " $ll_info " in
                *" subreaper=1 "*)
                  case " $ll_info " in
                    *" pgroup=1 "*)
                      PF_SANDBOX=landlock
                      PF_PY="$py"
                      PF_SANDBOX_INFO="$ll_info"
                      return 0
                      ;;
                  esac
                  ;;
              esac
              ;;
          esac
          errs="$errs; landlock: launcher did not report seccomp, subreaper=1 and pgroup=1 (info: $(pf_oneline "$ll_info"))"
        else
          errs="$errs; landlock: $(pf_oneline "$out")"
        fi
      else
        errs="$errs; landlock: python3 not found"
      fi
      errs="$errs; sandbox-exec: not available on Linux"
      ;;
    Darwin)
      errs="$errs; landlock: not available on Darwin"
      if command -v sandbox-exec >/dev/null 2>&1; then
        if out="$(sandbox-exec -p "$PF_SEATBELT" /bin/sh -c : </dev/null 2>&1)"; then
          be=sandbox-exec
          be_why="no Linux backend on Darwin; sandbox-exec keeps mach-lookup (launchd, LaunchServices) reachable and does not reap descendants"
          errs="$errs; sandbox-exec: works, best effort only"
        else
          errs="$errs; sandbox-exec: $(pf_oneline "$out")"
        fi
      else
        errs="$errs; sandbox-exec: not installed"
      fi
      ;;
    *)
      errs="$errs; landlock: unsupported OS $(uname -s 2>/dev/null); sandbox-exec: unsupported OS"
      ;;
  esac
  # Best-effort backends (host_ipc_confined=False: bwrap without its seccomp filter, macOS sandbox-exec) admit an
  # unconfined same-uid escape (a reachable docker/LXD socket; launchd/LaunchServices), so they are selected ONLY on
  # explicit operator opt-in (PROOF_FINDER_ALLOW_BEST_EFFORT_SANDBOX=1, implied by PROOF_FINDER_ALLOW_UNSANDBOXED_BUILD=1:
  # a best-effort sandbox is still strictly better than none). Otherwise: fail closed.
  if [ "$bw_plain" = 1 ]; then
    be=bwrap
    be_why="bwrap cannot load its seccomp filter ($bw_why), and Landlock is unavailable; pathname unix sockets outside the masked runtime directories stay reachable"
  fi
  if [ -n "$be" ]; then
    local be_name="$be"
    [ "$be" = bwrap ] && be_name="bwrap without seccomp"
    if [ "${PF_ALLOW_BEST_EFFORT:-0}" = 1 ] || [ "${PF_ALLOW_UNSANDBOXED:-0}" = 1 ]; then
      PF_SANDBOX="$be"
      [ "$be" = bwrap ] && PF_SANDBOX_INFO="pid-namespace net-namespace ipc-namespace run-masked seccomp="
      printf 'pf-sandbox: WARNING: using best-effort confinement only (%s, host_ipc_confined=False) by operator opt-in: %s\n' "$be_name" "$be_why" >&2
      return 0
    fi
    PF_SANDBOX_BEST_EFFORT="$be"
    PF_SANDBOX_ERROR="only best-effort confinement is available ($be_name, host_ipc_confined=False): $be_why [$errs]. Run on Linux with bwrap+seccomp or Landlock, or set PROOF_FINDER_ALLOW_BEST_EFFORT_SANDBOX=1 to accept best-effort confinement explicitly"
    return 1
  fi
  PF_SANDBOX_ERROR="$errs"
  if [ "$PF_ALLOW_UNSANDBOXED" = "1" ]; then
    PF_SANDBOX=none
    printf 'pf-sandbox: WARNING: running Lean WITHOUT OS confinement (PROOF_FINDER_ALLOW_UNSANDBOXED_BUILD=1): %s\n' "$errs" >&2
    return 0
  fi
  return 1
}
# True when "$1" is "$2" or lies beneath it.
pf_within() { case "$1/" in "$2"/*) return 0 ;; esac; return 1; }
pf_sandbox_argv() {
  local p rp i=0 rws=()
  PF_ARGV=()
  # Writable paths: existing, non-symlink directories (or /dev/null); access is granted to the resolved path, so a
  # symlinked component can never redirect write access elsewhere.
  for p in ${PF_RW[@]+"${PF_RW[@]}"}; do
    if [ "$p" = /dev/null ]; then rws+=(/dev/null); continue; fi
    if [ -L "$p" ] || [ ! -d "$p" ] || ! rp="$(cd "$p" 2>/dev/null && pwd -P)" || [ -z "$rp" ]; then
      echo "pf-sandbox: writable path $p is not a real directory; refusing to grant write access" >&2
      return __PF_FAIL__
    fi
    rws+=("$rp")
  done
  case "$PF_SANDBOX" in
    bwrap)
      local a=("${PF_BWRAP_NS[@]}" --ro-bind / / --dev /dev --proc /proc --tmpfs /tmp --tmpfs /run) masks=(/tmp /run) x=""
      # Host IPC endpoints: /run (session bus, systemd private socket, docker/podman sockets), a real /var/run, and an
      # XDG_RUNTIME_DIR outside /run -- unless hiding it would hide the workspace, toolchain or scratch (never $HOME:
      # ~/.elan, the workspaces and $TMPDIR routinely live there).
      if [ -d /var/run ] && [ ! -L /var/run ]; then a+=(--tmpfs /var/run); masks+=(/var/run); fi
      if [ -n "${XDG_RUNTIME_DIR:-}" ] && [ -d "$XDG_RUNTIME_DIR" ] && x="$(cd "$XDG_RUNTIME_DIR" 2>/dev/null && pwd -P)" \
        && [ -n "$x" ] && ! pf_within "$x" /run && [ "$x" != / ] && [ "$x" != /tmp ]; then
        local hide=1 q
        for q in "${ws:-}" "${sysroot:-}" "${PF_SCRATCH:-}"; do
          [ -n "$q" ] || continue
          pf_within "$q" "$x" && hide=0  # $x is $q or an ancestor of it
        done
        [ "$hide" = 1 ] && { a+=(--tmpfs "$x"); masks+=("$x"); }
      fi
      # The masks hide anything hosted beneath them (e.g. pytest ``tmp_path`` workspaces under /tmp); re-expose the
      # workspace, toolchain and cwd read-only BEFORE adding the narrower writable ``--bind`` entries. ``PATH``
      # directories strictly beneath a mask are re-exposed too (NixOS keeps ``rm``/``sh`` in
      # ``/run/current-system/sw/bin`` and ``/run/wrappers/bin``), never a mask itself.
      local seen=() m cand=("${ws:-}" "${sysroot:-}" "$PWD") pdirs=() pd prd hit
      IFS=: read -r -a pdirs <<< "${PATH:-}"
      for pd in ${pdirs[@]+"${pdirs[@]}"}; do
        case "$pd" in /*) ;; *) continue ;; esac
        pd="${pd%/}"
        [ -n "$pd" ] && [ -d "$pd" ] || continue
        prd="$(cd "$pd" 2>/dev/null && pwd -P)" || continue
        hit=""
        for m in "${masks[@]}"; do
          if pf_within "$pd" "$m" && [ "$pd" != "$m" ]; then hit="$pd"; break; fi
        done
        if [ -z "$hit" ]; then
          # Only the realpath is masked (``/foo/bin -> /tmp/real/bin``): bind "$prd" "$prd", never the symlink path
          # (bwrap would follow the host symlink into the empty tmpfs).
          for m in "${masks[@]}"; do
            if pf_within "$prd" "$m" && [ "$prd" != "$m" ]; then hit="$prd"; break; fi
          done
        fi
        [ -n "$hit" ] && cand+=("$hit")
      done
      for p in "${cand[@]}"; do
        [ -n "$p" ] || continue
        for m in "${masks[@]}"; do
          if pf_within "$p" "$m"; then
            local dup=0 s
            for s in ${seen[@]+"${seen[@]}"}; do pf_within "$p" "$s" && dup=1; done
            [ "$dup" = 0 ] && { a+=(--ro-bind "$p" "$p"); seen+=("$p"); }
            break
          fi
        done
      done
      for p in ${rws[@]+"${rws[@]}"}; do
        [ "$p" = /dev/null ] && continue
        a+=(--bind "$p" "$p")
      done
      for p in ${PF_RO_FILES[@]+"${PF_RO_FILES[@]}"}; do
        [ -f "$p" ] && [ ! -L "$p" ] && a+=(--ro-bind "$p" "$p")
      done
      if [ "${PF_BWRAP_SECCOMP:-0}" = 1 ]; then
        if [ -z "$PF_SECCOMP_BPF" ] || [ -L "$PF_SECCOMP_BPF" ] || [ ! -s "$PF_SECCOMP_BPF" ]; then
          echo "pf-sandbox: the bwrap seccomp filter is missing; refusing to run" >&2
          return __PF_FAIL__
        fi
        # ``exec`` keeps the PID: the launched process IS bwrap, with fd 8 open on the filter (bwrap reads and closes it).
        PF_ARGV=(/bin/sh -c 'exec "$@" 8<"$0"' "$PF_SECCOMP_BPF" bwrap "${a[@]}" --seccomp 8 --chdir "$PWD" -- "$@")
      else
        PF_ARGV=(bwrap "${a[@]}" --chdir "$PWD" -- "$@")
      fi
      ;;
    landlock)
      PF_ARGV=("$PF_PY" -I -c "$PF_LANDLOCK_PY" "${#rws[@]}" ${rws[@]+"${rws[@]}"} -- "$@")
      ;;
    sandbox-exec)
      # Writable directories are never executable: a binary copied there (``cp /bin/launchctl $TMPDIR/l``) cannot run.
      local prof="$PF_SEATBELT"' (allow file-write* (literal "/dev/null")' d=() noexec=""
      for p in ${rws[@]+"${rws[@]}"}; do
        [ "$p" = /dev/null ] && continue
        d+=(-D "PF_RW$i=$p")
        prof="$prof (subpath (param \"PF_RW$i\"))"
        noexec="$noexec (deny process-exec (subpath (param \"PF_RW$i\")))"
        i=$((i + 1))
      done
      PF_ARGV=(sandbox-exec ${d[@]+"${d[@]}"} -p "$prof)$noexec" "$@")
      ;;
    none)
      PF_ARGV=("$@")
      ;;
    *)
      echo "pf-sandbox: no OS confinement backend selected" >&2
      return __PF_FAIL__
      ;;
  esac
  return 0
}
pf_sandbox_run() {
  pf_sandbox_argv "$@" || return $?
  "${PF_ARGV[@]}"
}
pf_lean_env() {
  sysroot="$(lean --print-prefix 2>/dev/null </dev/null)"
  if [ -z "$sysroot" ] || ! sysroot="$(cd "$sysroot" 2>/dev/null && pwd -P)" || [ ! -x "$sysroot/bin/lean" ] || [ ! -x "$sysroot/bin/lake" ]; then
    echo "pf-sandbox: cannot resolve the Lean toolchain (lean --print-prefix)" >&2
    return 127
  fi
  export PATH="$sysroot/bin:$PATH"
  ws="$(pwd -P)"
  if ! pf_sandbox_select; then
    if [ -n "$PF_SANDBOX_BEST_EFFORT" ]; then
      echo "pf-sandbox: refusing to run untrusted Lean under best-effort confinement; $PF_SANDBOX_ERROR." >&2
    else
      echo "pf-sandbox: refusing to run untrusted Lean without OS confinement; no backend works ($PF_SANDBOX_ERROR). Set PROOF_FINDER_ALLOW_UNSANDBOXED_BUILD=1 to run unconfined at your own risk." >&2
    fi
    return __PF_FAIL__
  fi
  PF_SCRATCH="$(mktemp -d "${TMPDIR:-/tmp}/pf-sandbox.XXXXXX")" && PF_SCRATCH="$(cd "$PF_SCRATCH" && pwd -P)" || {
    echo "pf-sandbox: cannot create a scratch directory" >&2
    return 1
  }
  trap pf_cleanup EXIT
  # Never create anything through a planted ``.lake`` symlink (builds refuse it in ``pf_check_build_dir``).
  if [ ! -L "$ws/.lake" ]; then mkdir -p "$ws/.lake" || return 1; fi
  return 0
}
# ``$ws/.lake`` must be a real directory BEFORE any wrapper opens ``.lake/.pf-build.lock`` (``exec 9>``), which would
# otherwise create the lock file through a planted symlink in its target. ``$1`` names the caller in the diagnostic.
pf_check_lake_dir() {
  if [ -L "$ws/.lake" ] || [ ! -d "$ws/.lake" ]; then
    echo "${1:-pf-sandbox}: $ws/.lake is a symlink or not a real directory; refusing to open .lake/.pf-build.lock through it" >&2
    return __PF_FAIL__
  fi
  return 0
}
# ``$ws/.lake/build`` may be granted write access only when it is a real directory inside the workspace: a symlink
# (e.g. left over from an unconfined era) would hand write access to whatever it points at.
pf_check_build_dir() {
  local b
  # Symlinks are refused BEFORE ``mkdir -p``, which would otherwise create directories through them.
  if [ -L "$ws/.lake" ] || [ -L "$ws/.lake/build" ] || { [ -e "$ws/.lake" ] && [ ! -d "$ws/.lake" ]; }; then
    echo "pf-sandbox: $ws/.lake/build is not a real directory inside the workspace; refusing to grant write access" >&2
    return __PF_FAIL__
  fi
  mkdir -p "$ws/.lake/build" 2>/dev/null
  if [ -L "$ws/.lake" ] || [ -L "$ws/.lake/build" ] || [ ! -d "$ws/.lake/build" ] \
    || ! b="$(cd "$ws/.lake/build" 2>/dev/null && pwd -P)" || [ "$b" != "$ws/.lake/build" ]; then
    echo "pf-sandbox: $ws/.lake/build is not a real directory inside the workspace; refusing to grant write access" >&2
    return __PF_FAIL__
  fi
  case "$b/" in "$ws"/*) return 0 ;; esac
  return __PF_FAIL__
}
pf_ensure_manifest() {
  if [ ! -e "$ws/lake-manifest.json" ] && [ -f "$ws/lakefile.toml" ] && [ ! -e "$ws/lakefile.lean" ]; then
    local PF_RW=("$ws" "$PF_SCRATCH" /dev/null) PF_RO_FILES=()
    TMPDIR="$PF_SCRATCH" pf_sandbox_run lake resolve-deps </dev/null >&2 9>&- || return $?
  fi
  return 0
}
# Lake 5 compiles every ``lakefile.lean`` (root or pinned package such as Mathlib) into
# ``<ws>/.lake/config/<pkgIdx>/lakefile.olean`` (+ ``.olean.trace``), and ``fetchFileHash`` writes a ``<file>.hash``
# sidecar next to any prebuilt package file that arrived without one (e.g. Mathlib's ``lake exe cache get`` omits a
# few ``.hash`` files). Once warmed, Lake validates traces and hashes read-only under a shared lock, so untrusted
# builds, audits and ``lake serve`` never need write access to ``.lake/config`` or ``.lake/packages``.
# Runs at most once per workspace (sentinel ``.lake/.pf-deps-warmed``, mode 0444 inside the read-only ``.lake`` dir)
# and NEVER compiles or elaborates worker code (``lake env`` with no command; ``"$sysroot/bin/lake" build --no-build``
# on required pinned packages only).
pf_ensure_lake_config() {
  local c p
  if [ -L "$ws/.lake" ] || [ -L "$ws/.lake/.pf-deps-warmed" ]; then
    echo "pf-sandbox: $ws/.lake or .pf-deps-warmed is a symlink; refusing" >&2
    return __PF_FAIL__
  fi
  if [ -L "$ws/.lake/config" ] || { [ -e "$ws/.lake/config" ] && [ ! -d "$ws/.lake/config" ]; }; then
    echo "pf-sandbox: $ws/.lake/config is not a real directory; refusing to grant write access" >&2
    return __PF_FAIL__
  fi
  if [ -L "$ws/.lake/packages" ] || { [ -e "$ws/.lake/packages" ] && [ ! -d "$ws/.lake/packages" ]; }; then
    echo "pf-sandbox: $ws/.lake/packages is not a real directory; refusing to grant write access" >&2
    return __PF_FAIL__
  fi
  [ -f "$ws/.lake/.pf-deps-warmed" ] && return 0
  local has_lean_cfg=0 has_pkgs=0
  if [ -f "$ws/lakefile.lean" ] || { [ -d "$ws/.lake/packages" ] && find "$ws/.lake/packages" -maxdepth 3 -name lakefile.lean 2>/dev/null | head -n 1 | grep -q .; }; then
    has_lean_cfg=1
  fi
  if [ -d "$ws/.lake/packages" ] && [ -f "$ws/lake-manifest.json" ] && find "$ws/.lake/packages" -mindepth 1 -maxdepth 1 -type d 2>/dev/null | head -n 1 | grep -q .; then
    has_pkgs=1
  fi
  if [ "$has_lean_cfg" = 0 ] && [ "$has_pkgs" = 0 ]; then
    return 0
  fi
  if [ "$has_lean_cfg" = 1 ]; then
    mkdir -p "$ws/.lake/config" 2>/dev/null
    if [ -L "$ws/.lake" ] || [ -L "$ws/.lake/config" ] || [ ! -d "$ws/.lake/config" ] \
      || ! c="$(cd "$ws/.lake/config" 2>/dev/null && pwd -P)" || [ "$c" != "$ws/.lake/config" ]; then
      echo "pf-sandbox: $ws/.lake/config is not a real directory inside the workspace; refusing to grant write access" >&2
      return __PF_FAIL__
    fi
    local PF_RW=("$ws/.lake/config" "$PF_SCRATCH" /dev/null) PF_RO_FILES=()
    ( unset LEAN_PATH LEAN_SRC_PATH; TMPDIR="$PF_SCRATCH" pf_sandbox_run "$sysroot/bin/lake" env </dev/null >/dev/null 9>&- ) || return $?
  fi
  local can_mark=1
  if [ "$has_pkgs" = 1 ]; then
    if ! p="$(cd "$ws/.lake/packages" 2>/dev/null && pwd -P)" || [ "$p" != "$ws/.lake/packages" ]; then
      echo "pf-sandbox: $ws/.lake/packages is not a real directory inside the workspace; refusing to grant write access" >&2
      return __PF_FAIL__
    fi
    local dep_targets=() t py
    if py="$(command -v python3 2>/dev/null)" && [ -n "$py" ]; then
      while IFS= read -r t; do [ -n "$t" ] && dep_targets+=("@$t"); done < <(
        "$py" -I -c 'import json,os,re,sys
ws=sys.argv[1]; names=[]
toml_p=os.path.join(ws,"lakefile.toml")
if os.path.isfile(toml_p) and not os.path.exists(os.path.join(ws,"lakefile.lean")):
    try:
        import tomllib
        d=tomllib.loads(open(toml_p,encoding="utf-8").read())
        for r in d.get("require") or []:
            if isinstance(r,dict) and isinstance(r.get("name"),str):
                names.append(r["name"])
    except Exception:
        pass
if not names:
    try:
        m=json.load(open(os.path.join(ws,"lake-manifest.json"),encoding="utf-8"))
        for p in m.get("packages") or []:
            if isinstance(p,dict) and isinstance(p.get("name"),str):
                names.append(p["name"])
    except Exception:
        pass
seen=set()
for n in names:
    if n not in seen and re.fullmatch(r"[A-Za-z_][A-Za-z0-9_.-]*", n):
        seen.add(n); print(n)' "$ws" 2>/dev/null
      )
    else
      can_mark=0
    fi
    if [ "${#dep_targets[@]}" -gt 0 ]; then
      local PF_RW=("$ws/.lake/packages" "$PF_SCRATCH" /dev/null) PF_RO_FILES=()
      [ -d "$ws/.lake/config" ] && [ ! -L "$ws/.lake/config" ] && PF_RW+=("$ws/.lake/config")
      mkdir -p "$PF_SCRATCH/lake-cache" || return 1
      ( unset LEAN_PATH LEAN_SRC_PATH; TMPDIR="$PF_SCRATCH" LAKE_NO_CACHE=true LAKE_CACHE_DIR="$PF_SCRATCH/lake-cache" \
        pf_sandbox_run "$sysroot/bin/lake" build --no-build "${dep_targets[@]}" </dev/null >/dev/null 9>&- )
      local wrc=$?
      case "$wrc" in
        __PF_FAIL__|__PF_REAP_FAIL__) return "$wrc" ;;
        0|3) ;; # 0 = up to date; 3 = Lake noBuildCode (unbuilt optional target skipped, hashes written)
        *) can_mark=0 ;;
      esac
    fi
  fi
  if [ "$can_mark" = 1 ]; then
    : > "$ws/.lake/.pf-deps-warmed" && chmod 0444 "$ws/.lake/.pf-deps-warmed" 2>/dev/null
  fi
  return 0
}
"""


def _sandbox_metadata(backend: str, info: str) -> dict[str, Any]:
    """What the selected confinement backend guarantees (see ``LeanRunner.probe_build_sandbox``)."""
    fields = dict(part.split("=", 1) for part in info.split() if "=" in part)
    abi: Optional[int] = None
    if backend == "landlock":
        try:
            abi = int(fields.get("abi", ""))
        except ValueError:
            abi = None
    seccomp = fields.get("seccomp", "") if backend in ("landlock", "bwrap") else ""
    # Landlock: the launcher reports its seccomp table, the subreaper and the process-group lock (``pgroup=1``:
    # setsid/setpgid are no-ops, so the group kill reaches every descendant).
    landlock_ok = (
        backend == "landlock" and bool(seccomp) and fields.get("subreaper") == "1" and fields.get("pgroup") == "1"
    )
    return {
        "landlock_abi": abi,
        "seccomp": seccomp,
        "network_confined": backend in ("bwrap", "sandbox-exec") or landlock_ok,
        # bwrap only with its seccomp filter: without ``socket(2)`` denied, pathname unix sockets outside the tmpfs
        # masks (``~/.docker/desktop/docker.sock``, ``/nix/var/nix/daemon-socket``, ...) would stay reachable.
        "host_ipc_confined": (backend == "bwrap" and bool(seccomp)) or landlock_ok,
        "descendants_reaped": backend == "bwrap" or landlock_ok,
        # bwrap: PID namespace (no host pid is visible). Landlock: ``LANDLOCK_SCOPE_SIGNAL`` exists only on ABI >= 6;
        # below that only the supervisor itself is protected (seccomp guard), not other same-uid host processes.
        "signal_scoped": backend == "bwrap" or (landlock_ok and (abi or 0) >= 6),
    }


def allow_unsandboxed_build() -> bool:
    """Operator opt-out (``PROOF_FINDER_ALLOW_UNSANDBOXED_BUILD=1``) for hosts with no confinement backend."""
    return str(os.environ.get(_ALLOW_UNSANDBOXED_ENV) or "").strip() == "1"


def allow_best_effort_sandbox() -> bool:
    """Operator opt-in (``PROOF_FINDER_ALLOW_BEST_EFFORT_SANDBOX=1``) for hosts whose only working backend is best
    effort (``host_ipc_confined`` False: macOS ``sandbox-exec``, bwrap without its seccomp filter). Without it such a
    host fails closed. ``PROOF_FINDER_ALLOW_UNSANDBOXED_BUILD=1`` implies it inside the shell library (a best-effort
    sandbox is strictly better than none), so this reports only the explicit opt-in."""
    return str(os.environ.get(_ALLOW_BEST_EFFORT_ENV) or "").strip() == "1"


def sandbox_shell_prelude(
    *, allow_unsandboxed: Optional[bool] = None, allow_best_effort: Optional[bool] = None
) -> str:
    """Bash text defining the confinement library (see ``_SANDBOX_SHELL_LIB``); contains no caller data."""
    allow = allow_unsandboxed_build() if allow_unsandboxed is None else bool(allow_unsandboxed)
    best_effort = allow_best_effort_sandbox() if allow_best_effort is None else bool(allow_best_effort)
    lib = (
        _SANDBOX_SHELL_LIB.replace("__PF_LANDLOCK_PY__", _LANDLOCK_LAUNCHER_PY.strip("\n"))
        .replace("__PF_SECCOMP_GEN_PY__", _SECCOMP_GEN_PY.strip("\n"))
        .replace("__PF_FAIL__", str(SANDBOX_FAIL_EXIT))
        .replace("__PF_REAP_FAIL__", str(SANDBOX_REAP_FAIL_EXIT))
    )
    return (
        f"PF_ALLOW_UNSANDBOXED={'1' if allow else '0'}\n"
        f"PF_ALLOW_BEST_EFFORT={'1' if best_effort else '0'}\n" + lib
    )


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

    # A real runner really compiles ``.olean`` files, so build-artifact integrity checks (``Challenge.olean`` digests,
    # workspace config digests, ``.lake/build`` hygiene) always apply to it. Test doubles that only simulate builds
    # do not set this.
    compiles_oleans = True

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
        new_session: bool = False,
    ) -> subprocess.Popen[bytes]:
        """Spawn a long-lived process (such as ``lake serve``) with binary pipes."""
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
        is_windows = platform.system().lower() == "windows"
        return subprocess.Popen(
            cmd,
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            env=env,
            creationflags=_NO_WINDOW if is_windows else 0,
            # Own process group on POSIX, so the whole tree (e.g. ``lake serve`` and its ``lean --server`` workers)
            # can be signalled together on shutdown (``LeanLspSession.close``).
            start_new_session=new_session and not is_windows,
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

    def probe_build_sandbox(self) -> dict[str, Any]:
        """Which OS confinement backend confined Lean runs (build, audit, ``lake serve``) would use right now.

        ``backend`` is ``bwrap`` / ``landlock`` / ``sandbox-exec``, ``none`` when no backend works but the operator
        opted out (``PROOF_FINDER_ALLOW_UNSANDBOXED_BUILD=1``), or ``""`` when no backend works (confined runs then
        fail closed); ``error`` names every unavailable backend. Both keys are unchanged from earlier versions.
        ``available`` is ``bool(backend)``: whether confined runs would start at all. A best-effort backend
        (``host_ipc_confined`` False: macOS ``sandbox-exec``, bwrap without its seccomp filter) is selected only on
        operator opt-in (``PROOF_FINDER_ALLOW_BEST_EFFORT_SANDBOX=1``, or ``PROOF_FINDER_ALLOW_UNSANDBOXED_BUILD=1``);
        without it ``backend`` is ``""``, ``available`` False and ``error`` says so.

        Additional metadata describing what the selected backend actually confines:
          * ``landlock_abi``: the kernel's Landlock ABI (Landlock backend only, else ``None``);
          * ``seccomp``: the architecture whose verified syscall table the seccomp filter uses (Landlock launcher, and
            bwrap via ``--seccomp``); ``""`` when no seccomp filter is installed;
          * ``network_confined``: no network socket can be used (bwrap: empty network namespace; Landlock: ``socket(2)``
            denied by seccomp on EVERY ABI; sandbox-exec: ``(deny network*)``);
          * ``host_ipc_confined``: host pathname/abstract IPC endpoints are unreachable (bwrap: ``socket(2)`` denied by
            its seccomp filter plus net/IPC namespaces and masked ``/run``; Landlock: ``socket(2)`` denied). ``False``
            for bwrap running without its filter and for sandbox-exec, whose ``(allow default)`` profile still permits
            ``mach-lookup``;
          * ``descendants_reaped``: no process started by a confined command outlives it (bwrap: PID namespace;
            Landlock: subreaper supervisor that group-kills the command's process group, which no descendant can
            leave). ``False`` for sandbox-exec and ``none``;
          * ``signal_scoped``: confined code cannot signal host processes (bwrap: PID namespace; Landlock: ABI >= 6
            ``LANDLOCK_SCOPE_SIGNAL``). On Landlock ABI < 6 only the supervisor is protected (``False``); ``False``
            for sandbox-exec and ``none``.
        """
        script = sandbox_shell_prelude() + (
            "if pf_sandbox_select 2>/dev/null; then printf 'backend=%s\\n' \"$PF_SANDBOX\"; "
            "else printf 'backend=\\n'; fi\n"
            "printf 'error=%s\\n' \"$PF_SANDBOX_ERROR\"\n"
            "printf 'info=%s\\n' \"$PF_SANDBOX_INFO\"\n"
        )
        try:
            rc, out, err = self.run_bash(script, timeout=60)
        except Exception as exc:
            return {"backend": "", "error": str(exc), "available": False, **_sandbox_metadata("", "")}
        info: dict[str, str] = {}
        for line in out.splitlines():
            if "=" in line:
                k, v = line.split("=", 1)
                info.setdefault(k.strip(), v.strip())
        if rc != 0 and "backend" not in info:
            err_msg = (err or out).strip()[-240:] or f"sandbox probe failed (rc={rc})"
            return {"backend": "", "error": err_msg, "available": False, **_sandbox_metadata("", "")}
        backend = info.get("backend", "")
        return {
            "backend": backend,
            "error": info.get("error", ""),
            "available": bool(backend),
            **_sandbox_metadata(backend, info.get("info", "")),
        }

    def probe_environment(self, *, include_paths: bool = False) -> dict[str, Any]:
        """Inspect runner health: Lean, Lake, comparator, bwrap, build sandbox, nanoda, rg, Mathlib template."""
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
        build_sandbox = self.probe_build_sandbox()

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
            # Confinement for lake build / audit / lake serve ("" = none works: those runs fail closed).
            "build_sandbox": build_sandbox["backend"],
            "build_sandbox_error": build_sandbox["error"],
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
