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


def test_ssh_runner_config_quoting_and_control_master(monkeypatch, pf_pkg):
    """SSH runner quotes arbitrary scripts/args safely and builds short ControlMaster socket paths."""
    import subprocess

    runner_mod = importlib.import_module(f"{pf_pkg}.runner")
    monkeypatch.setenv("PROOF_FINDER_RUNNER_MODE", "ssh")
    monkeypatch.setenv("PROOF_FINDER_SSH_TARGET", "colab-very-long-hostname-for-testing-socket-length.example.internal")
    monkeypatch.setenv("PROOF_FINDER_SSH_CONTROL_PERSIST", "300")
    monkeypatch.setenv("PROOF_FINDER_SSH_EXTRA_ARGS", "-i ~/.ssh/custom_key -p 2222")

    cfg = runner_mod.load_runner_config()
    assert cfg.effective_mode == "ssh"
    assert cfg.ssh_target.startswith("colab-very-long")
    assert cfg.ssh_control_persist == 300
    assert cfg.ssh_extra_args == ("-i", "~/.ssh/custom_key", "-p", "2222")

    r = runner_mod.LeanRunner(cfg)
    script = 'printf "%s|%s\\n" "$1" "$2"'
    weird_arg1 = "hello 'single' \"double\" $HOME `uname`"
    weird_arg2 = "line1\nline2"
    cmd = r._base_cmd(script, [weird_arg1, weird_arg2])

    assert cmd[0] == "ssh"
    assert "-i" in cmd and "~/.ssh/custom_key" in cmd
    # OpenSSH options are first-match-wins; ssh_extra_args must precede default keepalives.
    assert cmd.index("-i") < cmd.index("ServerAliveInterval=30")
    assert cmd.index("BatchMode=yes") < cmd.index("-i")
    assert "--" in cmd
    dash_idx = cmd.index("--")
    assert cmd[dash_idx + 1] == cfg.ssh_target
    remote_cmd = cmd[dash_idx + 2]

    # Verify socket path respects macOS's 104-byte Unix domain socket path limit.
    cp_opts = [c for c in cmd if c.startswith("ControlPath=")]
    if cp_opts:
        assert len(cp_opts[0].split("=", 1)[1]) < 104

    if os.name == "posix":
        # Execute the exact remote shell string locally via /bin/sh -c to prove byte-exact argument survival.
        proc = subprocess.run(["/bin/sh", "-c", remote_cmd], capture_output=True, text=True, check=True)
        assert proc.stdout == f"{weird_arg1}|{weird_arg2}\n"


def test_ssh_runner_requires_target_and_disables_control_master_at_zero(pf_pkg):
    """Missing ssh_target fails cleanly in probe_environment and _base_cmd; persist=0 omits ControlMaster."""
    runner_mod = importlib.import_module(f"{pf_pkg}.runner")

    r_missing = runner_mod.LeanRunner(runner_mod.RunnerConfig(mode="ssh", ssh_target=""))
    env = r_missing.probe_environment()
    assert env["ready"] is False
    assert env["runner_mode"] == "ssh"
    assert "ssh_target" in env["error"]

    r_no_cm = runner_mod.LeanRunner(
        runner_mod.RunnerConfig(mode="ssh", ssh_target="box", ssh_control_persist=0)
    )
    cmd = r_no_cm._base_cmd("echo hi", [])
    assert not any(tok.startswith("ControlMaster=") for tok in cmd)


def test_ssh_spawn_detached_bash_uses_nohup_and_returns_remote_pid(tmp_path, pf_pkg):
    """In ssh mode, spawn_detached_bash detaches via remote nohup, forwards args, and emits a PID."""
    import subprocess
    import time

    runner_mod = importlib.import_module(f"{pf_pkg}.runner")
    r = runner_mod.LeanRunner(runner_mod.RunnerConfig(mode="ssh", ssh_target="colab-proofs"))

    seen: dict = {}

    def fake_run_bash(script, *, args=None, cwd=None, stdin_text=None, timeout=120):
        seen["script"] = script
        seen["args"] = list(args or [])
        return 0, "42424\n", ""

    r.run_bash = fake_run_bash
    out_file = tmp_path / "out.txt"
    pid = r.spawn_detached_bash('printf "%s|%s" "$1" "$2" > "$3"', args=["--paranoid", "val", str(out_file)], cwd=str(tmp_path))
    assert pid == 42424
    assert "nohup" in seen["script"]
    assert seen["args"][1] == str(tmp_path)
    assert seen["args"][2:5] == ["--paranoid", "val", str(out_file)]

    if os.name == "posix":
        # Actually execute the generated detached wrapper locally to verify ${@:2} forwarding and PID output.
        proc = subprocess.run(
            ["bash", "-c", seen["script"], "pf_detached", *seen["args"]],
            capture_output=True,
            text=True,
            timeout=10,
            check=True,
        )
        child_pid = int(proc.stdout.strip().splitlines()[-1])
        assert child_pid > 0
        for _ in range(40):
            if out_file.exists() and out_file.read_text() == "--paranoid|val":
                break
            time.sleep(0.05)
        assert out_file.read_text() == "--paranoid|val"


@pytest.mark.skipif(os.name != "posix", reason="POSIX 0700 permissions, symlinks, and Unix socket path limits")
def test_ssh_control_socket_dir_per_uid_0700_and_fallback(monkeypatch, pf_pkg):
    """ControlMaster sockets live in a 0700 per-UID dir (<86 bytes) with symlink/owner fallback."""
    import shutil
    import tempfile
    from pathlib import Path

    runner_mod = importlib.import_module(f"{pf_pkg}.runner")
    uid = getattr(os, "getuid", lambda: 0)()

    # 1. Normal deterministic per-UID 0700 directory under a short temp dir.
    short_root = Path(tempfile.mkdtemp(prefix="pf-t-", dir="/tmp" if Path("/tmp").is_dir() else None))
    created_fallbacks: list[Path] = []
    try:
        monkeypatch.setattr(tempfile, "gettempdir", lambda: str(short_root))
        runner_mod._SSH_CONTROL_FALLBACK_DIRS.clear()
        r = runner_mod.LeanRunner(
            runner_mod.RunnerConfig(mode="ssh", ssh_target="colab-very-long-hostname.example.internal")
        )
        sock_path = Path(r._ssh_control_path())
        assert len(str(sock_path)) < 86
        assert sock_path.name.endswith(".sock")
        assert len(sock_path.stem) == 12
        sock_dir = sock_path.parent
        assert sock_dir == short_root / f"pf-ssh-{uid}"
        st = os.lstat(sock_dir)
        assert stat.S_ISDIR(st.st_mode)
        assert not stat.S_ISLNK(st.st_mode)
        assert stat.S_IMODE(st.st_mode) == 0o700
        if hasattr(os, "getuid"):
            assert st.st_uid == uid

        # 2. Symlink at deterministic path must NOT be followed; falls back to cached private mkdtemp.
        shutil.rmtree(sock_dir)
        decoy = short_root / "decoy"
        decoy.mkdir()
        sock_dir.symlink_to(decoy)
        fb_sock1 = Path(r._ssh_control_path())
        fb_sock2 = Path(r._ssh_control_path())
        created_fallbacks.append(fb_sock1.parent)
        assert fb_sock1 == fb_sock2
        assert fb_sock1.parent != sock_dir
        assert fb_sock1.parent != decoy
        assert len(str(fb_sock1)) < 86
        fb_st = os.lstat(fb_sock1.parent)
        assert stat.S_ISDIR(fb_st.st_mode)
        assert stat.S_IMODE(fb_st.st_mode) == 0o700

        # 3. Foreign-UID directory must also trigger private mkdtemp fallback.
        if hasattr(os, "getuid"):
            sock_dir.unlink()
            sock_dir.mkdir(mode=0o700)
            runner_mod._SSH_CONTROL_FALLBACK_DIRS.clear()
            real_lstat = os.lstat

            class _FakeStat:
                def __init__(self, inner, st_uid):
                    self._inner = inner
                    self.st_uid = st_uid

                def __getattr__(self, name):
                    return getattr(self._inner, name)

            def fake_lstat(p, *args, **kwargs):
                st_res = real_lstat(p, *args, **kwargs)
                if not kwargs.get("dir_fd") and Path(p) == sock_dir:
                    return _FakeStat(st_res, uid + 9999)
                return st_res

            monkeypatch.setattr(os, "lstat", fake_lstat)
            try:
                fb_owner = Path(r._ssh_control_path())
            finally:
                monkeypatch.setattr(os, "lstat", real_lstat)
            created_fallbacks.append(fb_owner.parent)
            assert fb_owner.parent != sock_dir
            assert len(str(fb_owner)) < 86
            assert stat.S_IMODE(real_lstat(fb_owner.parent).st_mode) == 0o700

        # 4. macOS-style ~50-char TMPDIR where primary candidate fits (<86) but mkdtemp fallback
        #    would exceed 86 bytes (leaving <17 bytes for OpenSSH's ControlMaster suffix): must redirect to /tmp.
        if Path("/tmp").is_dir():
            target_len = 86 - len(f"/pf-ssh-{uid}/" + "0" * 12 + ".sock") - 4
            pad = max(1, target_len - len(str(short_root)) - 1)
            med_root = short_root / ("a" * pad)
            med_root.mkdir(parents=True, exist_ok=True)
            med_candidate = med_root / f"pf-ssh-{uid}"
            if len(str(med_candidate / ("0" * 12 + ".sock"))) < 86:
                assert len(str(med_root / f"pf-ssh-{uid}-xxxxxxxx" / ("0" * 12 + ".sock"))) >= 86
                med_candidate.symlink_to(decoy)
                monkeypatch.setattr(tempfile, "gettempdir", lambda: str(med_root))
                runner_mod._SSH_CONTROL_FALLBACK_DIRS.clear()
                fb_long = Path(r._ssh_control_path())
                created_fallbacks.append(fb_long.parent)
                assert fb_long.parent.parent == Path("/tmp")
                assert len(str(fb_long)) < 86

            # 5. TMPDIR containing whitespace or '%' breaks OpenSSH ControlPath parsing; redirect to /tmp.
            for bad_name in ("dir with space", "dir%100"):
                bad_root = short_root / bad_name
                bad_root.mkdir(parents=True, exist_ok=True)
                monkeypatch.setattr(tempfile, "gettempdir", lambda r=bad_root: str(r))
                runner_mod._SSH_CONTROL_FALLBACK_DIRS.clear()
                safe_sock = Path(r._ssh_control_path())
                assert safe_sock.parent.parent == Path("/tmp")
                assert not any(ch.isspace() or ch == "%" for ch in str(safe_sock))
    finally:
        runner_mod._SSH_CONTROL_FALLBACK_DIRS.clear()
        for fb in created_fallbacks:
            shutil.rmtree(fb, ignore_errors=True)
        shutil.rmtree(short_root, ignore_errors=True)


def test_ssh_extra_args_malformed_quote_graceful_fallback(monkeypatch, caplog, pf_pkg):
    """Unbalanced quotes in PROOF_FINDER_SSH_EXTRA_ARGS warn and fall back to empty tuple."""
    import logging

    runner_mod = importlib.import_module(f"{pf_pkg}.runner")
    monkeypatch.setenv("PROOF_FINDER_RUNNER_MODE", "ssh")
    monkeypatch.setenv("PROOF_FINDER_SSH_TARGET", "colab-proofs")
    monkeypatch.setenv("PROOF_FINDER_SSH_EXTRA_ARGS", '-i "/unclosed/quote')

    with caplog.at_level(logging.WARNING, logger=runner_mod.__name__):
        cfg = runner_mod.load_runner_config()

    assert cfg.ssh_extra_args == ()
    assert any("ssh_extra_args" in rec.message for rec in caplog.records)


@pytest.mark.skipif(os.name != "posix", reason="POSIX shell and symlinked PATH test")
def test_file_sha256_shasum_fallback(tmp_path, pf_pkg):
    """Non-local file_sha256 falls back to `shasum -a 256` when `sha256sum` is absent."""
    import hashlib
    import subprocess

    runner_mod = importlib.import_module(f"{pf_pkg}.runner")
    sample = tmp_path / "challenge.lean"
    payload = b"theorem demo : True := trivial\n"
    sample.write_bytes(payload)
    expected = hashlib.sha256(payload).hexdigest()

    # Create a tiny bin dir exposing a fake shasum and masking sha256sum via PATH.
    fake_bin = tmp_path / "bin"
    fake_bin.mkdir()
    fake_shasum = fake_bin / "shasum"
    fake_shasum.write_bytes(
        (
            "#!/bin/sh\n"
            'if [ "$1" = "-a" ] && [ "$2" = "256" ]; then\n'
            f'  printf "%s  %s\\n" "{expected}" "$3"\n'
            "  exit 0\n"
            "fi\n"
            "exit 1\n"
        ).encode("utf-8")
    )
    fake_shasum.chmod(0o755)
    # Also provide awk in fake_bin (symlink to system awk) so PATH contains no sha256sum.
    import shutil

    awk_path = shutil.which("awk")
    bash_path = shutil.which("bash")
    assert awk_path is not None and bash_path is not None
    (fake_bin / "awk").symlink_to(awk_path)

    r = runner_mod.LeanRunner(runner_mod.RunnerConfig(mode="ssh", ssh_target="box"))

    def local_no_sha256sum(script, *, args=None, cwd=None, stdin_text=None, timeout=120):
        env = dict(os.environ)
        env["PATH"] = str(fake_bin)
        proc = subprocess.run(
            [bash_path, "-c", script, "_"] + list(args or []),
            capture_output=True,
            text=True,
            env=env,
            timeout=timeout,
            check=False,
        )
        return proc.returncode, proc.stdout, proc.stderr

    r.run_bash = local_no_sha256sum
    assert r.file_sha256(str(sample)) == expected


def test_paper_pipeline_ssh_hint_quotes_extra_args_and_paths(pf_pkg):
    """_wsl_hint_block quotes ssh_extra_args, target, and paper_dir safely."""
    runner_mod = importlib.import_module(f"{pf_pkg}.runner")
    paper_mod = importlib.import_module(f"{pf_pkg}.paper_pipeline")

    r = runner_mod.LeanRunner(
        runner_mod.RunnerConfig(
            mode="ssh",
            ssh_target="colab-proofs",
            ssh_extra_args=("-i", "/path/with space/id_ed25519", "-p", "2222"),
        )
    )
    hint = paper_mod._wsl_hint_block("/content/my ws", "/content/my ws/paper", r)
    assert "-i '/path/with space/id_ed25519' -p 2222" in hint
    assert "-- colab-proofs" in hint
    assert "'/content/my ws/paper'" in hint


def test_parse_extra_args_preserves_windows_backslashes(monkeypatch, pf_pkg):
    """On Windows (os.name == 'nt'), _parse_extra_args preserves backslashes in key paths."""
    runner_mod = importlib.import_module(f"{pf_pkg}.runner")
    monkeypatch.setattr(runner_mod.os, "name", "nt")

    assert runner_mod._parse_extra_args(r"-i C:\Users\me\.ssh\id_ed25519 -p 2222") == (
        "-i",
        r"C:\Users\me\.ssh\id_ed25519",
        "-p",
        "2222",
    )
    assert runner_mod._parse_extra_args(r'-i "C:\Users\me\my keys\id_ed25519" -p 2222') == (
        "-i",
        r"C:\Users\me\my keys\id_ed25519",
        "-p",
        "2222",
    )


def test_ssh_math_python_enforces_remote_timeout_wrapper(pf_pkg):
    """In ssh mode, run_math_python passes remote timeout seconds and honors __PF_TIMED_OUT=1."""
    runner_mod = importlib.import_module(f"{pf_pkg}.runner")
    r = runner_mod.LeanRunner(runner_mod.RunnerConfig(mode="ssh", ssh_target="colab-proofs"))

    seen: dict = {}

    def fake_run_bash(script, *, args=None, cwd=None, stdin_text=None, timeout=120):
        seen["script"] = script
        seen["args"] = list(args or [])
        seen["timeout"] = timeout
        return 124, "", "__PF_SANDBOX=subprocess\n__PF_TIMED_OUT=1\n"

    r.run_bash = fake_run_bash
    res = r.run_math_python("while True: pass\n", timeout=7.2)

    assert "timeout -k 5" in seen["script"]
    assert "pf_mark_timeout" in seen["script"]
    assert "\\n__PF_TIMED_OUT=1\\n" in seen["script"]
    assert seen["args"][1] == "8"
    assert seen["timeout"] == pytest.approx(17.2)
    assert res["timed_out"] is True
    assert res["exit_code"] == 124
    assert "__PF_TIMED_OUT" not in res["stderr"]

    # Partial stderr without trailing newline followed by '\n__PF_TIMED_OUT=1\n' still marks timeout cleanly.
    r.run_bash = lambda *a, **k: (124, "", "__PF_SANDBOX=subprocess\npartial progress\n__PF_TIMED_OUT=1\n")
    res_partial = r.run_math_python("import sys; sys.stderr.write('partial progress')\n", timeout=5.0)
    assert res_partial["timed_out"] is True
    assert res_partial["exit_code"] == 124
    assert "partial progress" in res_partial["stderr"]
    assert "__PF_TIMED_OUT" not in res_partial["stderr"]

    # Instant SIGKILL (e.g. OOM well before timeout) or immediate sys.exit(124) emits no marker -> timed_out=False.
    r.run_bash = lambda *a, **k: (137, "", "__PF_SANDBOX=subprocess\n")
    res_oom = r.run_math_python("x = [0] * 10**12\n", timeout=30.0)
    assert res_oom["timed_out"] is False
    assert res_oom["exit_code"] == 137

    r.run_bash = lambda *a, **k: (124, "", "__PF_SANDBOX=subprocess\n")
    res_124 = r.run_math_python("import sys; sys.exit(124)\n", timeout=30.0)
    assert res_124["timed_out"] is False
    assert res_124["exit_code"] == 124


@pytest.mark.skipif(os.name != "posix", reason="POSIX OpenSSH ControlPath probing")
def test_ssh_runner_honors_ssh_config_control_path(tmp_path, monkeypatch, pf_pkg):
    """When ssh -G reports a configured ControlPath, runner defers Control* options to ~/.ssh/config."""
    import shutil

    if shutil.which("ssh") is None:
        pytest.skip("ssh binary not available")

    runner_mod = importlib.import_module(f"{pf_pkg}.runner")

    # 1. Explicit ControlPath in ssh_config -> omit CLI -o ControlMaster/ControlPath/ControlPersist,
    #    and cache the probe verdict so repeated _base_cmd calls do not re-invoke ssh -G.
    cfg_with_cm = tmp_path / "ssh_with_cm"
    cfg_with_cm.write_text(
        "Host colab-shared\n"
        "  User root\n"
        "  ControlMaster auto\n"
        "  ControlPath /tmp/ssh-shared-%C.sock\n"
        "  ControlPersist 600\n",
        encoding="utf-8",
    )
    real_run = runner_mod.subprocess.run
    probe_calls = 0

    def counting_run(*args, **kwargs):
        nonlocal probe_calls
        probe_calls += 1
        return real_run(*args, **kwargs)

    monkeypatch.setattr(runner_mod.subprocess, "run", counting_run)
    r_shared = runner_mod.LeanRunner(
        runner_mod.RunnerConfig(
            mode="ssh",
            ssh_target="colab-shared",
            ssh_control_persist=600,
            ssh_extra_args=("-F", str(cfg_with_cm)),
        )
    )
    cmd_shared = r_shared._base_cmd("echo hi", [])
    cmd_shared_2 = r_shared._base_cmd("echo again", [])
    assert probe_calls == 1
    for cmd in (cmd_shared, cmd_shared_2):
        assert not any(tok.startswith("ControlMaster=") for tok in cmd)
        assert not any(tok.startswith("ControlPath=") for tok in cmd)
        assert not any(tok.startswith("ControlPersist=") for tok in cmd)
    monkeypatch.setattr(runner_mod.subprocess, "run", real_run)

    # 2. Empty ssh_config (-F /dev/null) -> inject proof-finder's private ControlMaster socket.
    r_unconfigured = runner_mod.LeanRunner(
        runner_mod.RunnerConfig(
            mode="ssh",
            ssh_target="colab-unconfigured",
            ssh_control_persist=600,
            ssh_extra_args=("-F", "/dev/null"),
        )
    )
    cmd_unconf = r_unconfigured._base_cmd("echo hi", [])
    assert "ControlMaster=auto" in cmd_unconf
    assert any(tok.startswith("ControlPath=") for tok in cmd_unconf)
    assert "ControlPersist=600" in cmd_unconf

    # 3. Explicit ControlPath=none in ssh_config -> treated as unconfigured; private socket injected.
    cfg_none = tmp_path / "ssh_cp_none"
    cfg_none.write_text(
        "Host colab-none\n"
        "  ControlPath none\n",
        encoding="utf-8",
    )
    r_none = runner_mod.LeanRunner(
        runner_mod.RunnerConfig(
            mode="ssh",
            ssh_target="colab-none",
            ssh_control_persist=600,
            ssh_extra_args=("-F", str(cfg_none)),
        )
    )
    cmd_none = r_none._base_cmd("echo hi", [])
    assert "ControlMaster=auto" in cmd_none
    assert any(tok.startswith("ControlPath=") for tok in cmd_none)

    # 4. Probe failure (e.g. missing ssh binary / timeout) -> safe fallback to private ControlMaster.
    def failing_run(*args, **kwargs):
        raise OSError("ssh not executable")

    monkeypatch.setattr(runner_mod.subprocess, "run", failing_run)
    r_fallback = runner_mod.LeanRunner(
        runner_mod.RunnerConfig(mode="ssh", ssh_target="colab-fallback", ssh_control_persist=300)
    )
    cmd_fb = r_fallback._base_cmd("echo hi", [])
    assert "ControlMaster=auto" in cmd_fb
    assert any(tok.startswith("ControlPath=") for tok in cmd_fb)
    assert "ControlPersist=300" in cmd_fb

    # 5. ssh_control_persist=0 skips the ssh -G probe altogether and omits Control* flags.
    called: list[bool] = []

    def fail_if_probed(*args, **kwargs):
        called.append(True)
        raise AssertionError("ssh -G must not run when ssh_control_persist=0")

    monkeypatch.setattr(runner_mod.subprocess, "run", fail_if_probed)
    r_zero = runner_mod.LeanRunner(
        runner_mod.RunnerConfig(mode="ssh", ssh_target="colab-zero", ssh_control_persist=0)
    )
    cmd_zero = r_zero._base_cmd("echo hi", [])
    assert called == []
    assert not any(tok.startswith("ControlMaster=") for tok in cmd_zero)
    assert not any(tok.startswith("ControlPath=") for tok in cmd_zero)
