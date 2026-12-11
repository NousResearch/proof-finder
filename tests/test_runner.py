"""Unit tests for the math_python sandbox bridge (no Lean required)."""

from __future__ import annotations

import importlib
import os
import stat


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
    assert "--" in cmd
    dash_idx = cmd.index("--")
    assert cmd[dash_idx + 1] == cfg.ssh_target
    remote_cmd = cmd[dash_idx + 2]

    # Verify socket path respects macOS's 104-byte Unix domain socket path limit.
    cp_opts = [c for c in cmd if c.startswith("ControlPath=")]
    if cp_opts:
        assert len(cp_opts[0].split("=", 1)[1]) < 104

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


def test_ssh_spawn_detached_bash_uses_nohup_and_returns_remote_pid(pf_pkg):
    """In ssh mode, spawn_detached_bash detaches via remote nohup and returns the remote PID."""
    runner_mod = importlib.import_module(f"{pf_pkg}.runner")
    r = runner_mod.LeanRunner(runner_mod.RunnerConfig(mode="ssh", ssh_target="colab-proofs"))

    seen: dict = {}

    def fake_run_bash(script, *, args=None, cwd=None, stdin_text=None, timeout=120):
        seen["script"] = script
        seen["args"] = list(args or [])
        return 0, "42424\n", ""

    r.run_bash = fake_run_bash
    pid = r.spawn_detached_bash("lake comparator", args=["--paranoid"], cwd="/content/ws")
    assert pid == 42424
    assert "nohup" in seen["script"]
    assert seen["args"][1] == "/content/ws"
    assert seen["args"][2] == "--paranoid"
