"""Isolation guarantees of the math_python sandbox (no Lean required).

The sandbox is advertised as untrusted-code containment, but a bare ``--ro-bind / /``
only makes the filesystem read-only: the invoking user's home directory - SSH keys,
cloud credentials, ``.netrc``/``.git-credentials``, agent auth stores - stayed readable,
so a model-written snippet could print them into the transcript. These tests pin the
confidentiality and resource limits that ``runner.math_python`` must keep.
"""

from __future__ import annotations

import importlib
import os
import shutil

import pytest

pytestmark = pytest.mark.skipif(shutil.which("bwrap") is None, reason="bubblewrap not installed")


def _runner(pf_pkg, workspaces_root: str, mode: str = "local"):
    runner_mod = importlib.import_module(f"{pf_pkg}.runner")
    return runner_mod, runner_mod.LeanRunner(runner_mod.RunnerConfig(mode=mode, workspaces_root=workspaces_root))


def test_math_python_hides_home_directory_secrets(tmp_path, monkeypatch, pf_pkg):
    """A secret in $HOME must not be readable from inside the sandbox."""
    fake_home = tmp_path / "home"
    fake_home.mkdir()
    (fake_home / ".ssh").mkdir()
    (fake_home / ".ssh" / "id_ed25519").write_text("PRIVATE-KEY\n", encoding="utf-8")
    (fake_home / ".netrc").write_text("machine example.invalid password hunter2\n", encoding="utf-8")
    monkeypatch.setenv("HOME", str(fake_home))

    runner_mod, runner = _runner(pf_pkg, str(tmp_path / "ws"))
    code = (
        "import os\n"
        "for p in ['.ssh/id_ed25519', '.netrc']:\n"
        "    try:\n"
        "        open(os.path.join(os.path.expanduser('~'), p)).read()\n"
        "    except OSError:\n"
        "        print('blocked', p)\n"
        "    else:\n"
        "        print('LEAKED', p)\n"
    )

    result = runner.run_math_python(code, timeout=30)

    if result["sandbox"] != "bwrap":
        pytest.skip("bwrap cannot create a namespace in this environment")
    assert result["ok"] is True, result
    # HOME is remapped to /tmp inside the sandbox, so the host home is gone entirely.
    assert "LEAKED" not in result["stdout"], result["stdout"]


def test_math_python_applies_resource_limits(tmp_path, pf_pkg):
    """A generated snippet must not be able to allocate without bound."""
    runner_mod, runner = _runner(pf_pkg, str(tmp_path / "ws"))
    code = "import resource\nprint('as_limit', resource.getrlimit(resource.RLIMIT_AS)[0])\n"

    result = runner.run_math_python(code, timeout=30)

    if result["sandbox"] != "bwrap":
        pytest.skip("bwrap cannot create a namespace in this environment")
    assert result["ok"] is True, result
    limit = int(result["stdout"].split("as_limit")[1].split()[0])
    assert 0 < limit <= 8 * 1024**3, f"address space limit not applied: {limit}"


def test_math_python_keeps_workspace_visible_inside_masked_home(tmp_path, monkeypatch, pf_pkg):
    """Masking $HOME must not hide the workspace root when it lives under $HOME."""
    fake_home = tmp_path / "home"
    ws_root = fake_home / "proof-finder-workspaces"
    ws_root.mkdir(parents=True)
    (ws_root / "marker.txt").write_text("ok\n", encoding="utf-8")
    monkeypatch.setenv("HOME", str(fake_home))

    runner_mod, runner = _runner(pf_pkg, str(ws_root))
    code = f"import os\nprint('marker', os.path.exists({str(ws_root / 'marker.txt')!r}))\n"

    result = runner.run_math_python(code, timeout=30)

    if result["sandbox"] != "bwrap":
        pytest.skip("bwrap cannot create a namespace in this environment")
    assert result["ok"] is True, result
    assert "marker True" in result["stdout"], result["stdout"]


def test_math_python_runs_in_its_own_pid_namespace(tmp_path, pf_pkg):
    """Without PID isolation /proc/<host-pid>/root hands back the masked home directory."""
    runner_mod, runner = _runner(pf_pkg, str(tmp_path / "ws"))
    code = "import os\nprint('proc_entries', len(os.listdir('/proc')))\n"

    result = runner.run_math_python(code, timeout=30)

    if result["sandbox"] != "bwrap":
        pytest.skip("bwrap cannot create a namespace in this environment")
    assert result["ok"] is True, result
    assert "proc_entries 0" in result["stdout"], result["stdout"]


def test_math_python_masks_directories_outside_home(tmp_path, monkeypatch, pf_pkg):
    """Container images keep credentials outside $HOME; PF_SANDBOX_MASK must hide them."""
    secrets = tmp_path / "agent-state"
    secrets.mkdir()
    (secrets / "token").write_text("api-key\n", encoding="utf-8")
    monkeypatch.setenv("PF_SANDBOX_MASK", str(secrets))

    runner_mod, runner = _runner(pf_pkg, str(tmp_path / "ws"))
    code = (
        "import os\n"
        f"p = {str(secrets / 'token')!r}\n"
        "try:\n"
        "    print('len', len(open(p).read()))\n"
        "except OSError:\n"
        "    print('blocked')\n"
    )

    result = runner.run_math_python(code, timeout=30)

    if result["sandbox"] != "bwrap":
        pytest.skip("bwrap cannot create a namespace in this environment")
    assert result["ok"] is True, result
    assert "len 0" in result["stdout"] or "blocked" in result["stdout"], result["stdout"]


def test_math_python_refuses_a_workspace_that_contains_home(tmp_path, monkeypatch, pf_pkg):
    """Masking $HOME would hide the workspace; re-exposing it would undo the mask. Refuse."""
    fake_home = tmp_path / "home"
    fake_home.mkdir()
    monkeypatch.setenv("HOME", str(fake_home))

    runner_mod, runner = _runner(pf_pkg, str(fake_home))
    result = runner.run_math_python("print('SHOULD NOT RUN')", timeout=30)

    assert result["sandbox"] == "refused", result
    assert result["ok"] is False
    assert "SHOULD NOT RUN" not in result["stdout"]
    assert "refusing to sandbox" in result["stderr"], result["stderr"]


def test_math_python_fails_closed_when_namespaces_are_rejected(tmp_path, monkeypatch, pf_pkg):
    """A rejected flag must not degrade into unsandboxed execution."""
    shim = tmp_path / "shim"
    shim.mkdir()
    fake = shim / "bwrap"
    fake.write_text("#!/bin/sh\nexit 1\n", encoding="utf-8")
    fake.chmod(0o755)
    monkeypatch.setenv("PATH", f"{shim}:{os.environ.get('PATH', '')}")

    runner_mod, runner = _runner(pf_pkg, str(tmp_path / "ws"))
    result = runner.run_math_python("print('SHOULD NOT RUN')", timeout=30)

    assert result["sandbox"] == "refused", result
    assert result["ok"] is False
    assert "SHOULD NOT RUN" not in result["stdout"]
