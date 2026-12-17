"""Isolation guarantees of the math_python sandbox (no Lean required).

The sandbox is advertised as untrusted-code containment, but a bare ``--ro-bind / /``
only makes the filesystem read-only: the invoking user's home directory - SSH keys,
cloud credentials, ``.netrc``/``.git-credentials``, agent auth stores - stayed readable,
so a model-written snippet could print them into the transcript. These tests pin the
confidentiality and resource limits that ``runner.run_math_python`` must keep.

Canaries deliberately live outside /tmp: the sandbox mounts a fresh tmpfs there, so a canary
placed under /tmp is hidden by the mount rather than by the mask under test. They also live
outside $HOME, so "the file is missing" cannot be confused with "HOME was masked".

The module skips when bubblewrap cannot create an unprivileged namespace instead of asserting
vacuously: the earlier canaries all sat inside the masked tmpfs, so those tests passed on a
sandbox without any home masking at all.
"""

from __future__ import annotations

import importlib
import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

import pytest


def _bwrap_can_create_namespace() -> bool:
    if not sys.platform.startswith("linux") or shutil.which("bwrap") is None:
        return False
    probe = subprocess.run(
        ["bwrap", "--ro-bind", "/", "/", "--dev", "/dev", "--tmpfs", "/tmp", "--unshare-pid", "--", "/bin/true"],
        capture_output=True,
        text=True,
    )
    return probe.returncode == 0


_required = os.environ.get("PF_REQUIRE_BWRAP") == "1"
_available = _bwrap_can_create_namespace()
if _required and not _available:
    raise pytest.UsageError("PF_REQUIRE_BWRAP=1 requires working bubblewrap namespaces")

pytestmark = pytest.mark.skipif(
    not _available,
    reason="bubblewrap cannot create an unprivileged namespace on this host",
)


@pytest.fixture()
def canary_root():
    """A scratch directory outside /tmp and outside $HOME."""
    root = Path("/var/tmp")
    if not os.access(root, os.W_OK):
        if _required:
            pytest.fail("/var/tmp is required for sandbox canaries")
        pytest.skip("/var/tmp is not writable: no canary location outside the sandbox tmpfs")
    path = Path(tempfile.mkdtemp(prefix="pf-sbx-", dir=root))
    try:
        yield path
    finally:
        shutil.rmtree(path, ignore_errors=True)


def _runner(pf_pkg, workspaces_root: str, mode: str = "local", **kwargs):
    runner_mod = importlib.import_module(f"{pf_pkg}.runner")
    config = runner_mod.RunnerConfig(mode=mode, workspaces_root=workspaces_root, **kwargs)
    return runner_mod, runner_mod.LeanRunner(config)


def _read_snippet(path: Path) -> str:
    return (
        "try:\n"
        f"    print('leaked=' + open({str(path)!r}).read().strip())\n"
        "except OSError as exc:\n"
        "    print('blocked', type(exc).__name__)\n"
    )


def test_math_python_hides_home_directory_secrets(canary_root, monkeypatch, pf_pkg):
    """An absolute path into $HOME must be unreadable inside the sandbox.

    Reading $HOME/.ssh by its literal path is the attack: ``--ro-bind / /`` leaves the directory
    readable, and remapping HOME to a fresh tmp does not change that absolute path.
    """
    fake_home = canary_root / "home"
    (fake_home / ".ssh").mkdir(parents=True)
    secret = fake_home / ".ssh" / "id_ed25519"
    secret.write_text("PRIVATE-KEY-CANARY\n", encoding="utf-8")
    (fake_home / ".netrc").write_text("machine example.invalid password hunter2\n", encoding="utf-8")
    monkeypatch.setenv("HOME", str(fake_home))

    runner_mod, runner = _runner(pf_pkg, str(canary_root / "ws"))
    code = (
        "import os\n"
        f"for p in {[str(secret), str(fake_home / '.netrc')]!r}:\n"
        "    try:\n"
        "        open(p).read()\n"
        "    except OSError:\n"
        "        print('blocked', os.path.basename(p))\n"
        "    else:\n"
        "        print('LEAKED', os.path.basename(p))\n"
    )

    result = runner.run_math_python(code, timeout=60)

    assert result["sandbox"] == "bwrap", result
    assert "LEAKED" not in result["stdout"], result["stdout"]
    assert result["stdout"].count("blocked") == 2, result["stdout"]
    # Control: the same reads succeed on the host, so the assertions above mean something.
    assert secret.read_text(encoding="utf-8").startswith("PRIVATE-KEY")


def test_math_python_applies_resource_limits(canary_root, pf_pkg):
    """A generated snippet must not be able to allocate or write without bound."""
    _mod, runner = _runner(pf_pkg, str(canary_root / "ws"))
    code = (
        "import resource\n"
        "print('as_limit', resource.getrlimit(resource.RLIMIT_AS)[0])\n"
        "print('fs_limit', resource.getrlimit(resource.RLIMIT_FSIZE)[0])\n"
    )
    result = runner.run_math_python(code, timeout=30)

    assert result["sandbox"] == "bwrap", result
    lines = dict(line.split(None, 1) for line in result["stdout"].splitlines() if line.strip())
    limit = int(lines["as_limit"])
    assert 0 < limit <= 8 * 1024**3, f"address space limit not applied: {limit}"
    # bash counts `ulimit -f` in 1024-byte blocks; 64 MiB is 65536 blocks, not 131072 (128 MiB).
    assert int(lines["fs_limit"]) == 64 * 1024**2, f"file size limit not 64 MiB: {lines['fs_limit']}"


def test_math_python_keeps_workspace_visible_inside_masked_home(tmp_path, monkeypatch, pf_pkg):
    """Masking $HOME must not hide the workspace root when it lives under $HOME."""
    fake_home = tmp_path / "home"
    ws_root = fake_home / "proof-finder-workspaces"
    ws_root.mkdir(parents=True)
    (ws_root / "marker.txt").write_text("ok\n", encoding="utf-8")
    monkeypatch.setenv("HOME", str(fake_home))

    _mod, runner = _runner(pf_pkg, str(ws_root))
    code = f"import os\nprint('marker', os.path.exists({str(ws_root / 'marker.txt')!r}))\n"

    result = runner.run_math_python(code, timeout=30)

    assert result["sandbox"] == "bwrap", result
    assert "marker True" in result["stdout"], result["stdout"]


def test_math_python_runs_in_its_own_pid_namespace(canary_root, pf_pkg):
    """``os.getpid() <= 2`` proves the pid namespace; an empty /proc only proves ``--tmpfs /proc``.

    Without PID isolation ``/proc/<host-pid>/root`` hands back the masked home directory.
    """
    _mod, runner = _runner(pf_pkg, str(canary_root / "ws"))
    result = runner.run_math_python("import os\nprint('pid', os.getpid())\n", timeout=30)

    assert result["sandbox"] == "bwrap", result
    tokens = result["stdout"].split()
    assert tokens and tokens[0] == "pid", result["stdout"]
    assert int(tokens[1]) <= 2, f"still in the host pid namespace: {result['stdout']}"
    assert result["python"].endswith("python") or "/python" in result["python"], result["python"]


def test_math_python_masks_directories_outside_home(canary_root, pf_pkg):
    """Container images keep credentials outside $HOME; ``sandbox_mask`` must hide them."""
    agent_state = canary_root / "agent-state"
    agent_state.mkdir()
    token = agent_state / "token"
    token.write_text("API-TOKEN-CANARY\n", encoding="utf-8")

    _mod, runner = _runner(pf_pkg, str(canary_root / "ws"), sandbox_mask=str(agent_state))
    result = runner.run_math_python(_read_snippet(token), timeout=30)

    assert result["sandbox"] == "bwrap", result
    assert "leaked=" not in result["stdout"], result["stdout"]
    assert token.read_text(encoding="utf-8").startswith("API-TOKEN")


def test_mask_entries_are_not_glob_expanded(canary_root, pf_pkg):
    """A mask entry containing ``*`` is a path, not a glob: expanding it masks every sibling."""
    keep = canary_root / "keep"
    keep.mkdir()
    ordinary = keep / "notes.txt"
    ordinary.write_text("ORDINARY-FILE\n", encoding="utf-8")

    _mod, runner = _runner(pf_pkg, str(canary_root / "ws"), sandbox_mask=str(canary_root / "*"))
    result = runner.run_math_python(_read_snippet(ordinary), timeout=30)

    assert result["sandbox"] == "bwrap", result
    assert "ORDINARY-FILE" in result["stdout"], result["stdout"]


def test_math_python_refuses_a_workspace_that_contains_home(tmp_path, monkeypatch, pf_pkg):
    """Masking $HOME would hide the workspace; re-exposing it would undo the mask. Refuse."""
    fake_home = tmp_path / "home"
    fake_home.mkdir()
    monkeypatch.setenv("HOME", str(fake_home))

    _mod, runner = _runner(pf_pkg, str(fake_home))
    result = runner.run_math_python("print('SHOULD NOT RUN')", timeout=30)

    assert result["sandbox"] == "refused", result
    assert result["ok"] is False
    assert "SHOULD NOT RUN" not in result["stdout"]
    assert "refusing to sandbox" in result["stderr"], result["stderr"]


def test_math_python_hides_host_environment_variables(canary_root, monkeypatch, pf_pkg):
    """Host env vars (API keys loaded from ``.env``) must not reach ``os.environ`` in a snippet."""
    monkeypatch.setenv("PF_FAKE_API_KEY", "sk-canary")
    _mod, runner = _runner(pf_pkg, str(canary_root / "ws"))
    code = "import os\nprint('key', os.environ.get('PF_FAKE_API_KEY'))\n"

    result = runner.run_math_python(code, timeout=30)

    assert result["sandbox"] == "bwrap", result
    assert "sk-canary" not in result["stdout"], result["stdout"]
    assert "key None" in result["stdout"], result["stdout"]


def test_math_python_hides_ancestor_mask_but_keeps_workspace(canary_root, pf_pkg):
    """A mask entry above the workspace hides its siblings; the workspace root is re-bound on top."""
    data = canary_root / "data"
    ws_root = data / "home" / "proof-finder-workspaces"
    ws_root.mkdir(parents=True)
    marker = ws_root / "marker.txt"
    marker.write_text("ok\n", encoding="utf-8")
    secret = data / "secret.txt"
    secret.write_text("ANCESTOR-SECRET-CANARY\n", encoding="utf-8")

    _mod, runner = _runner(pf_pkg, str(ws_root), sandbox_mask=str(data))
    code = (
        "import os\n"
        f"try:\n    print('leaked=' + open({str(secret)!r}).read().strip())\n"
        "except OSError as exc:\n    print('blocked', type(exc).__name__)\n"
        f"print('marker', os.path.exists({str(marker)!r}))\n"
    )
    result = runner.run_math_python(code, timeout=30)

    assert result["sandbox"] == "bwrap", result
    assert "leaked=" not in result["stdout"], result["stdout"]
    assert "ANCESTOR-SECRET-CANARY" not in result["stdout"], result["stdout"]
    assert "blocked" in result["stdout"], result["stdout"]
    assert "marker True" in result["stdout"], result["stdout"]


@pytest.mark.parametrize("entry_kind", ["root", "workspace", "inside"])
def test_math_python_refuses_mask_entries_covering_the_workspace(canary_root, pf_pkg, entry_kind):
    """Masking the workspace root or a path inside it cannot be honoured; refusing beats reporting bwrap."""
    data = canary_root / "data"
    ws_root = data / "ws"
    ws_root.mkdir(parents=True)
    secret = ws_root / "secrets" / "token"
    secret.parent.mkdir()
    secret.write_text("TOKEN-CANARY\n", encoding="utf-8")
    entry = { "root": "/", "workspace": str(ws_root), "inside": str(secret.parent) }[entry_kind]

    _mod, runner = _runner(pf_pkg, str(ws_root), sandbox_mask=entry)
    result = runner.run_math_python("print('SHOULD NOT RUN')\n", timeout=30)

    assert result["sandbox"] == "refused", result
    assert result["ok"] is False
    assert "SHOULD NOT RUN" not in result["stdout"]
    assert "sandbox_mask entry" in result["stderr"], result["stderr"]


def test_math_python_rejects_a_traversal_workspace_root(tmp_path, monkeypatch, pf_pkg):
    """``$HOME/proof-finder-workspaces/..`` compares unequal to $HOME but *is* $HOME resolved.

    The raw string comparison used to pass and then re-exposed the whole home directory through
    ``--ro-bind "$ws_root" "$ws_root"``.
    """
    fake_home = tmp_path / "home"
    (fake_home / "proof-finder-workspaces").mkdir(parents=True)
    (fake_home / ".ssh").mkdir()
    secret = fake_home / ".ssh" / "id_ed25519"
    secret.write_text("PRIVATE-KEY-CANARY\n", encoding="utf-8")
    monkeypatch.setenv("HOME", str(fake_home))

    traversal = str(fake_home / "proof-finder-workspaces" / "..")
    _mod, runner = _runner(pf_pkg, traversal)
    result = runner.run_math_python(_read_snippet(secret), timeout=30)

    assert result["sandbox"] == "refused", result
    assert "leaked=" not in result["stdout"], result["stdout"]
    assert "refusing to sandbox" in result["stderr"], result["stderr"]


def test_math_python_fails_closed_when_namespaces_are_rejected(tmp_path, monkeypatch, pf_pkg):
    """A rejected flag must not degrade into unsandboxed execution, and must keep the real error."""
    shim = tmp_path / "shim"
    shim.mkdir()
    fake = shim / "bwrap"
    fake.write_text('#!/bin/sh\necho "bwrap: setting up uid map: Permission denied" >&2\nexit 1\n', encoding="utf-8")
    fake.chmod(0o755)
    monkeypatch.setenv("PATH", f"{shim}{os.pathsep}{os.environ.get('PATH', '')}")

    _mod, runner = _runner(pf_pkg, str(tmp_path / "ws"))
    result = runner.run_math_python("print('SHOULD NOT RUN')", timeout=30)

    assert result["sandbox"] == "refused", result
    assert result["ok"] is False
    assert "SHOULD NOT RUN" not in result["stdout"]
    # The real bubblewrap error must survive into stderr instead of being discarded.
    assert "Permission denied" in result["stderr"], result["stderr"]
    assert "sandbox_allow_unsandboxed" in result["stderr"], result["stderr"]


def test_math_python_unsandboxed_opt_out_still_finds_a_home_interpreter(tmp_path, monkeypatch, pf_pkg):
    """With the documented opt-out the run must happen even when every python lives under $HOME.

    ``pick_py`` deliberately skips interpreters under the masked home; the fallback path does not
    mask anything, so an explicit ``sandbox_allow_unsandboxed`` must not be defeated by it.
    """
    fake_home = tmp_path / "home"
    bin_dir = fake_home / "venv" / "bin"
    bin_dir.mkdir(parents=True)
    launcher = bin_dir / "python3"
    host_python = shutil.which("python3") or "/usr/bin/python3"
    launcher.write_text(f'#!/bin/sh\nexec {host_python} "$@"\n', encoding="utf-8")
    launcher.chmod(0o755)
    monkeypatch.setenv("HOME", str(fake_home))
    # A bwrap that always fails: nothing else can rescue the run except the opt-out.
    shim = tmp_path / "shim"
    shim.mkdir()
    fake_bwrap = shim / "bwrap"
    fake_bwrap.write_text("#!/bin/sh\nexit 1\n", encoding="utf-8")
    fake_bwrap.chmod(0o755)
    monkeypatch.setenv("PATH", f"{shim}{os.pathsep}{bin_dir}{os.pathsep}/usr/bin{os.pathsep}/bin")
    monkeypatch.delenv("PF_ALLOW_UNSANDBOXED", raising=False)

    _mod, runner = _runner(
        pf_pkg,
        str(tmp_path / "ws"),
        sandbox_python=str(launcher),
        sandbox_allow_unsandboxed=True,
    )
    result = runner.run_math_python("print('fallback', 6 * 7)\n", timeout=30)

    assert result["sandbox"] == "subprocess", result
    assert result["ok"] is True, result
    assert "fallback 42" in result["stdout"], result["stdout"]
    # A configured interpreter is operator intent: silently switching to /usr/bin/python3 would
    # drop the venv's sympy/numpy/z3 and turn a working setup into an ImportError.
    assert result["python"] == str(launcher), result["python"]


def test_blas_threads_are_capped_inside_the_sandbox(canary_root, pf_pkg):
    """48 OpenBLAS threads on a 48-core host ate 2.06 GB of a 4 GB address space in one matmul."""
    _mod, runner = _runner(pf_pkg, str(canary_root / "ws"), sandbox_threads=6)
    code = "import os\nprint('blas', os.environ.get('OPENBLAS_NUM_THREADS'), os.environ.get('OMP_NUM_THREADS'))\n"

    result = runner.run_math_python(code, timeout=30)

    assert result["sandbox"] == "bwrap", result
    assert "blas 6 6" in result["stdout"], result["stdout"]
