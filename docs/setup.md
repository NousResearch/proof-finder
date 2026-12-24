# Setup and configuration

Configure the Lean 4 execution environment, optional computational math and LaTeX tools, and
plugin settings.

## 1. Install Lean 4 and system tools

Inside Linux, macOS, or your Windows WSL distribution:

1. Install [`elan`](https://github.com/leanprover/elan#installation) (Lean 4 toolchain manager).
2. On Debian / Ubuntu / WSL, install search, sandboxing, and optional PDF rendering packages:

```bash
sudo apt-get update && sudo apt-get install -y ripgrep bubblewrap poppler-utils
```

For Phase C paper compilation, install [`tectonic`](https://tectonic-typesetting.github.io/) (or
`texlive` with `pdflatex`).

### Docker containers & Ubuntu 24.04 AppArmor (`bwrap`)

`math_python` refuses to run without a working sandbox unless explicitly opted out.
`lake comparator` (`proof_verify`) uses Lake's own sandbox, independent of that setting.
In Lean 4.35.0, Lake needs `/run/user` to exist before it binds `/` read-only, and it
must be able to mount a fresh procfs in a private PID namespace. Check both inside the runner:

```bash
test -d /run/user && bwrap --ro-bind / / --tmpfs /run/user --unshare-all --proc /proc -- /usr/bin/true
```

If `/run/user` is missing, provision the empty mount point in the runner image or at startup.
If mounting procfs is denied, use a compatible Linux VM or runner. Do not substitute the host's
`/proc` or disable verification. This check covers mount prerequisites, not a proof verdict.

When running Hermes inside a hardened Docker container on Ubuntu 24.04+
(`kernel.apparmor_restrict_unprivileged_userns = 1`), `bwrap` can fail even when installed:

- `bwrap: No permissions to create new namespace` — Docker's default seccomp profile blocks
  unprivileged `unshare(CLONE_NEWUSER)`.
- `bwrap: loopback: Failed RTM_NEWADDR: Operation not permitted` — Ubuntu 24.04 AppArmor
  transitions `unconfined` user-namespace creation into the restrictive `unprivileged_userns`
  profile.

To enable `bwrap` for a single container without disabling AppArmor host-wide:

1. Create a dedicated AppArmor profile on the host (e.g. `/etc/apparmor.d/hermes-agent-userns`)
   that grants `userns,` while keeping standard container `/proc` and `/sys` write restrictions,
   and load it with `sudo apparmor_parser -r /etc/apparmor.d/hermes-agent-userns`.
2. Assign that profile and relax seccomp on the Hermes container (keeping `cap_drop: [ALL]` and
   `no-new-privileges:true`):

```yaml
security_opt:
  - no-new-privileges:true
  - apparmor=hermes-agent-userns
  - seccomp=unconfined
```

`proof_status(include_environment=true)` reports `bwrap` and `bwrap_error` for `math_python`
only. A successful Python probe does not establish that Lake can run.

For a live WSL check, run `$env:PF_TEST_WSL='1'; python -m pytest -q tests/test_runner.py -k live_wsl`
in Windows PowerShell with Python, bubblewrap and Bash installed in the WSL distribution.
Set `PROOF_FINDER_WSL_DISTRO` to select a non-default distribution.

## 2. Optional `math_python` scientific environment

`math_python` automatically uses `<workspaces_root>/.pyvenv/bin/python` if present, falling back
to system `python3`. To give workers symbolic and SMT packages:

```bash
python3 -m venv ~/proof-finder-workspaces/.pyvenv
~/proof-finder-workspaces/.pyvenv/bin/pip install sympy numpy scipy mpmath z3-solver
```

## 3. Initialize the shared Mathlib base workspace

Open **Proofs** (`/proofs`) in Hermes Desktop and click **Setup Mathlib**. This creates
`<workspaces_root>/_base` using the configured `lean_toolchain` and downloads prebuilt Mathlib
`.olean` caches via `lake exe cache get`. New projects hardlink `.lake/packages` from `_base`
with near-zero extra disk usage.

If you already have a prebuilt Lean/Mathlib checkout on the same filesystem, point
`mathlib_template_dir` at it to skip downloading.

## 4. Plugin settings (`config.yaml`)

Configure under `plugins.entries.proof-finder.settings`; the environment variables below override
them. Every sandbox control exists as a plugin setting because `wsl.exe` does not forward Windows
variables into WSL without `WSLENV`, so a setting is the only way to configure the sandbox from the
Windows side:

| Setting | Env override | Default | Description |
| --- | --- | --- | --- |
| `runner_mode` | `PROOF_FINDER_RUNNER_MODE` | `"auto"` | `"auto"` (`wsl` on Windows, `local` on Linux/macOS), `"local"`, or `"wsl"` |
| `wsl_distro` | `PROOF_FINDER_WSL_DISTRO` | `"Ubuntu"` | WSL distribution name on Windows; set `""` to use the default WSL distribution |
| `workspaces_root` | `PROOF_FINDER_WORKSPACES_ROOT` | `"~/proof-finder-workspaces"` | Directory inside the runner holding `_base` and per-project workspaces |
| `mathlib_template_dir` | `PROOF_FINDER_MATHLIB_TEMPLATE` | `""` | Optional existing prebuilt Mathlib template directory |
| `lean_toolchain` | `PROOF_FINDER_LEAN_TOOLCHAIN` | `"leanprover/lean4:v4.35.0"` | Lean 4 toolchain used when bootstrapping `_base` |
| `default_timeout_seconds` | — | `90` | Timeout for warm Lean LSP checks and goal queries |
| `max_open_docs` | `PROOF_FINDER_MAX_OPEN_DOCS` | `4` | Max Lean documents held open per LSP session before LRU `textDocument/didClose` eviction |
| `comparator_timeout_seconds` | — | `7200` | Timeout for async `lake comparator` runs (`--paranoid` allows at least `14400`) |
| `sandbox_allow_unsandboxed` | `PF_ALLOW_UNSANDBOXED` | `false` | Run `math_python` in a plain subprocess when bubblewrap cannot build the namespace (bubblewrap is Linux-only, so macOS needs this). Without it `math_python` refuses instead of running model-written code unisolated |
| `sandbox_mask` | `PF_SANDBOX_MASK` | `""` | Colon-separated directories outside `$HOME` to hide from `math_python` (mounted agent state, shared caches, CI credential mounts). An entry equal to the workspace root or inside it is refused |
| `sandbox_sockets` | `PF_SANDBOX_SOCKETS` | `""` | Extra container runtime socket paths to mask, for rootless Podman or non-standard Docker socket locations |
| `sandbox_python` | `PF_PYTHON` | `""` | Interpreter for `math_python` when the workspace venv is unusable; its venv and prefix are mounted read-only inside the sandbox instead of being skipped |
| `sandbox_threads` | — | `4` | `OPENBLAS_NUM_THREADS`/`OMP_NUM_THREADS` inside the sandbox, so a large numpy matmul does not hit the 4 GB address-space limit on high-core hosts |
| `paper_author_name` | `PROOF_FINDER_PAPER_AUTHOR` | `"Hermes Agent"` | Author name in Phase C LaTeX preambles and PDF metadata |
| `paper_author_affiliation` | `PROOF_FINDER_PAPER_AFFILIATION` | `""` | Optional affiliation line in Phase C LaTeX preambles and PDF metadata |
| `paper_referee_model` | `PROOF_FINDER_PAPER_REFEREE_MODEL` | `""` | Optional fallback cross-model referee ID for Phase C when none is set on the campaign |
| `paper_referee_provider` | `PROOF_FINDER_PAPER_REFEREE_PROVIDER` | `""` | Optional provider for `paper_referee_model` |

Example `config.yaml` snippet:

```yaml
plugins:
  enabled:
    - proof-finder
  entries:
    proof-finder:
      settings:
        runner_mode: auto
        workspaces_root: ~/proof-finder-workspaces
        paper_author_name: "Your Name"
        paper_author_affiliation: "Your Lab"
```

## 5. Ledger and board storage

- Proof ledger SQLite database: `<hermes home>/plugin-data/proof-finder/data.db`
- Campaign Kanban board: `<hermes home>/kanban/boards/proof-finder/kanban.db`
- Lean workspaces: `<workspaces_root>/<project-slug>/`
