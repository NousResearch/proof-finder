# Setup and configuration

Configure the Lean 4 execution environment, optional computational math and LaTeX tools, and
plugin settings.

## 1. Install Lean 4 and system tools

Inside Linux, macOS, your Windows WSL distribution, or your remote SSH host:

1. Install [`elan`](https://github.com/leanprover/elan#installation) (Lean 4 toolchain manager).
2. On Debian / Ubuntu / WSL, install search, sandboxing, and optional PDF rendering packages:

```bash
sudo apt-get update && sudo apt-get install -y ripgrep bubblewrap poppler-utils
```

For Phase C paper compilation, install [`tectonic`](https://tectonic-typesetting.github.io/) (or
`texlive` with `pdflatex`).

### Docker containers & Ubuntu 24.04 AppArmor (`bwrap`)

`math_python` automatically falls back to a temporary-directory subprocess if `bwrap` is absent or
cannot create namespaces, but `lake comparator` (`proof_verify`) requires a working `bwrap` sandbox.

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

You can verify `bwrap` inside the runner with `proof_status(include_environment=true)` — `bwrap`
reports `true` only when namespace creation succeeds (otherwise `bwrap_error` shows the failure).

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

Configure under `plugins.entries.proof-finder.settings` (environment variables override config):

| Setting | Env override | Default | Description |
| --- | --- | --- | --- |
| `runner_mode` | `PROOF_FINDER_RUNNER_MODE` | `"auto"` | `"auto"` (`wsl` on Windows, `local` on Linux/macOS), `"local"`, `"wsl"`, or `"ssh"` |
| `wsl_distro` | `PROOF_FINDER_WSL_DISTRO` | `"Ubuntu"` | WSL distribution name on Windows; set `""` to use the default WSL distribution |
| `ssh_target` | `PROOF_FINDER_SSH_TARGET` | `""` | SSH host alias (`~/.ssh/config`) or `user@host` when `runner_mode: ssh` |
| `ssh_control_persist` | `PROOF_FINDER_SSH_CONTROL_PERSIST` | `600` | OpenSSH `ControlPersist` seconds for multiplexing parallel workers over one socket when `~/.ssh/config` does not already set `ControlPath` (`0` omits `proof-finder`'s `-o Control*` flags and defers to `~/.ssh/config`) |
| `ssh_extra_args` | `PROOF_FINDER_SSH_EXTRA_ARGS` | `""` | Optional extra `ssh` flags when `runner_mode: ssh` (e.g. `"-i ~/.ssh/id_ed25519"`) |
| `workspaces_root` | `PROOF_FINDER_WORKSPACES_ROOT` | `"~/proof-finder-workspaces"` | Directory inside the runner holding `_base` and per-project workspaces |
| `mathlib_template_dir` | `PROOF_FINDER_MATHLIB_TEMPLATE` | `""` | Optional existing prebuilt Mathlib template directory |
| `lean_toolchain` | `PROOF_FINDER_LEAN_TOOLCHAIN` | `"leanprover/lean4:v4.35.0"` | Lean 4 toolchain used when bootstrapping `_base` |
| `default_timeout_seconds` | — | `90` | Timeout for warm Lean LSP checks and goal queries |
| `max_open_docs` | `PROOF_FINDER_MAX_OPEN_DOCS` | `4` | Max Lean documents held open per LSP session before LRU `textDocument/didClose` eviction |
| `comparator_timeout_seconds` | — | `7200` | Timeout for async `lake comparator` runs (`--paranoid` allows at least `14400`) |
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

## 5. Remote Linux & Google Colab (`runner_mode: ssh`)

You can keep Hermes and the SQLite proof ledger local on a laptop (such as a 16 GB Mac without `bwrap`) while executing Lean 4, Mathlib builds, `math_python`, and `lake comparator` on a remote Linux workstation or cloud VM over SSH.

OpenSSH `ControlMaster` multiplexing is enabled automatically (`ssh_control_persist: 600`) so parallel workers, warm LSP sessions, and `lake build` calls share a single connection. When `~/.ssh/config` does not already define a `ControlPath` for `ssh_target` (checked via `ssh -G`), `proof-finder` stores its control socket inside a user-private `0700` per-UID directory (`<tmpdir>/pf-ssh-<uid>/<hash12>.sock`, kept under macOS's 104-byte Unix socket path limit, with an automatic private `mkdtemp` fallback if the deterministic path is unsafe). When `~/.ssh/config` already defines a `ControlPath`, `proof-finder` defers all `Control*` options to `~/.ssh/config` so `proof-finder`, interactive shells, and external agents share the same multiplexed tunnel.

Example `~/.ssh/config` for a Google Colab high-RAM CPU runtime using `google-colab-cli`'s native `ProxyCommand` (`mkdir -m 700 -p ~/.ssh/cm` once; setting `ControlMaster` and `ControlPath` here allows multiple local clients or agents to share the single WebSocket allowed per `colab ssh --proxy-mode` session without HTTP 429 collisions):

```sshconfig
Host colab-proofs
  User root
  ProxyCommand colab ssh --proxy-mode -s proofs --high-mem
  ControlMaster auto
  ControlPath ~/.ssh/cm/%C.sock
  ControlPersist 600
  StrictHostKeyChecking accept-new
```

> **Security note on SSH host-key verification:** Use `StrictHostKeyChecking accept-new` by default so persistent SSH hosts remain protected against host-key MITM attacks. Ephemeral Google Colab VMs regenerate their SSH host key on every runtime restart; if you see a host-key mismatch after restarting a Colab runtime, either remove the stale key with `ssh-keygen -R colab-proofs` or—**only** for ephemeral Colab VMs whose host keys rotate every restart, **never** for persistent SSH hosts—add `UserKnownHostsFile /dev/null` (which disables host-key MITM protection).

Then configure `proof-finder` in `config.yaml`:

```yaml
plugins:
  entries:
    proof-finder:
      settings:
        runner_mode: ssh
        ssh_target: colab-proofs
        workspaces_root: /content/proof-finder-workspaces
```

Note: on Google Colab, always point `workspaces_root` at fast local ephemeral SSD (`/content/...`), never at a Google Drive FUSE mount (`/content/drive/...`). Sync git commits or compressed Mathlib caches to Drive separately.

Because OpenSSH `-o` options are first-match-wins and command-line `-o` flags always take precedence over `~/.ssh/config` (`ssh_config(5)`), `runner.py` passes `ssh_extra_args` after `BatchMode=yes` and before its default `ServerAlive*` and `Control*` options. To override keepalive timers (for example `ServerAliveInterval` or `ServerAliveCountMax`), pass them via `ssh_extra_args` (e.g. `"-o ServerAliveInterval=60 -o ServerAliveCountMax=5"`).

## 6. Ledger and board storage

- Proof ledger SQLite database: `<hermes home>/plugin-data/proof-finder/data.db`
- Campaign Kanban board: `<hermes home>/kanban/boards/proof-finder/kanban.db`
- Lean workspaces: `<workspaces_root>/<project-slug>/`
