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
| `runner_mode` | `PROOF_FINDER_RUNNER_MODE` | `"auto"` | `"auto"` (`wsl` on Windows, `local` on Linux/macOS), `"local"`, or `"wsl"` |
| `wsl_distro` | `PROOF_FINDER_WSL_DISTRO` | `"Ubuntu"` | WSL distribution name on Windows; set `""` to use the default WSL distribution |
| `workspaces_root` | `PROOF_FINDER_WORKSPACES_ROOT` | `"~/proof-finder-workspaces"` | Directory inside the runner holding `_base` and per-project workspaces |
| `mathlib_template_dir` | `PROOF_FINDER_MATHLIB_TEMPLATE` | `""` | Optional existing prebuilt Mathlib template directory |
| `lean_toolchain` | `PROOF_FINDER_LEAN_TOOLCHAIN` | `"leanprover/lean4:v4.35.0"` | Lean 4 toolchain used when bootstrapping `_base` |
| `default_timeout_seconds` | — | `90` | Timeout for warm Lean LSP checks and goal queries |
| `max_open_docs` | `PROOF_FINDER_MAX_OPEN_DOCS` | `4` | Max Lean documents held open per LSP session before LRU `textDocument/didClose` eviction |
| `comparator_timeout_seconds` | — | `7200` | Timeout for async `lake comparator` runs (`--paranoid` allows at least `14400`) |
| `lean_num_threads` | `PROOF_FINDER_LEAN_NUM_THREADS` | `0` | Optional `LEAN_NUM_THREADS` cap exported to Lean and Lake (`0` keeps Lake's default; useful on 16 GB hosts) |
| `lake_build_args` | `PROOF_FINDER_LAKE_BUILD_ARGS` | `""` | Optional extra flags passed to `lake build` (e.g. `"--no-ansi"` or `"-q"`; avoid global warning-as-error flags like `"--wfail"` because `init_project`, `decompose_lemma`, and `compile_blueprint` intentionally compile `sorry`-bearing stubs) |
| `extra_requires` | `PROOF_FINDER_EXTRA_REQUIRES` | `[]` | Optional operator-only YAML list (or JSON array string via env var) of Lake `[[require]]` deps (`{name, path}` with an absolute path and no `..` segments, or `{name, git, rev?}` with an `https://` URL); cannot override seeded Mathlib packages |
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
