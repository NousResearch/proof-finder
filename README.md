# Hermes Proof Finder

![Hermes Proof Finder radial proof DAG](docs/screenshot.png)

`proof-finder` is a Hermes Agent plugin for autonomous Lean 4 theorem proving, counterexample
disproof, machine verification, and adversarial paper authoring. It pairs a persistent warm Lean
LSP and a SQLite proof ledger with multi-round Kanban campaigns and a live Desktop UI.

See [NousResearch/math-and-science](https://github.com/NousResearch/math-and-science) for formal
Lean 4 proofs, six-kernel verification receipts, and companion papers produced with `proof-finder`.

## Supported platforms

| Platform | Execution mode | Notes |
| --- | --- | --- |
| Linux | `local` | Native Lean 4, `bwrap` sandboxing, and `lake comparator` |
| macOS | `local` | Native Lean 4; `math_python` falls back to isolated temp subprocess when `bwrap` is absent |
| Windows | `wsl` | Bridges Lean 4, `lake`, `bwrap`, and `math_python` through WSL (`wsl_distro`, default `Ubuntu`) |
| Remote Linux / Colab | `ssh` | Runs Lean 4, `lake`, `bwrap`, and `lake comparator` over OpenSSH (`ssh_target`, with ControlMaster multiplexing) |

## Requirements

- [Hermes Agent](https://hermes-agent.nousresearch.com/docs) with Desktop / Gateway enabled
- [`elan`](https://github.com/leanprover/elan) (Lean 4 + `lake`) and `ripgrep` (`rg`) in the runner environment
- `bubblewrap` (`bwrap`) for networkless `math_python` sandboxing and `lake comparator` verification (Linux / WSL)
- Optional: `python3` with `sympy`, `numpy`, `mpmath`, `z3-solver` for `math_python`, and `tectonic` + `poppler-utils` (`pdfinfo`, `pdftoppm`) for Phase C paper compilation

## Quickstart

1. Install the plugin into your Hermes plugins directory:

```bash
hermes plugins install https://github.com/NousResearch/proof-finder
```

Or copy/symlink a local checkout into `<hermes home>/plugins/proof-finder` and enable
`proof-finder` in `config.yaml` (or Desktop **Capabilities → Plugins**).

2. Validate the plugin and restart the Hermes Gateway:

```bash
hermes plugins validate "<hermes home>/plugins/proof-finder"
```

3. Open **Proofs** (`/proofs`) in Hermes Desktop and click **Setup Mathlib** once to initialize
   the shared `<workspaces_root>/_base` Mathlib template.

4. Start a proof from **Draft in chat** (collaborative Phase 0 statement drafting with vacuity
   checks) or **New Project** (lock an existing `Challenge.lean` by SHA-256 and start a campaign).

## How it works

```mermaid
flowchart LR
  P0[Phase 0: Draft & Lock Challenge.lean] --> PA[Phase A: Research & Cross-Model Referee]
  PA -->|Manuscript approved| PB[Phase B: Bulk Lean Blueprint & Parallel Workers]
  PB -->|Stalled leaf escalates| PA
  PB -->|All lemmas proved| V[Gate: lake build + axioms + lake comparator]
  V -->|Accepted| PC[Phase C: Adversarial LaTeX Paper & Referee]
```

- **Zero-trust verification:** `Challenge.lean` is locked by SHA-256 at project creation.
  `proof_submit_lemma` enforces `lake build` and `#print axioms` (standard axioms only: `propext`,
  `Classical.choice`, `Quot.sound`). `proof_verify` runs `lake comparator` (`plain` or `--paranoid`)
  in an isolated `bwrap` sandbox.
- **Dual-polarity discovery:** Phase A can run a structure-guided counterexample worker alongside
  proof researchers; root disproofs require a kernel-checked Lean contradiction bridge via
  `proof_submit_disproof`.

## Documentation

| Page | Covers |
| --- | --- |
| [Docs index](docs/README.md) | Overview of all guides |
| [Setup and configuration](docs/setup.md) | Prerequisites, WSL setup, `math_python` venv, and all `plugin.yaml` settings |
| [Tools and API reference](docs/reference.md) | All 15 agent tools, REST routes, and worker skill |
| [Architecture and security](docs/architecture.md) | Phase 0/A/B/C pipeline, blind mode, sandboxing, and verification guarantees |

## Running tests

```bash
ruff check .
node tests/js/render_test.mjs
pytest -v tests/test_store.py tests/test_api.py
```

`tests/test_lean_integration.py` runs end-to-end against a live Lean 4 + Mathlib template and
automatically skips when none is initialized.

## License

MIT — see [LICENSE](LICENSE).
