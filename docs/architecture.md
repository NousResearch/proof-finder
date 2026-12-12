# Architecture and security

Overview of the four-phase discovery pipeline, verification gates, and isolation boundaries.

## Multi-phase discovery loop

1. **Phase 0 (Collaborative statement drafting):** Users refine definitions against Mathlib in
   warm scratch mode (`lean_search` + `lean_check` with no `project_id`), check non-vacuity with
   `example` witnesses, and lock `Challenge.lean` by SHA-256 via an approval card.
2. **Phase A (Research & adversarial review):** Parallel workers explore distinct mathematical
   lenses using `math_python` and `lean_search`, maintaining at most 2 active `drafting`
   manuscripts. When a cross-model `referee_model` is configured, rounds alternate between the
   primary model (`[Research]`) and secondary model (`[Challenger]` / `[Referee]` / periodic
   `[Portfolio Audit]`). When `falsification_track` is enabled, one slot hunts counterexamples
   within proved structural restrictions.
3. **Phase B (Bulk Lean formalization):** Once a manuscript is approved, `proof_compile_blueprint`
   scaffolds the multi-layer module DAG and parallel workers fill leaves concurrently. Every
   `lake build` is serialized per workspace using an in-process `RLock` plus cross-process `flock`
   on `.lake/.pf-build.lock`. If Phase B hits a plateau on a genuine mathematical obstruction, the
   campaign escalates the failing Lean leaves back to Phase A while preserving proved modules.
4. **Phase C (Adversarial paper authoring):** After verification passes, an Author ⇄ Referee ⇄
   Revise loop drafts `paper.tex` + `paper.pdf` + `README.md`, audits claims line-by-line against
   `Challenge.lean` and `src/`, inspects rendered PNGs, and archives prior audits under
   `paper/history/`.

## Verification and integrity guarantees

- **Frozen target:** `Challenge.lean` cannot be modified by `proof_submit_lemma` (writes are
  restricted to `src/`). `proof_verify` checks `Challenge.lean`'s SHA-256 against the locked
  digest before invoking `lake comparator`.
- **Standard axioms only:** Both `proof_submit_lemma` and `proof_submit_disproof` inspect
  `#print axioms` and reject `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`, or any custom
  axiom. Only `propext`, `Classical.choice`, and `Quot.sound` are accepted.
- **Root disproof gate:** `proof_record_attempt` cannot mark a root theorem `disproved`. Root
  disproofs require `proof_submit_disproof`, which checks a Lean kernel contradiction bridge
  `(_root_.<disproof>) (_root_.<target>) : False` with standard axioms only.
- **Detached multi-kernel comparator:** `proof_verify` launches `lake comparator` (plain:
  `nanoda` + default Lean kernel; `--paranoid`: adds `leanchecker-paranoid`, `lean4lean`,
  `con-leche`, `con-ron`) as a detached process with PID/exit sentinels and duplicate-run guards.
  When an operator configures a custom `comparator_command` override, every run is durably
  recorded in SQLite with `custom_comparator: true` and surfaced as unsandboxed across API/tool
  responses, Desktop UI, and Phase C paper briefs.
- **Dependency trust boundary (`extra_requires`):** Lake dependencies execute build code during
  `lake update`/`lake build`. All `extra_requires` entries enforce strict identifier, absolute
  no-traversal path, and `https://`-only git URL validation, and LLM calls to
  `proof_create_project` are restricted to operator-allowlisted entries in `settings.extra_requires`
  unless the operator explicitly opts in via `allow_tool_extra_requires: true`.

## Sandboxing and blind mode

- **`math_python` sandbox:** Runs inside `bwrap --ro-bind / / --dev /dev --proc /proc --tmpfs /tmp --unshare-net --die-with-parent`
  on Linux/WSL so experiments cannot modify host files or access the network. On hosts without
  `bwrap` (such as macOS), it falls back to a temporary working directory subprocess.
- **Blind mode (`blind=True`):** Enforced via Hermes's `pre_tool_call` hook keyed on
  `HERMES_KANBAN_TASK`, blocking `web_*`, `browser_*`, and network shell/code calls for blind
  campaign tasks and their subagents, and omitting `project.description` from worker prompts so
  external hints cannot leak. Interactive user chats are never blocked.
- **Host execution scope:** The plugin runs in the Hermes plugin host (`plugins.isolation: host`)
  and invokes `lean`, `lake`, `rg`, `bwrap`, and optional `tectonic`/`pdftoppm` inside the
  configured local or WSL runner environment.
