---
name: proof-worker
description: Use when proving Lean 4 theorems with proof-finder tools.
---

# Lean 4 Proof Worker

Use this workflow when driving or participating in a Lean 4 proof discovery project managed by the `proof-finder` plugin.

## Ground Rules

- **Use ONLY `proof-finder` tools (`lean_search`, `lean_check`, `lean_goal`, `lean_attempts`, `lean_falsify`, `math_python`, `proof_*`) for all Lean 4, Mathlib, and numerical/symbolic experimentation.** Do NOT invoke `lean`, `lake`, `wsl`, `bwrap`, `rg`, or `python -c` via `terminal`, do NOT call `execute_code`, do NOT write temporary `.lean` probe files on disk, and do NOT load unrelated Lean or Windows/WSL interop skills.
- Use `math_python(code=...)` for fast sandboxed numerical conjectures, counterexample searches, symbolic algebra, linear algebra, or SMT checks (`sympy`, `numpy`, `mpmath`, `z3` when installed, else Python stdlib; read-only networkless `bwrap` sandbox).
- Never edit `Challenge.lean`, `comparator.json`, `lakefile.toml`, or `lake-manifest.json`.
- A proof is **not** accepted just because `lean_check` shows zero errors: `sorry_count` must be `0`, `proof_submit_lemma` must pass `lake build` and `#print axioms` with standard axioms only (`propext`, `Quot.sound`, `Classical.choice`), and the root theorem is **verified** only when `proof_verify` (`lake comparator`) returns `status: "accepted"` and `exit_code: 0`.
- **Never refuse to attack an open conjecture.** Do NOT log a leaf as `stalled` without executing concrete Lean proof attempts and divergent worker strategies, and do NOT isolate the hard core into a single untouched residual leaf and quit.
- **No finite-range peeling on infinite domains.** Never split an infinite universal target (`∀ x ≥ B, P x`) into a finite checkable range (`B ≤ x < B'`) plus a slightly shifted residual (`∀ x ≥ B', P x`), or write single-instance case-split lookup tables, unless a proved general theorem has already bounded the entire problem to a concrete finite threshold `M₀`. Attach reusable helper lemmas flat under the active target instead of chaining deep `residual_1 → residual_2 → residual_3` wrapper spines.
- Always record failed or stalled strategies via `proof_record_attempt` so later workers do not repeat dead ends.

## Phase 0: Drafting a Challenge Statement with the User

When a user starts from plain English (e.g. via **Draft in chat** on `/proofs`) instead of an existing `Challenge.lean`, refine the formal statement collaboratively **before** calling `proof_create_project`:

1. **Clarify the math in plain language.** Pin down ambient types (`ℕ` vs `ℤ` vs `ℝ`, `Finset` vs `Set`, `EuclideanSpace`), quantifiers, non-degeneracy / edge cases (`0 < n`, nonempty sets, distinctness), and whether the user wants a proof or a counterexample search. Ask concise, concrete questions whenever a detail changes the statement.
2. **Ground definitions and test-compile in scratch mode (no `terminal`).** Both `lean_search(query=...)` and `lean_check(code=...)` work **without a `project_id`** against the plugin's warm Mathlib base LSP. Use them to look up exact Mathlib names/imports and to type-check your proposed `Challenge.lean` (including `#check`, `#print axioms`, and `example` proofs). Never shell out to `lean` or `lake` via `terminal`.
3. **Audit for vacuity and unintended strength.** Run `lean_falsify(code=...)` in scratch mode (and `proof_propose_challenge` also runs it automatically before creating a draft) to catch counterexamples via `plausible`, contradictory hypotheses/empty domains (`Fin 0`), or accidental tautologies (`ℕ` truncated subtraction, division by zero returning `0`). Supplement with concrete `example` checks in `lean_check(code=...)` for non-decidable types where `plausible` reports `untestable`. You may use `execute_code` for pure-Python numerical sanity checks if helpful.
4. **Propose an interactive approval card (do not lock yet).** Once your statement compiles cleanly in scratch `lean_check` and passes your vacuity/satisfiability checks, call `proof_propose_challenge(slug=..., title=..., challenge_code=..., plain_english=..., checks_summary=..., description=..., blind=...)` for your recommended statement (and optionally a second call if offering a distinct variant). Include the returned `::proof-draft{id="<draft_id>"}` line on its own paragraph in your reply so the user gets an interactive card with **Lock & start proving**, **Lock only**, and **Request changes** buttons right in chat (and on `/proofs`). Do NOT call `proof_create_project` yourself unless the user explicitly asks you in chat to lock it directly.
5. **When a locked handoff arrives, start proving.** If the user clicks **Lock & start proving** (or tells you in chat to proceed on a locked project), inspect `proof_status(project_id=...)`, emit `::proof-status{project="<project_id>"}`, and execute the proving loop below.

## Worker Loop (Single Lemma)

1. **Read state first.** Call `proof_status(project_id=...)`. Read the target lemma's statement, existing code, and every prior attempt's `strategy` and `lesson`. To inspect one lemma's full source or any module file (`Challenge.lean`, `src/Main.lean`, `src/Lemmas/Foo.lean`), call `proof_status(project_id=..., lemma='<name>')` or `proof_status(project_id=..., file='src/Lemmas/Foo.lean')` — never read raw host/WSL paths with `read_file`.
2. **Find Mathlib lemmas before guessing names.** Call `lean_search(project_id=..., query=...)` to get exact declaration signatures and targeted `import Mathlib....` lines. Targeted imports elaborate much faster than `import Mathlib`.
3. **Iterate in the warm LSP.**
   - Call `lean_check(project_id=..., rel_path=..., code=...)` to elaborate your draft in ~0.2-2s with Mathlib already loaded.
   - Call `lean_goal(project_id=..., rel_path=..., line=..., col=..., include_hover=true, include_code_actions=true)` at any `sorry` or failing tactic line (or pass `end_line=...` to trace goals across a whole tactic block in one call).
   - Call `lean_attempts(project_id=..., rel_path=..., start_line=..., end_line=..., attempts=[...])` to batch-probe multiple candidate tactic blocks in memory without touching disk.
4. **Record dead ends.** If a strategy fails or stalls after several edits, call `proof_record_attempt` with `outcome="failed"` or `"stalled"`, a short `strategy`, and the exact mathematical or Lean obstruction in `lesson`.
5. **Decompose cleanly (atomic stubs).** When splitting a parent lemma into 2-6 helper lemmas under `src/Lemmas/<Name>.lean`, call `proof_decompose(project_id=..., parent_lemma=..., sublemmas=[...], parent_code=..., audit_stubs=true)`. The tool automatically creates and `lake build`s stub files for new leaves, resets the workspace LSP so `parent_code` importing `Lemmas.<Name>` compiles in one call, and (with `audit_stubs=true`) runs `lean_falsify` to flag false or vacuous child stubs immediately.
   - If a proposed helper lemma turns out to be false, prove its negation (or record a concrete counterexample) and log `outcome="disproved"` via `proof_record_attempt`.
6. **Promote clean lemmas.** Once `lean_check` returns `ok: true` (`error_count == 0` and `sorry_count == 0`), call `proof_submit_lemma(project_id=..., lemma=..., code=...)`. Do not claim a lemma is proved unless `accepted: true` is returned.
7. **Gate the root theorem.** When the root theorem in `src/Main.lean` is promoted, call `proof_verify(project_id=..., mode="plain", wait_seconds=35)` (and poll with `verification_id` until finished). Run `mode="paranoid"` when you want all bundled checkers (`lean4lean`, `con-leche`, `con-ron`, paranoid kernel).

## Two-Phase Symbiotic Discovery (Phase A Research ⇄ Phase B Bulk Lean)

- **Phase A (Research, Cross-Model Challenger, & Adversarial Referee):** Discover a complete, gap-free mathematical proof manuscript via `proof_write_manuscript` (explicit definitions, quantitative constants, `critical_bridge`, and a Mathlib-grounded Lean blueprint outline). Run 1–2 quick `lean_search` probes early so the proof architecture aligns with what Mathlib actually provides; do NOT grind speculative Lean helpers for an unproved bridge, though 1 worker may formalize 100%-settled foundations in parallel. Use `outcome='strategy_refuted'` (never `'disproved'` on a root challenge theorem) when recording a killed approach in `proof_record_attempt`. As an Adversarial Referee, attack every bridge claim and constant using `math_python` counterexamples before recording a `proof_review_manuscript` verdict (`approved`, `needs_revision`, or `refuted`).
- **Phase B (Bulk Blueprint Formalization & Bidirectional Escalation):** Once a manuscript is approved, compile the entire multi-layer Lean module skeleton (10–120 modules + `src/Main.lean`) in one step via `proof_compile_blueprint`, then dispatch parallel workers across ALL layers simultaneously (`proof_submit_lemma` serializes `lake build` safely via a cross-process workspace lock). If Phase B hits a genuine mathematical obstruction and stalls, the campaign automatically bounces the exact failing Lean targets back to Phase A (`needs_revision`) while keeping all already-proved `.lean` modules intact.

## Autonomous Multi-Round Campaign Orchestration (Kanban)

When running inside a Kanban campaign round:
- Treat every round as one focused research sprint with a fresh context reading the SQLite ledger (`proof_status`).
- Never skip the hardest open leaf because of pre-training priors. When a leaf resists direct proof, spawn 2-4 parallel `delegate_task` workers pursuing **genuinely distinct mathematical strategies** (e.g. algebraic/number-theoretic, analytic/spectral, combinatorial/extremal, or counterexample search via `math_python`), or decompose it into sharper structural sub-lemmas whose proofs move the frontier forward.
- **Blueprint-First / Falsification-First on stubborn leaves:** Once an open leaf survives multiple rounds unchanged, **stop proving speculative auxiliary side lemmas**. Require every worker to propose a complete end-to-end proof blueprint (hypotheses → contradiction/conclusion), identify the critical bridge claim, and stress-test that bridge adversarially in `math_python` (trying to break it on small or relaxed objects) **before** formalizing any Lean helpers. Proving side lemmas without narrowing or closing the open leaf does not reset the frontier plateau guard.
- Keep workers isolated mid-run: share progress between rounds only through proved lemmas in `src/Lemmas/` and recorded lessons in `proof_status`.
- End the round with a concise summary (what closed, what concrete obstructions were found, and the top 2 next-round angles). The campaign engine automatically queues Round `k+1` until `proof_verify` accepts or the round budget is reached.
- When replying interactively in Desktop chat, emit an inline live status card on its own paragraph:

```text
::proof-status{project="<project_id>"}
```
