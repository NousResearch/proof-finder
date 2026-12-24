# Tools and API reference

Summary of the 16 agent tools, bundled worker skill, and Desktop/Gateway HTTP routes registered
by `proof-finder`.

## Agent tools

| Tool | Purpose |
| --- | --- |
| `proof_propose_challenge` | Record a type-checked candidate `Challenge.lean` draft and emit an interactive `::proof-draft` card |
| `proof_create_project` | Create a hardlinked Mathlib workspace, lock `Challenge.lean` by SHA-256, and register root theorems |
| `proof_status` | List projects, return compact DAG/manuscript/attempt status, inspect one lemma, or read a project file |
| `lean_check` | Elaborate Lean 4 code in the persistent warm LSP (supports project-less scratch mode for Phase 0) |
| `lean_goal` | Inspect `$/lean/plainGoal`, term goal, optional hover/code actions at `(line, col)`, or a multi-line goal trace via `end_line` |
| `lean_attempts` | Test up to 20 candidate tactic replacements for `[start_line, end_line]` in memory in one warm LSP call |
| `lean_search` | Ripgrep Mathlib and workspace `src/` for declaration signatures and exact `import` lines |
| `math_python` | Run pure-Python numerical, symbolic, or SMT experiments inside a networkless `bwrap` sandbox: read-only root, masked home directory, own PID namespace with an empty `/proc`, masked daemon sockets (`/run/user/<uid>` included, symlinked socket paths resolved first), allowlisted environment (host variables holding `.env` secrets stay out of `os.environ`), extra masks via the `sandbox_mask` setting (an entry covering the workspace root is refused, an ancestor hides its siblings while the workspace is re-bound), capped memory/CPU/file size, capped BLAS threads. It refuses to run rather than degrade to unsandboxed execution (`sandbox_allow_unsandboxed` in the plugin settings, or `PF_ALLOW_UNSANDBOXED=1`, overrides deliberately) and reports which interpreter actually ran. The process-count cap is skipped under a root runner, where the kernel does not enforce `RLIMIT_NPROC` - use a cgroup `pids` limit there. |
| `proof_write_manuscript` | Create, revise, or supersede a Phase A proof manuscript (enforces max 2 active `drafting` manuscripts) |
| `proof_review_manuscript` | Record an Adversarial Referee verdict (`approved`, `needs_revision`, or `refuted`) on a manuscript |
| `proof_compile_blueprint` | Bulk-create 10–120 stubbed Lean modules and `src/Main.lean` for Phase B parallel formalization |
| `proof_record_attempt` | Log a `failed`, `stalled`, `partial`, `strategy_refuted`, or `disproved` attempt with its lesson |
| `proof_decompose` | Split an open lemma into 2–6 child sub-lemmas, build stubs, and compile-check the parent skeleton |
| `proof_submit_lemma` | Write a proved module under `src/`, run locked `lake build` and `#print axioms`, and promote if clean |
| `proof_submit_disproof` | Submit a formal Lean 4 counterexample/negation verified by a kernel contradiction bridge |
| `proof_verify` | Start or poll an asynchronous `lake comparator` (`plain` or `paranoid`) verification run |

## Bundled skill and UI surfaces

- **Worker skill:** `proof-finder:proof-worker` (`skills/proof-worker/SKILL.md`), automatically
  attached to Kanban campaign rounds.
- **Desktop surfaces:** `/proofs` route, sidebar navigation item, command palette entry, live
  status-bar chip, and inline `::proof-draft{id="..."}` / `::proof-status{project="..."}` cards.

## Hosted HTTP routes (`/api/plugins/proof-finder/...`)

| Group | Endpoints |
| --- | --- |
| Environment & setup | `GET /environment`, `POST /setup` |
| Drafts & projects | `GET/POST /drafts`, `POST /drafts/{id}/lock`, `GET/POST /projects`, `GET/DELETE /projects/{id}`, `GET /projects/{id}/file` |
| Campaigns | `POST /projects/{id}/campaign/{start,pause,continue,hint,spawn}`, `DELETE /projects/{id}/campaign/hint`, `PATCH /projects/{id}/campaign/config` |
| Verification & LSP | `POST /projects/{id}/verify`, `POST /lemmas/{id}/check` |
| Phase C papers | `POST /projects/{id}/paper/{start,pause,continue}`, `GET /projects/{id}/paper/{artifacts,pdf}` |
