# `.sbean` Optimiser Profile (`#@kind opt`) Expressiveness Audit

- **Audited modules:** `optimisers/obean.py`, `checkers/bean/sbean.py` (`_opt_validate_expr`, `_OPT_SECTION_ORDER`, `_validate_opt_spec`, `parse_sbean_opt`), `optimisers/verify.py`, `optimisers/meta_evolve.py`
- **Canonical format:** `#@sbean version=2` / `#@kind opt` (legacy `.obean` v1 is retired on new competitive submissions; no public `.obean` intake and no external branding)
- **Scope:** Empirical optimizer specification only (`proof_verified: false`, `eligible_for_algorithm_record: false`, `autonomous_production_promotion_allowed: false`)

## 1. Current Grammar & Hard Limits

A valid `#@sbean version=2` `#@kind opt` document declares 17 required sections plus optional `expr_clauses` (`<= 16` scalar math expressions):

- **Envelope limits (`checkers/bean/sbean.py`):** `MAX_SBEAN_OPT_BYTES = 16,384`, `MAX_SBEAN_OPT_LINES = 256`, `MAX_SBEAN_OPT_DEPTH = 4`, `MAX_SBEAN_OPT_EXPR_LEN = 160`, `MAX_SBEAN_OPT_EXPR_NODES = 32`.
- **Expression language (`_opt_validate_expr`):** arithmetic (`+ - * / **`, unary `+/-`), numeric constants, 8 functions (`min`, `max`, `abs`, `exp`, `log`, `cos`, `sin`, `sqrt`), and 11 read-only variables (`step`, `progress`, `temp`, `delta`, `accept_rate`, `scale`, `stale`, `diversity`, `surrogate_err`, `pi`, `e`). No comparisons, booleans, conditionals, indexing, or loops.
- **Structural bounds:** `population_size ∈ [1, 64]`, `elite_count ∈ [1, 16]` (`<= pop_size`), `num_islands ∈ [1, 8]`, `migration_interval ∈ [1, 100]`, `migration_rate ∈ [0, 1]`, `memory.history_window ∈ [1, 64]`, `state_budget.max_history_entries ∈ [1, 64]`, `state_budget.max_state_bytes ∈ [256, 65,536]`.

## 2. What Search Strategies Can vs Cannot Be Expressed Today

| Strategy Family | Expressible Today? | Concrete Mechanism / Bottleneck |
|---|---|---|
| Greedy hill climbing / random-restart local search | **Yes** | `population_size=1`, `acceptance.kind=greedy`, `restart.stale_steps` |
| Constant-T Metropolis & Simulated Annealing | **Yes** | `acceptance ∈ {metropolis, boltzmann}`, `schedule ∈ {constant, linear, exponential, cosine, adaptive}` with `cooldown_expr` & `acceptance.expr` |
| Threshold accepting | **Yes** | `acceptance.kind=threshold`, `threshold ∈ [0, 1000]` |
| Basic elitist GA / 2-parent crossover | **Yes** | `population_size > 1`, `elite_count`, `recombination.mode ∈ {arithmetic, uniform, order}` |
| Multi-island Parallel Tempering (fixed ladder) | **Partial** | Exact MH swap `(1/Ti - 1/Tj)*(Oi - Oj)`, but ladder shape is hardcoded to `1.0 + 2.5 * (i / (n - 1))` (`obean.py:1241`) |
| Adaptive coordinate-step decaying search | **Partial** | Achievable stochastically (e.g., PR #1786 `opt01-pop8-coord-decay-v1`), but no deterministic coordinate sweep cursor |
| MAP-Elites QD archive sampling | **Partial** | Uniform random parent draw from fixed 2D descriptor archive capped at hardcoded `32` niches (`obean.py:1487`) |
| IDW/RBF surrogate pre-screening | **Partial** | Fixed kernel (`bw_len = 0.25 * dim`), fixed pool size (`6`), continuous/custom-feature spaces only; unregularized centered targets |
| CMA-ES / Natural ES / full covariance adaptation | **No** | `memory.covariance_adapt` is only a diagonal EMA of normalized step magnitude (`obean.py:1525-1528`), not a covariance matrix or evolution path |
| Differential Evolution (`DE/rand/1/bin`) / PSO | **No** | No 3-parent difference vector, no per-particle personal-best memory, no velocity attractor equation |
| 2-opt / 3-opt / insertion / k-flip / LNS / ruin-recreate | **No** | Mutation kinds are fixed to `{gaussian, swap, scramble, coordinate}`; on discrete/permutation spaces `gaussian` and `coordinate` collapse to identical `_mutate_candidate` calls |
| Tabu search / short-term forbidden memory | **No** | No FIFO/hash tabu set or aspiration rule |
| Surrogate model & acquisition choice | **No** | Cannot pick Ridge/kNN/ExtraTrees/GP, kernel lengthscale, `EI`/`PI`/`UCB`/Thompson, or candidate pool size |
| Multi-phase conditional switching | **No** | No comparisons (`<`, `<=`, `>`) or `if/else` in expressions; only `step_mod` is read from `expr_clauses` |
| Problem-aware constructive / repair heuristics | **No** | Zero read-only problem statistics (e.g., conflict count, row degree, constraint margin) |

## 3. Code-Level Dead Knobs & Contract Drift Found

1. **Unused `expr_clauses` keys:** `sbean.py` allows up to 16 named expressions, but `SbeanOptimiser._effective_scale` (`obean.py:1341`) reads **only** `expr_clauses["step_mod"]`. The other 15 slots are validated, hashed, and silently ignored.
2. **Unused `budget_split.search_fraction`:** parsed and required by `sbean.py`, never read by `SbeanOptimiser` (only `warmup_fraction` and `refine_fraction` are used at `obean.py:1345,1360`).
3. **Validator bound drift (`sbean.py` vs `optimisers/verify.py`):**
   - `state_budget.max_state_bytes`: `sbean.py` accepts up to `65,536`, while `verify.py` rejects `> 32,768` (`_MAX_STATE_BYTES`).
   - `population_size` / `num_islands`: `sbean.py` caps at `64` / `8`, while `verify.py` checks `128` / `16`.
4. **Hardcoded runtime constants not exposed in grammar:** surrogate candidate pool (`6`), surrogate bandwidth (`0.25 * dim`), surrogate history cap (`min(64, max_history_entries)`), archive cap (`32`), UCB exploration bonus (`0.35`), PT ladder spread (`2.5`), `restart_elite` probability (`0.35`).
5. **Misleading knob name:** `memory.covariance_adapt` adapts diagonal step ratios via EMA, not covariance; its effect is strictly continuous-space only.
6. **Docstring vs code mismatch in `mutate_sbean_opt_guided`:** docstring claims neutral edits are skipped, yet `active_kinds` statically includes all 14 mutation kinds unconditionally — explaining the 30%–100% per-kind neutrality observed on `dev_inner` (`budget=16`).

## 4. Genuine Safety Invariants vs Unnecessary Restrictions

| Category | Keep Strictly Enforced (Genuine Safety Invariant) | Relax / Parameterize Safely (Unnecessary Restriction) |
|---|---|---|
| Execution & sandboxing | Zero arbitrary code, zero `eval`/`exec`/`import`, zero network/filesystem/subprocess/credentials, zero callbacks/hooks | Allow a bounded, pure, total `if_lt(a, b, t, f)` ternary AST node (`<= 48` nodes, zero loops/recursion) |
| Termination & memory | External `BudgetTracker`, hard `max_state_bytes`, hard `max_history_entries`, bounded `population_size`, `num_islands`, `pool_size` | Align `verify.py` directly to `sbean.py` constants; expose `pool_size ∈ [2, 32]` and `archive_cap ∈ [4, 64]` inside the same global byte ceiling |
| Determinism & integrity | Seeded PRNG, canonical SHA-256 hashing, strict finite-number checks, immutable parent lineage, read-only evaluator boundary | Replace unregularized fixed-width Nadaraya-Watson surrogate with selectable bounded surrogates (`idw_rbf`, `ridge_linear`, `knn_local`) and explicit lengthscale/prior |
| Search expressiveness | Fixed `eval_objective` capability only; no problem-closure access or oracle calls | Expose discrete operators (`reverse_2opt`, `insert`, `k_flip`), deterministic `coord_cursor`, and 3-parent `diff_vector` (`DE/rand/1`) |
| Meta-evolution integrity | Reject duplicate `sbean_sha256`, forbid production auto-promotion, forbid public `.obean` intake | Wire `active_kinds` dynamically in `mutate_sbean_opt_guided` to skip inactive fields for the current spec & target space type |

## 5. Minimal Bounded Declarative Primitives Proposed (Next Revision)

All proposals remain **pure declarative finite-state data**, deterministic, CPU-only, bounded in memory/time, zero arbitrary code, zero unrestricted recursion, zero network/fs/subprocess/credentials, and zero `.obean`/MetaBean branding:

1. **`mutation.kind_weights` + operator set extension:** add `reverse_2opt`, `insert`, `k_flip`, `diff_vector` (with `de_f ∈ [0.1, 2.0]`, `de_cr ∈ [0.0, 1.0]`), and `coord_cursor` (deterministic cyclic coordinate sweep). Keep all weights `>= 0` and finite.
2. **`selection` block:** `mode ∈ {elite_uniform, tournament, rank_weighted, crowding}`, `tournament_k ∈ [2, 8]`, `ladder_spread ∈ [0.1, 10.0]` (replaces hardcoded `2.5`).
3. **`tabu` block:** `enabled: bool`, `max_len ∈ [0, 32]` storing canonical 128-bit candidate digests (bounded RAM, O(1) lookup, aspiration on strict best).
4. **`surrogate` block extension:** `model ∈ {idw_rbf, ridge_linear, knn_local}`, `acquisition ∈ {mean, ucb, lcb}`, `ucb_beta ∈ [0.0, 4.0]`, `lengthscale ∈ [0.05, 10.0]`, `pool_size ∈ [2, 32]`. Explicitly fixes the flat `bw_len = 0.25 * dim` underfitting and lets cross-validation tune the surrogate cleanly.
5. **Total conditional expression primitive:** add `if_lt(a, b, then_val, else_val)` (pure 4-arg call in `_OPT_ALLOWED_EXPR_FUNCS`, AST cap raised from `32` to `48`, still strictly acyclic and finite). Wire `expr_clauses.accept_mod`, `explore_mod`, and `temp_mod` (or remove unused keys from the schema so there are zero silent no-ops).
6. **Single-source-of-truth limits + mutation pruning:** have `optimisers/verify.py` import caps directly from `checkers/bean/sbean.py`, and have `mutate_sbean_opt_guided` mask out provably inert mutation kinds (e.g., `restart` when `stale_steps >= budget`, `recombination` when `pop=1`, `diversity.archive_bins` when `novelty_weight=0`).
7. **Keep explicitly forbidden:** arbitrary Python/DSL bytecode, unbounded loops/while/recursion, dynamic memory allocation, reading evaluator internals/hidden optima, modifying `BudgetTracker` or `contracts.json`, autonomous production promotion, and legacy `.obean` intake.
