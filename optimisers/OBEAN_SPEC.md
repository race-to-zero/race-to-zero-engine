# Safe `.obean` v1 Optimizer Strategy Specification

`.obean` v1 is a **compatible restricted Bean profile** describing bounded, auditable **optimizer strategies** (meta-algorithms that propose candidates), strictly separate from `.sbean` (candidate **solutions**).

> **Principle:** *Maximum freedom of mathematical expression, minimum authority over the execution environment.*

## Why a Restricted Bean Profile (Not a New Host Language)?

Audit of installed `bean-lang==0.5.3`:
- `BeanProgram` carries `states: List[Param]`, and `bean_evo_api` separates mathematical AST, algebraic transform sequences, and execution schedules — designed for **numeric array kernels**, not persistent ask/tell search controllers over arbitrary discrete/permutation/graph spaces.
- `.obean` v1 therefore uses a structured `#@obean` header + canonical bounded JSON strategy specification (JSON Schema: [`challenges/schemas/obean-optimiser.schema.json`](../challenges/schemas/obean-optimiser.schema.json)) with optional pure-math expression clauses (`acceptance.expr`, `schedule.cooldown_expr`, `bean_expr_clauses`).
- Expressions are parsed via strict safe AST allowlist (`+`, `-`, `*`, `/`, `**`, unary `+/-`, finite numeric constants, bounded variable names, and `min`/`max`/`abs`/`exp`/`log`/`cos`/`sin`/`sqrt`) and evaluated via a pure-Python recursive interpreter — **never `eval()` or `exec()`**.

## Mandatory Header

```text
#@obean version=1
#@kind obean
#@name <IDENT>
#@parent none | <PARENT_SHA256_OR_ID>
#@capabilities eval_objective
```

- Only `#@capabilities eval_objective` is allowed (project-owned evaluator under external `BudgetTracker`).
- Limits: `<= 16,384` bytes, `<= 256` lines, JSON depth `<= 12`, `state_budget.max_state_bytes <= 65,536`, `history_window <= 64`, `population_size <= 64`, `num_islands <= 8`.

## Expressible Strategy Axes

| Axis | Fields |
|---|---|
| Population & islands | `population_size`, `elite_count`, `num_islands`, `migration_interval`, `migration_rate` |
| Mutation | `scale`, `rate`, `swap_count`, `adaptive_step`, `kind_weights` (`gaussian`/`swap`/`scramble`/`coordinate`) |
| Recombination | `enabled`, `rate`, `blend_alpha`, `mode` (`none`/`arithmetic`/`uniform`/`order`) |
| Adaptive acceptance | `kind` (`greedy`/`metropolis`/`threshold`/`boltzmann`/`archive`), `threshold`, optional safe `expr` |
| Temperature / annealing | `kind` (`constant`/`linear`/`exponential`/`cosine`/`adaptive`), `temp_start`, `temp_end`, `decay`, optional safe `cooldown_expr` |
| Momentum & memory | `momentum`, `history_window`, `covariance_adapt`, `step_adapt_rate`, `target_accept_rate` |
| Diversity & surrogate | `diversity` (`novelty_weight`, `archive_bins`), `surrogate` (`enabled`, `blend_weight`, `min_samples`) |
| Exploration / restart / budget | `exploration_split`, `restart`, `budget_split`, `state_budget`, optional `bean_expr_clauses` |

## Strictly Forbidden Authority

Rejected fail-closed:
- `exec`, `eval`, `import`, `open`, `subprocess`, `socket`, `callback`, `hook`, `oracle`, `assume`, `extern`, `evaluator_source`, `hidden_optima`, `lambda`, `class`, `def`, `__`, `..`, URIs (`http://`, `https://`, `file://`), `NaN`, `Infinity`, duplicate JSON keys, unknown keys, UTF-8 BOM, NUL bytes.

## Built-In Programs (`BUILTIN_OBEAN_PROGRAMS`)

1. `obean_metropolis_v1` — single-chain adaptive Metropolis
2. `obean_sa_adaptive_v1` — adaptive simulated annealing with pure-math `cooldown_expr` and Boltzmann acceptance `expr`
3. `obean_es_momentum_v1` — multi-island momentum evolution strategy with recombination and diversity archive

All three execute deterministically on `continuous`, `discrete`, `permutation`, `mixed`, `graph`, and `program` spaces via `ObeanOptimiser`, support SHA-256-checked `state_dict()`/`load_state_dict()`, and mutate cleanly into valid successors referencing their immutable parent SHA-256 via `mutate_obean_program()`.
