# AD01 (v1) — Cross-country Jacobian accumulation (vertex elimination)

> **Discover however you want. Submit in Safe Bean. Everyone can verify.**

- **Contract classification:** `mathematical_subproblem`
- **Lifecycle / Headroom status:** `open` / `HEADROOM_UNKNOWN`
- **Executable scope:** Exact cross-country vertex elimination for Jacobian accumulation on computational DAGs. Strong baseline is min(forward-mode, reverse-mode); reference strictly beats both modes under exact path-sum Jacobian preservation (checkJacobianElim_sound).
- **Headroom note:** Open for algorithmic discovery; neither a tight Lean lower bound nor a strictly better valid candidate has been established yet.
- **Verifier theorem:** `RaceToZero.Families.GraphElimination.checkJacobianElim_sound` (pure core Lean 4.14.0, standard axioms only)
- **Scope disclaimer:** Structural scalar Markowitz multiplication count on DAGs; excludes memory-bandwidth and GPU kernel latency.

## Frozen Executable Cases

| Case | Executable Shape | Baseline (`Structural Markowitz multiplications`) | Shipped Reference (`0` pts) | Lower Bound | Headroom Status | Bot Eligible |
|---|---|---:|---:|---:|---|---|
| `AD01-1` | `num_nodes=11, num_edges=12` | `27` | `15` | `Unproved` | `HEADROOM_UNKNOWN` | `yes` |
| `AD01-2` | `num_nodes=13, num_edges=15` | `36` | `19` | `Unproved` | `HEADROOM_UNKNOWN` | `yes` |
| `AD01-3` | `num_nodes=15, num_edges=18` | `56` | `25` | `Unproved` | `HEADROOM_UNKNOWN` | `yes` |
| **Total** | | **`119`** | **`59`** | **`Unproved`** | **`HEADROOM_UNKNOWN`** | **`yes`** |

## Local Check & Replay

```bash
python3 -m checkers.bean.sbean check challenges/AD01/v1/reference.sbean
python3 -m checkers.replay --input challenges/AD01/v1/reference.sbean
```
