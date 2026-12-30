# ML111 (v1) — Mixed-mode AD Jacobian elimination on transformer block DAGs (RMSNorm, SwiGLU, GQA+SwiGLU)

> **Discover however you want. Submit in Safe Bean. Everyone can verify.**

- **Contract classification:** `mathematical_subproblem`
- **Lifecycle / Headroom status:** `open` / `HEADROOM_UNKNOWN`
- **Executable scope:** Exact cross-country Griewank-Naumann vertex elimination for Jacobian accumulation on transformer-inspired linearized DAGs with non-unit integer local partial-derivative weights: RMSNorm + linear projection (14 nodes), SwiGLU MLP block (16 nodes), and coupled GQA + SwiGLU block (18 nodes). Strong baseline is min(forward-mode, reverse-mode); reference strictly beats both modes under exact path-sum Jacobian preservation (checkJacobianElim_sound).
- **Headroom note:** Open for algorithmic discovery; neither a tight Lean lower bound nor a strictly better valid candidate has been established yet.
- **Verifier theorem:** `RaceToZero.Families.GraphElimination.checkJacobianElim_sound` (pure core Lean 4.14.0, standard axioms only)
- **Scope disclaimer:** Structural scalar Markowitz multiplication count on linearized DAGs with fixed integer local partials; excludes tensorization, activation memory traffic, and GPU kernel latency.

## Frozen Executable Cases

| Case | Executable Shape | Baseline (`Structural Markowitz multiplications`) | Shipped Reference (`0` pts) | Lower Bound | Headroom Status | Bot Eligible |
|---|---|---:|---:|---:|---|---|
| `ML111-1` | `num_nodes=14, num_edges=15` | `44` | `24` | `Unproved` | `HEADROOM_UNKNOWN` | `yes` |
| `ML111-2` | `num_nodes=16, num_edges=25` | `68` | `34` | `Unproved` | `HEADROOM_UNKNOWN` | `yes` |
| `ML111-3` | `num_nodes=18, num_edges=27` | `76` | `35` | `Unproved` | `HEADROOM_UNKNOWN` | `yes` |
| **Total** | | **`188`** | **`93`** | **`Unproved`** | **`HEADROOM_UNKNOWN`** | **`yes`** |

## Local Check & Replay

```bash
python3 -m checkers.bean.sbean check challenges/ML111/v1/reference.sbean
python3 -m checkers.replay --input challenges/ML111/v1/reference.sbean
```
