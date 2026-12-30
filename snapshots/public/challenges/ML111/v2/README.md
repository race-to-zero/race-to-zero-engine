# ML111 (v2) — Harder mixed-mode AD Jacobian elimination DAGs (N=28, 44, 64 intermediates)

> **Discover however you want. Submit in Safe Bean. Everyone can verify.**

- **Contract classification:** `mathematical_subproblem`
- **Lifecycle / Headroom status:** `open` / `HEADROOM_UNKNOWN`
- **Executable scope:** Harder versioned successor to ML111 v1 (frozen v1 untouched) on the unmodified pure-core GraphElimination.checkJacobianElim_sound verifier. Scales intermediate counts to N=28 (36 nodes, 61 edges), N=44 (52 nodes, 88 edges), and N=64 (72 nodes, 123 edges) -- far beyond 2^N subset DP. Models multi-layer RMSNorm/attention, SwiGLU, and MoE-router topologies with non-unit signed integer local partial-derivative weights in {-3..-1, 1..3}, residual skip highways, and reusable bottlenecks. Baseline is min(forward-mode, reverse-mode); reference is deterministic Markowitz.
- **Headroom note:** Open for algorithmic discovery; neither a tight Lean lower bound nor a strictly better valid candidate has been established yet.
- **Verifier theorem:** `RaceToZero.Families.GraphElimination.checkJacobianElim_sound` (pure core Lean 4.14.0, standard axioms only)
- **Scope disclaimer:** Uses existing unmodified GraphElimination.lean v1: enforces non-unit signed integer edge partial-derivative weights and exact path-sum Jacobian preservation, while charging structural scalar Markowitz multiplications (inDeg * outDeg). Heterogeneous per-node tensor dimensions dim[v] and peak live-edge memory caps M_max are NOT enforced yet and require the future WeightedMemoryGraphElimination extension.

## Frozen Executable Cases

| Case | Executable Shape | Baseline (`Structural Markowitz multiplications`) | Shipped Reference (`0` pts) | Lower Bound | Headroom Status | Bot Eligible |
|---|---|---:|---:|---:|---|---|
| `ML111-v2-1` | `num_nodes=36, num_edges=61` | `217` | `105` | `Unproved` | `HEADROOM_UNKNOWN` | `yes` |
| `ML111-v2-2` | `num_nodes=52, num_edges=88` | `325` | `145` | `Unproved` | `HEADROOM_UNKNOWN` | `yes` |
| `ML111-v2-3` | `num_nodes=72, num_edges=123` | `465` | `193` | `Unproved` | `HEADROOM_UNKNOWN` | `yes` |
| **Total** | | **`1007`** | **`443`** | **`Unproved`** | **`HEADROOM_UNKNOWN`** | **`yes`** |

## Local Check & Replay

```bash
python3 -m checkers.bean.sbean check challenges/ML111/v2/reference.sbean
python3 -m checkers.replay --input challenges/ML111/v2/reference.sbean
```
