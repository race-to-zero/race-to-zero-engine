# ML099 (v1) — Sparse and conditional neural network execution

> **Discover however you want. Submit in Safe Bean. Everyone can verify.**

- **Contract classification:** `scheduling_abstraction`
- **Lifecycle / Headroom status:** `open` / `HEADROOM_UNKNOWN`
- **Executable scope:** Discrete 3-tier HBM/SRAM/register scheduling DAG modeling conditional sparse subgraphs with asymmetric fan-in and selective recomputation costs.
- **Headroom note:** Open for algorithmic discovery; neither a tight Lean lower bound nor a strictly better valid candidate has been established yet.
- **Verifier theorem:** `RaceToZero.Families.CoupledHierarchySchedule.checkHierSchedule_sound` (pure core Lean 4.14.0, standard axioms only)
- **Scope disclaimer:** Discrete 3-tier HBM/SRAM/register abstract-machine scheduling metric only; does not prove floating-point kernel semantics or measured GPU wall-clock latency.

## Frozen Executable Cases

| Case | Executable Shape | Baseline (`Weighted 3-tier HBM/SRAM/remat cost`) | Shipped Reference (`0` pts) | Lower Bound | Headroom Status | Bot Eligible |
|---|---|---:|---:|---:|---|---|
| `ML099-1` | `num_nodes=10, allow_recompute=true` | `840` | `252` | `Unproved` | `HEADROOM_UNKNOWN` | `yes` |
| `ML099-2` | `num_nodes=12, allow_recompute=true` | `975` | `303` | `Unproved` | `HEADROOM_UNKNOWN` | `yes` |
| `ML099-3` | `num_nodes=14, allow_recompute=true` | `1422` | `321` | `Unproved` | `HEADROOM_UNKNOWN` | `yes` |
| **Total** | | **`3237`** | **`876`** | **`Unproved`** | **`HEADROOM_UNKNOWN`** | **`yes`** |

## Local Check & Replay

```bash
python3 -m checkers.bean.sbean check challenges/ML099/v1/reference.sbean
python3 -m checkers.replay --input challenges/ML099/v1/reference.sbean
```
