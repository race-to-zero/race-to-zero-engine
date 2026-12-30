# ML031 (v2) — Online softmax and parallel softmax reductions (v2)

> **Discover however you want. Submit in Safe Bean. Everyone can verify.**

- **Contract classification:** `scheduling_abstraction`
- **Lifecycle / Headroom status:** `open` / `HEADROOM_UNKNOWN`
- **Executable scope:** Coupled 3-tier HBM/SRAM/register scheduling DAG modeling paged KV-cache tiles and online softmax reduction staging under tight capacity caps.
- **Headroom note:** Open for algorithmic discovery; neither a tight Lean lower bound nor a strictly better valid candidate has been established yet.
- **Verifier theorem:** `RaceToZero.Families.CoupledHierarchySchedule.checkHierSchedule_sound` (pure core Lean 4.14.0, standard axioms only)
- **Scope disclaimer:** Discrete 3-tier HBM/SRAM/register abstract-machine scheduling metric only; does not prove floating-point kernel semantics or measured GPU wall-clock latency.

## Frozen Executable Cases

| Case | Executable Shape | Baseline (`Weighted 3-tier HBM/SRAM/remat cost`) | Shipped Reference (`0` pts) | Lower Bound | Headroom Status | Bot Eligible |
|---|---|---:|---:|---:|---|---|
| `ML031-v2-1` | `num_nodes=11, allow_recompute=true` | `992` | `322` | `Unproved` | `HEADROOM_UNKNOWN` | `yes` |
| `ML031-v2-2` | `num_nodes=14, allow_recompute=true` | `1479` | `382` | `Unproved` | `HEADROOM_UNKNOWN` | `yes` |
| `ML031-v2-3` | `num_nodes=16, allow_recompute=true` | `1786` | `477` | `Unproved` | `HEADROOM_UNKNOWN` | `yes` |
| **Total** | | **`4257`** | **`1181`** | **`Unproved`** | **`HEADROOM_UNKNOWN`** | **`yes`** |

## Local Check & Replay

```bash
python3 -m checkers.bean.sbean check challenges/ML031/v2/reference.sbean
python3 -m checkers.replay --input challenges/ML031/v2/reference.sbean
```
