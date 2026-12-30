# ML089 (v1) — Autoregressive transformer decode scheduling

> **Discover however you want. Submit in Safe Bean. Everyone can verify.**

- **Contract classification:** `scheduling_abstraction`
- **Lifecycle / Headroom status:** `open` / `HEADROOM_UNKNOWN`
- **Executable scope:** Discrete 3-tier HBM/SRAM/register scheduling DAG modeling autoregressive transformer decode step staging (KV projections, norms, MLP intermediates) under tight capacity limits.
- **Headroom note:** Open for algorithmic discovery; neither a tight Lean lower bound nor a strictly better valid candidate has been established yet.
- **Verifier theorem:** `RaceToZero.Families.CoupledHierarchySchedule.checkHierSchedule_sound` (pure core Lean 4.14.0, standard axioms only)
- **Scope disclaimer:** Discrete 3-tier HBM/SRAM/register abstract-machine scheduling metric only; does not prove floating-point kernel semantics or measured GPU wall-clock latency.

## Frozen Executable Cases

| Case | Executable Shape | Baseline (`Weighted 3-tier HBM/SRAM/remat cost`) | Shipped Reference (`0` pts) | Lower Bound | Headroom Status | Bot Eligible |
|---|---|---:|---:|---:|---|---|
| `ML089-1` | `num_nodes=10, allow_recompute=true` | `708` | `188` | `Unproved` | `HEADROOM_UNKNOWN` | `yes` |
| `ML089-2` | `num_nodes=12, allow_recompute=true` | `1008` | `348` | `Unproved` | `HEADROOM_UNKNOWN` | `yes` |
| `ML089-3` | `num_nodes=14, allow_recompute=true` | `1320` | `396` | `Unproved` | `HEADROOM_UNKNOWN` | `yes` |
| **Total** | | **`3036`** | **`932`** | **`Unproved`** | **`HEADROOM_UNKNOWN`** | **`yes`** |

## Local Check & Replay

```bash
python3 -m checkers.bean.sbean check challenges/ML089/v1/reference.sbean
python3 -m checkers.replay --input challenges/ML089/v1/reference.sbean
```
