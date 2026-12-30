# ML065 (v2) — Adafactor factored second moments (v2)

> **Discover however you want. Submit in Safe Bean. Everyone can verify.**

- **Contract classification:** `scheduling_abstraction`
- **Lifecycle / Headroom status:** `open` / `HEADROOM_UNKNOWN`
- **Executable scope:** Coupled 3-tier HBM/SRAM/register scheduling DAG modeling optimizer weight, gradient, and factored first/second moment paging across tight register/SRAM budgets.
- **Headroom note:** Open for algorithmic discovery; neither a tight Lean lower bound nor a strictly better valid candidate has been established yet.
- **Verifier theorem:** `RaceToZero.Families.CoupledHierarchySchedule.checkHierSchedule_sound` (pure core Lean 4.14.0, standard axioms only)
- **Scope disclaimer:** Discrete 3-tier HBM/SRAM/register abstract-machine scheduling metric only; does not prove floating-point kernel semantics or measured GPU wall-clock latency.

## Frozen Executable Cases

| Case | Executable Shape | Baseline (`Weighted 3-tier HBM/SRAM/remat cost`) | Shipped Reference (`0` pts) | Lower Bound | Headroom Status | Bot Eligible |
|---|---|---:|---:|---:|---|---|
| `ML065-v2-1` | `num_nodes=12, allow_recompute=true` | `1037` | `292` | `Unproved` | `HEADROOM_UNKNOWN` | `yes` |
| `ML065-v2-2` | `num_nodes=14, allow_recompute=true` | `1224` | `344` | `Unproved` | `HEADROOM_UNKNOWN` | `yes` |
| `ML065-v2-3` | `num_nodes=16, allow_recompute=true` | `1843` | `542` | `Unproved` | `HEADROOM_UNKNOWN` | `yes` |
| **Total** | | **`4104`** | **`1178`** | **`Unproved`** | **`HEADROOM_UNKNOWN`** | **`yes`** |

## Local Check & Replay

```bash
python3 -m checkers.bean.sbean check challenges/ML065/v2/reference.sbean
python3 -m checkers.replay --input challenges/ML065/v2/reference.sbean
```
