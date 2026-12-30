# ML083 (v1) — Grouped expert GEMM

> **Discover however you want. Submit in Safe Bean. Everyone can verify.**

- **Contract classification:** `scheduling_abstraction`
- **Lifecycle / Headroom status:** `open` / `HEADROOM_UNKNOWN`
- **Executable scope:** Discrete 3-tier HBM/SRAM/register scheduling DAG modeling grouped MoE expert GEMM tile staging and accumulator reuse across tight register/SRAM budgets. Cost is weighted HBM+SRAM+remat units.
- **Headroom note:** Open for algorithmic discovery; neither a tight Lean lower bound nor a strictly better valid candidate has been established yet.
- **Verifier theorem:** `RaceToZero.Families.CoupledHierarchySchedule.checkHierSchedule_sound` (pure core Lean 4.14.0, standard axioms only)
- **Scope disclaimer:** Discrete 3-tier HBM/SRAM/register abstract-machine scheduling metric only; does not prove floating-point kernel semantics or measured GPU wall-clock latency.

## Frozen Executable Cases

| Case | Executable Shape | Baseline (`Weighted 3-tier HBM/SRAM/remat cost`) | Shipped Reference (`0` pts) | Lower Bound | Headroom Status | Bot Eligible |
|---|---|---:|---:|---:|---|---|
| `ML083-1` | `num_nodes=9, allow_recompute=true` | `720` | `201` | `Unproved` | `HEADROOM_UNKNOWN` | `yes` |
| `ML083-2` | `num_nodes=11, allow_recompute=true` | `855` | `273` | `Unproved` | `HEADROOM_UNKNOWN` | `yes` |
| `ML083-3` | `num_nodes=13, allow_recompute=true` | `1275` | `364` | `Unproved` | `HEADROOM_UNKNOWN` | `yes` |
| **Total** | | **`2850`** | **`838`** | **`Unproved`** | **`HEADROOM_UNKNOWN`** | **`yes`** |

## Local Check & Replay

```bash
python3 -m checkers.bean.sbean check challenges/ML083/v1/reference.sbean
python3 -m checkers.replay --input challenges/ML083/v1/reference.sbean
```
