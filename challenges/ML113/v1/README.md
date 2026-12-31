# ML113 (v1) — Shared-prefix multi-layer paged KV radix-tree scheduling

> **Discover however you want. Submit in Safe Bean. Everyone can verify.**

- **Contract classification:** `scheduling_abstraction`
- **Lifecycle / Headroom status:** `open` / `HEADROOM_UNKNOWN`
- **Executable scope:** Unit-slot fast-memory DAG scheduling abstraction for 2-layer shared-prefix paged KV radix trees (2x2, 2x3, 3x2 branches; 28, 36, 40 nodes) with allow_recompute=true and tight capacity=5 (strictly smaller than the 6-block active cross-layer live prefix working set, forcing genuine eviction/spill/recompute trade-offs where cost strictly exceeds the unique input/output floor). Costs: load=5, store=4, recompute=2.
- **Headroom note:** Open for algorithmic discovery; neither a tight Lean lower bound nor a strictly better valid candidate has been established yet.
- **Verifier theorem:** `RaceToZero.Families.MemorySchedule.checkMemSchedule_sound` (pure core Lean 4.14.0, standard axioms only)
- **Scope disclaimer:** Uses unmodified unit-slot MemorySchedule.lean (each KV block occupies 1 slot): does NOT enforce heterogeneous block byte sizes, dynamic batch arrivals, or floating-point attention numerics.

## Frozen Executable Cases

| Case | Executable Shape | Baseline (`Fast-memory transfer and recomputation cost`) | Shipped Reference (`0` pts) | Lower Bound | Headroom Status | Bot Eligible |
|---|---|---:|---:|---:|---|---|
| `ML113-1` | `num_nodes=28, capacity=5, load_cost=5, store_cost=4, recompute_cost=2, allow_recompute=true` | `112` | `94` | `Unproved` | `HEADROOM_UNKNOWN` | `yes` |
| `ML113-2` | `num_nodes=36, capacity=5, load_cost=5, store_cost=4, recompute_cost=2, allow_recompute=true` | `150` | `140` | `Unproved` | `HEADROOM_UNKNOWN` | `yes` |
| `ML113-3` | `num_nodes=40, capacity=5, load_cost=5, store_cost=4, recompute_cost=2, allow_recompute=true` | `163` | `132` | `Unproved` | `HEADROOM_UNKNOWN` | `yes` |
| **Total** | | **`425`** | **`366`** | **`Unproved`** | **`HEADROOM_UNKNOWN`** | **`yes`** |

## Local Check & Replay

```bash
python3 -m checkers.bean.sbean check challenges/ML113/v1/reference.sbean
python3 -m checkers.replay --input challenges/ML113/v1/reference.sbean
```
