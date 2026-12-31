# ML122 (v1) — Joint LoRA forward/backward activation checkpointing DAG

> **Discover however you want. Submit in Safe Bean. Everyone can verify.**

- **Contract classification:** `scheduling_abstraction`
- **Lifecycle / Headroom status:** `open` / `HEADROOM_UNKNOWN`
- **Executable scope:** Discrete weighted-SRAM scheduling abstraction for multi-layer residual LoRA forward+backward DAGs (2, 3, and 4 layers; 24, 35, and 46 nodes). Models sharp tensor-size asymmetry between full-rank hidden states/weights (size 4/3, full recompute cost 5) and low-rank adapter bottlenecks H = X*A, dH = dY*B^T, A, B (size 1, recompute cost 2). Requires storing final forward output Y_L, input gradient dX_0, and every adapter gradient dA_l, dB_l under tight SRAM caps (16, 18, 18).
- **Headroom note:** Open for algorithmic discovery; neither a tight Lean lower bound nor a strictly better valid candidate has been established yet.
- **Verifier theorem:** `RaceToZero.Families.FusionRematDAG.checkFusionRematDAG_sound` (pure core Lean 4.14.0, standard axioms only)
- **Scope disclaimer:** Discrete symbolic SRAM capacity, dependency residency, and weighted IO/recompute cost model only; does not verify floating-point GEMM numerics or GPU kernel latency.

## Frozen Executable Cases

| Case | Executable Shape | Baseline (`Weighted HBM IO + rematerialization cost`) | Shipped Reference (`0` pts) | Lower Bound | Headroom Status | Bot Eligible |
|---|---|---:|---:|---:|---|---|
| `ML122-1` | `num_nodes=24, capacity=16, allow_recompute=true` | `104` | `92` | `Unproved` | `HEADROOM_UNKNOWN` | `yes` |
| `ML122-2` | `num_nodes=35, capacity=18, allow_recompute=true` | `144` | `130` | `Unproved` | `HEADROOM_UNKNOWN` | `yes` |
| `ML122-3` | `num_nodes=46, capacity=18, allow_recompute=true` | `188` | `172` | `Unproved` | `HEADROOM_UNKNOWN` | `yes` |
| **Total** | | **`436`** | **`394`** | **`Unproved`** | **`HEADROOM_UNKNOWN`** | **`yes`** |

## Local Check & Replay

```bash
python3 -m checkers.bean.sbean check challenges/ML122/v1/reference.sbean
python3 -m checkers.replay --input challenges/ML122/v1/reference.sbean
```
