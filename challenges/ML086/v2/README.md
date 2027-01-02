# ML086 v2 -- Deep checkpointed GQA, RMSNorm, and SwiGLU activation-rematerialization DAG (v2)

- **Status:** `review` / `draft` (staged v2 successor to archived PROVEN_OPTIMAL `ML086 v1`)
- **Checker family:** `FusionRematDAG` (`RaceToZero.Families.FusionRematDAG.checkFusionRematDAG_sound`)
- **Contract classification:** `scheduling_abstraction`
- **Work unit:** Weighted HBM IO + rematerialization cost (minimize)

## Scope

Harder v2 successor to archived PROVEN_OPTIMAL ML086 v1 (v1 archived untouched; v1 hit mandatory-IO floor at 18..30 nodes). Scales to 50, 61, and 72 nodes with shared GQA KV projections, dual Q-head attention paths, fused SwiGLU, reverse-order backward gradient accumulation, and asymmetric HBM costs (load=3, store=2) under tight SRAM caps 16..18.

## Cases

| Case ID | Tier | Baseline | Reference |
|---|---|---|---|
| `ML086-v2-1` | `Tier 3` | `688` | `418` |
| `ML086-v2-2` | `Tier 4` | `866` | `492` |
| `ML086-v2-3` | `Frontier` | `1044` | `581` |

## Equivalence Audit

Strictly distinct from ML086 v1 (18..30 nodes) and ML051 v2 (51/63/75-node residual+SwiGLU with load=2,store=2): ML086 v2 couples dual Q-head GQA sharing KV tensors with asymmetric load=3,store=2 costs across 50/61/72 nodes.
