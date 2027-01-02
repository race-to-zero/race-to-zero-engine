# ML051 v2 -- Fused residual, RMSNorm, and SwiGLU activation-checkpointing DAG (v2)

- **Status:** `open` / `open` (live in `open_races.json`)
- **Checker family:** `FusionRematDAG` (`RaceToZero.Families.FusionRematDAG.checkFusionRematDAG_sound`)
- **Contract classification:** `scheduling_abstraction`
- **Work unit:** Weighted HBM IO + rematerialization cost (minimize)

## Scope

Harder v2 successor to PROVEN_OPTIMAL ML051 v1 (v1 archived untouched; v1 hit the mandatory-IO floor). Couples forward-then-reverse activation lifetimes across 4, 5, and 6 tiles (51, 63, 75 nodes; tight SRAM caps 15, 16, 16) with dual shared gradient accumulators (dgamma, dW_gate), leaving +134 to +186 headroom above the trivial IO floor. Symbolic SRAM scheduling abstraction only; requires_backward=false for Lean replay.

## Cases

| Case ID | Tier | Baseline | Reference |
|---|---|---|---|
| `ML051-v2-1` | `Tier 3` | `514` | `278` |
| `ML051-v2-2` | `Tier 4` | `658` | `322` |
| `ML051-v2-3` | `Frontier` | `796` | `390` |

## Equivalence Audit

Distinct from ML051 v1 (single-pass per-tile fwd+bwd hitting trivial IO floor) and ML054/ML130/ML131: ML051 v2 couples full-batch forward activations with reverse-order backward dgamma+dW_gate accumulators.
