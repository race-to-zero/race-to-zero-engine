# ML087 v2 -- Pipelined FSDP gradient-bucket overlap with asymmetric rank latencies (v2)

- **Status:** `review` / `draft` (staged v2 successor to archived PROVEN_OPTIMAL `ML087 v1`)
- **Checker family:** `JointCommComputeSchedule` (`RaceToZero.Families.JointCommComputeSchedule.checkCommCompSchedule_sound`)
- **Contract classification:** `scheduling_abstraction`
- **Work unit:** Discrete-event schedule makespan (slots) (minimize)

## Scope

Harder v2 successor to archived PROVEN_OPTIMAL ML087 v1 (v1 archived untouched; v1 hit compute_slots=1 rank-compute LB). 3-layer FSDP weight-gather + fwd(1-slot) + bwd(2-slot) + grad-bucket scatter + optimizer step across 4, 6, and 8 ranks with multi-owner shards, asymmetric link latencies, and straggler rank compute skew; reference makespan strictly exceeds compute-area and critical-path lower bounds. Verified universally by checkCommCompSchedule_sound.

## Cases

| Case ID | Tier | Baseline | Reference |
|---|---|---|---|
| `ML087-v2-1` | `Tier 3` | `315` | `46` |
| `ML087-v2-2` | `Tier 4` | `519` | `55` |
| `ML087-v2-3` | `Frontier` | `415` | `37` |

## Equivalence Audit

Strictly distinct from ML087 v1 (compute_slots=1 ring), ML084 v2 (MoE 2D torus), and ML097 v2 (hierarchical NVLink+IB): ML087 v2 models 3-layer pipelined FSDP with straggler compute skew.
