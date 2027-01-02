# ML097 v2 -- Hierarchical NVLink and InfiniBand dual-source TP+EP overlap (v2)

- **Status:** `review` / `draft` (staged v2 successor to archived PROVEN_OPTIMAL `ML097 v1`)
- **Checker family:** `JointCommComputeSchedule` (`RaceToZero.Families.JointCommComputeSchedule.checkCommCompSchedule_sound`)
- **Contract classification:** `scheduling_abstraction`
- **Work unit:** Discrete-event schedule makespan (slots) (minimize)

## Scope

Harder v2 successor to archived PROVEN_OPTIMAL ML097 v1 (v1 archived untouched; v1 was rank-0 star prefetch). Non-star dual-source hierarchical NVLink (lat=1,bw=1) + IB rail (lat=3,bw=2) + cross-rail (lat=4,bw=2) fabric across 2x3, 2x4, and 3x4 GPUs with port_limit=2, compute_slots=2; reference makespan strictly exceeds compute-area and critical-path lower bounds. Verified universally by checkCommCompSchedule_sound.

## Cases

| Case ID | Tier | Baseline | Reference |
|---|---|---|---|
| `ML097-v2-1` | `Tier 3` | `287` | `37` |
| `ML097-v2-2` | `Tier 4` | `382` | `37` |
| `ML097-v2-3` | `Frontier` | `574` | `38` |

## Equivalence Audit

Strictly distinct from ML097 v1 (star prefetch), ML084 v2 (2D torus MoE), and ML087 v2 (chordal FSDP): ML097 v2 models 2-tier NVLink+IB hybrid TP+EP clusters up to 12 GPUs.
