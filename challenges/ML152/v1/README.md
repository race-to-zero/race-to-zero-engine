# ML152 (v1): Beam-search prefix checkpointing with non-invertible gates

- **Checker family:** `BranchingStateRecovery` (`RaceToZero.Families.BranchingStateRecovery`)
- **Soundness theorem:** `RaceToZero.Families.BranchingStateRecovery.checkBranchingState_sound`
- **Contract classification:** `scheduling_abstraction`
- **Work unit:** Exact recovery trace actions (apply/rollback/checkpoint/evict/restore)
- **Baseline total:** 59 | **Reference total:** 51

## Executable Scope
Exact branching state recovery mixing invertible transitions with non-invertible reset gates requiring LCA checkpoints (9/11/13 nodes, max_slots=3).

## Cases
| Case | Baseline | Reference |
|---|---:|---:|
| `ML152-1` | 15 | 14 |
| `ML152-2` | 19 | 16 |
| `ML152-3` | 25 | 21 |
