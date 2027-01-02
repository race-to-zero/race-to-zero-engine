# ML154 (v1): Deep asymmetric draft-tree hybrid rollback and checkpoint recovery

- **Checker family:** `BranchingStateRecovery` (`RaceToZero.Families.BranchingStateRecovery`)
- **Soundness theorem:** `RaceToZero.Families.BranchingStateRecovery.checkBranchingState_sound`
- **Contract classification:** `scheduling_abstraction`
- **Work unit:** Exact recovery trace actions (apply/rollback/checkpoint/evict/restore)
- **Baseline total:** 76 | **Reference total:** 57

## Executable Scope
Exact asymmetric draft-tree state recovery combining invertible rollback and bounded-slot checkpointing (10/13/15 nodes, max_slots=3).

## Cases
| Case | Baseline | Reference |
|---|---:|---:|
| `ML154-1` | 18 | 14 |
| `ML154-2` | 28 | 20 |
| `ML154-3` | 30 | 23 |
