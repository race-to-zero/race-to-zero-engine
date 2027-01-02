# ML149 (v1): Speculative decoding draft-tree state recovery

- **Checker family:** `BranchingStateRecovery` (`RaceToZero.Families.BranchingStateRecovery`)
- **Soundness theorem:** `RaceToZero.Families.BranchingStateRecovery.checkBranchingState_sound`
- **Contract classification:** `scheduling_abstraction`
- **Work unit:** Exact recovery trace actions (apply/rollback/checkpoint/evict/restore)
- **Baseline total:** 65 | **Reference total:** 49

## Executable Scope
Exact affine-modular branching recurrent-state recovery over speculative draft trees (9/12/14 nodes, max_slots=2).

## Cases
| Case | Baseline | Reference |
|---|---:|---:|
| `ML149-1` | 15 | 12 |
| `ML149-2` | 24 | 17 |
| `ML149-3` | 26 | 20 |
