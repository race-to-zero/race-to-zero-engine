# ML151 (v1): Eagle lookahead tree-attention state recovery

- **Checker family:** `BranchingStateRecovery` (`RaceToZero.Families.BranchingStateRecovery`)
- **Soundness theorem:** `RaceToZero.Families.BranchingStateRecovery.checkBranchingState_sound`
- **Contract classification:** `scheduling_abstraction`
- **Work unit:** Exact recovery trace actions (apply/rollback/checkpoint/evict/restore)
- **Baseline total:** 79 | **Reference total:** 58

## Executable Scope
Exact branching state recovery over deep shared-prefix Eagle lookahead draft trees (11/14/16 nodes).

## Cases
| Case | Baseline | Reference |
|---|---:|---:|
| `ML151-1` | 19 | 15 |
| `ML151-2` | 29 | 20 |
| `ML151-3` | 31 | 23 |
