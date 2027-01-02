# ML150 (v1): Medusa multi-head KV-state rollback tree

- **Checker family:** `BranchingStateRecovery` (`RaceToZero.Families.BranchingStateRecovery`)
- **Soundness theorem:** `RaceToZero.Families.BranchingStateRecovery.checkBranchingState_sound`
- **Contract classification:** `scheduling_abstraction`
- **Work unit:** Exact recovery trace actions (apply/rollback/checkpoint/evict/restore)
- **Baseline total:** 74 | **Reference total:** 55

## Executable Scope
Exact branching recurrent-state rollback trees modeling multi-head Medusa candidate verification (10/13/14 nodes).

## Cases
| Case | Baseline | Reference |
|---|---:|---:|
| `ML150-1` | 19 | 14 |
| `ML150-2` | 25 | 20 |
| `ML150-3` | 30 | 21 |
