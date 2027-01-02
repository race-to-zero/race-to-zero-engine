# ML177 (v1): DualPipe-style asymmetric F/B/W overlap scheduling

- **Checker family:** `PipelineMicrobatchSchedule` (`RaceToZero.Families.PipelineMicrobatchSchedule`)
- **Soundness theorem:** `RaceToZero.Families.PipelineMicrobatchSchedule.checkPipelineSchedule_sound`
- **Contract classification:** `scheduling_abstraction`
- **Work unit:** Exact pipeline makespan ticks
- **Baseline total:** 343 | **Reference total:** 191

## Executable Scope
Exact asymmetric F/B/W pipeline scheduling (B > F > W) maximizing bubble-free overlap under tight stage activation budgets (4/5/6 stages).

## Cases
| Case | Baseline | Reference |
|---|---:|---:|
| `ML177-1` | 81 | 50 |
| `ML177-2` | 120 | 72 |
| `ML177-3` | 142 | 69 |
