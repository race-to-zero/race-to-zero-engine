# ML121 (v1): Zero-Bubble F/B/W pipeline microbatch scheduling (ZB-1P / ZB-2P)

- **Checker family:** `PipelineMicrobatchSchedule` (`RaceToZero.Families.PipelineMicrobatchSchedule`)
- **Soundness theorem:** `RaceToZero.Families.PipelineMicrobatchSchedule.checkPipelineSchedule_sound`
- **Contract classification:** `scheduling_abstraction`
- **Work unit:** Exact pipeline makespan ticks
- **Baseline total:** 248 | **Reference total:** 156

## Executable Scope
Exact Zero-Bubble F/B/W pipeline microbatch scheduling over 3/4 stages and 4/6/8 microbatches under hard per-stage activation memory caps.

## Cases
| Case | Baseline | Reference |
|---|---:|---:|
| `ML121-1` | 40 | 30 |
| `ML121-2` | 72 | 46 |
| `ML121-3` | 136 | 80 |
