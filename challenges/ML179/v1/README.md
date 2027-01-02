# ML179 (v1): Asymmetric MoE-stage interleaved pipeline scheduling

- **Checker family:** `PipelineMicrobatchSchedule` (`RaceToZero.Families.PipelineMicrobatchSchedule`)
- **Soundness theorem:** `RaceToZero.Families.PipelineMicrobatchSchedule.checkPipelineSchedule_sound`
- **Contract classification:** `scheduling_abstraction`
- **Work unit:** Exact pipeline makespan ticks
- **Baseline total:** 384 | **Reference total:** 232

## Executable Scope
Exact pipeline scheduling with alternating dense and heavy MoE transformer stages under per-stage activation limits (4/5/6 stages).

## Cases
| Case | Baseline | Reference |
|---|---:|---:|
| `ML179-1` | 105 | 73 |
| `ML179-2` | 117 | 72 |
| `ML179-3` | 162 | 87 |
