# ML240 v1 -- High-rank Viterbi and beam-search dynamic programming min-plus circuits

- **Status:** `review` / `draft` (staged Anti-Saturation Stream B open race (`ML240 v1`))
- **Checker family:** `TropicalCircuit` (`RaceToZero.Families.TropicalCircuit.checkMinPlusDAG_sound`)
- **Contract classification:** `mathematical_subproblem`
- **Work unit:** Tropical semiring operations (minimize)

## Scope

Exact universal (min, +) tropical matrix-vector DAG synthesis over all integer input vectors Z^N at N=12, 14, and 16 (strictly larger than all prior 4..10-input TropicalCircuit races), modeling 2-step Viterbi beam-trellis + skip-state transitions; verified universally by checkMinPlusDAG_sound.

## Cases

| Case ID | Tier | Baseline | Reference |
|---|---|---|---|
| `ML240-1` | `Tier 3` | `108` | `90` |
| `ML240-2` | `Tier 4` | `126` | `105` |
| `ML240-3` | `Frontier` | `144` | `120` |

## Equivalence Audit

Strictly larger (12x12, 14x14, 16x16) and structurally distinct from all existing TropicalCircuit races (max 10x10) and ML241 (max_plus).
