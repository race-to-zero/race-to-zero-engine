# ML241 v1 -- Multi-source longest-path and attention-max-pool tropical max-plus circuits

- **Status:** `review` / `draft` (staged Anti-Saturation Stream B open race (`ML241 v1`))
- **Checker family:** `TropicalCircuit` (`RaceToZero.Families.TropicalCircuit.checkMaxPlusDAG_sound`)
- **Contract classification:** `mathematical_subproblem`
- **Work unit:** Tropical semiring operations (minimize)

## Scope

Exact universal (max, +) tropical matrix-vector DAG synthesis over all integer input vectors Z^N at N=12, 14, and 16 (strictly larger than all prior 4..10-input TropicalCircuit races), modeling multi-scale attention max-logit windows + global sink tokens + relative biases; verified universally by checkMaxPlusDAG_sound.

## Cases

| Case ID | Tier | Baseline | Reference |
|---|---|---|---|
| `ML241-1` | `Tier 3` | `121` | `96` |
| `ML241-2` | `Tier 4` | `141` | `112` |
| `ML241-3` | `Frontier` | `164` | `128` |

## Equivalence Audit

Strictly larger (12x12..16x16) than all existing TropicalCircuit races (max 10x10) and distinct semiring/structure from ML240 (min_plus Viterbi).
