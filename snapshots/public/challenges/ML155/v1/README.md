# ML155 (v1): Viterbi / CTC alignment shortest-path trellis

- **Checker family:** `GraphDP` (`RaceToZero.Families.GraphDP`)
- **Soundness theorem:** `RaceToZero.Families.GraphDP.checkRoutePlan_sound`
- **Contract classification:** `mathematical_subproblem`
- **Work unit:** Exact directed path weight
- **Baseline total:** 65 | **Reference total:** 49

## Executable Scope
Exact directed-trellis Viterbi/CTC alignment routing over layered graphs (11/14/18 states) minimizing total negative-log-likelihood edge weight.

## Cases
| Case | Baseline | Reference |
|---|---:|---:|
| `ML155-1` | 18 | 17 |
| `ML155-2` | 24 | 15 |
| `ML155-3` | 23 | 17 |
