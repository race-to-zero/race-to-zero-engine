# ML239 v1 -- Compositional MoE top-k-of-N partial-selection networks (12/4, 14/5, 16/6)

- **Checker family:** `ComparatorNetwork` (`RaceToZero.Families.ComparatorNetwork.checkTopKCert_sound`)
- **Contract classification:** `mathematical_subproblem`
- **Work unit:** Compare-exchange operations (minimize)
- **Licence:** Apache-2.0 (clean-room specification)

## Scope

Exact stable descending top-k partial-selection comparator networks for (N=12,k=4), (N=14,k=5), and (N=16,k=6) verified universally via Knuth 0-1 principle and TopKCert (checkTopKCert_sound). Distinct from ML095 (k=3 on N=10/12/14) and O02 (16/3, 32/5, 64/8).

## Cases

| Case ID | Tier | Baseline | Reference |
|---|---|---|---|
| `ML239-1` | `Tier 3` | `38` | `32` |
| `ML239-2` | `Tier 4` | `55` | `40` |
| `ML239-3` | `Frontier` | `75` | `52` |

## Scope Disclaimer

Oblivious compare-exchange count only; excludes data-dependent branching selection, hardware circuit depth, and GPU latency.
