# ML200 (v1): Hybrid sliding-window and global-anchor non-commutative scan circuits

- **Checker family:** `NonCommPrefixCircuit` (`RaceToZero.Families.NonCommPrefixCircuit`)
- **Soundness theorem:** `RaceToZero.Families.NonCommPrefixCircuit.checkNonCommPrefix_sound`
- **Contract classification:** `mathematical_subproblem`
- **Work unit:** Exact internal non-commutative combine gates
- **Baseline total:** 266 | **Reference total:** 107
- **Provenance:** Clean-room Apache-2.0 (Hybrid Attention-SSM Sliding Scans & Comba)

## Executable Scope
Exact non-commutative hybrid sliding-window + global-anchor scan circuits for (n=12,W=4), (n=16,W=4), and (n=20,W=5).

## Cases
| Case | Baseline | Reference |
|---|---:|---:|
| `ML200-1` | 53 | 25 |
| `ML200-2` | 94 | 35 |
| `ML200-3` | 119 | 47 |
