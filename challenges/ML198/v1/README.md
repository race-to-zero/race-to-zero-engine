# ML198 (v1): Bounded-depth bounded-fanout non-commutative full prefix circuits (Mamba-2 / DeltaNet)

- **Checker family:** `NonCommPrefixCircuit` (`RaceToZero.Families.NonCommPrefixCircuit`)
- **Soundness theorem:** `RaceToZero.Families.NonCommPrefixCircuit.checkNonCommPrefix_sound`
- **Contract classification:** `mathematical_subproblem`
- **Work unit:** Exact internal non-commutative combine gates
- **Baseline total:** 151 | **Reference total:** 77
- **Provenance:** Clean-room Apache-2.0 (Mamba-2 / Gated DeltaNet & Snir-Deficiency Prefix Synthesis)

## Executable Scope
Exact non-commutative full prefix circuits for n=12, 16, 20 chunks under strict depth, fan-out, and peak live-buffer constraints.

## Cases
| Case | Baseline | Reference |
|---|---:|---:|
| `ML198-1` | 33 | 18 |
| `ML198-2` | 49 | 26 |
| `ML198-3` | 69 | 33 |
