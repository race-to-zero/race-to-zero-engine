# C05 v2 -- High-fanin coupled GF(2) S-box and quantization Boolean synthesis (v2)

- **Status:** `review` / `draft` (staged v2 successor to archived PROVEN_OPTIMAL `C05 v1`)
- **Checker family:** `BitwiseCircuit` (`RaceToZero.Families.BitwiseCircuit.checkBitDAG_sound`)
- **Contract classification:** `mathematical_subproblem`
- **Work unit:** Nonlinear Boolean gates (AND/OR) (minimize)

## Scope

Harder v2 successor to archived PROVEN_OPTIMAL C05 v1 (v1 archived untouched). Exact universal 2^N Boolean DAG synthesis in nonlinear gate-count mode (AND+OR) over 6-in/6-out GF(2^3)+cubic S-box, 7-in/8-out quantization-rounding S-box, and 8-in/8-out dual-nibble GF(2^4) tower-field S-box; verified across all 2^N vectors by checkBitDAG_sound.

## Cases

| Case ID | Tier | Baseline | Reference |
|---|---|---|---|
| `C05-v2-1` | `Tier 3` | `54` | `18` |
| `C05-v2-2` | `Tier 4` | `64` | `22` |
| `C05-v2-3` | `Frontier` | `48` | `21` |

## Equivalence Audit

Strictly harder and structurally distinct from C05 v1 (4..6-in priority argmax) and all existing BitwiseCircuit races: couples high-ANF-degree GF(2^k) products across 6..8 outputs.
