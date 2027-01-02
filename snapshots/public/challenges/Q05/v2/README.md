# Q05 v2 -- Bit-sliced LUT, masked popcount, and SIMD-swizzle Boolean circuits (v2)

- **Status:** `review` / `draft` (staged v2 successor to archived PROVEN_OPTIMAL `Q05 v1`)
- **Checker family:** `BitwiseCircuit` (`RaceToZero.Families.BitwiseCircuit.checkBitDAG_sound`)
- **Contract classification:** `mathematical_subproblem`
- **Work unit:** Total Boolean gates (AND/OR/XOR/NOT/CONST) (minimize)

## Scope

Harder v2 successor to archived PROVEN_OPTIMAL Q05 v1 (v1 archived untouched). Exact universal 2^N Boolean DAG synthesis in total gate-count mode over 6-in/6-out, 7-in/8-out, and 8-in/10-out masked popcount + bit-sliced LUT + SIMD swizzle circuits; verified universally by checkBitDAG_sound.

## Cases

| Case ID | Tier | Baseline | Reference |
|---|---|---|---|
| `Q05-v2-1` | `Tier 3` | `108` | `42` |
| `Q05-v2-2` | `Tier 4` | `198` | `56` |
| `Q05-v2-3` | `Frontier` | `178` | `73` |

## Equivalence Audit

Strictly distinct from Q05 v1 (4..6-in 3..4-out nonlinear mode) and C05 v2 (GF(2) S-box nonlinear mode): Q05 v2 targets total gate count on coupled masked popcount + LUT + SIMD swizzle.
