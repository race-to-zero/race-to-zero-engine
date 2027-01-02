# ML243 v1 -- High-width BitNet-b1.58 ternary multi-block shift-add linear operators

- **Status:** `review` / `draft` (staged Anti-Saturation Stream B open race (`ML243 v1`))
- **Checker family:** `QuantizedLinear` (`RaceToZero.Families.QuantizedLinear.checkQuantLinearDAG_sound`)
- **Contract classification:** `mathematical_subproblem`
- **Work unit:** Shift-add operations (minimize)

## Scope

Exact universal integer shift-add linear DAG synthesis for 24x18, 32x20, and 40x22 structured ternary ({-1, 0, +1}) BitNet-b1.58 operators with bounded depth and bounded L1 intermediate register width; wider than all prior QuantizedLinear races. Verified universally by checkQuantLinearDAG_sound.

## Cases

| Case ID | Tier | Baseline | Reference |
|---|---|---|---|
| `ML243-1` | `Tier 3` | `157` | `77` |
| `ML243-2` | `Tier 4` | `234` | `109` |
| `ML243-3` | `Frontier` | `256` | `125` |

## Equivalence Audit

Strictly wider (up to 40x22) and structurally distinct from ML108/ML126 and ML244 (INT2/INT4): ML243 models pure BitNet-b1.58 {-1,0,+1} multi-block ternary motifs.
