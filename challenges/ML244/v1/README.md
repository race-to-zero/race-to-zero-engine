# ML244 v1 -- High-width INT2/INT4 group-quantized weight-sharing projection operators

- **Status:** `review` / `draft` (staged Anti-Saturation Stream B open race (`ML244 v1`))
- **Checker family:** `QuantizedLinear` (`RaceToZero.Families.QuantizedLinear.checkQuantLinearDAG_sound`)
- **Contract classification:** `mathematical_subproblem`
- **Work unit:** Shift-add operations (minimize)

## Scope

Exact universal integer shift-add linear DAG synthesis for 20x16, 28x18, and 36x20 signed INT2/INT4 group-quantized projections (coefficients in [-14..14] with shared 4-element group scales) under bounded depth and L1 overflow norms; verified universally by checkQuantLinearDAG_sound.

## Cases

| Case ID | Tier | Baseline | Reference |
|---|---|---|---|
| `ML244-1` | `Tier 3` | `491` | `240` |
| `ML244-2` | `Tier 4` | `513` | `277` |
| `ML244-3` | `Frontier` | `577` | `307` |

## Equivalence Audit

Strictly distinct from ML243 (pure ternary {-1,0,+1}) and ML108/ML126 (smaller widths): ML244 combines signed INT2 motifs with shared group multipliers in [-14..+14] up to 36x20.
