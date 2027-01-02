# G4-01 (v1) — Exact low-precision FP4 E2M1 bilinear decompositions

> **Status: `draft` / `review` (not open for competitive submission or bots).**

- **Contract classification:** `mathematical_subproblem`
- **Lifecycle / Activation status:** `draft` / `review`
- **Executable scope:** Exact bilinear decomposition of signed integer domains into pure fixed-set FP4 E2M1 (`{0, ±0.5, ±1, ±1.5, ±2, ±3, ±4, ±6}`, 15 distinct values scaled by 2) with exact integer reconstruction and verified signed partial-accumulator bounds. Tracks **both** `fp4_product_count` and `total_charged_ops` (encoding + reconstruction shifts/adds). Scalar verification lifts directly to arbitrary-K GEMM via `lift_scalar_to_gemm`. Excludes hardware tensor-core latency, shared-exponent MXFP4 block scaling, and Safe Bean runtime lowering.
- **Lean 4.14.0 verifier:** `checkers/lean/RaceToZero/Families/ExactLowPrecArith.lean`
  - `checkExactLowPrec_sound` (axioms: `[propext, Quot.sound]`)
  - `lift_scalar_to_gemm` (axioms: `[propext, Quot.sound]`)
  - `int4xInt4_3prod_verified` (kernel `decide`, zero axioms)
- **Python verifier & reference library:** `checkers/exact_lowprec.py` (pure stdlib)

## Verified Cases (Full Exhaustive Domain Check)

| Case | Domain | Baseline (`prods` / `ops`) | Reference (`prods` / `ops`) | Min Signed Acc Bits | Pairs Verified | Lower Bound | Headroom Status |
|---|---|---:|---:|---:|---:|---:|---|
| `G4-01-1` | `INT4 [-8,7] × INT4 [-8,7]` | `4` / `14` | `3` / `13` | `10` | `256` | `3` (rank+pigeonhole) | `PROVEN_OPTIMAL` |
| `G4-01-2` | `INT4 [-8,7] × INT8 [-128,127]` | `6` / `21` | `5` / `25` | `14` | `4,096` | `3` (pigeonhole) | `HEADROOM_UNKNOWN` |
| `G4-01-3` | `INT8 [-128,127] × INT8 [-128,127]` | `9` / `31` | `6` / `77` | `18` (`17` sym) | `65,536` | `3` (pigeonhole) | `HEADROOM_UNKNOWN` |
| `G4-01-4` | `TERNARY {-1,0,1} × INT8 [-128,127]` | `3` / `10` | `3` / `10` | `11` (`10` sym) | `768` | `3` (pigeonhole: `15²=225<255`) | `PROVEN_OPTIMAL` |

## Key Asymmetric Endpoint & Overhead Findings

- `INT4 × INT4` includes `-8` in **3** exact FP4 products (`hi = a >> 1`, `lo = a & 1`, `sum = hi + lo`, `scales = [2, -1, 2]`, `reconDen = 4`).
- `INT4 × INT8` power-of-2 hybrid Karatsuba `(1, 4, 32)` hits **5** exact FP4 products (all `4,096` pairs incl. `-8, -128`), while scalar `total_charged_ops` rises from `21` to `25`. Exact 4-product FP4 E2M1 remains open (best uniform-k deg1×deg2 interpolation reached `252/256`, missing `[-101, -65, 65, 101]` at `k=9`).
- `INT8 × INT8` 3-way Karatsuba with radix `(1, 29, 37)` (or `(1, 7, 56)`) hits **6** exact FP4 products on all `65,536` pairs incl. `-128`. Asymmetric `-128 × -128 × 4 = 65,536` requires **18-bit** signed accumulation vs **17-bit** for symmetric `[-127, 127]` (`64,516`). Non-power-of-2 reconstruction weights carry `59` shift/add ops (amortized by `1/K` in GEMM). Pure power-of-2 Karatsuba `(1, 4, 32)` misses `[-117, 117]`.
- `TERNARY × INT8` **cannot** be done in 2 pure FP4 E2M1 products (`15² = 225 < 255 ≤ |domB|`).

## Local Verification

```bash
python3 -m checkers.exact_lowprec
python3 -m unittest tests/test_g4_exact_lowprec.py -v
cd checkers/lean && lake env lean RaceToZero/Families/ExactLowPrecArith.lean
```
