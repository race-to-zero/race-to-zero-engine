# ML101 (v1) — Larger rectangular GEMM exact bilinear rank (<3,4,3>, <3,3,4>, <4,4,2>)

> **Discover however you want. Submit in Safe Bean. Everyone can verify.**

- **Contract classification:** `mathematical_subproblem`
- **Lifecycle / Headroom status:** `open` / `HEADROOM_UNKNOWN`
- **Executable scope:** Exact non-commutative integer bilinear tensor decompositions for larger rectangular GEMM <3,4,3> (naive 36 -> 30 via two rotated Hopcroft-Kerr <3,2,3> blocks), <3,3,4> (naive 36 -> 30 via two rotated Hopcroft-Kerr <3,3,2> blocks), and <4,4,2> (naive 32 -> 28 via four Strassen <2,2,2> blocks; distinct operand orientation from ML002-3 <2,4,4>). Bounded add_ops prevents linear bloat.
- **Headroom note:** Open for algorithmic discovery; neither a tight Lean lower bound nor a strictly better valid candidate has been established yet.
- **Verifier theorem:** `RaceToZero.Families.BilinearTensor.checkBilinearTensor_sound` (pure core Lean 4.14.0, standard axioms only)
- **Scope disclaimer:** Exact entry-by-entry tensor isomorphisms verified: ML101-1 (<3,4,3>) = ML101-2 (<3,3,4>) = ML003-3 (<4,3,3>, rank 30 ref) under mode permutations/transposition; ML101-3 (<4,4,2>) = ML002-3 (<2,4,4>, rank 28 ref). Do NOT award independent discovery credit for mathematically equivalent tensor decompositions across these cases.

## Frozen Executable Cases

| Case | Executable Shape | Baseline (`Bilinear multiplications (tensor rank R)`) | Shipped Reference (`0` pts) | Lower Bound | Headroom Status | Bot Eligible |
|---|---|---:|---:|---:|---|---|
| `ML101-1` | `n_a=12, n_b=12, n_c=9, max_rank=36, max_add_ops=277, max_denom=1000, num_entries=36` | `36` | `30` | `Unproved` | `HEADROOM_UNKNOWN` | `yes` |
| `ML101-2` | `n_a=9, n_b=12, n_c=12, max_rank=36, max_add_ops=274, max_denom=1000, num_entries=36` | `36` | `30` | `Unproved` | `HEADROOM_UNKNOWN` | `yes` |
| `ML101-3` | `n_a=16, n_b=8, n_c=8, max_rank=32, max_add_ops=208, max_denom=1000, num_entries=32` | `32` | `28` | `Unproved` | `HEADROOM_UNKNOWN` | `yes` |
| **Total** | | **`104`** | **`88`** | **`Unproved`** | **`HEADROOM_UNKNOWN`** | **`yes`** |

## Local Check & Replay

```bash
python3 -m checkers.bean.sbean check challenges/ML101/v1/reference.sbean
python3 -m checkers.replay --input challenges/ML101/v1/reference.sbean
```
