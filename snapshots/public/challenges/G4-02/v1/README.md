# G4-02 (v1) — Exact rational unbiased gradient estimators

> **Status:** `review` / `draft` (Generation IV Wave 1 Workstream C — not yet active in `open_races.json`).

- **Contract classification:** `mathematical_subproblem`
- **Lifecycle / Activation / Headroom status:** `draft` / `review` / `HEADROOM_UNKNOWN`
- **Executable scope:** Finite discrete exact rational model verified via `fractions.Fraction` (`checkers/unbiased_estimator.py`) and pure core Lean 4.14.0 (`RaceToZero.Families.UnbiasedEstimator`). **Local exact unbiasedness and finite trace variance bounds do NOT prove floating-point rounding accuracy, Monte Carlo concentration, or end-to-end training convergence.**
- **Verifier theorem:** `RaceToZero.Families.UnbiasedEstimator.checkUnbiasedEstimator_sound` (pure core Lean 4.14.0; standard axioms `[propext, Quot.sound]` only).
- **Cost metric (minimize):** Charged expected work `sum_j p_j * (selCost_j + probOverhead + readCost_j)` (exact rational units). Uncharged oracles, negative cost credits, and hidden inactive-coordinate reads are rejected.

## Frozen Draft Cases

| Case | Mode | Baseline (full deterministic) | Shipped Reference (`0` pts) | Variance Bound `epsSq` | Reference Exact Variance |
|---|---|---:|---:|---:|---:|
| `G4-02-1` | Stratified WOR (`N=4, k=2`) | `40` | `24` | `6` | `5` (vs uniform `371/3`) |
| `G4-02-2` | Control-variate residual (`n=4, k=1`) | `40` | `16` | `2` | `2` (vs pure HT `249`) |
| `G4-02-3` | Stratified WOR (`N=6, k=3`) | `60` | `37` | `12` | `12` |

## Local Verification

```bash
cd checkers/lean && lake env lean RaceToZero/Families/UnbiasedEstimator.lean
python3 -m unittest tests/test_g4_unbiased_estimator.py -v
```
