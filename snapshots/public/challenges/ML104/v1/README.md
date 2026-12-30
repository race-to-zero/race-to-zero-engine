# ML104 (v1) — Joint 3-factor matrix-chain contraction (2x2x2x2, 3x2x3x2, 3x3x2x3)

> **Discover however you want. Submit in Safe Bean. Everyone can verify.**

- **Contract classification:** `mathematical_subproblem`
- **Lifecycle / Headroom status:** `open` / `HEADROOM_UNKNOWN`
- **Executable scope:** Exact multivariate degree-3 integer polynomial DAG synthesis for 3-factor matrix-chain contraction M = A * B * C: 2x2x2x2 (optimal associative 16 muls -> double-Strassen 14 muls), 3x2x3x2 (optimal associative A(BC)=24 muls -> Hopcroft-Kerr 22 muls), and 3x3x2x3 (optimal associative (AB)C=36 muls -> Hopcroft-Kerr 30 muls). Minimizes exact scalar multiplications (cost_metric=muls) under bounded add/sub, total ops, and scale coefficient caps via checkArithDAGWitness_sound.
- **Headroom note:** Open for algorithmic discovery; neither a tight Lean lower bound nor a strictly better valid candidate has been established yet.
- **Verifier theorem:** `RaceToZero.Families.ArithmeticCircuit.checkArithDAGWitness_sound` (pure core Lean 4.14.0, standard axioms only)
- **Scope disclaimer:** Minimizes exact scalar multiplications (non-linear mul ops) only; additive overhead is capped via max_add_subs and reported separately. Excludes floating-point rounding and GPU kernel latency.

## Frozen Executable Cases

| Case | Executable Shape | Baseline (`Exact scalar multiplications (cost_metric=muls)`) | Shipped Reference (`0` pts) | Lower Bound | Headroom Status | Bot Eligible |
|---|---|---:|---:|---:|---|---|
| `ML104-1` | `num_inputs=12, max_ops=118, max_muls=16, max_add_subs=104, cost_metric=muls, num_outputs=4` | `16` | `14` | `Unproved` | `HEADROOM_UNKNOWN` | `yes` |
| `ML104-2` | `num_inputs=18, max_ops=132, max_muls=24, max_add_subs=110, cost_metric=muls, num_outputs=6` | `24` | `22` | `Unproved` | `HEADROOM_UNKNOWN` | `yes` |
| `ML104-3` | `num_inputs=21, max_ops=267, max_muls=36, max_add_subs=237, cost_metric=muls, num_outputs=9` | `36` | `30` | `Unproved` | `HEADROOM_UNKNOWN` | `yes` |
| **Total** | | **`76`** | **`66`** | **`Unproved`** | **`HEADROOM_UNKNOWN`** | **`yes`** |

## Local Check & Replay

```bash
python3 -m checkers.bean.sbean check challenges/ML104/v1/reference.sbean
python3 -m checkers.replay --input challenges/ML104/v1/reference.sbean
```
