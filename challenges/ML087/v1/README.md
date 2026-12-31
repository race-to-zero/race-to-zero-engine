# ML087 (v1) — Sequence and context parallelism

> **Discover however you want. Submit in Safe Bean. Everyone can verify.**

- **Contract classification:** `scheduling_abstraction`
- **Lifecycle / Headroom status:** `optimal` / `PROVEN_OPTIMAL`
- **Executable scope:** Overlapped ring context-parallelism scheduling pairing asynchronous KV-chunk ring forwards with causal block-attention compute tasks across 3, 4, and 5 ranks.
- **Headroom note:** All 3 cases formally proved optimal in pure core Lean 4.14.0 (upper = lower = 30). Shipped reference earns 0 pts; archived and excluded from bot search.
- **Verifier theorem:** `RaceToZero.Families.JointCommComputeSchedule.checkCommCompSchedule_sound` (pure core Lean 4.14.0, standard axioms only)
- **Scope disclaimer:** Discrete-event overlapped send/exec makespan metric on a synthetic link topology; does not prove collective numerical bitwise equality or real cluster wall-clock speedup.
- **Lower-bound replay:** `cd checkers/lean && lake build RaceToZero.LowerBoundCerts && python3 check_axioms.py` (shipped reference earns `0` pts; archived and excluded from bot search)

## Frozen Executable Cases

| Case | Executable Shape | Baseline (`Discrete-event schedule makespan (slots)`) | Shipped Reference (`0` pts) | Lower Bound | Headroom Status | Bot Eligible |
|---|---|---:|---:|---:|---|---|
| `ML087-1` | `num_ranks=3, num_chunks=3, port_limit=1, num_edges=6` | `33` | `8` | `8` | `PROVEN_OPTIMAL` | `no` |
| `ML087-2` | `num_ranks=4, num_chunks=4, port_limit=1, num_edges=8` | `64` | `10` | `10` | `PROVEN_OPTIMAL` | `no` |
| `ML087-3` | `num_ranks=5, num_chunks=5, port_limit=1, num_edges=10` | `100` | `12` | `12` | `PROVEN_OPTIMAL` | `no` |
| **Total** | | **`197`** | **`30`** | **`30`** | **`PROVEN_OPTIMAL`** | **`no`** |

## Formally Verified Lower-Bound Theorems

- `ML087-1` (`>= 8`): `RaceToZero.Families.JointCommComputeOptimalCerts.opt_ml087_1`
- `ML087-2` (`>= 10`): `RaceToZero.Families.JointCommComputeOptimalCerts.opt_ml087_2`
- `ML087-3` (`>= 12`): `RaceToZero.Families.JointCommComputeOptimalCerts.opt_ml087_3`

## Local Check & Replay

```bash
python3 -m checkers.bean.sbean check challenges/ML087/v1/reference.sbean
python3 -m checkers.replay --input challenges/ML087/v1/reference.sbean
```
