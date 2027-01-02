# ML085 (v2) — Tensor-parallel transformer execution (v2)

> **Discover however you want. Submit in Safe Bean. Everyone can verify.**

- **Contract classification:** `scheduling_abstraction`
- **Lifecycle / Headroom status:** `optimal` / `PROVEN_OPTIMAL`
- **Executable scope:** Discrete-event overlapped tensor-parallel AllGather/ReduceScatter and GEMM makespan scheduling across 4, 5, and 6 bidirectional-ring ranks under port_limit=1, compute_slots=1.
- **Headroom note:** All 3 cases formally proved optimal in pure core Lean 4.14.0 (upper = lower = 32). Shipped reference earns 0 pts; archived and excluded from bot search.
- **Verifier theorem:** `RaceToZero.Families.JointCommComputeSchedule.checkCommCompSchedule_sound` (pure core Lean 4.14.0, standard axioms only)
- **Scope disclaimer:** Discrete-event overlapped send/exec makespan metric on a synthetic link topology; does not prove collective numerical bitwise equality or real cluster wall-clock speedup.
- **Lower-bound replay:** `cd checkers/lean && lake build RaceToZero.LowerBoundCerts && python3 check_axioms.py` (shipped reference earns `0` pts; archived and excluded from bot search)

## Frozen Executable Cases

| Case | Executable Shape | Baseline (`Discrete-event schedule makespan (slots)`) | Shipped Reference (`0` pts) | Lower Bound | Headroom Status | Bot Eligible |
|---|---|---:|---:|---:|---|---|
| `ML085-v2-1` | `num_ranks=4, num_chunks=8, port_limit=1, num_edges=8` | `60` | `9` | `9` | `PROVEN_OPTIMAL` | `no` |
| `ML085-v2-2` | `num_ranks=5, num_chunks=10, port_limit=1, num_edges=10` | `95` | `11` | `11` | `PROVEN_OPTIMAL` | `no` |
| `ML085-v2-3` | `num_ranks=6, num_chunks=12, port_limit=1, num_edges=12` | `120` | `12` | `12` | `PROVEN_OPTIMAL` | `no` |
| **Total** | | **`275`** | **`32`** | **`32`** | **`PROVEN_OPTIMAL`** | **`no`** |

## Formally Verified Lower-Bound Theorems

- `ML085-v2-1` (`>= 9`): `RaceToZero.Families.JointCommComputeOptimalCerts.opt_ml085_v2_1`
- `ML085-v2-2` (`>= 11`): `RaceToZero.Families.JointCommComputeOptimalCerts.opt_ml085_v2_2`
- `ML085-v2-3` (`>= 12`): `RaceToZero.Families.JointCommComputeOptimalCerts.opt_ml085_v2_3`

## Local Check & Replay

```bash
python3 -m checkers.bean.sbean check challenges/ML085/v2/reference.sbean
python3 -m checkers.replay --input challenges/ML085/v2/reference.sbean
```
