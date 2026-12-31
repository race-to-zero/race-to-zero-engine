# ML097 (v1) — Model loading and weight-transfer scheduling

> **Discover however you want. Submit in Safe Bean. Everyone can verify.**

- **Contract classification:** `scheduling_abstraction`
- **Lifecycle / Headroom status:** `optimal` / `PROVEN_OPTIMAL`
- **Executable scope:** Overlapped model-weight prefetching from host rank 0 to worker ranks interleaved with sequential layer-forward execution under single-port egress bounds.
- **Headroom note:** All 3 cases formally proved optimal in pure core Lean 4.14.0 (upper = lower = 96). Shipped reference earns 0 pts; archived and excluded from bot search.
- **Verifier theorem:** `RaceToZero.Families.JointCommComputeSchedule.checkCommCompSchedule_sound` (pure core Lean 4.14.0, standard axioms only)
- **Scope disclaimer:** Discrete-event overlapped send/exec makespan metric on a synthetic link topology; does not prove collective numerical bitwise equality or real cluster wall-clock speedup.
- **Lower-bound replay:** `cd checkers/lean && lake build RaceToZero.LowerBoundCerts && python3 check_axioms.py` (shipped reference earns `0` pts; archived and excluded from bot search)

## Frozen Executable Cases

| Case | Executable Shape | Baseline (`Discrete-event schedule makespan (slots)`) | Shipped Reference (`0` pts) | Lower Bound | Headroom Status | Bot Eligible |
|---|---|---:|---:|---:|---|---|
| `ML097-1` | `num_ranks=3, num_chunks=3, port_limit=1, num_edges=4` | `42` | `22` | `22` | `PROVEN_OPTIMAL` | `no` |
| `ML097-2` | `num_ranks=4, num_chunks=3, port_limit=1, num_edges=6` | `72` | `32` | `32` | `PROVEN_OPTIMAL` | `no` |
| `ML097-3` | `num_ranks=4, num_chunks=4, port_limit=1, num_edges=6` | `108` | `42` | `42` | `PROVEN_OPTIMAL` | `no` |
| **Total** | | **`222`** | **`96`** | **`96`** | **`PROVEN_OPTIMAL`** | **`no`** |

## Formally Verified Lower-Bound Theorems

- `ML097-1` (`>= 22`): `RaceToZero.Families.JointCommComputeOptimalCerts.opt_ml097_1`
- `ML097-2` (`>= 32`): `RaceToZero.Families.JointCommComputeOptimalCerts.opt_ml097_2`
- `ML097-3` (`>= 42`): `RaceToZero.Families.JointCommComputeOptimalCerts.opt_ml097_3`

## Local Check & Replay

```bash
python3 -m checkers.bean.sbean check challenges/ML097/v1/reference.sbean
python3 -m checkers.replay --input challenges/ML097/v1/reference.sbean
```
