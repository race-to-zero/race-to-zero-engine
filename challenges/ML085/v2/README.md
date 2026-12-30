# ML085 (v2) — Tensor-parallel transformer execution (v2)

> **Discover however you want. Submit in Safe Bean. Everyone can verify.**

- **Contract classification:** `scheduling_abstraction`
- **Lifecycle / Headroom status:** `open` / `HEADROOM_UNKNOWN`
- **Executable scope:** Discrete-event overlapped tensor-parallel AllGather/ReduceScatter and GEMM makespan scheduling across 4, 5, and 6 bidirectional-ring ranks under port_limit=1, compute_slots=1.
- **Headroom note:** Open for algorithmic discovery; neither a tight Lean lower bound nor a strictly better valid candidate has been established yet.
- **Verifier theorem:** `RaceToZero.Families.JointCommComputeSchedule.checkCommCompSchedule_sound` (pure core Lean 4.14.0, standard axioms only)
- **Scope disclaimer:** Discrete-event overlapped send/exec makespan metric on a synthetic link topology; does not prove collective numerical bitwise equality or real cluster wall-clock speedup.

## Frozen Executable Cases

| Case | Executable Shape | Baseline (`Discrete-event schedule makespan (slots)`) | Shipped Reference (`0` pts) | Lower Bound | Headroom Status | Bot Eligible |
|---|---|---:|---:|---:|---|---|
| `ML085-v2-1` | `num_ranks=4, num_chunks=8, port_limit=1, num_edges=8` | `60` | `9` | `Unproved` | `HEADROOM_UNKNOWN` | `yes` |
| `ML085-v2-2` | `num_ranks=5, num_chunks=10, port_limit=1, num_edges=10` | `95` | `11` | `Unproved` | `HEADROOM_UNKNOWN` | `yes` |
| `ML085-v2-3` | `num_ranks=6, num_chunks=12, port_limit=1, num_edges=12` | `120` | `12` | `Unproved` | `HEADROOM_UNKNOWN` | `yes` |
| **Total** | | **`275`** | **`32`** | **`Unproved`** | **`HEADROOM_UNKNOWN`** | **`yes`** |

## Local Check & Replay

```bash
python3 -m checkers.bean.sbean check challenges/ML085/v2/reference.sbean
python3 -m checkers.replay --input challenges/ML085/v2/reference.sbean
```
