# ML097 (v1) — Model loading and weight-transfer scheduling

> **Discover however you want. Submit in Safe Bean. Everyone can verify.**

- **Contract classification:** `scheduling_abstraction`
- **Lifecycle / Headroom status:** `open` / `HEADROOM_UNKNOWN`
- **Executable scope:** Overlapped model-weight prefetching from host rank 0 to worker ranks interleaved with sequential layer-forward execution under single-port egress bounds.
- **Headroom note:** Open for algorithmic discovery; neither a tight Lean lower bound nor a strictly better valid candidate has been established yet.
- **Verifier theorem:** `RaceToZero.Families.JointCommComputeSchedule.checkCommCompSchedule_sound` (pure core Lean 4.14.0, standard axioms only)
- **Scope disclaimer:** Discrete-event overlapped send/exec makespan metric on a synthetic link topology; does not prove collective numerical bitwise equality or real cluster wall-clock speedup.

## Frozen Executable Cases

| Case | Executable Shape | Baseline (`Discrete-event schedule makespan (slots)`) | Shipped Reference (`0` pts) | Lower Bound | Headroom Status | Bot Eligible |
|---|---|---:|---:|---:|---|---|
| `ML097-1` | `num_ranks=3, num_chunks=3, port_limit=1, num_edges=4` | `42` | `22` | `Unproved` | `HEADROOM_UNKNOWN` | `yes` |
| `ML097-2` | `num_ranks=4, num_chunks=3, port_limit=1, num_edges=6` | `72` | `32` | `Unproved` | `HEADROOM_UNKNOWN` | `yes` |
| `ML097-3` | `num_ranks=4, num_chunks=4, port_limit=1, num_edges=6` | `108` | `42` | `Unproved` | `HEADROOM_UNKNOWN` | `yes` |
| **Total** | | **`222`** | **`96`** | **`Unproved`** | **`HEADROOM_UNKNOWN`** | **`yes`** |

## Local Check & Replay

```bash
python3 -m checkers.bean.sbean check challenges/ML097/v1/reference.sbean
python3 -m checkers.replay --input challenges/ML097/v1/reference.sbean
```
