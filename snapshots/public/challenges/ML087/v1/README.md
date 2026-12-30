# ML087 (v1) — Sequence and context parallelism

> **Discover however you want. Submit in Safe Bean. Everyone can verify.**

- **Contract classification:** `scheduling_abstraction`
- **Lifecycle / Headroom status:** `open` / `HEADROOM_UNKNOWN`
- **Executable scope:** Overlapped ring context-parallelism scheduling pairing asynchronous KV-chunk ring forwards with causal block-attention compute tasks across 3, 4, and 5 ranks.
- **Headroom note:** Open for algorithmic discovery; neither a tight Lean lower bound nor a strictly better valid candidate has been established yet.
- **Verifier theorem:** `RaceToZero.Families.JointCommComputeSchedule.checkCommCompSchedule_sound` (pure core Lean 4.14.0, standard axioms only)
- **Scope disclaimer:** Discrete-event overlapped send/exec makespan metric on a synthetic link topology; does not prove collective numerical bitwise equality or real cluster wall-clock speedup.

## Frozen Executable Cases

| Case | Executable Shape | Baseline (`Discrete-event schedule makespan (slots)`) | Shipped Reference (`0` pts) | Lower Bound | Headroom Status | Bot Eligible |
|---|---|---:|---:|---:|---|---|
| `ML087-1` | `num_ranks=3, num_chunks=3, port_limit=1, num_edges=6` | `33` | `8` | `Unproved` | `HEADROOM_UNKNOWN` | `yes` |
| `ML087-2` | `num_ranks=4, num_chunks=4, port_limit=1, num_edges=8` | `64` | `10` | `Unproved` | `HEADROOM_UNKNOWN` | `yes` |
| `ML087-3` | `num_ranks=5, num_chunks=5, port_limit=1, num_edges=10` | `100` | `12` | `Unproved` | `HEADROOM_UNKNOWN` | `yes` |
| **Total** | | **`197`** | **`30`** | **`Unproved`** | **`HEADROOM_UNKNOWN`** | **`yes`** |

## Local Check & Replay

```bash
python3 -m checkers.bean.sbean check challenges/ML087/v1/reference.sbean
python3 -m checkers.replay --input challenges/ML087/v1/reference.sbean
```
