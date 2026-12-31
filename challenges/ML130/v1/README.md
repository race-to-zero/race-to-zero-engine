# ML130 (v1) -- DiT timestep feature-reuse and invariant conditioning DAG

> **Discover however you want. Submit in Safe Bean. Everyone can verify.**

- **Contract classification:** `scheduling_abstraction`
- **Status:** `review` / `draft` (staged for maintainer review; NOT yet in `open_races.json`)
- **Requires backward:** `false`
- **Executable scope:** Discrete weighted-SRAM inference scheduling abstraction for multi-step Diffusion Transformer (DiT) denoising DAGs (T=3,4,5 timesteps; B=3 blocks; 24, 29, and 34 nodes; SRAM cap=15,16,16). Models invariant text cross-attention K/V branches (size 3, recompute cost 4) reused across ALL denoising steps, compact per-step AdaLN modulation tensors (size 1, recompute cost 1), full-latent DiT blocks (size 4, recompute cost 6), and cross-step summary skip features (size 2, recompute cost 2). Exact feature reuse only (zero approximation); requires_backward=false -- does not cover approximate Taylor/DeepCache error thresholds, backward training gradients, or GPU kernel latency.
- **Verifier theorem:** `RaceToZero.Families.FusionRematDAG.checkFusionRematDAG_sound` (pure core Lean 4.14.0, standard axioms only)
- **Equivalence audit:** Keyword and topology audit against all 242 open races (including all 23 FusionRematDAG races): zero prior diffusion or DiT races exist. Distinct from ML056 (single-pass multi-layer transformer), ML058 (uniform checkpointing), and ML086 (pipeline-parallel schedule): ML130 couples T-step sequential denoising with invariant cross-step conditioning fan-out and heterogeneous latent/cond_kv/adaln/summary sizes.
- **Scope disclaimer:** Discrete symbolic SRAM capacity, dependency residency, and weighted IO/recompute cost model for exact inference reuse only; does not cover approximate caching error bounds, training backward passes, or wall-clock latency.

## Frozen Executable Cases

| Case | Executable Shape | Baseline (`Weighted HBM IO + rematerialization cost`) | Shipped Reference (`0` pts) | Lower Bound | Headroom Status |
|---|---|---:|---:|---:|---|
| `ML130-1` | `num_nodes=24, capacity=15, allow_recompute=true` | `296` | `126` | `Unproved` | `HEADROOM_UNKNOWN` |
| `ML130-2` | `num_nodes=29, capacity=16, allow_recompute=true` | `382` | `152` | `Unproved` | `HEADROOM_UNKNOWN` |
| `ML130-3` | `num_nodes=34, capacity=16, allow_recompute=true` | `468` | `178` | `Unproved` | `HEADROOM_UNKNOWN` |
| **Total** | | **`1146`** | **`456`** | **`Unproved`** | **`HEADROOM_UNKNOWN`** |

## Local Check & Replay

```bash
python3 -m checkers.bean.sbean check challenges/ML130/v1/reference.sbean
python3 -m checkers.replay --input challenges/ML130/v1/reference.sbean
```
