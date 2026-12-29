# XLR8 Pilot #1 (`XLR8-AT04` · Dynamic Attention-Mask Tile Compiler)

> **INTERNAL RESEARCH PILOT ONLY (`internal_only: true`, `activation_status: "research_backlog_draft"`).**
> Do **not** merge into `challenges/open_races.json` or publish to `snapshots/public/**`.

## Contract Summary

- **Checker family:** `DynamicMaskCover` (`checkers/lean/RaceToZero/Families/DynamicMaskCover.lean`, `checkers/families/dynamic_mask_cover.py`)
- **Safe Bean v2 block:** `dyn_mask_cover`
- **Contract classification:** `scheduling_abstraction` (`scope: "tile_plan_only"`, `proves_fp_kernel_correctness: false`)
- **Compact metadata only:** `spec_data` carries only `num_q`, `num_k`, `doc_ids_q`, `doc_ids_k`, `causal`, `window_radius`, `global_k`, `allowed_tiles`, `build_cost_per_tile`, `meta_read_cost`, `partial_pred_overhead`, `max_tiles`, `max_cost`. No pre-expanded dense mask is stored or trusted.
- **Exact dense predicate recomputed in Lean 4.14.0:**
  ```text
  maskPred(q, k) := q < num_q ∧ k < num_k ∧ doc_ids_q[q] = doc_ids_k[k]
                    ∧ (¬causal ∨ k ≤ q)
                    ∧ (|q - k| ≤ window_radius ∨ k ∈ global_k)
  ```
- **Honest cost model:**
  ```text
  total_cost = sum(h * w)
             + (build_cost_per_tile + meta_read_cost) * num_tiles
             + partial_pred_overhead * num_partial_tiles
  ```
- **Soundness theorem:** `RaceToZero.Families.DynamicMaskCover.checkDynamicMaskCover_sound` proves zero cross-document/mask leakage, pairwise rectangle disjointness, exact multiplicity-1 coverage of every active `(q, k)`, allowed tile shapes, and exact `tileCost`.

## Pilot Cases

| Case | Split | Grid | Structure |
|---|---|---|---|
| `AT04-1` | `public` | `16 × 16` | Packed docs (`10 + 6`), causal, local window `6`, global sinks `[0, 10]` |
| `AT04-2` | `public` | `32 × 32` | Packed docs (`12 + 11 + 9`), causal, moving window `8`, global sinks `[0, 1, 12, 23]` |
| `AT04-3` | `held_out` | `40 × 40` | Uneven docs (`14 + empty 2 + 9 + 15` vs `14 + 11 + 15`, empty query rows `14, 15`), causal, window `10`, global sinks `[0, 14, 25, 26]` |

## Replay

Use the internal pilot registry explicitly (`open_races_path="challenges/xlr8/pilots/AT04/pilot_registry.json"`). Default production intake (`open_races_path=None`) fails closed.
