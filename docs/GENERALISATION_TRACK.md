# Generalisable Algorithm Discovery Track (`GEN01`–`GEN05`)

The Generalisation Track (`rtz-gen-algo-v1`) evaluates **bounded, declarative, parameterised algorithm specifications** across unseen problem instances — rather than hand-tuning a single fixed circuit or schedule.

> **Status:** `staged_preview` (`counts_toward_open_instance_races: false`). These tracks do **not** inflate open competitive instance race counts.
>
> **Policy:** `autonomous_production_optimiser_promotion: "disabled_by_policy"`. Discovered generators never self-promote into production.
>
> **Proof boundary:** `proof_scope: "empirical_sampled_generalisation"`. Every *generated instance solution* is checked against exact mathematical semantics, while cross-instance ranking over a finite partition is strictly **empirical**, never a universal proof.

---

## 1. Safe Declarative Format (`rtz-gen-algo-v1`)

Submissions are pure-data `.obean` v1 (or `.sbean` v2) envelopes with `#@kind gen_algo` and `#@capabilities generate_solution`:

```text
#@obean version=1
#@kind gen_algo
#@schema rtz-gen-algo-v1
#@track GEN01
#@name my_matrix_chain_policy_v1
#@parent none
#@capabilities generate_solution
{
  "schema_version": "rtz-gen-algo-v1",
  "track_id": "GEN01",
  "algorithm_id": "my_matrix_chain_policy_v1",
  "description": "Bounded-band DP matrix-chain optimiser.",
  "strategy": {
    "kind": "memo_dp",
    "tie_break": "balanced",
    "band_width": 4
  }
}
```

Security and termination guarantees enforced by `checkers/generalisation.py`:
- **Pure Python stdlib** positive allowlist interpreter — zero `eval`, `exec`, `import`, filesystem, network, host hooks, or contributor code execution.
- Optional arithmetic priority expressions (`score_expr`) use a strict AST allowlist (`+`, `-`, `*`, `/`, `**`, unary `+/-`, track-specific scalar feature variables, and 8 clamped math helpers with static arity checks).
- Hard structural limits: `<= 16 KiB`, `<= 256` lines, JSON depth `<= 10`, duplicate keys and `NaN`/`Infinity` rejected, UTF-8 BOM/NUL/CRLF rejected.
- Hard runtime execution ceilings: `max_steps` (`250,000`), `max_memory_items` (`65,536`), and `max_output_bytes` (`262,144`), failing closed with `BudgetExceededError`.

---

## 2. Five Initial Tracks (`challenges/generalisation/tracks.json`)

| Track | Problem Family | Strategy Kinds | Exact Per-Instance Verifier | Work Metric | `gen_op_weight` |
|---|---|---|---|---|---:|
| `GEN01` | Matrix-chain / tensor contraction | `left_to_right`, `right_to_left`, `greedy_min_dim`, `greedy_min_cost`, `memo_dp`, `recursive_split` | Exact contiguous binary split tree replay | Exact scalar multiplications | `1.00` |
| `GEN02` | Memory-aware DAG scheduler | `topo_naive`, `priority_lru`, `weighted_priority`, `critical_path` | Full SRAM-bounded HBM IO & remat simulator | Exact HBM IO + remat bytes | `0.05` |
| `GEN03` | Sparse GEMV CSE circuit generator | `naive_row_by_row`, `cse_greedy`, `cse_beam`, `cse_grouped` | Exact symbolic linearity over $\mathbb{Z}^n$ | Exact add/sub/neg op count | `0.01` |
| `GEN04` | Causal/windowed attention tiling | `fixed_tile`, `adaptive_max_tile`, `diagonal_split`, `dp_q_partition` | Exact non-overlapping active-mask coverage + SRAM check | Exact HBM IO + wasted mask cells | `0.10` |
| `GEN05` | Comparator network (Top-k / sorting) | `bubble_full`, `selection_topk`, `odd_even_merge`, `bitonic_topk`, `pairwise_tournament`, `insertion_topk` | Bit-sliced exhaustive $2^w$ zero-one principle proof | Exact comparator count | `0.01` |

Starter baseline and reference descriptors live in `challenges/generalisation/references/`. References intentionally leave genuine headroom for stronger declarative strategies.

---

## 3. Three Evaluation Partitions & Commit-Reveal Protocol

1. **`public_dev`** (seed `rtz-gen-public-dev-v1`, 6 instances): visible development partition for local iteration.
2. **`frozen_validation`** (seed `rtz-gen-frozen-val-v1`, 8 instances): repeatable comparison partition across contributors.
3. **`fresh_confirmation`** (commit-reveal required, 8 instances): genuinely unseen confirmation partition.

### Commit-Reveal Flow (`tools/generalisation_eval.py`)

1. **Candidate precommitment:** contributor freezes `candidate_sha256` with a nonce (`12..128` chars), `target_round_id`, `track_id`, `generator_version`, and UTC timestamp via `create_precommitment(...)`, producing `precommitment_sha256`.
2. **Seed commitment:** evaluation authority commits `seed_commitment_sha256` over the secret round seed via `create_seed_commitment(...)` (rejecting collisions with `public_dev` or `frozen_validation`).
3. **Seed reveal & evaluation:** `evaluate_partition(..., partition="fresh_confirmation", ...)` verifies:
   - exact `candidate_sha256` match (rejects post-reveal candidate edits),
   - exact `precommitment_sha256` integrity,
   - matching `track_id`, `generator_version`, and `target_round_id` (prevents cross-track/round replay),
   - exact `seed_commitment_sha256` match (rejects wrong revealed seed),
   - strict UTC ordering `revealed_at_utc > committed_at_utc`,
   - domain separation from `public_dev` and `frozen_validation` seeds.

---

## 4. Anti-Memorisation Rules

Every submission must pass both static and partition-level anti-memorisation checks:
- **No lookup keys:** keys matching `instance`, `instance_id`, `seed`, `hash`, `sha256`, `digest`, `lookup`, `table`, `cache`, `answers`, `solutions`, `precomputed`, `override`, `mapping`, `by_id`, `by_seed`, `by_hash`, `by_case`, `per_instance`, `hardcoded`, `lut`, or `rom` are rejected.
- **No indexed/digest keys:** integer-indexed keys (`"0"`, `"1"`), hex-digest-like keys (`>= 12` hex chars), and instance-ID prefixes (`GEN01-`, `case_`, `inst_`, `seed_`) are rejected.
- **Bounded constants:** max `32` list elements, max `128` string chars, max `16` dict keys per object, and max `48` total scalar leaf values.
- **Description-length bound:** `descriptor_bytes` of the canonical `strategy` JSON must be **strictly smaller** than the canonical JSON byte size of the evaluated partition's instance set.

---

## 5. Cost Accounting & Empirical vs Universal Proof Boundary

Each evaluation report records both solution work and generator compute:
- `eval_cost`: exact verified instance work metric (e.g. scalar multiplications, HBM IO bytes, add/sub/neg ops, comparator count).
- `gen_ops`: deterministic operation count charged inside the bounded declarative interpreter (independent of hardware wall-clock timing).
- `combined_score = total_eval_cost + gen_op_weight * total_gen_ops`.
- Aggregate metrics: `mean_cost`, `median_cost`, `worst_case_cost`, `ratio_vs_reference`, `mean_instance_ratio`, `worst_instance_ratio`, `total_gen_ops`, and `total_eval_cost`.

> **Empirical vs universal:** Even though every individual `GEN03` circuit is symbolically exact over $\mathbb{Z}^n$ and every `GEN05` network is exhaustively checked over all $2^w$ binary inputs, passing 6–8 sampled instances only supports **`empirical_sampled_generalisation`**. Claiming a universal algorithm theorem requires an independent parametric Lean proof (Level C).

---

## 6. RSI@home Readiness & Lineage Integration

- `rtz-gen-algo-v1` keeps the same `#@obean` header conventions and SHA-256 content addressing used by `tools/optimiser_lineage.py` (immutable `#@parent` IDs/digests, zero circular lineage, non-monetary attribution).
- All execution is pure CPU stdlib, deterministic, and isolated behind explicit step/memory/output ceilings — ready for future bounded local RSI@home experiments once separate operator safety gates are approved.
- Production self-promotion remains strictly off (`autonomous_production_optimiser_promotion: "disabled_by_policy"`).

## 7. Quick CLI Check

```bash
python3 tools/generalisation_eval.py --list-tracks
python3 tools/generalisation_eval.py --evaluate-all-starters
python3 -m unittest tests.test_generalisation_track -v
```
