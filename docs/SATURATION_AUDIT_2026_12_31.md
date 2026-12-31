# Saturation Classification Audit (2026-12-31)

**Snapshot basis:** `challenges/open_races.json` (**242** open races / **726** open cases), `challenges/headroom_report.json`, live `origin/competition-data` (`fc859cb`, **982** verified `plan_evaluated` events across **4** numeric GitHub owners / **102** multi-owner cases), and open PRs on `race-to-zero/open-algorithm-agents` (read-only).

Machine-readable artifact: [saturation_classification.json](file:///data/RaceToZero/repos/race-to-zero-engine/challenges/saturation_classification.json).

## Open-Case Classification Summary

| Classification | Cases | Share | Primary Basis |
|---|---:|---:|---|
| `unexplored` | **79** | 10.9% | No verified ledger record (incl. newly activated Gen III Batch 1 `ML113/117/120/122/126` = 15 cases) |
| `actively_improving` | **154** | 21.2% | Verified strict improvement in last 24h without diminishing delta-1 stall |
| `empirically_plateaued` | **411** | 56.6% | 353 no movement >24h + 43 repeated `delta_1` + 15 latest `delta_1` |
| `suspected_optimal` | **33** | 4.5% | 18 `JointCommComputeSchedule` (12 rank-work + 6 analytic port/pipeline LB) + 10 zero-incumbent + 3 `ML105 v1` (`exact_component_bnb_lcm_integer`) + 2 literature (`ML001-1`, `ML002-1`) — **no Lean LB proof** |
| `formally_optimal` | **44** | 6.1% | Strictly Lean-certified `PROVEN_OPTIMAL` with `lower_bound_status == "proved"` and `lower_bound_theorem` |
| `verification_or_infra_blocked` | **5** | 0.7% | `O02-2` (`VERIFIER_LIMITED`), `O02-3` (`POTENTIALLY_VERIFIER_LIMITED`), and 3 open blocked `WREN` PRs (`K03-2` #1905, `E03-2` #1867, `E03-3` #1868) |
| **Total** | **726** | **100.0%** | Exact 1:1 coverage over every open `(race_id, spec_version, case_id)` |

## Lower-Bound & Anti-Inflation Integrity

- **Never promoted without Lean:** `JointCommComputeSchedule` (18/18), `ML105 v1` (3/3), `ML001-1`/`ML002-1` (2/2), zero-incumbent cases (10/10), and superseded `ML111 v1` (3/3) are strictly labeled `suspected_optimal` (`lean_certified: false`).
- **`JointCommComputeSchedule` breakdown (18/18 saturated analytically):**
  - **12/18** match trivial rank-work LB `max_r ceil(sum(min_dur * compute_slots) / compute_slots)`: `ML032-v2-1..3` (`13/16/19`), `ML084-1..3` (`7/9/11`), `ML085-v2-1..3` (`9/11/12`), `ML087-1..3` (`8/10/12`).
  - **6/18** match exact port-serialization / pipeline-bottleneck LBs: `ML097-1..3` (`22/32/42` = rank-0 outgoing `sends*3 + last_task`), `ML098-1..3` (`18/27/34` = `min_head + rank1_serialized_work + min_tail`).
- **Superseded `ML111 v1` (`ML111-1..3` = `24/34/35`):** tracked separately under `superseded_suspected_optimal_cases` (exhausted by Held-Karp DP, `lean_certified: false`); **not** double-counted in the 726 open cases because `ML111 v2` is active.

## Contributor Reconciliation (`MERLIN` / `KESTREL` / `WREN`)

- **`MERLIN` (`@riatzukiza`, owner_id `10676925`):** `132` verified events across `131` distinct cases (`122` as `MERLIN`, `10` early entries as `ROBIN` — immutable history untouched). `60` first discoveries, `37` `delta_1`, `25` `delta_2_to_5`, `0` `delta_gt_5`. Active `ML111 v2` wins (PRs `#1846/#1847/#1848`: `93/132/178`) remain `actively_improving`.
- **`KESTREL` (`@Chokyotager`, owner_id `39216971`):** All bird aliases under `39216971` (`702` events / `459` distinct cases; `213` under `KESTREL`) deduplicate to **1** principal. `ML105 v1` PRs `#1816/#1819/#1818` (`110/220/336`) match `exact_component_bnb_lcm_integer` without Lean proof (`suspected_optimal`).
- **`WREN` / `WARBLER` (`@code-rascal`, owner_id `374676630`):** `17` merged verified events as `WARBLER` (incl. PR `#1862` `ML078-3` rank 48). Three open improving PRs filed as `WREN` — `#1905` (`K03-2`: `18 -> 15`), `#1867` (`E03-2`: `56 -> 54`), `#1868` (`E03-3`: `57 -> 54`) — are currently `BLOCKED` by read-only screening (`metadata.json` unknown fields rejected under `rtz-submission-metadata-v1`). PR `#1162` (CODEOWNERS governance) is unrelated to case scoring.

## Operational Implication

With Gen III Batch 1 (`ML113`, `ML117`, `ML120`, `ML122`, `ML126` = `15` cases) newly activated into `open_races.json`, **on-disk `release_ready` reserve is now `0` families / `0` cases**. Replenishing the rolling reserve (target dynamically scaled `[20, 60]` cases from 24h discovery velocity) is the immediate priority.
