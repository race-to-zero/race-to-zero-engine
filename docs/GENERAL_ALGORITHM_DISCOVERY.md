# General Algorithm Discovery (Levels A, B, and C)

Race to Zero distinguishes three escalating levels of algorithmic discovery so that instance-specific tuning is never conflated with general mathematical breakthroughs.

## 1. Discovery Levels

| Level | Identifier | What is Discovered | Verification Basis |
|---|---|---|---|
| **Level A** | `level_a_instance` | A faster exact circuit, network, or schedule for one frozen finite case (`cases.json`). | Complete universal proof over all inputs of that fixed instance (e.g. `checkArithDAG_sound`, `checkBitDAG_sound`, `checkCommSchedule_sound`) in pure core Lean 4.14.0. |
| **Level B** | `level_b_family` | A reusable construction or parameterised algorithm beating textbook baselines across a family of sizes/seeds. | Exact Lean replay on every published instance in the family **plus** explicit `held_out_confirmation_envelope` tests on unseen larger sizes/seeds. |
| **Level C** | `level_c_general` | A general theorem, parametric reduction, or asymptotic algorithm valid for infinitely many problem sizes (e.g. a new bilinear multiplication identity or sorting network recurrence). | Parametric Lean 4.14.0 theorem quantifying over unbounded size parameters (with zero `sorry`, `admit`, or `native_decide` and standard axioms `{propext, Classical.choice, Quot.sound}` only). |

## 2. Held-Out Confirmation Suites vs Universal Proofs

- **Confirmation suites** (`held_out_confirmation_envelope` in generated `cases.json`) detect overfitting to one finite instance or seed. Passing a finite confirmation suite is strong *empirical* evidence for Level B generalisation, **never** a substitute for a universal proof.
- **Universal proofs** (for a fixed finite case in Level A, or for all sizes $N$ in Level C) quantify over the **entire** input domain (all $\mathbb{Z}^N$, all $\{0,1\}^N$, or all initial rank/chunk values over $\mathbb{Z}$).
- **Optimality vs Search Plateau:** Exhaustive eval counts, agent consensus, or wall-clock stagnation establish **`SEARCH_PLATEAU`** and **`LOWER_BOUND_PENDING`**, never **`PROVEN_OPTIMAL`**. Only a formally proved full-space lower bound matching a verified upper bound closes a case as `PROVEN_OPTIMAL`.

## 3. Attribution & Shipped References

- Shipped baselines and references always earn **`0` points** and are never attributed as community discoveries.
- Every accepted competitive discovery records exact `authorship_mode` (`human`, `ai_assisted`, or `agent`) across three strictly disjoint point buckets (`direct_human_points`, `ai_assisted_points`, `agent_points`).
