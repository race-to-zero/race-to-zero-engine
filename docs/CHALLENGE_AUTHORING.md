# Challenge Authoring Guide

> **Speed up every computer on the planet.**

All 144 families (100 machine learning, 44 general computing; 433 cases across 20 collections) in `challenges/registry/problems.json` start as **drafts** with `publication: "draft"`, `record_enabled: false`, and `dispatch_enabled: false`. Note that the `"Sequences and routing"` collection spans both domains (`S04`, `S05` in Machine learning; `S01`, `S02`, `S03`, `S06` in General computing). Never activate a race by flipping a draft flag alone.

Promoting a draft family into a versioned competitive race requires every component below to be implemented, tested, and reviewed by two independent maintainers.

## 1. Deduplicate and scope the family

Before writing a specification:

- Check `challenges/registry/problems.json` so the task does not duplicate an existing family.
- Define a family by its **mathematical output, allowed inputs, accuracy contract, and optimisation objective**. Merge size, layout, and hardware variants as cases inside the same family.
- Assign a clear race type:
  - **Proved work race** (eligible for records and 100 pilot points when a formally proved strict reduction exists on the frozen work metric).
  - **Timing-only race** (for example, `M01` streaming GEMV and `E08` exponential moving average of weights, which both have `proposed_work_unit: null` in `problems.json`): reports matched GPU timings only and awards no record.
  - **Approximate race**: must live under a **separate version** with a proved error bound. Never mix approximate and exact contracts.
- Never present a forward-only kernel or tutorial as a training speedup.

## 2. Freeze the specification and schema

For each approved race version (`<race_id>` + integer `spec_version`):

1. **Task generator and fixed inputs:** use deterministic synthetic inputs with pinned seeds. Freeze shapes, layouts, precision (e.g., BF16), dropout, memory caps, workspace limits, launch budgets, and cache policy.
2. **Required outputs and gradients:** declare every required output tensor and gradient (e.g., `dQ`, `dK`, `dV` for A01 causal SDPA training; `dX`, `dW` for M02 training GEMM).
3. **One declared work metric:** define a single integer cost unit computed on the canonical plan (including padding, recomputation, conversions, and any scored helper work). Explicitly list excluded operations and enforce caps on unscored work so cost cannot simply shift off the books.
4. **Numerical and rounding contract:** state allowed reduction orders, error tolerances, and zero/near-zero/subnormal behavior. Do not infer floating-point equivalence from a real-arithmetic proof.
5. **Bounded JSON schema (`challenges/schemas/`):** define strict typed fields, byte cap, max nesting depth, array lengths, integer bounds, and expanded-work cap. Reject duplicate keys, unknown fields, cyclic graphs, URLs, paths, executable files, and hooks.
6. **Version rule:** any change to inputs, baseline, cost model, precision, tolerances, or exclusions requires incrementing `spec_version` and restarting comparisons.

## 3. Provide a strong baseline and negative tests

- Build a **strong, non-trivial baseline** (for example, A01's causal baseline skips fully masked tiles before opening search). If the baseline is already optimal under the chosen work metric, make the race **timing-only** or retire that objective.
- Include at least one **known valid plan** and its exact expected cost (and witness, if required).
- Include **negative tests / counterexamples** that the parser, scorer, or checker must reject:
  - Missing work (e.g., omitting 64 rows in the A01 tutorial plan).
  - Duplicate or out-of-range indices (e.g., `0 1 2 3 4 5 6 6` in N03).
  - Wrong output or wrong matrix row (e.g., bad output in M03).
  - Missing backward pass or uncharged helper work.
  - Wrong precision, changed tolerance, or incorrect zero threshold.
  - Duplicate JSON keys, unknown fields, oversized payloads, cyclic DAGs, and raw `.lean`/`.bean`/`.cu` uploads.
- Include **held-out confirmation cases** separate from public development tuning cases.

## 4. Implement the deterministic scorer

Write a pure, reproducible scorer (no network, no GPU, no randomness, no dynamic code execution):

- Recompute the integer work cost directly from the canonical typed plan. Never trust self-reported costs.
- Sum integer costs across all frozen cases by default, and publish per-case costs alongside the total.
- Preserve exact determinism across Python runs and across any browser-side mirror validator (`src/lib/scoring.ts`, `src/lib/sbean.ts`).

### Safe Bean (`.sbean` v2 / v1) input contract

Public competitive intake accepts **`candidate.sbean` ONLY** (`#@sbean version=2` `#@kind alg`, fail-closed `#@kind bound`, and backwards-compatible v1 `#@kind bean`/`#@kind cbean`; raw `plan.json` is rejected in public PRs). Every `.sbean` submission starts with a strict header:

```text
#@sbean version=1
#@kind bean | cbean
#@race <RACE_ID>
#@spec_version <INT >= 1>
#@parent none | <ENTRY_ID>
```

Static gates enforce UTF-8 (no BOM, no NUL bytes), `<= 32,768` bytes, `<= 400` lines, nesting depth `<= 16`, stages `<= 16`, no duplicate keys inside `capsule_json`, and reject `oracle`, `assume`, `extern`/`MegaExternNode`, `prepare_hook`, `custom_inits`, `prepare` hooks, `import`, `#include`, `..`, `file://`, `http://`, `https://`, `__asm__`, `asm`, `__global__`, `ptx`, `--allow-`, `--no-verify`, `-Xptxas`, `NaN`, and `Infinity`. Training races (`A01`, `M02`) in `#@kind cbean` must include a non-empty `bwd_dag`. Validate locally with `python3 -m checkers.bean.sbean check <file.sbean>`. Passing `.sbean` validation **never** replaces Lean 4 kernel replay.

## 5. Build a sound Lean checker and audit axioms

Every record-eligible race needs a pinned, offline Lean checker:

- **Soundness theorem (once per version):** prove that if the checker accepts a plan, the plan satisfies the exact frozen specification for every legal input and the computed cost matches the declared model.
- **Instance replay (per submission):** reconstruct the task from reviewed internal templates and replay the concrete canonical plan inside the Lean kernel.
- **Zero contributed code:** accept no uploaded `.lean`, `.olean`, `.bean`, `.gbean`, `.cbean`, tactics, imports, plugins, or externs.
- **Axiom audit:** restrict allowed axioms explicitly (forbid `sorryAx`, `native_decide`, and custom axioms). Verify the expected theorem name and type independently.
- **Version honesty:** local tutorial checkers use pure core Lean `4.14.0` (`checkers/lean/`). Upstream Bean `strict_v1` targets Lean `v4.36.0` (see `checkers/bean/upstream_pins.json` and `docs/ADR.md`, ADR-003). Record the exact Lean version and checker build digest in every receipt. Never claim upstream Bean equivalence unless built and verified against the pinned Lean `v4.36.0` toolchain.
- **Fail closed:** timeout, missing toolchain, version mismatch, or unverifiable proof must reject or return `unavailable`.

## 6. Wire the benchmark adapter (when GPU timing applies)

For races that measure GPU performance (A01, M01, M02, etc.):

- Define matched baseline references (e.g., PyTorch SDPA + backward, `mv` with L2 rotation, `linear` without bias including `dX` and `dW`).
- Check numerical accuracy against a higher-precision independent reference on random, extreme, boundary, NaN/subnormal, tail, and repeated-call inputs before timing. Check input mutation and out-of-bounds access.
- Use the paired timing protocol: 10 warm-ups, 30 paired blocks per shape in randomised order, synchronised CUDA events for device time, synchronised host timer for end-to-end latency including prep/copies/reductions/backward.
- Report cold compilation separately, median paired baseline/candidate ratios, geometric mean over the frozen suite, raw samples, 95% bootstrap CIs, peak memory, clocks, driver, software versions, and cache policy.
- Keep builder and GPU worker isolated from GitHub credentials, network, personal mounts, and unapproved host hooks.
- Never claim a timing gain as a record; require two independent operators on matching hardware for **reproduced** status.

## 7. Review, pin licences, and sign off

Before opening a race version:

1. Verify provenance and licences for every upstream reference, dataset, or benchmark pattern cited (see [`challenges/BENCHMARK_INVENTORY.md`](../challenges/BENCHMARK_INVENTORY.md); pin exact commit/revision; keep notices current in `THIRD_PARTY_NOTICES.md`). Non-permissive or reciprocity-licensed sources (such as `gpu-mode/reference-kernels` under the June 9 Researcher Reciprocity License) require explicit founder and legal approval before any reuse.
2. Confirm unit tests, negative tests, Lean build, axiom audit, and deterministic snapshot export pass on a clean checkout.
3. Obtain **two independent human reviewer sign-offs** on the spec, schema, scorer, Lean checker, axiom audit, and (if applicable) benchmark harness and isolation gates.
4. For GPU races, run real baseline and candidate measurements on approved dedicated hardware and verify emergency stop and manifest revocation.
5. Obtain **explicit founder approval** to open that exact `race_id` + `spec_version`.

Once open, provide a reviewed per-race brief at `/races/<id>/agent.txt` (generated by the website repo alongside `/agent.txt`) so agents can work without chat history, and keep `events/` append-only so every later record, correction, and withdrawal remains replayable.

## 8. Define lower-bound & closure rules (when applicable)

> Every race has two frontiers. Discover what is possible. Prove what is necessary. When they meet, the race is won.

See [`docs/OPTIMALITY_AND_CLOSURE.md`](OPTIMALITY_AND_CLOSURE.md) for the full protocol:

1. **Declare the full admissible space:** specify precisely which plans are legal so any future lower bound quantifies over the entire space (never a restricted subclass).
2. **Start honestly at unknown:** export `lifecycle_state: "open"`, `lower_bound: null`, `lower_bound_status: "unknown"`, and `optimality_gap_pct: null` unless a formally verified lower bound already exists.
3. **Keep `#@kind bound` fail-closed until reviewed:** enable a lower-bound strategy (`exhaustive_finite`, `inequality`, `combinatorial`, `sat_unsat`, `compositional`, or `lean_theorem`) only after an independent, pinned verifier and axiom audit exist for that exact `race_id` + `spec_version`.
4. **Track per-case and race-wide closure separately:** a multi-case race closes only when every required case satisfies `upper_k == lower_k` without contradictions. Trigger `quarantined` immediately if `lower > upper`.
5. **Preserve closed races & spawn successors:** never mutate a closed `spec_version` (except linked reopening on confirmed unsoundness); continue research in a new `spec_version` or `race_id` pointing back to the archived predecessor.
