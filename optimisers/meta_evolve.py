# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Bounded recursive self-improvement loop for `.obean` optimizers (`optimisers.meta_evolve`).

Implements the exact 11-step safe meta-evolution protocol:
1. Validate incumbent `.obean` optimizer + record immutable `parent_sha256`.
2. Freeze `dev` and `fresh_confirmation` benchmark suite digests + budgets.
3. Each generation (checking `stop_file`, `wall_budget_s`, `max_generations`
   before EVERY step): generate successor `.obean` programs via
   `mutate_obean_program`, preserving an immutable parent SHA-256 chain.
4. Evaluate independently on `dev` suite via `optimisers.evaluator.evaluate_optimiser`.
5. Retain diverse archive (top NAUC + distinct strategy signatures).
6. Freeze shortlisted candidates by canonical SHA-256.
7. Evaluate shortlisted candidates on `fresh_confirmation` suite.
8. Compare against incumbent AND reference methods (`uniform_random`,
   `hill_climbing`, `metropolis`, `simulated_annealing`, `cma_es`).
9. Emit reproducible evidence JSON (`convergence_curves`, `dev_vs_confirmation`,
   `reference_comparison`, `lineage`).
10. Research-archive-only promotion (ONLY when beating incumbent strictly on
    `fresh_confirmation`; emits honest `no_improvement_over_incumbent`
    otherwise). NEVER auto-deploys to production, NEVER modifies the evaluator,
    NEVER modifies resource limits.
11. Write append-only JSONL checkpoints after every generation + support
    `rollback_to_generation(state_dir, generation)` preserving full lineage.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from datetime import datetime, timezone
import hashlib
import json
import math
import os
from pathlib import Path
import random
import tempfile
import time
from typing import Any

from .verify import EMPIRICAL_DISCLAIMER

SCHEMA_VERSION = "rtz-meta-evolve-v1"
HARD_MAX_GENERATIONS = 20
HARD_MAX_CANDIDATES_PER_GEN = 32
DEFAULT_REFERENCE_NAMES: tuple[str, ...] = (
    "uniform_random",
    "hill_climbing",
    "metropolis",
    "simulated_annealing",
    "cma_es",
)


@dataclass(frozen=True)
class MetaEvolveConfig:
    """Immutable bounded configuration for one meta-evolution run."""

    parent_id: str
    max_generations: int = 3
    candidates_per_gen: int = 4
    budget_evals: int = 40
    wall_budget_s: float = 60.0
    max_memory_mb: int = 512
    dev_seeds: tuple[int, ...] = (0, 1)
    confirmation_seeds: tuple[int, ...] = (100, 101)
    shortlist_size: int = 2
    stop_file: Path | None = None
    state_dir: Path = field(default_factory=lambda: Path("meta_evolve_state"))
    rng_seed: int = 42
    min_confirmation_delta: float = 1e-6

    def __post_init__(self) -> None:
        if not self.parent_id or not isinstance(self.parent_id, str):
            raise ValueError("parent_id must be a non-empty string.")
        if type(self.max_generations) is not int or not (1 <= self.max_generations <= HARD_MAX_GENERATIONS):
            raise ValueError(f"max_generations must be in [1, {HARD_MAX_GENERATIONS}].")
        if type(self.candidates_per_gen) is not int or not (1 <= self.candidates_per_gen <= HARD_MAX_CANDIDATES_PER_GEN):
            raise ValueError(f"candidates_per_gen must be in [1, {HARD_MAX_CANDIDATES_PER_GEN}].")
        if type(self.budget_evals) is not int or self.budget_evals < 1:
            raise ValueError("budget_evals must be an integer >= 1.")
        if (
            isinstance(self.wall_budget_s, bool)
            or not isinstance(self.wall_budget_s, (int, float))
            or not math.isfinite(float(self.wall_budget_s))
            or not (float(self.wall_budget_s) > 0.0)
        ):
            raise ValueError("wall_budget_s must be a finite number > 0.")
        if type(self.max_memory_mb) is not int or self.max_memory_mb < 16:
            raise ValueError("max_memory_mb must be an integer >= 16.")
        if type(self.shortlist_size) is not int or self.shortlist_size < 1:
            raise ValueError("shortlist_size must be >= 1.")
        if type(self.rng_seed) is not int:
            raise ValueError("rng_seed must be an integer.")
        if (
            isinstance(self.min_confirmation_delta, bool)
            or not isinstance(self.min_confirmation_delta, (int, float))
            or not math.isfinite(float(self.min_confirmation_delta))
            or float(self.min_confirmation_delta) < 0.0
        ):
            raise ValueError("min_confirmation_delta must be a finite number >= 0.")
        if not self.dev_seeds or not self.confirmation_seeds:
            raise ValueError("dev_seeds and confirmation_seeds must be non-empty.")


def _sha256_text(text: str) -> str:
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def _utc_now() -> str:
    return datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def _canonical_json(obj: Any) -> str:
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=False, allow_nan=False)


def _atomic_write_json(path: Path, data: Any) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    raw = json.dumps(data, indent=2, sort_keys=True, ensure_ascii=False, allow_nan=False).encode("utf-8")
    fd, tmp_name = tempfile.mkstemp(prefix=".tmp_me_", dir=path.parent)
    try:
        with os.fdopen(fd, "wb") as fh:
            fh.write(raw)
            fh.flush()
            os.fsync(fh.fileno())
        os.replace(tmp_name, path)
    except Exception:
        if os.path.exists(tmp_name):
            os.unlink(tmp_name)
        raise


def _append_jsonl(path: Path, obj: dict[str, Any]) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("a", encoding="utf-8") as fh:
        fh.write(_canonical_json(obj) + "\n")
        fh.flush()


def _extract_strategy_sig(obean_text: str) -> str:
    """Compute a structural strategy signature for archive diversity."""
    from . import obean as obean_mod

    try:
        prog = obean_mod.parse_obean(obean_text)
    except Exception:
        return "unparsed"
    spec = prog.spec
    acc = (spec.get("acceptance") or {}).get("kind", "?")
    sched = (spec.get("schedule") or {}).get("kind", "?")
    pop = spec.get("population_size", 1)
    islands = spec.get("num_islands", 1)
    adaptive = bool((spec.get("mutation") or {}).get("adaptive_step", False))
    recomb = (spec.get("recombination") or {}).get("mode", "none")
    surr = bool((spec.get("surrogate") or {}).get("enabled", False))
    return f"acc={acc}|sch={sched}|pop={pop}|isl={islands}|adp={adaptive}|rec={recomb}|sur={surr}"


def _eval_factory(
    evaluator_mod: Any,
    factory: Any,
    tasks: Any,
    seeds: tuple[int, ...],
    budget_evals: int,
    wall_budget_s: float,
    optimiser_name: str,
) -> dict[str, Any]:
    report = evaluator_mod.evaluate_optimiser(
        factory,
        tasks,
        budget_evals=budget_evals,
        wall_budget_s=wall_budget_s,
        seeds=seeds,
        optimiser_name=optimiser_name,
    )
    agg = report.get("aggregate", {})
    nauc = float(agg["mean_nauc"])
    return {
        "nauc": nauc,
        "median_nauc": float(agg.get("median_nauc", nauc)),
        "mean_valid_proposal_rate": float(agg.get("mean_valid_proposal_rate", 0.0)),
        "mean_search_diversity": float(agg.get("mean_search_diversity", 0.0)),
        "total_evals_consumed": int(agg.get("total_evals_consumed", 0)),
        "total_wall_seconds": float(agg.get("total_wall_seconds", 0.0)),
        "multi_seed_summary": report.get("multi_seed_summary", {}),
        "convergence_curve": report.get("convergence_curve", []),
    }


def _stopped(config: MetaEvolveConfig, start_monotonic: float) -> tuple[bool, str | None]:
    if config.stop_file is not None and Path(config.stop_file).exists():
        return True, f"stop_file detected: {config.stop_file}"
    elapsed = time.monotonic() - start_monotonic
    if elapsed >= config.wall_budget_s:
        return True, f"wall_budget_s exhausted ({elapsed:.2f}s >= {config.wall_budget_s:.2f}s)"
    return False, None


def assert_production_promotion_disabled(doc: dict[str, Any] | None = None) -> None:
    """Fail closed unless autonomous production optimizer promotion is disabled by policy."""
    from security.capabilities import CapabilityDisabledError, get_capability, load_capabilities

    cfg = load_capabilities() if doc is None else doc
    if cfg.get("autonomous_production_promotion_allowed") is not False:
        raise CapabilityDisabledError(
            "autonomous_production_promotion_allowed must be false in capabilities.json."
        )
    entry = get_capability("autonomous_optimiser_promotion", doc=cfg)
    if entry["status"] != "disabled_by_policy" or entry["enabled_in_production"] is not False:
        raise CapabilityDisabledError(
            "autonomous_optimiser_promotion must remain disabled_by_policy with "
            "enabled_in_production=false."
        )


def promote_optimiser_to_production(*_args: Any, **_kwargs: Any) -> dict[str, Any]:
    """Disabled production promotion entry point — unconditionally fails closed."""
    from security.capabilities import assert_capability_enabled

    # Always raises CapabilityDisabledError while disabled_by_policy.
    assert_capability_enabled("autonomous_optimiser_promotion", context="production")
    raise RuntimeError("Autonomous production optimizer promotion is prohibited by policy.")


def run_meta_evolution(
    parent_obean_text: str,
    config: MetaEvolveConfig,
    *,
    reference_names: tuple[str, ...] = DEFAULT_REFERENCE_NAMES,
) -> dict[str, Any]:
    """Execute the 11-step bounded recursive self-improvement loop (research archive only)."""
    assert_production_promotion_disabled()
    from . import benchmarks as benchmarks_mod
    from . import evaluator as evaluator_mod
    from . import library as library_mod
    from . import obean as obean_mod

    start_mono = time.monotonic()
    rng = random.Random(config.rng_seed)
    state_dir = Path(config.state_dir)
    state_dir.mkdir(parents=True, exist_ok=True)
    checkpoint_log = state_dir / "checkpoints.jsonl"
    archive_head_path = state_dir / "archive_head.json"

    # Step 1: Validate incumbent `.obean` optimizer + record immutable parent SHA-256.
    inc_val = obean_mod.validate_obean(parent_obean_text)
    if not inc_val.valid:
        raise ValueError(f"Incumbent .obean failed validation: {'; '.join(inc_val.errors)}")
    parent_sha = _sha256_text(parent_obean_text)

    # Step 2: Freeze `dev` and `fresh_confirmation` suite digests + budgets.
    dev_suite = benchmarks_mod.get_benchmark_suite("dev", seed=config.rng_seed)
    conf_suite = benchmarks_mod.get_benchmark_suite("fresh_confirmation", seed=config.rng_seed)
    dev_digest = evaluator_mod.suite_digest(dev_suite)
    conf_digest = evaluator_mod.suite_digest(conf_suite)
    frozen_limits = {
        "max_generations": config.max_generations,
        "candidates_per_gen": config.candidates_per_gen,
        "budget_evals": config.budget_evals,
        "wall_budget_s": config.wall_budget_s,
        "max_memory_mb": config.max_memory_mb,
        "dev_seeds": list(config.dev_seeds),
        "confirmation_seeds": list(config.confirmation_seeds),
        "shortlist_size": config.shortlist_size,
        "rng_seed": config.rng_seed,
        "min_confirmation_delta": config.min_confirmation_delta,
    }
    per_eval_wall = min(10.0, max(1.0, config.wall_budget_s / 4.0))

    # Evaluate incumbent independently on BOTH dev and fresh_confirmation suites.
    inc_factory = lambda space, *, seed=0, _t=parent_obean_text: obean_mod.ObeanOptimiser(_t, space, seed=seed)
    inc_dev_report = _eval_factory(
        evaluator_mod, inc_factory, dev_suite, config.dev_seeds, config.budget_evals, per_eval_wall, config.parent_id
    )
    inc_conf_report = _eval_factory(
        evaluator_mod, inc_factory, conf_suite, config.confirmation_seeds, config.budget_evals, per_eval_wall, config.parent_id
    )
    inc_dev_nauc = inc_dev_report["nauc"]
    inc_conf_nauc = inc_conf_report["nauc"]

    # Steps 3–5 & 11: Bounded generation loop with stop/wall checks & JSONL checkpoints.
    lineage: list[dict[str, Any]] = [{
        "optimiser_id": config.parent_id,
        "parent_id": None,
        "parent_sha256": None,
        "generation": 0,
        "sha256": parent_sha,
        "strategy_sig": _extract_strategy_sig(parent_obean_text),
        "dev_nauc": inc_dev_nauc,
        "confirmation_nauc": inc_conf_nauc,
        "promoted_in_research_archive": False,
        "is_incumbent": True,
    }]
    archive_texts: dict[str, str] = {parent_sha: parent_obean_text}
    archive_records: dict[str, dict[str, Any]] = {parent_sha: lineage[0]}
    best_dev_parent_sha = parent_sha
    best_dev_parent_id = config.parent_id

    convergence_curves: list[dict[str, Any]] = [{
        "generation": 0,
        "best_dev_nauc": inc_dev_nauc,
        "incumbent_dev_nauc": inc_dev_nauc,
        "valid_candidates": 1,
        "rejected_candidates": 0,
    }]

    stopped_early = False
    stop_reason: str | None = None
    generations_completed = 0

    for gen in range(1, config.max_generations + 1):
        halted, reason = _stopped(config, start_mono)
        if halted:
            stopped_early = True
            stop_reason = reason
            break

        gen_best_nauc = archive_records[best_dev_parent_sha]["dev_nauc"]
        gen_valid = 0
        gen_rejected = 0
        gen_entries: list[dict[str, Any]] = []
        parent_text = archive_texts[best_dev_parent_sha]

        for idx in range(config.candidates_per_gen):
            halted, reason = _stopped(config, start_mono)
            if halted:
                stopped_early = True
                stop_reason = reason
                break

            opt_id = f"{config.parent_id}-g{gen}-c{idx}"
            try:
                cand_text = obean_mod.mutate_obean_program(
                    parent_text, rng, parent_id=best_dev_parent_id
                )
                c_val = obean_mod.validate_obean(cand_text)
            except Exception as exc:
                gen_rejected += 1
                gen_entries.append({
                    "optimiser_id": opt_id,
                    "parent_id": best_dev_parent_id,
                    "parent_sha256": best_dev_parent_sha,
                    "generation": gen,
                    "valid": False,
                    "error": str(exc),
                })
                continue

            if not c_val.valid:
                gen_rejected += 1
                gen_entries.append({
                    "optimiser_id": opt_id,
                    "parent_id": best_dev_parent_id,
                    "parent_sha256": best_dev_parent_sha,
                    "generation": gen,
                    "valid": False,
                    "error": "; ".join(c_val.errors),
                })
                continue

            cand_sha = _sha256_text(cand_text)
            cand_factory = lambda space, *, seed=0, _t=cand_text: obean_mod.ObeanOptimiser(_t, space, seed=seed)
            # Step 4: Independent evaluation on dev suite (never self-reported fitness!).
            dev_report = _eval_factory(
                evaluator_mod, cand_factory, dev_suite, config.dev_seeds, config.budget_evals, per_eval_wall, opt_id
            )
            dev_nauc = dev_report["nauc"]
            gen_valid += 1
            rec = {
                "optimiser_id": opt_id,
                "parent_id": best_dev_parent_id,
                "parent_sha256": best_dev_parent_sha,
                "generation": gen,
                "sha256": cand_sha,
                "strategy_sig": _extract_strategy_sig(cand_text),
                "dev_nauc": dev_nauc,
                "confirmation_nauc": None,
                "promoted_in_research_archive": False,
                "is_incumbent": False,
            }
            lineage.append(rec)
            gen_entries.append(rec)
            # Step 5: Retain diverse archive (best per SHA + highest dev score).
            if cand_sha not in archive_records or dev_nauc > archive_records[cand_sha]["dev_nauc"]:
                archive_texts[cand_sha] = cand_text
                archive_records[cand_sha] = rec
            if dev_nauc > gen_best_nauc:
                gen_best_nauc = dev_nauc

        best_rec = max(archive_records.values(), key=lambda r: (r["dev_nauc"], -r["generation"]))
        best_dev_parent_sha = best_rec["sha256"]
        best_dev_parent_id = best_rec["optimiser_id"]

        generations_completed = gen
        convergence_curves.append({
            "generation": gen,
            "best_dev_nauc": gen_best_nauc,
            "incumbent_dev_nauc": inc_dev_nauc,
            "valid_candidates": gen_valid,
            "rejected_candidates": gen_rejected,
        })

        # Step 11: Append-only JSONL checkpoint after every generation.
        _append_jsonl(checkpoint_log, {
            "timestamp_utc": _utc_now(),
            "generation": gen,
            "best_dev_sha256": best_dev_parent_sha,
            "best_dev_id": best_dev_parent_id,
            "best_dev_nauc": gen_best_nauc,
            "valid_candidates": gen_valid,
            "rejected_candidates": gen_rejected,
            "entries": gen_entries,
        })
        if stopped_early:
            break

    # Step 6: Freeze shortlisted diverse candidates (excluding incumbent) by canonical SHA-256.
    non_inc = [r for sha, r in archive_records.items() if sha != parent_sha]
    non_inc_sorted = sorted(non_inc, key=lambda r: (-r["dev_nauc"], r["generation"], r["sha256"]))
    shortlist: list[dict[str, Any]] = []
    seen_sigs: set[str] = set()
    for rec in non_inc_sorted:
        if len(shortlist) >= config.shortlist_size:
            break
        if rec["strategy_sig"] not in seen_sigs:
            shortlist.append(rec)
            seen_sigs.add(rec["strategy_sig"])
    for rec in non_inc_sorted:
        if len(shortlist) >= config.shortlist_size:
            break
        if rec not in shortlist:
            shortlist.append(rec)

    frozen_shortlist = [
        {
            "optimiser_id": r["optimiser_id"],
            "sha256": r["sha256"],
            "strategy_sig": r["strategy_sig"],
            "dev_nauc": r["dev_nauc"],
        }
        for r in shortlist
    ]

    # Step 7: Evaluate shortlisted candidates on `fresh_confirmation` suite.
    dev_vs_confirmation: list[dict[str, Any]] = [{
        "optimiser_id": config.parent_id,
        "sha256": parent_sha,
        "is_incumbent": True,
        "dev_nauc": inc_dev_nauc,
        "confirmation_nauc": inc_conf_nauc,
        "delta_vs_incumbent_confirmation": 0.0,
    }]
    best_conf_rec: dict[str, Any] | None = None
    best_conf_nauc = inc_conf_nauc

    for rec in shortlist:
        halted, reason = _stopped(config, start_mono)
        if halted:
            stopped_early = True
            stop_reason = reason
            break
        c_text = archive_texts[rec["sha256"]]
        c_factory = lambda space, *, seed=0, _t=c_text: obean_mod.ObeanOptimiser(_t, space, seed=seed)
        conf_report = _eval_factory(
            evaluator_mod, c_factory, conf_suite, config.confirmation_seeds, config.budget_evals, per_eval_wall, rec["optimiser_id"]
        )
        c_nauc = conf_report["nauc"]
        rec["confirmation_nauc"] = c_nauc
        delta = c_nauc - inc_conf_nauc
        dev_vs_confirmation.append({
            "optimiser_id": rec["optimiser_id"],
            "sha256": rec["sha256"],
            "is_incumbent": False,
            "dev_nauc": rec["dev_nauc"],
            "confirmation_nauc": c_nauc,
            "delta_vs_incumbent_confirmation": round(delta, 6),
        })
        if delta > config.min_confirmation_delta and c_nauc > best_conf_nauc:
            best_conf_nauc = c_nauc
            best_conf_rec = rec

    # Step 8: Compare against classical reference methods on `fresh_confirmation`.
    reference_comparison: list[dict[str, Any]] = []
    for ref_name in reference_names:
        ref_factory = lambda space, *, seed=0, _n=ref_name: library_mod.get_optimiser(_n, space, seed=seed)
        # Filter cleanly to tasks whose space_type is supported by this reference optimizer.
        compat_tasks = []
        skipped_spaces: list[str] = []
        for task in conf_suite:
            try:
                probe_opt = ref_factory(task.space, seed=0)
                if task.space.space_type in probe_opt.capabilities.supported_spaces:
                    compat_tasks.append(task)
                else:
                    skipped_spaces.append(task.task_id)
            except Exception:
                skipped_spaces.append(task.task_id)
        if not compat_tasks:
            reference_comparison.append({
                "name": ref_name,
                "status": "skipped",
                "reason": "Incompatible with all task spaces in fresh_confirmation.",
                "skipped_tasks": skipped_spaces,
            })
            continue
        try:
            ref_report = _eval_factory(
                evaluator_mod, ref_factory, compat_tasks, config.confirmation_seeds, config.budget_evals, per_eval_wall, ref_name
            )
            reference_comparison.append({
                "name": ref_name,
                "status": "evaluated" if not skipped_spaces else "evaluated_partial",
                "tasks_evaluated": len(compat_tasks),
                "skipped_tasks": skipped_spaces,
                "confirmation_nauc": ref_report["nauc"],
            })
        except Exception as exc:
            reference_comparison.append({
                "name": ref_name,
                "status": "skipped",
                "reason": str(exc),
                "skipped_tasks": skipped_spaces,
            })

    # Step 10: Research-archive-only promotion (NEVER auto-deploys to production!).
    promoted: dict[str, Any] | None = None
    if best_conf_rec is not None:
        best_conf_rec["promoted_in_research_archive"] = True
        promoted = {
            "optimiser_id": best_conf_rec["optimiser_id"],
            "sha256": best_conf_rec["sha256"],
            "generation": best_conf_rec["generation"],
            "confirmation_nauc": best_conf_rec["confirmation_nauc"],
            "delta_vs_incumbent": round(best_conf_rec["confirmation_nauc"] - inc_conf_nauc, 6),
        }
        outcome = "promoted_in_research_archive"
    else:
        outcome = "no_improvement_over_incumbent"

    active_head = promoted or {
        "optimiser_id": config.parent_id,
        "sha256": parent_sha,
        "generation": 0,
        "confirmation_nauc": inc_conf_nauc,
        "delta_vs_incumbent": 0.0,
    }
    _atomic_write_json(archive_head_path, {
        "schema_version": SCHEMA_VERSION,
        "active_head": active_head,
        "outcome": outcome,
        "auto_deployed_to_production": False,
        "updated_at_utc": _utc_now(),
    })

    # Step 9: Emit reproducible evidence JSON.
    evidence = {
        "schema_version": SCHEMA_VERSION,
        "outcome": outcome,
        "stopped_early": stopped_early,
        "stop_reason": stop_reason,
        "generations_completed": generations_completed,
        "parent_id": config.parent_id,
        "parent_sha256": parent_sha,
        "frozen_dev_suite_digest": dev_digest,
        "frozen_confirmation_suite_digest": conf_digest,
        "frozen_limits": frozen_limits,
        "frozen_shortlist": frozen_shortlist,
        "promoted_in_research_archive": promoted,
        "incumbent": {
            "optimiser_id": config.parent_id,
            "sha256": parent_sha,
            "dev_nauc": inc_dev_nauc,
            "confirmation_nauc": inc_conf_nauc,
        },
        "convergence_curves": convergence_curves,
        "dev_vs_confirmation": dev_vs_confirmation,
        "reference_comparison": reference_comparison,
        "lineage": lineage,
        "auto_deployed_to_production": False,
        "modified_evaluator": False,
        "modified_limits": False,
        "empirical_disclaimer": EMPIRICAL_DISCLAIMER,
        "checkpoint_log_path": str(checkpoint_log),
        "elapsed_seconds": round(time.monotonic() - start_mono, 4),
    }
    _atomic_write_json(state_dir / "evidence.json", evidence)
    return evidence


def _meta_search_with_optimiser(
    outer_opt_text: str,
    seed_pool: list[str],
    meta_task: Any,
    *,
    outer_budget: int,
    rng_seed: int,
    parent_id: str,
    generation_label: int,
    wall_budget_s: float = 30.0,
) -> dict[str, Any]:
    """Run an `.sbean` v2 `#@kind opt` optimizer AS the outer meta-searcher over `OPT-05`.

    Tracks every outer and nested inner evaluation deterministically.
    """
    from . import interface as iface
    from . import obean as obean_mod

    rng = random.Random(rng_seed)
    seen_texts: list[str] = list(seed_pool)

    def _meta_sample(r: random.Random) -> str:
        base = seen_texts[r.randrange(len(seen_texts))] if seen_texts else outer_opt_text
        return obean_mod.mutate_sbean_opt(base, r, parent_id=parent_id, race="OPT-05")

    meta_space = iface.SearchSpace(
        space_type="program",
        dimension=1,
        metadata={"family": "meta_sbean_opt", "generation": generation_label},
        sampler=_meta_sample,
    )
    opt = obean_mod.SbeanOptimiser(
        outer_opt_text, meta_space, seed=rng_seed, budget_evals=outer_budget, allow_legacy_obean=True
    )
    tracker = iface.BudgetTracker(max_evals=outer_budget, max_wall_seconds=wall_budget_s)
    best_text: str | None = None
    best_nauc = -1.0
    total_inner_evals = 0
    trace: list[dict[str, Any]] = []

    step = 0
    while not tracker.over_budget():
        reqs = opt.ask(1)
        if not reqs:
            break
        req = reqs[0]
        step += 1
        cand_text = str(req.candidate)
        fb = meta_task.evaluate(cand_text, eval_index=step)
        tracker.charge(fb)
        opt.tell([req], [fb])
        inner_used = int(fb.metadata.get("inner_evals_used", 0))
        total_inner_evals += inner_used
        if fb.valid and math.isfinite(float(fb.objective)):
            nauc = float(fb.metadata.get("mean_nauc", max(0.0, 1.0 - float(fb.objective))))
            trace.append({"step": step, "nauc": round(nauc, 6), "inner_evals_used": inner_used})
            if nauc > best_nauc:
                best_nauc = nauc
                best_text = cand_text
                seen_texts.append(cand_text)
    if best_text is None:
        best_text = outer_opt_text
        best_nauc = 0.0
    return {
        "best_text": best_text,
        "best_sha256": _sha256_text(best_text),
        "best_dev_nauc": round(best_nauc, 6),
        "outer_evals_used": int(tracker.evals_used),
        "inner_evals_used": int(total_inner_evals),
        "trace": trace,
    }


def run_recursive_rsi_experiment(
    gen0_sbean_text: str,
    *,
    confirmation_salt: str,
    outer_budget: int = 6,
    inner_budget: int = 24,
    inner_seeds: tuple[int, ...] = (0, 1),
    confirmation_seeds: tuple[int, ...] = (100, 101),
    rng_seed: int = 20261230,
    wall_budget_s: float = 90.0,
) -> dict[str, Any]:
    """Genuine bounded recursive experiment: Gen 0 -> Gen 1 -> (Gen 1 discovers Gen 2) vs fixed control.

    Evaluates all four artifacts (Gen 0, Gen 1, Recursive Gen 2, Control Gen 2) on
    freshly salted `fresh_confirmation` tasks never seen during search. Never
    manufactures a positive result — reports `positive` | `inconclusive` | `negative`.
    """
    assert_production_promotion_disabled()
    from . import benchmarks as benchmarks_mod
    from . import evaluator as evaluator_mod
    from . import obean as obean_mod

    start_mono = time.monotonic()
    val0 = obean_mod.validate_obean(gen0_sbean_text, allow_legacy_obean=True)
    if not val0.valid:
        raise ValueError(f"Gen 0 optimizer invalid: {'; '.join(val0.errors)}")
    gen0_canon = obean_mod.parse_optimiser_source(gen0_sbean_text, allow_legacy_obean=True).canonical_text

    # Disjoint inner dev sub-suite vs freshly salted confirmation suite.
    dev_inner = [
        benchmarks_mod._make_continuous_task(
            "rastrigin", benchmarks_mod._rastrigin, split="dev", seed=rng_seed, dim=4, rotated=True
        ),
        benchmarks_mod.get_n03_optimiser_task(seed=rng_seed, split="dev"),
        benchmarks_mod._make_bin_packing_task(split="dev", seed=rng_seed),
    ]
    conf_suite = [
        benchmarks_mod._make_continuous_task(
            "rastrigin",
            benchmarks_mod._rastrigin,
            split="fresh_confirmation",
            seed=rng_seed,
            dim=5,
            rotated=True,
            confirmation_salt=confirmation_salt,
        ),
        benchmarks_mod.get_n03_optimiser_task(
            seed=rng_seed, split="fresh_confirmation", confirmation_salt=confirmation_salt
        ),
        benchmarks_mod._make_bin_packing_task(
            split="fresh_confirmation", seed=rng_seed, confirmation_salt=confirmation_salt
        ),
    ]
    max_nested = max(2000, outer_budget * inner_budget * len(dev_inner) * len(inner_seeds) * 4)

    # Phase 1: Gen 0 searches OPT-05 to discover Gen 1.
    meta_task_g1 = benchmarks_mod.make_meta_optimiser_task(
        dev_inner,
        budget_evals=inner_budget,
        seed=rng_seed,
        split="dev",
        inner_seeds=inner_seeds,
        max_nested_evals=max_nested,
    )
    g1_search = _meta_search_with_optimiser(
        gen0_canon,
        [gen0_canon],
        meta_task_g1,
        outer_budget=outer_budget,
        rng_seed=rng_seed + 1,
        parent_id="gen0",
        generation_label=1,
        wall_budget_s=max(5.0, wall_budget_s / 3.0),
    )
    gen1_canon = obean_mod.parse_optimiser_source(g1_search["best_text"], allow_legacy_obean=True).canonical_text

    # Phase 2 (TRUE RECURSION): Gen 1 ITSELF searches OPT-05 to discover Gen 2.
    meta_task_g2 = benchmarks_mod.make_meta_optimiser_task(
        dev_inner,
        budget_evals=inner_budget,
        seed=rng_seed,
        split="dev",
        inner_seeds=inner_seeds,
        max_nested_evals=max_nested,
    )
    g2_search = _meta_search_with_optimiser(
        gen1_canon,
        [gen0_canon, gen1_canon],
        meta_task_g2,
        outer_budget=outer_budget,
        rng_seed=rng_seed + 2,
        parent_id="gen1",
        generation_label=2,
        wall_budget_s=max(5.0, wall_budget_s / 3.0),
    )
    gen2_canon = obean_mod.parse_optimiser_source(g2_search["best_text"], allow_legacy_obean=True).canonical_text

    # Phase 3 (MATCHED-BUDGET FIXED-SEARCH CONTROL): fixed Gen 0 searches identical OPT-05 budget & seed.
    meta_task_ctrl = benchmarks_mod.make_meta_optimiser_task(
        dev_inner,
        budget_evals=inner_budget,
        seed=rng_seed,
        split="dev",
        inner_seeds=inner_seeds,
        max_nested_evals=max_nested,
    )
    ctrl_search = _meta_search_with_optimiser(
        gen0_canon,
        [gen0_canon, gen1_canon],
        meta_task_ctrl,
        outer_budget=outer_budget,
        rng_seed=rng_seed + 2,
        parent_id="gen0_control",
        generation_label=2,
        wall_budget_s=max(5.0, wall_budget_s / 3.0),
    )
    ctrl_canon = obean_mod.parse_optimiser_source(ctrl_search["best_text"], allow_legacy_obean=True).canonical_text

    # Phase 4: Independent evaluation on freshly salted confirmation suite.
    def _eval_conf(label: str, text: str) -> dict[str, Any]:
        rep = evaluator_mod.evaluate_optimiser(
            lambda space, *, seed=0, budget_evals=inner_budget, _t=text: obean_mod.SbeanOptimiser(
                _t, space, seed=seed, budget_evals=budget_evals, allow_legacy_obean=True
            ),
            conf_suite,
            budget_evals=inner_budget,
            wall_budget_s=10.0,
            seeds=confirmation_seeds,
            optimiser_name=label,
        )
        return rep

    conf_g0 = _eval_conf("gen0", gen0_canon)
    conf_g1 = _eval_conf("gen1", gen1_canon)
    conf_g2 = _eval_conf("gen2_recursive", gen2_canon)
    conf_ctrl = _eval_conf("control_gen2", ctrl_canon)

    g0_n = float(conf_g0["aggregate"]["mean_nauc"])
    g1_n = float(conf_g1["aggregate"]["mean_nauc"])
    g2_n = float(conf_g2["aggregate"]["mean_nauc"])
    ctrl_n = float(conf_ctrl["aggregate"]["mean_nauc"])

    # Paired bootstrap CI comparing Recursive Gen 2 vs Matched-Budget Control Gen 2.
    ctrl_map = {(r["task_id"], r["seed"]): r["nauc"] for r in conf_ctrl["runs"]}
    paired_vs_ctrl = [r["nauc"] - ctrl_map[(r["task_id"], r["seed"])] for r in conf_g2["runs"]]
    ci_lo, ci_hi = evaluator_mod._bootstrap_ci95(paired_vs_ctrl, statistic="mean")
    mean_vs_ctrl = sum(paired_vs_ctrl) / len(paired_vs_ctrl)

    if mean_vs_ctrl > 0.005 and ci_lo > 0.0 and g2_n > g0_n:
        verdict = "positive"
    elif mean_vs_ctrl < -0.005 and ci_hi < 0.0:
        verdict = "negative"
    else:
        verdict = "inconclusive"

    return {
        "schema_version": "rtz-rsi-recursive-experiment-v1",
        "recursion_mechanism": "gen1_instantiated_as_outer_meta_optimiser_on_OPT-05",
        "verdict": verdict,
        "confirmation_salt_sha256": hashlib.sha256(confirmation_salt.encode("utf-8")).hexdigest(),
        "dev_inner_suite_digest": evaluator_mod.suite_digest(dev_inner),
        "confirmation_suite_digest": evaluator_mod.suite_digest(conf_suite),
        "budgets": {
            "outer_budget_per_phase": int(outer_budget),
            "inner_budget_evals": int(inner_budget),
            "inner_seeds": list(inner_seeds),
            "confirmation_seeds": list(confirmation_seeds),
        },
        "generations": [
            {
                "generation": 0,
                "label": "gen0",
                "sha256": _sha256_text(gen0_canon),
                "parent_sha256": None,
                "discovered_by": "reference_seed",
                "confirmation_nauc": g0_n,
                "outer_evals_used": 0,
                "inner_evals_used": 0,
            },
            {
                "generation": 1,
                "label": "gen1",
                "sha256": g1_search["best_sha256"],
                "parent_sha256": _sha256_text(gen0_canon),
                "discovered_by": "gen0_searching_OPT-05",
                "dev_nauc": g1_search["best_dev_nauc"],
                "confirmation_nauc": g1_n,
                "outer_evals_used": g1_search["outer_evals_used"],
                "inner_evals_used": g1_search["inner_evals_used"],
            },
            {
                "generation": 2,
                "label": "gen2_recursive",
                "sha256": g2_search["best_sha256"],
                "parent_sha256": g1_search["best_sha256"],
                "discovered_by": "gen1_searching_OPT-05",
                "dev_nauc": g2_search["best_dev_nauc"],
                "confirmation_nauc": g2_n,
                "outer_evals_used": g2_search["outer_evals_used"],
                "inner_evals_used": g2_search["inner_evals_used"],
            },
        ],
        "fixed_search_control": {
            "label": "control_gen2",
            "sha256": ctrl_search["best_sha256"],
            "discovered_by": "fixed_gen0_searching_OPT-05",
            "dev_nauc": ctrl_search["best_dev_nauc"],
            "confirmation_nauc": ctrl_n,
            "outer_evals_used": ctrl_search["outer_evals_used"],
            "inner_evals_used": ctrl_search["inner_evals_used"],
        },
        "gen2_vs_control_confirmation": {
            "mean_delta_nauc": round(mean_vs_ctrl, 6),
            "ci95_low": round(ci_lo, 6),
            "ci95_high": round(ci_hi, 6),
            "n_pairs": len(paired_vs_ctrl),
        },
        "gen2_vs_gen0_delta": round(g2_n - g0_n, 6),
        "total_compute_expenditure": {
            "outer_evals": (
                g1_search["outer_evals_used"]
                + g2_search["outer_evals_used"]
                + ctrl_search["outer_evals_used"]
            ),
            "inner_evals": (
                g1_search["inner_evals_used"]
                + g2_search["inner_evals_used"]
                + ctrl_search["inner_evals_used"]
            ),
        },
        "auto_deployed_to_production": False,
        "modified_evaluator": False,
        "modified_limits": False,
        "elapsed_seconds": round(time.monotonic() - start_mono, 4),
        "empirical_disclaimer": EMPIRICAL_DISCLAIMER,
    }


def rollback_to_generation(state_dir: Path, generation: int) -> dict[str, Any]:
    """Restore research archive head to an earlier verified generation without deleting history."""
    if type(generation) is not int or generation < 0:
        raise ValueError("generation must be a non-negative integer.")
    sdir = Path(state_dir)
    evidence_path = sdir / "evidence.json"
    if not evidence_path.is_file():
        raise FileNotFoundError(f"Meta-evolution evidence not found: {evidence_path}")
    evidence = json.loads(evidence_path.read_text(encoding="utf-8"))
    lineage = evidence.get("lineage", [])
    candidates = [r for r in lineage if r.get("generation") == generation and r.get("sha256")]
    if not candidates:
        raise ValueError(f"No verified lineage entry found for generation {generation}.")

    target = max(candidates, key=lambda r: (r.get("dev_nauc") or 0.0))
    rollback_entry = {
        "timestamp_utc": _utc_now(),
        "action": "rollback",
        "target_generation": generation,
        "restored_optimiser_id": target["optimiser_id"],
        "restored_sha256": target["sha256"],
        "history_preserved": True,
    }
    _append_jsonl(sdir / "checkpoints.jsonl", rollback_entry)
    head_doc = {
        "schema_version": SCHEMA_VERSION,
        "active_head": {
            "optimiser_id": target["optimiser_id"],
            "sha256": target["sha256"],
            "generation": generation,
            "confirmation_nauc": target.get("confirmation_nauc"),
        },
        "outcome": f"rolled_back_to_generation_{generation}",
        "auto_deployed_to_production": False,
        "updated_at_utc": rollback_entry["timestamp_utc"],
    }
    _atomic_write_json(sdir / "archive_head.json", head_doc)
    return head_doc
