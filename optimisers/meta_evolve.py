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
    use_outer_surrogate: bool = False,
    surrogate_pool_size: int = 6,
    surrogate_min_samples: int = 6,
    surrogate_blend_weight: float = 0.7,
    surrogate_archive: list[tuple[list[float], float]] | None = None,
) -> dict[str, Any]:
    """Run an `.sbean` v2 `#@kind opt` optimizer AS the outer meta-searcher over `OPT-05`.

    Tracks every outer and nested inner evaluation deterministically. Does NOT
    suppress mutation classes solely from aggregate-score ties; only prunes
    genuinely budget-infeasible kinds (`restart` when `stale_steps >= budget`,
    `islands` when `budget < 4`). When `use_outer_surrogate=True` (or when the
    outer `.sbean` itself enables `surrogate`), ranks candidate proposals via
    the fold-safe NW-RBF surrogate and records prospective predictions.
    """
    from . import interface as iface
    from . import obean as obean_mod

    rng = random.Random(rng_seed)
    seen_texts: list[str] = list(seed_pool)
    task_meta = getattr(getattr(meta_task, "space", None), "metadata", None)
    inner_budget_hint = (
        int(task_meta["budget_evals"])
        if isinstance(task_meta, dict) and isinstance(task_meta.get("budget_evals"), int)
        else None
    )
    aggregate_tie_counts: dict[str, list[int]] = {}
    behavioral_neutral_counts: dict[str, list[int]] = {}
    cand_lineage: dict[str, tuple[str, tuple[str, ...]]] = {}
    nauc_by_text: dict[str, float] = {}
    behavior_sig_by_text: dict[str, str] = {}
    outer_archive: list[tuple[list[float], float]] = list(surrogate_archive or [])
    prospective_outer_pairs: list[tuple[float, float]] = []
    outer_surrogate_selections = 0
    outer_surrogate_changed = 0

    def _meta_sample(r: random.Random) -> str:
        base = seen_texts[r.randrange(len(seen_texts))] if seen_texts else outer_opt_text
        chosen: list[str] = []
        child = obean_mod.mutate_sbean_opt_guided(
            base,
            r,
            parent_id=parent_id,
            race="OPT-05",
            active_budget=inner_budget_hint,
            neutral_counts=None,
            chosen_kinds_out=chosen,
        )
        cand_lineage[child] = (base, tuple(chosen))
        return child

    def _meta_mut(
        cand: Any,
        r: random.Random,
        *,
        scale: float = 0.15,
        rate: float = 0.5,
        swap_count: int = 1,
        op_kind: str = "gaussian",
    ) -> str:
        base = str(cand)
        chosen: list[str] = []
        child = obean_mod.mutate_sbean_opt_guided(
            base,
            r,
            scale=scale,
            rate=rate,
            swap_count=swap_count,
            op_kind=op_kind,
            parent_id=parent_id,
            race="OPT-05",
            active_budget=inner_budget_hint,
            neutral_counts=None,
            chosen_kinds_out=chosen,
        )
        cand_lineage[child] = (base, tuple(chosen))
        return child

    def _meta_xover(a: Any, b: Any, r: random.Random, *, mode: str = "uniform", blend_alpha: float = 0.5) -> str:
        return obean_mod.crossover_sbean_opt(str(a), str(b), r, mode=mode, blend_alpha=blend_alpha, parent_id=parent_id, race="OPT-05")

    meta_space = iface.SearchSpace(
        space_type="program",
        dimension=1,
        metadata={
            "family": "meta_sbean_opt",
            "generation": generation_label,
            "mutator": _meta_mut,
            "crossover": _meta_xover,
            "descriptor": lambda c: obean_mod.sbean_opt_behavior_descriptor(str(c), bins=4),
            "features": lambda c: obean_mod.sbean_opt_feature_vector(str(c)),
        },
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
    max_nested = getattr(meta_task, "max_nested_evals", None)

    step = 0
    while not tracker.over_budget():
        outer_sur_info: dict[str, Any] | None = None
        if use_outer_surrogate and len(outer_archive) >= int(surrogate_min_samples):
            pool_reqs = [opt.ask(1)[0] for _ in range(max(2, int(surrogate_pool_size)))]
            pool_feats = [
                (r.candidate, obean_mod.sbean_opt_feature_vector(str(r.candidate)))
                for r in pool_reqs
            ]
            chosen_idx, outer_sur_info = obean_mod.surrogate_select_candidate(
                pool_feats,
                outer_archive,
                min_samples=surrogate_min_samples,
                blend_weight=surrogate_blend_weight,
                maximize=True,
            )
            req = pool_reqs[chosen_idx]
            if outer_sur_info["used"]:
                outer_surrogate_selections += 1
                if outer_sur_info["changed_from_first"]:
                    outer_surrogate_changed += 1
        else:
            reqs = opt.ask(1)
            if not reqs:
                break
            req = reqs[0]
        step += 1
        cand_text = str(req.candidate)
        cand_sha = _sha256_text(cand_text)
        cand_mut_rate = None
        cand_mut_scale = None
        try:
            cp = obean_mod.parse_optimiser_source(cand_text, allow_legacy_obean=True)
            cand_mut_rate = float(cp.spec["mutation"]["rate"])
            cand_mut_scale = float(cp.spec["mutation"]["scale"])
            cand_sha = cp.sha256
        except Exception:
            pass
        sur_info = outer_sur_info if outer_sur_info is not None else dict(opt._last_surrogate_info)
        nested_rem = (
            None if max_nested is None else max(0, int(max_nested) - total_inner_evals)
        )
        fb = meta_task.evaluate(
            cand_text, eval_index=step, nested_budget_remaining=nested_rem
        )
        tracker.charge(fb)
        opt.tell([req], [fb])
        inner_used = int(fb.metadata.get("inner_evals_used", 0))
        total_inner_evals += inner_used
        if fb.valid and math.isfinite(float(fb.objective)):
            nauc = float(fb.metadata.get("mean_nauc", max(0.0, 1.0 - float(fb.objective))))
            if sur_info.get("used") and sur_info.get("pred_chosen") is not None:
                if outer_sur_info is not None:
                    prospective_outer_pairs.append((float(sur_info["pred_chosen"]), nauc))
            outer_archive.append((obean_mod.sbean_opt_feature_vector(cand_text), nauc))
            nauc_by_text[cand_text] = nauc
            beh_sig = None
            if "per_task_scores" in fb.metadata or "per_task_nauc" in fb.metadata:
                beh_sig = _sha256_text(
                    _canonical_json(fb.metadata.get("per_task_scores") or fb.metadata.get("per_task_nauc"))
                )
                behavior_sig_by_text[cand_text] = beh_sig
            lin = cand_lineage.pop(cand_text, None)
            p_sha = None
            kinds_used: tuple[str, ...] = ()
            if lin is not None:
                p_text, kinds_used = lin
                p_sha = _sha256_text(p_text)[:16]
                p_nauc = nauc_by_text.get(p_text)
                if p_nauc is not None:
                    is_agg_tie = abs(nauc - p_nauc) <= 1e-9
                    p_bsig = behavior_sig_by_text.get(p_text)
                    is_beh_neutral = (
                        beh_sig is not None and p_bsig is not None and beh_sig == p_bsig
                    )
                    for mk in kinds_used:
                        t_entry = aggregate_tie_counts.setdefault(mk, [0, 0])
                        if is_agg_tie:
                            t_entry[0] += 1
                        t_entry[1] += 1
                        b_entry = behavioral_neutral_counts.setdefault(mk, [0, 0])
                        if is_beh_neutral:
                            b_entry[0] += 1
                        b_entry[1] += 1
            is_new_best = nauc > best_nauc
            trace.append({
                "step": step,
                "candidate_sha256": cand_sha[:16],
                "parent_sha256": p_sha,
                "tag": req.tag,
                "op_kind": opt._last_op,
                "mutation_kinds": list(kinds_used),
                "mutation_rate": cand_mut_rate,
                "mutation_scale": cand_mut_scale,
                "surrogate_used": bool(sur_info.get("used")),
                "surrogate_chosen_index": int(sur_info.get("chosen_index", 0)),
                "surrogate_changed_from_first": bool(sur_info.get("changed_from_first", False)),
                "surrogate_pred_before_eval": sur_info.get("pred_chosen"),
                "nauc": round(nauc, 6),
                "inner_evals_used": inner_used,
                "is_new_best": is_new_best,
            })
            if is_new_best:
                best_nauc = nauc
                best_text = cand_text
                seen_texts.append(cand_text)
    if best_text is None:
        best_text = outer_opt_text
        best_nauc = 0.0
    opt_sur_diag = opt.surrogate_diagnostics()
    if use_outer_surrogate:
        p_preds = [p for p, _y in prospective_outer_pairs]
        p_trues = [y for _p, y in prospective_outer_pairs]
        p_rho = obean_mod.spearman_tie_aware(p_preds, p_trues)
        p_pw = obean_mod.pairwise_ranking_accuracy(p_preds, p_trues)
        opt_sur_diag = {
            **opt_sur_diag,
            "outer_surrogate_enabled": True,
            "outer_surrogate_selections": outer_surrogate_selections,
            "outer_surrogate_changed_from_first": outer_surrogate_changed,
            "outer_n_prospective": len(prospective_outer_pairs),
            "outer_prospective_spearman_tie_aware": round(p_rho, 4) if p_rho is not None else None,
            "outer_prospective_pairwise_accuracy": round(p_pw, 4) if p_pw is not None else None,
        }
    return {
        "best_text": best_text,
        "best_sha256": _sha256_text(best_text),
        "best_dev_nauc": round(best_nauc, 6),
        "outer_evals_used": int(tracker.evals_used),
        "inner_evals_used": int(total_inner_evals),
        "trace": trace,
        "opt_surrogate_diagnostics": opt_sur_diag,
        "aggregate_tie_counts": {k: {"ties": v[0], "trials": v[1]} for k, v in sorted(aggregate_tie_counts.items())},
        "behavioral_neutral_counts": {k: {"neutral": v[0], "trials": v[1]} for k, v in sorted(behavioral_neutral_counts.items())},
        "outer_archive": outer_archive,
    }


def _random_meta_search(
    gen0_canon: str,
    meta_task: Any,
    *,
    outer_budget: int,
    rng_seed: int,
    wall_budget_s: float = 30.0,
) -> dict[str, Any]:
    """Matched-budget pure random mutation control over OPT-05 (zero selection guidance)."""
    from . import interface as iface
    from . import obean as obean_mod

    rng = random.Random(rng_seed)
    tracker = iface.BudgetTracker(max_evals=outer_budget, max_wall_seconds=wall_budget_s)
    best_text = gen0_canon
    best_nauc = -1.0
    total_inner_evals = 0
    max_nested = getattr(meta_task, "max_nested_evals", None)
    pool = sorted(obean_mod.BUILTIN_SBEAN_OPT_PROGRAMS.values())
    step = 0
    while not tracker.over_budget():
        step += 1
        base = pool[rng.randrange(len(pool))]
        cand_text = obean_mod.mutate_sbean_opt(base, rng, parent_id="random_ctrl", race="OPT-05")
        nested_rem = None if max_nested is None else max(0, int(max_nested) - total_inner_evals)
        fb = meta_task.evaluate(cand_text, eval_index=step, nested_budget_remaining=nested_rem)
        tracker.charge(fb)
        inner_used = int(fb.metadata.get("inner_evals_used", 0))
        total_inner_evals += inner_used
        if fb.valid and math.isfinite(float(fb.objective)):
            nauc = float(fb.metadata.get("mean_nauc", max(0.0, 1.0 - float(fb.objective))))
            if nauc > best_nauc:
                best_nauc = nauc
                best_text = cand_text
    if best_nauc < 0.0:
        best_nauc = 0.0
    return {
        "best_text": best_text,
        "best_sha256": _sha256_text(best_text),
        "best_dev_nauc": round(best_nauc, 6),
        "outer_evals_used": int(tracker.evals_used),
        "inner_evals_used": int(total_inner_evals),
    }


def _cohens_d_paired(deltas: Sequence[float]) -> float:
    n = len(deltas)
    if n < 2:
        return 0.0
    mean_d = sum(deltas) / n
    var = sum((x - mean_d) ** 2 for x in deltas) / (n - 1)
    sd = math.sqrt(var)
    if sd <= 1e-12:
        return 0.0
    return mean_d / sd


def measure_rsi_diagnostics(
    seed_texts: Sequence[str],
    probe_tasks: Sequence[Any],
    *,
    budget_evals: int = 16,
    n_mutations_per_seed: int = 6,
    rng_seed: int = 20261230,
) -> dict[str, Any]:
    """Measure behavioral neutrality, effective vs nominal diversity, and surrogate rank calibration."""
    from . import evaluator as evaluator_mod
    from . import obean as obean_mod

    rng = random.Random(rng_seed)
    n_total = 0
    n_syntactic_distinct = 0
    n_neutral = 0
    n_agg_ties = 0
    all_syn_hashes: set[str] = set()
    all_beh_hashes: set[str] = set()
    feat_rows: list[tuple[list[float], float]] = []
    neutral_counts: dict[str, list[int]] = {}
    agg_tie_counts: dict[str, list[int]] = {}

    def _behavior_sig(text: str) -> tuple[str, float]:
        rep = evaluator_mod.evaluate_optimiser(
            lambda sp, *, seed=0, b=budget_evals, _t=text: obean_mod.SbeanOptimiser(
                _t, sp, seed=seed, budget_evals=b, allow_legacy_obean=True
            ),
            probe_tasks,
            budget_evals=budget_evals,
            wall_budget_s=10.0,
            seeds=(0,),
            optimiser_name="diag",
        )
        # Full per-task curve/score trajectory (distinguishes behavioral equivalence from aggregate ties).
        traj = tuple(
            (r["task_id"], r["nauc"], r["final_norm_score"], tuple(r.get("best_so_far_curve", ())))
            for r in rep["runs"]
        )
        return _sha256_text(json.dumps(traj, separators=(",", ":"))), float(rep["aggregate"]["mean_nauc"])

    for base_text in seed_texts:
        base_prog = obean_mod.parse_optimiser_source(base_text, allow_legacy_obean=True)
        base_sig, base_nauc = _behavior_sig(base_prog.canonical_text)
        all_syn_hashes.add(base_prog.sha256)
        all_beh_hashes.add(base_sig)
        feat_rows.append((obean_mod.sbean_opt_feature_vector(base_prog.canonical_text), base_nauc))
        for _ in range(n_mutations_per_seed):
            n_total += 1
            chosen_kinds: list[str] = []
            # Do NOT suppress mutation kinds solely because of equal aggregate fitness.
            child = obean_mod.mutate_sbean_opt_guided(
                base_prog.canonical_text,
                rng,
                race="OPT-05",
                active_budget=budget_evals,
                neutral_counts=None,
                chosen_kinds_out=chosen_kinds,
            )
            c_prog = obean_mod.parse_optimiser_source(child, allow_legacy_obean=True)
            all_syn_hashes.add(c_prog.sha256)
            if c_prog.sha256 != base_prog.sha256:
                n_syntactic_distinct += 1
            c_sig, c_nauc = _behavior_sig(c_prog.canonical_text)
            all_beh_hashes.add(c_sig)
            feat_rows.append((obean_mod.sbean_opt_feature_vector(c_prog.canonical_text), c_nauc))
            is_agg_tie = c_prog.sha256 != base_prog.sha256 and abs(c_nauc - base_nauc) <= 1e-9
            is_neutral = c_prog.sha256 != base_prog.sha256 and c_sig == base_sig
            if is_agg_tie:
                n_agg_ties += 1
            if is_neutral:
                n_neutral += 1
            if c_prog.sha256 != base_prog.sha256:
                for mk in chosen_kinds:
                    t_entry = agg_tie_counts.setdefault(mk, [0, 0])
                    if is_agg_tie:
                        t_entry[0] += 1
                    t_entry[1] += 1
                    entry = neutral_counts.setdefault(mk, [0, 0])
                    if is_neutral:
                        entry[0] += 1
                    entry[1] += 1

    # Leave-one-out AND prospective (walk-forward out-of-sample) RBF surrogate rank calibration.
    preds: list[float] = []
    trues: list[float] = []
    if len(feat_rows) >= 6:
        for idx, (xv, ytrue) in enumerate(feat_rows):
            pred_mean, _var, _min_d = obean_mod.nw_rbf_predict(feat_rows, xv, exclude_index=idx)
            preds.append(pred_mean)
            trues.append(ytrue)
    surr_spearman = obean_mod.spearman_tie_aware(preds, trues)

    prosp_preds: list[float] = []
    prosp_trues: list[float] = []
    if len(feat_rows) >= 8:
        for idx in range(6, len(feat_rows)):
            xv, ytrue = feat_rows[idx]
            pred_mean, _var, _min_d = obean_mod.nw_rbf_predict(feat_rows[:idx], xv)
            prosp_preds.append(pred_mean)
            prosp_trues.append(ytrue)
    prosp_spearman = obean_mod.spearman_tie_aware(prosp_preds, prosp_trues)
    prosp_pw_acc = obean_mod.pairwise_ranking_accuracy(prosp_preds, prosp_trues)

    suppressed_kinds = sorted(
        k for k, (nn, nt) in neutral_counts.items() if nt >= 3 and (nn / nt) >= 0.9
    )
    return {
        "n_mutations_tested": n_total,
        "n_syntactic_distinct_mutations": n_syntactic_distinct,
        "n_behaviorally_neutral_mutations": n_neutral,
        "n_aggregate_tie_mutations": n_agg_ties,
        "neutral_mutation_rate": round(n_neutral / max(1, n_syntactic_distinct), 4),
        "aggregate_tie_rate": round(n_agg_ties / max(1, n_syntactic_distinct), 4),
        "nominal_unique_strategies": len(all_syn_hashes),
        "effective_unique_behaviors": len(all_beh_hashes),
        "effective_to_nominal_diversity_ratio": round(len(all_beh_hashes) / max(1, len(all_syn_hashes)), 4),
        "surrogate_loo_spearman": round(surr_spearman, 4) if surr_spearman is not None else None,
        "surrogate_prospective_spearman": round(prosp_spearman, 4) if prosp_spearman is not None else None,
        "surrogate_prospective_pairwise_accuracy": round(prosp_pw_acc, 4) if prosp_pw_acc is not None else None,
        "n_surrogate_samples": len(feat_rows),
        "n_prospective_samples": len(prosp_preds),
        "neutral_counts_by_kind": {k: {"neutral": v[0], "trials": v[1]} for k, v in sorted(neutral_counts.items())},
        "aggregate_tie_counts_by_kind": {k: {"ties": v[0], "trials": v[1]} for k, v in sorted(agg_tie_counts.items())},
        "suppressed_kinds": suppressed_kinds,
    }


def run_recursive_rsi_experiment(
    gen0_sbean_text: str,
    *,
    confirmation_salt: str,
    n_generations: int = 2,
    outer_budget: int = 6,
    inner_budget: int = 24,
    inner_seeds: tuple[int, ...] = (0, 1),
    confirmation_seeds: tuple[int, ...] = (100, 101),
    rng_seed: int = 20261230,
    wall_budget_s: float = 120.0,
    include_transfer: bool = False,
    n_reps: int = 1,
) -> dict[str, Any]:
    """Genuine bounded recursive experiment: Gen 0 -> Gen 1 -> ... -> Gen N vs matched controls.

    Uses a stateless OPT-05 task object (per-competitor nested accounting), compares
    against BOTH a matched-budget fixed-search control (Gen 0 searching from [gen0]
    ONLY for equal total `n_generations * outer_budget`, zero peeking at Gen 1+) and
    a matched-budget random-search control, and reports paired bootstrap 95% CI,
    Cohen's d, full compute/overhead, and optional transfer onto real RtZ tasks.
    Never manufactures a positive result — reports `positive` | `inconclusive` | `negative`.
    """
    assert_production_promotion_disabled()
    from . import benchmarks as benchmarks_mod
    from . import evaluator as evaluator_mod
    from . import library as library_mod
    from . import obean as obean_mod

    if type(n_generations) is not int or n_generations < 2:
        raise ValueError("n_generations must be an integer >= 2")

    start_mono = time.monotonic()
    val0 = obean_mod.validate_obean(gen0_sbean_text, allow_legacy_obean=True)
    if not val0.valid:
        raise ValueError(f"Gen 0 optimizer invalid: {'; '.join(val0.errors)}")
    gen0_canon = obean_mod.parse_optimiser_source(gen0_sbean_text, allow_legacy_obean=True).canonical_text

    # Disjoint 5-task inner dev sub-suite vs freshly salted confirmation suite.
    dev_inner = [
        benchmarks_mod._make_continuous_task(
            "rastrigin", benchmarks_mod._rastrigin, split="dev", seed=rng_seed, dim=4, rotated=True
        ),
        benchmarks_mod.get_n03_optimiser_task(seed=rng_seed, split="dev"),
        benchmarks_mod._make_bin_packing_task(split="dev", seed=rng_seed),
        benchmarks_mod._make_cse_task(split="dev", seed=rng_seed),
        benchmarks_mod.get_a01_causal_band_task(split="dev", seed=rng_seed),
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
        benchmarks_mod._make_cse_task(
            split="fresh_confirmation", seed=rng_seed, confirmation_salt=confirmation_salt
        ),
        benchmarks_mod.get_a01_causal_band_task(
            split="fresh_confirmation", seed=rng_seed, confirmation_salt=confirmation_salt
        ),
    ]
    total_outer_ctrl = n_generations * outer_budget
    max_nested = max(2000, total_outer_ctrl * inner_budget * len(dev_inner) * len(inner_seeds) * 2)

    # One single immutable stateless OPT-05 task reused fairly across ALL phases.
    meta_task = benchmarks_mod.make_meta_optimiser_task(
        dev_inner,
        budget_evals=inner_budget,
        seed=rng_seed,
        split="dev",
        inner_seeds=inner_seeds,
        max_nested_evals=max_nested,
    )

    per_phase_wall = max(5.0, wall_budget_s / float(n_generations + 2))
    cur_opt = gen0_canon
    seed_pool = [gen0_canon]
    cur_parent_id = "gen0"
    cur_parent_sha = _sha256_text(gen0_canon)
    gen_records: list[dict[str, Any]] = [
        {
            "generation": 0,
            "label": "gen0",
            "sha256": cur_parent_sha,
            "parent_sha256": None,
            "discovered_by": "reference_seed",
            "best_text": gen0_canon,
            "dev_nauc": None,
            "outer_evals_used": 0,
            "inner_evals_used": 0,
        }
    ]
    total_rec_outer = 0
    total_rec_inner = 0
    for g in range(1, n_generations + 1):
        search_res = _meta_search_with_optimiser(
            cur_opt,
            seed_pool,
            meta_task,
            outer_budget=outer_budget,
            rng_seed=rng_seed + g,
            parent_id=cur_parent_id,
            generation_label=g,
            wall_budget_s=per_phase_wall,
        )
        g_canon = obean_mod.parse_optimiser_source(search_res["best_text"], allow_legacy_obean=True).canonical_text
        discovered_by = f"{cur_parent_id}_searching_OPT-05"
        gen_records.append({
            "generation": g,
            "label": f"gen{g}_recursive" if g == n_generations else f"gen{g}",
            "sha256": search_res["best_sha256"],
            "parent_sha256": cur_parent_sha,
            "discovered_by": discovered_by,
            "best_text": g_canon,
            "dev_nauc": search_res["best_dev_nauc"],
            "outer_evals_used": search_res["outer_evals_used"],
            "inner_evals_used": search_res["inner_evals_used"],
        })
        total_rec_outer += search_res["outer_evals_used"]
        total_rec_inner += search_res["inner_evals_used"]
        cur_opt = g_canon
        seed_pool.append(g_canon)
        cur_parent_id = f"gen{g}"
        cur_parent_sha = search_res["best_sha256"]

    # Matched-budget fixed-search control: fixed Gen 0 from [gen0_canon] ONLY (zero peeking at Gen 1+).
    ctrl_search = _meta_search_with_optimiser(
        gen0_canon,
        [gen0_canon],
        meta_task,
        outer_budget=total_outer_ctrl,
        rng_seed=rng_seed + 100,
        parent_id="gen0_control",
        generation_label=n_generations,
        wall_budget_s=max(10.0, per_phase_wall * n_generations),
    )
    ctrl_canon = obean_mod.parse_optimiser_source(ctrl_search["best_text"], allow_legacy_obean=True).canonical_text

    # Matched-budget random-search control.
    rand_search = _random_meta_search(
        gen0_canon,
        meta_task,
        outer_budget=total_outer_ctrl,
        rng_seed=rng_seed + 200,
        wall_budget_s=max(10.0, per_phase_wall * n_generations),
    )
    rand_canon = obean_mod.parse_optimiser_source(rand_search["best_text"], allow_legacy_obean=True).canonical_text

    # Independent evaluation on freshly salted confirmation suite (withheld during search).
    def _eval_conf(label: str, text: str) -> dict[str, Any]:
        return evaluator_mod.evaluate_optimiser(
            lambda space, *, seed=0, budget_evals=inner_budget, _t=text: obean_mod.SbeanOptimiser(
                _t, space, seed=seed, budget_evals=budget_evals, allow_legacy_obean=True
            ),
            conf_suite,
            budget_evals=inner_budget,
            wall_budget_s=10.0,
            seeds=confirmation_seeds,
            optimiser_name=label,
        )

    conf_reports: list[dict[str, Any]] = []
    out_generations: list[dict[str, Any]] = []
    for rec in gen_records:
        rep = _eval_conf(rec["label"], rec["best_text"])
        conf_reports.append(rep)
        out_generations.append({
            "generation": rec["generation"],
            "label": rec["label"],
            "sha256": rec["sha256"],
            "parent_sha256": rec["parent_sha256"],
            "discovered_by": rec["discovered_by"],
            "dev_nauc": rec["dev_nauc"],
            "confirmation_nauc": rep["aggregate"]["mean_nauc"],
            "confirmation_ci95": [rep["multi_seed_summary"]["ci95_low"], rep["multi_seed_summary"]["ci95_high"]],
            "optimiser_overhead_s": rep["aggregate"]["mean_optimiser_overhead_s"],
            "outer_evals_used": rec["outer_evals_used"],
            "inner_evals_used": rec["inner_evals_used"],
        })

    conf_ctrl = _eval_conf("control_fixed_gen0", ctrl_canon)
    conf_rand = _eval_conf("control_random_search", rand_canon)

    # Best conventional baseline on identical freshly salted confirmation suite.
    conv_scores: dict[str, float] = {}
    best_conv_name = "simulated_annealing"
    best_conv_nauc = -1.0
    for cname in ("local_search", "simulated_annealing", "uniform_random"):
        crep = evaluator_mod.evaluate_optimiser(
            lambda space, *, seed=0, _n=cname: library_mod.get_optimiser(_n, space, seed=seed),
            conf_suite,
            budget_evals=inner_budget,
            wall_budget_s=10.0,
            seeds=confirmation_seeds,
            optimiser_name=cname,
        )
        cn = float(crep["aggregate"]["mean_nauc"])
        conv_scores[cname] = cn
        if cn > best_conv_nauc:
            best_conv_nauc = cn
            best_conv_name = cname

    conf_g0 = conf_reports[0]
    conf_final = conf_reports[-1]
    g0_n = float(conf_g0["aggregate"]["mean_nauc"])
    gf_n = float(conf_final["aggregate"]["mean_nauc"])
    ctrl_n = float(conf_ctrl["aggregate"]["mean_nauc"])
    rand_n = float(conf_rand["aggregate"]["mean_nauc"])

    def _paired(a: dict[str, Any], b: dict[str, Any]) -> dict[str, Any]:
        bmap = {(r["task_id"], r["seed"]): r["nauc"] for r in b["runs"]}
        deltas = [r["nauc"] - bmap[(r["task_id"], r["seed"])] for r in a["runs"]]
        lo, hi = evaluator_mod._bootstrap_ci95(deltas, statistic="mean")
        return {
            "mean_delta_nauc": round(sum(deltas) / len(deltas), 6),
            "ci95_low": round(lo, 6),
            "ci95_high": round(hi, 6),
            "cohens_d": round(_cohens_d_paired(deltas), 4),
            "n_pairs": len(deltas),
        }

    vs_ctrl = _paired(conf_final, conf_ctrl)
    vs_rand = _paired(conf_final, conf_rand)
    vs_g0 = _paired(conf_final, conf_g0)

    if vs_ctrl["mean_delta_nauc"] > 0.005 and vs_ctrl["ci95_low"] > 0.0 and gf_n > g0_n:
        verdict = "positive"
    elif vs_ctrl["mean_delta_nauc"] < -0.005 and vs_ctrl["ci95_high"] < 0.0:
        verdict = "negative"
    else:
        verdict = "inconclusive"

    transfer: dict[str, Any] | None = None
    if include_transfer:
        real_rtz = [
            benchmarks_mod.get_n03_optimiser_task(seed=rng_seed + 50, split="fresh_confirmation", confirmation_salt=confirmation_salt),
            benchmarks_mod.get_m03_optimiser_task(seed=rng_seed + 50, split="fresh_confirmation", confirmation_salt=confirmation_salt),
            benchmarks_mod.get_a01_causal_band_task(seed=rng_seed + 50, split="fresh_confirmation", confirmation_salt=confirmation_salt),
            benchmarks_mod.get_o02_topk_network_task(seed=rng_seed + 50, split="fresh_confirmation", confirmation_salt=confirmation_salt),
        ]
        tr_g0 = evaluator_mod.evaluate_optimiser(
            lambda sp, *, seed=0, budget_evals=32, _t=gen0_canon: obean_mod.SbeanOptimiser(_t, sp, seed=seed, budget_evals=budget_evals, allow_legacy_obean=True),
            real_rtz, budget_evals=32, wall_budget_s=10.0, seeds=confirmation_seeds, optimiser_name="gen0_transfer",
        )
        tr_gf = evaluator_mod.evaluate_optimiser(
            lambda sp, *, seed=0, budget_evals=32, _t=cur_opt: obean_mod.SbeanOptimiser(_t, sp, seed=seed, budget_evals=budget_evals, allow_legacy_obean=True),
            real_rtz, budget_evals=32, wall_budget_s=10.0, seeds=confirmation_seeds, optimiser_name="gen_final_transfer",
        )
        transfer = {
            "suite_digest": evaluator_mod.suite_digest(real_rtz),
            "tasks": [t.task_id for t in real_rtz],
            "budget_evals": 32,
            "gen0_mean_nauc": tr_g0["aggregate"]["mean_nauc"],
            "gen_final_mean_nauc": tr_gf["aggregate"]["mean_nauc"],
            "paired_delta": _paired(tr_gf, tr_g0),
            "per_task_gen0": {k: v["mean_nauc"] for k, v in tr_g0["per_family_results"].items()},
            "per_task_gen_final": {k: v["mean_nauc"] for k, v in tr_gf["per_family_results"].items()},
        }

    # Same-seed-pool meta-searcher head-to-head: does Gen N actually search OPT-05 better than Gen 0?
    rep_deltas_vs_ctrl: list[float] = []
    rep_deltas_vs_g0: list[float] = []
    rep_summaries: list[dict[str, Any]] = []
    if n_reps >= 2:
        for r_idx in range(n_reps):
            r_seed = rng_seed + 1000 * (r_idx + 1)
            r_rec = _meta_search_with_optimiser(
                cur_opt, [gen0_canon], meta_task, outer_budget=outer_budget,
                rng_seed=r_seed, parent_id="gen0_h2h_final", generation_label=n_generations, wall_budget_s=per_phase_wall,
            )
            r_g0 = _meta_search_with_optimiser(
                gen0_canon, [gen0_canon], meta_task, outer_budget=outer_budget,
                rng_seed=r_seed, parent_id="gen0_h2h_base", generation_label=1, wall_budget_s=per_phase_wall,
            )
            r_rand = _random_meta_search(
                gen0_canon, meta_task, outer_budget=outer_budget, rng_seed=r_seed + 50, wall_budget_s=per_phase_wall,
            )
            c_rec = _eval_conf(f"rep{r_idx}_final", r_rec["best_text"])
            c_g0 = _eval_conf(f"rep{r_idx}_gen0", r_g0["best_text"])
            c_rand = _eval_conf(f"rep{r_idx}_rand", r_rand["best_text"])
            d_g0 = float(c_rec["aggregate"]["mean_nauc"]) - float(c_g0["aggregate"]["mean_nauc"])
            d_rand = float(c_rec["aggregate"]["mean_nauc"]) - float(c_rand["aggregate"]["mean_nauc"])
            rep_deltas_vs_g0.append(round(d_g0, 6))
            rep_deltas_vs_ctrl.append(round(d_rand, 6))
            rep_summaries.append({
                "rep": r_idx,
                "final_searcher_confirm_nauc": c_rec["aggregate"]["mean_nauc"],
                "gen0_searcher_confirm_nauc": c_g0["aggregate"]["mean_nauc"],
                "random_searcher_confirm_nauc": c_rand["aggregate"]["mean_nauc"],
                "delta_final_vs_gen0": round(d_g0, 6),
                "delta_final_vs_random": round(d_rand, 6),
            })

    diagnostics = measure_rsi_diagnostics(
        [gen0_canon, cur_opt], dev_inner, budget_evals=inner_budget, n_mutations_per_seed=5, rng_seed=rng_seed + 77
    )
    diagnostics["dev_to_confirm_gap"] = (
        round(float(gen_records[-1]["dev_nauc"]) - gf_n, 6)
        if isinstance(gen_records[-1].get("dev_nauc"), (int, float))
        else None
    )

    return {
        "schema_version": "rtz-rsi-recursive-experiment-v2",
        "recursion_mechanism": "gen_k_instantiated_as_outer_meta_optimiser_on_stateless_OPT-05_guided",
        "verdict": verdict,
        "confirmation_salt_sha256": hashlib.sha256(confirmation_salt.encode("utf-8")).hexdigest(),
        "dev_inner_suite_digest": evaluator_mod.suite_digest(dev_inner),
        "confirmation_suite_digest": evaluator_mod.suite_digest(conf_suite),
        "budgets": {
            "n_generations": int(n_generations),
            "n_reps": int(n_reps),
            "outer_budget_per_phase": int(outer_budget),
            "control_total_outer_budget": int(total_outer_ctrl),
            "inner_budget_evals": int(inner_budget),
            "inner_seeds": list(inner_seeds),
            "confirmation_seeds": list(confirmation_seeds),
            "max_nested_evals_per_competitor": int(max_nested),
        },
        "generations": out_generations,
        "best_evolved_sbean_text": cur_opt,
        "fixed_search_control": {
            "label": "control_fixed_gen0",
            "sha256": ctrl_search["best_sha256"],
            "discovered_by": "fixed_gen0_searching_OPT-05_no_peeking",
            "dev_nauc": ctrl_search["best_dev_nauc"],
            "confirmation_nauc": ctrl_n,
            "confirmation_ci95": [conf_ctrl["multi_seed_summary"]["ci95_low"], conf_ctrl["multi_seed_summary"]["ci95_high"]],
            "outer_evals_used": ctrl_search["outer_evals_used"],
            "inner_evals_used": ctrl_search["inner_evals_used"],
        },
        "random_search_control": {
            "label": "control_random_search",
            "sha256": rand_search["best_sha256"],
            "discovered_by": "uniform_random_mutations_OPT-05",
            "dev_nauc": rand_search["best_dev_nauc"],
            "confirmation_nauc": rand_n,
            "confirmation_ci95": [conf_rand["multi_seed_summary"]["ci95_low"], conf_rand["multi_seed_summary"]["ci95_high"]],
            "outer_evals_used": rand_search["outer_evals_used"],
            "inner_evals_used": rand_search["inner_evals_used"],
        },
        "conventional_baselines": {
            "scores": conv_scores,
            "best_name": best_conv_name,
            "best_confirmation_nauc": best_conv_nauc,
        },
        "gen2_vs_control_confirmation": vs_ctrl,
        "final_vs_random_confirmation": vs_rand,
        "final_vs_gen0_confirmation": vs_g0,
        "gen2_vs_gen0_delta": round(gf_n - g0_n, 6),
        "head_to_head_reps": rep_summaries,
        "head_to_head_summary": {
            "n_reps": len(rep_summaries),
            "mean_delta_final_vs_gen0": round(sum(rep_deltas_vs_g0) / len(rep_deltas_vs_g0), 6) if rep_deltas_vs_g0 else None,
            "mean_delta_final_vs_random": round(sum(rep_deltas_vs_ctrl) / len(rep_deltas_vs_ctrl), 6) if rep_deltas_vs_ctrl else None,
        },
        "diagnostics": diagnostics,
        "real_rtz_transfer": transfer,
        "total_compute_expenditure": {
            "outer_evals": total_rec_outer + ctrl_search["outer_evals_used"] + rand_search["outer_evals_used"],
            "inner_evals": total_rec_inner + ctrl_search["inner_evals_used"] + rand_search["inner_evals_used"],
            "recursive_outer_evals": total_rec_outer,
            "recursive_inner_evals": total_rec_inner,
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
