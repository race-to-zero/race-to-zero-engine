# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Structural/formal vs empirical verification gate for `.sbean` v2 (`#@kind opt`) optimizers.

Scientific contract:
- Strictly separates **structurally/formally verified properties**
  (`verified_properties`) from **empirical benchmark observations**.
- An optimizer's empirical benchmark score (e.g., NAUC) NEVER proves universal
  optimality, formal computational work reduction, or GPU wall-clock speedup.
- Downstream discoveries emitted by an optimizer (e.g., M03 `.sbean` programs)
  still require independent pinned Lean 4.14.0 verification via
  `checkers.pipeline.run_sbean_pipeline`.
- Zero collapsed `"verified": true` summary flag.
"""

from __future__ import annotations

import hashlib
import math
from typing import Any

from checkers import pipeline
from checkers.bean import sbean as rtz_sbean

ALLOWED_OPT_DIMS: frozenset[str] = frozenset({
    "obean_syntax_valid",
    "bounded_state_transitions",
    "bounded_execution_and_memory",
    "bounds_and_index_safety",
    "external_budget_compliance",
    "candidate_representation_valid",
    "downstream_m03_sbean_lean_check",
})

EMPIRICAL_DISCLAIMER = (
    "Empirical optimizer benchmark scores (e.g. NAUC) reflect observed finite-budget "
    "search behavior on the declared suite ONLY. They NEVER prove universal "
    "optimality, formal work reduction, or GPU wall-clock speedup."
)

_MAX_BYTES = rtz_sbean.MAX_SBEAN_OPT_BYTES
_MAX_LINES = rtz_sbean.MAX_SBEAN_OPT_LINES
_MAX_STATE_BYTES = rtz_sbean.MAX_SBEAN_OPT_STATE_BYTES
_MAX_HISTORY_ENTRIES = rtz_sbean.MAX_SBEAN_OPT_HISTORY_ENTRIES
_MAX_POP_SIZE = rtz_sbean.MAX_SBEAN_OPT_POP_SIZE
_MAX_ISLANDS = rtz_sbean.MAX_SBEAN_OPT_ISLANDS
_PROBE_BUDGET = 12
_PROBE_DIM = 4


def _sha256_text(text: str) -> str:
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def _prop(status: str, detail: str, method: str) -> dict[str, str]:
    return {"status": status, "method": method, "detail": detail}


def _check_finite_vector(vec: Any, dim: int, bounds: tuple[float, float]) -> tuple[bool, str]:
    if not isinstance(vec, (list, tuple)):
        return False, f"Candidate must be a sequence (got {type(vec).__name__})."
    if len(vec) != dim:
        return False, f"Candidate length {len(vec)} != expected dim {dim}."
    lo, hi = bounds
    for i, v in enumerate(vec):
        if isinstance(v, bool) or not isinstance(v, (int, float)):
            return False, f"Candidate[{i}] is non-numeric ({type(v).__name__})."
        if not math.isfinite(float(v)):
            return False, f"Candidate[{i}] is non-finite ({v!r})."
        if float(v) < lo - 1e-9 or float(v) > hi + 1e-9:
            return False, f"Candidate[{i}]={v} outside bounds [{lo}, {hi}]."
    return True, f"Valid finite vector of dim {dim} within [{lo}, {hi}]."


def _probe_obean_runtime(
    opt_text: str,
    *,
    probe_budget: int = _PROBE_BUDGET,
    probe_dim: int = _PROBE_DIM,
    allow_legacy_obean: bool = False,
) -> tuple[dict[str, str], dict[str, str]]:
    """Run an `SbeanOptimiser` through the exact `BudgetTracker` / `ask` / `tell` interface."""
    from . import interface as iface
    from . import obean as obean_mod

    bounds = tuple((-5.0, 5.0) for _ in range(probe_dim))
    space = iface.SearchSpace(space_type="continuous", dimension=probe_dim, bounds=bounds)
    tracker = iface.BudgetTracker(max_evals=probe_budget, max_wall_seconds=10.0)

    try:
        opt = obean_mod.SbeanOptimiser(
            opt_text, space, seed=0, budget_evals=probe_budget, allow_legacy_obean=allow_legacy_obean
        )
    except Exception as exc:
        err = f"Failed to instantiate SbeanOptimiser: {exc}"
        return (
            _prop("failed", err, "runtime_budget_probe"),
            _prop("failed", err, "runtime_candidate_probe"),
        )

    cand_errors: list[str] = []
    step = 0
    try:
        while not tracker.over_budget():
            reqs = opt.ask(1)
            if not reqs:
                break
            req = reqs[0]
            ok_v, v_msg = _check_finite_vector(req.candidate, probe_dim, (-5.0, 5.0))
            if not ok_v:
                cand_errors.append(f"step {step}: {v_msg}")
            if step == probe_budget // 2:
                fb = iface.EvaluationFeedback(objective=float("nan"), valid=False, cost_charged=1)
            elif step == probe_budget // 2 + 1:
                fb = iface.EvaluationFeedback(objective=float("inf"), valid=False, cost_charged=1)
            else:
                loss = float(sum(float(x) * float(x) for x in req.candidate)) if ok_v else 1e6
                fb = iface.EvaluationFeedback(objective=loss, valid=ok_v, cost_charged=1)
            tracker.charge(fb)
            opt.tell([req], [fb])
            step += 1

        # Verify state_dict round-trip and SHA-256 integrity.
        st = opt.state_dict()
        reloaded = obean_mod.SbeanOptimiser(
            opt_text, space, seed=99, budget_evals=probe_budget, allow_legacy_obean=allow_legacy_obean
        )
        reloaded.load_state_dict(st)
    except Exception as exc:
        return (
            _prop("failed", f"Optimizer crashed under hostile feedback probe: {exc}", "runtime_budget_probe"),
            _prop("failed", f"Candidate probe halted: {exc}", "runtime_candidate_probe"),
        )

    budget_ok = tracker.over_budget() and tracker.evals_used == probe_budget
    budget_detail = (
        f"External BudgetTracker halted cleanly at {tracker.evals_used}/{probe_budget} evals "
        f"(invalid_feedback={tracker.invalid_count}); state_dict SHA-256 verified and reloaded."
    )
    budget_prop = _prop("passed" if budget_ok else "failed", budget_detail, "runtime_budget_probe")
    if cand_errors:
        cand_prop = _prop("failed", "; ".join(cand_errors[:3]), "runtime_candidate_probe")
    else:
        cand_prop = _prop(
            "passed",
            f"All {step} proposed candidates were finite vectors of dim {probe_dim} inside (-5.0, 5.0).",
            "runtime_candidate_probe",
        )
    return budget_prop, cand_prop


def verify_optimiser_submission(
    obean_text: str,
    *,
    m03_candidate_sbean: str | None = None,
    replay_lean: bool = True,
    allow_legacy_obean: bool = False,
) -> dict[str, Any]:
    """Verify structural/formal properties of an `.sbean` v2 (`#@kind opt`) optimizer separately from empirical metrics."""
    if not isinstance(obean_text, str) or not obean_text.strip():
        return {
            "schema_version": "rtz-optimiser-verification-v1",
            "sbean_sha256": _sha256_text(obean_text or ""),
            "obean_sha256": _sha256_text(obean_text or ""),
            "profile": "invalid",
            "status": "failed",
            "structural_checks_passed": False,
            "verified_properties": {
                k: _prop("failed", "Empty .sbean opt submission.", "input_guard")
                for k in sorted(ALLOWED_OPT_DIMS)
            },
            "empirical_disclaimer": EMPIRICAL_DISCLAIMER,
            "empirical_status": "not_evaluated_here",
        }

    obean_sha = _sha256_text(obean_text)
    from . import obean as obean_mod

    verified_props: dict[str, dict[str, str]] = {}

    # 1. Syntax & AST safety validation via canonical `.sbean` v2 `#@kind opt` validator.
    val_res = obean_mod.validate_obean(obean_text, allow_legacy_obean=allow_legacy_obean)
    syntax_ok = bool(val_res.valid)
    doc = None
    if syntax_ok:
        try:
            doc = obean_mod.parse_optimiser_source(obean_text, allow_legacy_obean=allow_legacy_obean)
        except Exception as exc:
            syntax_ok = False
            verified_props["obean_syntax_valid"] = _prop("failed", str(exc), "sbean.parse_sbean_opt")
    if "obean_syntax_valid" not in verified_props:
        verified_props["obean_syntax_valid"] = _prop(
            "passed" if syntax_ok else "failed",
            f"Valid .sbean v2 #@kind opt (profile={val_res.profile}, ast_checked={val_res.ast_checked}, sha256={val_res.sha256[:16]}...)."
            if syntax_ok else "; ".join(val_res.errors),
            "sbean.validate_sbean",
        )

    if doc is not None and syntax_ok:
        spec = doc.spec
        state_budget = spec.get("state_budget", {})
        pop_size = spec.get("population_size", 1)
        num_islands = spec.get("num_islands", 1)
        max_hist = state_budget.get("max_history_entries", 0)
        max_state_bytes = state_budget.get("max_state_bytes", 0)
        mem = spec.get("memory", {})
        hist_win = mem.get("history_window", 0)

        # 2. Bounded state transitions.
        state_ok = (
            isinstance(pop_size, int) and 1 <= pop_size <= _MAX_POP_SIZE
            and isinstance(num_islands, int) and 1 <= num_islands <= _MAX_ISLANDS
            and isinstance(max_hist, int) and 0 <= max_hist <= _MAX_HISTORY_ENTRIES
            and isinstance(hist_win, int) and 0 <= hist_win <= max_hist
        )
        verified_props["bounded_state_transitions"] = _prop(
            "passed" if state_ok else "failed",
            f"pop_size={pop_size}/{_MAX_POP_SIZE}, num_islands={num_islands}/{_MAX_ISLANDS}, "
            f"history_window={hist_win}/{max_hist} (cap {_MAX_HISTORY_ENTRIES}).",
            "static_state_analysis",
        )

        # 3. Bounded execution & memory ceilings.
        raw_bytes = len(obean_text.encode("utf-8"))
        raw_lines = len(obean_text.splitlines())
        exec_ok = (
            raw_bytes <= _MAX_BYTES
            and raw_lines <= _MAX_LINES
            and isinstance(max_state_bytes, int) and 0 < max_state_bytes <= _MAX_STATE_BYTES
        )
        verified_props["bounded_execution_and_memory"] = _prop(
            "passed" if exec_ok else "failed",
            f"bytes={raw_bytes}/{_MAX_BYTES}, lines={raw_lines}/{_MAX_LINES}, "
            f"max_state_bytes={max_state_bytes}/{_MAX_STATE_BYTES}.",
            "static_resource_analysis",
        )

        # 4. Bounds & index safety (AST-checked by obean.py + explicit forbidden-token scan).
        forbidden = ("__import__", "eval(", "exec(", "subprocess", "os.system", "open(", "socket", "callback")
        hits = [tok for tok in forbidden if tok in obean_text.lower()]
        verified_props["bounds_and_index_safety"] = _prop(
            "passed" if (val_res.ast_checked and not hits) else "failed",
            "AST expression check passed; no dynamic imports, eval/exec, subprocess, I/O, or callbacks."
            if (val_res.ast_checked and not hits) else f"Safety issue (ast_checked={val_res.ast_checked}, hits={hits}).",
            "obean_ast_and_safety_scan",
        )

        # 5 & 6. Runtime budget compliance & candidate validity under external BudgetTracker.
        budget_prop, cand_prop = _probe_obean_runtime(
            obean_text, allow_legacy_obean=allow_legacy_obean
        )
        verified_props["external_budget_compliance"] = budget_prop
        verified_props["candidate_representation_valid"] = cand_prop
    else:
        for key in (
            "bounded_state_transitions",
            "bounded_execution_and_memory",
            "bounds_and_index_safety",
            "external_budget_compliance",
            "candidate_representation_valid",
        ):
            verified_props[key] = _prop(
                "failed", "Skipped because .sbean (#@kind opt) syntax/validation failed.", "gate"
            )

    # 7. Optional downstream M03 `.sbean` Lean 4.14.0 verification.
    downstream_result: dict[str, Any] | None = None
    if m03_candidate_sbean is not None:
        downstream_result = pipeline.run_sbean_pipeline(
            m03_candidate_sbean,
            replay_lean=replay_lean,
        )
        m_status = downstream_result["dimensions"]["mathematical_correctness"]["status"]
        verified_props["downstream_m03_sbean_lean_check"] = _prop(
            m_status,
            f"M03 candidate cost={downstream_result['derived_cost']} "
            f"(eligible_for_record={downstream_result['eligible_for_record']}); "
            f"{downstream_result['dimensions']['mathematical_correctness']['detail']}",
            "checkers.pipeline+lean4.14.0" if replay_lean else "checkers.pipeline",
        )
    else:
        verified_props["downstream_m03_sbean_lean_check"] = _prop(
            "not_applicable",
            "No downstream M03 .sbean candidate supplied.",
            "none",
        )

    required_ok = all(
        verified_props[k]["status"] in ("passed", "proved", "not_applicable")
        for k in verified_props
    )

    return {
        "schema_version": "rtz-optimiser-verification-v1",
        "sbean_sha256": doc.sha256 if doc is not None else obean_sha,
        "obean_sha256": doc.sha256 if doc is not None else obean_sha,
        "profile": val_res.profile,
        "race_id": doc.header.race if doc is not None else None,
        "status": "checks_passed" if required_ok else "failed",
        "structural_checks_passed": required_ok,
        "verified_properties": verified_props,
        "downstream_m03_result": downstream_result,
        "empirical_status": "not_evaluated_here",
        "empirical_disclaimer": EMPIRICAL_DISCLAIMER,
    }
