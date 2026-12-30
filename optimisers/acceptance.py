# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Canonical RSI@home Alpha-r3 contracts, statistical acceptance, incumbent & lineage resolution.

Single source of truth shared by evaluation, hybrid-PQ receipt signing,
archive publication, reconciliation, and snapshot projection:
  - Distinct classifications: `confirmed_improvement` (advances competitive
    incumbent), `archived_inconclusive` (retained in research archive for
    lineage/credit without advancing incumbent), `rejected_non_improving`,
    and `rejected_invalid`.
  - Dynamic incumbent resolution from authenticated ledger events plus
    independent SHA-256 & structural verification of the incumbent `.sbean`.
  - Cycle-free lineage derivation and duplicate `sbean_sha256` rejection.
  - Canonical `compute_receipt_sha256` bound uniformly across every stage.
"""

from __future__ import annotations

import hashlib
import json
import math
from pathlib import Path
import random
import re
import statistics
from typing import Any, Mapping, Sequence

from optimisers.interface import canonical_json_bytes, sha256_hex

REPO_ROOT = Path(__file__).resolve().parent.parent
DEFAULT_CONTRACTS_PATH = REPO_ROOT / "challenges" / "rsi_at_home" / "contracts.json"

BOOTSTRAP_INCUMBENT_DEFAULT = "opt_metropolis_v1"
BOOTSTRAP_RESAMPLES_DEFAULT = 2000
BOOTSTRAP_SEED = 20261230

CLASSIFICATIONS: frozenset[str] = frozenset({
    "confirmed_improvement",
    "archived_inconclusive",
    "rejected_non_improving",
    "rejected_invalid",
})

_OPT_RACE_RE = re.compile(r"^OPT-0[1-5]$")
_SUB_DIR_RE = re.compile(r"^[A-Za-z0-9][A-Za-z0-9._-]{1,95}$")
_RECEIPT_EXCLUDED_KEYS: frozenset[str] = frozenset({
    "receipt_sha256",
    "signature",
    "signatures",
})


def load_rsi_contracts(
    contracts_path: Path = DEFAULT_CONTRACTS_PATH,
) -> tuple[dict[str, Any], str]:
    """Load frozen RSI@home contracts JSON and its exact raw-byte SHA-256 digest."""
    raw = Path(contracts_path).read_bytes()
    doc = json.loads(raw.decode("utf-8"))
    if not isinstance(doc, dict):
        raise ValueError("RSI@home contracts document must be a JSON object.")
    return doc, hashlib.sha256(raw).hexdigest()


def get_race_contract(contracts: Mapping[str, Any], race_id: str, spec_version: int = 1) -> dict[str, Any]:
    rid = str(race_id).strip().upper()
    sv = int(spec_version)
    for row in contracts.get("races") or []:
        if str(row.get("race_id") or "").upper() == rid and int(row.get("spec_version") or 0) == sv:
            return dict(row)
    raise ValueError(f"Unknown RSI@home race contract: {rid} v{sv}")


def compute_receipt_sha256(receipt: Mapping[str, Any]) -> str:
    """Compute canonical SHA-256 over the full receipt excluding signature/digest fields."""
    payload = {k: v for k, v in receipt.items() if k not in _RECEIPT_EXCLUDED_KEYS}
    return sha256_hex(canonical_json_bytes(payload))


def _quantile(sorted_vals: Sequence[float], q: float) -> float:
    n = len(sorted_vals)
    if n == 0:
        return 0.0
    if n == 1:
        return float(sorted_vals[0])
    pos = q * (n - 1)
    lo = int(math.floor(pos))
    hi = int(math.ceil(pos))
    frac = pos - lo
    return float(sorted_vals[lo] * (1.0 - frac) + sorted_vals[hi] * frac)


def _bootstrap_ci(
    values: Sequence[float],
    *,
    alpha: float = 0.05,
    resamples: int = BOOTSTRAP_RESAMPLES_DEFAULT,
    seed: int = BOOTSTRAP_SEED,
) -> tuple[float, float]:
    n = len(values)
    if n == 0:
        return (0.0, 0.0)
    if n == 1:
        v = float(values[0])
        return (v, v)
    rng = random.Random(seed)
    means: list[float] = []
    for _ in range(resamples):
        means.append(sum(values[rng.randrange(n)] for _ in range(n)) / n)
    means.sort()
    return (_quantile(means, alpha / 2.0), _quantile(means, 1.0 - alpha / 2.0))


def _cluster_bootstrap_ci(
    by_task: Mapping[str, Sequence[float]],
    *,
    alpha: float = 0.05,
    resamples: int = BOOTSTRAP_RESAMPLES_DEFAULT,
    seed: int = BOOTSTRAP_SEED + 7,
) -> tuple[float, float]:
    """Two-stage hierarchical bootstrap: sample tasks with replacement, then seeds within each task."""
    task_keys = sorted(by_task.keys())
    nt = len(task_keys)
    if nt == 0:
        return (0.0, 0.0)
    if nt == 1:
        return _bootstrap_ci(by_task[task_keys[0]], alpha=alpha, resamples=resamples, seed=seed)
    rng = random.Random(seed)
    means: list[float] = []
    for _ in range(resamples):
        vals: list[float] = []
        for _ in range(nt):
            tk = task_keys[rng.randrange(nt)]
            tvals = by_task[tk]
            ns = len(tvals)
            for _ in range(ns):
                vals.append(tvals[rng.randrange(ns)])
        means.append(sum(vals) / len(vals))
    means.sort()
    return (_quantile(means, alpha / 2.0), _quantile(means, 1.0 - alpha / 2.0))


def _betacf(a: float, b: float, x: float) -> float:
    """Continued fraction for regularized incomplete beta (Abramowitz & Stegun 26.5.8)."""
    max_iter = 200
    eps = 3.0e-12
    fpmin = 1.0e-300
    qab = a + b
    qap = a + 1.0
    qam = a - 1.0
    c = 1.0
    d = 1.0 - qab * x / qap
    if abs(d) < fpmin:
        d = fpmin
    d = 1.0 / d
    h = d
    for m in range(1, max_iter + 1):
        m2 = 2 * m
        aa = m * (b - m) * x / ((qam + m2) * (a + m2))
        d = 1.0 + aa * d
        if abs(d) < fpmin:
            d = fpmin
        c = 1.0 + aa / c
        if abs(c) < fpmin:
            c = fpmin
        d = 1.0 / d
        h *= d * c
        aa = -(a + m) * (qab + m) * x / ((a + m2) * (qap + m2))
        d = 1.0 + aa * d
        if abs(d) < fpmin:
            d = fpmin
        c = 1.0 + aa / c
        if abs(c) < fpmin:
            c = fpmin
        d = 1.0 / d
        delta = d * c
        h *= delta
        if abs(delta - 1.0) < eps:
            break
    return h


def _betainc(a: float, b: float, x: float) -> float:
    if x <= 0.0:
        return 0.0
    if x >= 1.0:
        return 1.0
    lbeta = math.lgamma(a + b) - math.lgamma(a) - math.lgamma(b)
    bt = math.exp(lbeta + a * math.log(x) + b * math.log(1.0 - x))
    if x < (a + 1.0) / (a + b + 2.0):
        return bt * _betacf(a, b, x) / a
    return 1.0 - bt * _betacf(b, a, 1.0 - x) / b


def _paired_two_sided_pvalue(deltas: Sequence[float]) -> float:
    """Exact two-sided paired Student-t p-value via regularized incomplete beta."""
    n = len(deltas)
    if n < 2:
        return 1.0
    mean_d = sum(deltas) / n
    var_d = sum((x - mean_d) ** 2 for x in deltas) / (n - 1)
    if var_d <= 1e-24:
        return 0.0 if abs(mean_d) > 1e-12 else 1.0
    t_abs = abs(mean_d) / math.sqrt(var_d / n)
    df = float(n - 1)
    x = df / (df + t_abs * t_abs)
    return max(0.0, min(1.0, _betainc(0.5 * df, 0.5, x)))


def _cohens_d_paired(deltas: Sequence[float]) -> float:
    n = len(deltas)
    if n < 2:
        return 0.0
    mean_d = sum(deltas) / n
    var_d = sum((x - mean_d) ** 2 for x in deltas) / (n - 1)
    sd = math.sqrt(var_d)
    return 0.0 if sd <= 1e-12 else mean_d / sd


def compute_paired_statistics(
    cand_report: Mapping[str, Any],
    inc_report: Mapping[str, Any],
    *,
    alpha_pair: float = 0.02,
    alpha_task: float = 0.05,
    resamples: int = BOOTSTRAP_RESAMPLES_DEFAULT,
    seed: int = BOOTSTRAP_SEED,
) -> dict[str, Any]:
    """Compute strictly paired, cluster-aware statistical comparison on identical suites."""
    c_digest = str(cand_report.get("suite_digest") or "")
    i_digest = str(inc_report.get("suite_digest") or "")
    if not c_digest or c_digest != i_digest:
        raise ValueError(
            f"Refusing unpaired comparison across different confirmation suites ({c_digest!r} != {i_digest!r})."
        )
    if cand_report.get("budget_evals") != inc_report.get("budget_evals"):
        raise ValueError("Refusing unpaired comparison with mismatched budget_evals.")
    if list(cand_report.get("seeds") or []) != list(inc_report.get("seeds") or []):
        raise ValueError("Refusing unpaired comparison with mismatched seeds.")

    inc_map: dict[tuple[str, int], float] = {
        (str(r["task_id"]), int(r["seed"])): float(r["nauc"])
        for r in (inc_report.get("runs") or [])
    }
    deltas: list[float] = []
    by_task: dict[str, list[float]] = {}
    for r in (cand_report.get("runs") or []):
        key = (str(r["task_id"]), int(r["seed"]))
        if key not in inc_map:
            raise ValueError(f"Missing paired incumbent run for {key!r}.")
        d = float(r["nauc"]) - inc_map[key]
        deltas.append(d)
        by_task.setdefault(key[0], []).append(d)

    if not deltas:
        raise ValueError("Cannot compute paired statistics over zero runs.")

    task_means = [sum(vs) / len(vs) for _, vs in sorted(by_task.items())]
    task_wins = sum(1 for m in task_means if m > 1e-9)
    task_losses = sum(1 for m in task_means if m < -1e-9)
    task_ties = len(task_means) - task_wins - task_losses

    inc_fam = inc_report.get("per_family_results") or {}
    cand_fam = cand_report.get("per_family_results") or {}
    family_deltas: dict[str, float] = {}
    for fam in sorted(set(cand_fam.keys()) | set(inc_fam.keys())):
        if fam in cand_fam and fam in inc_fam:
            family_deltas[fam] = round(
                float(cand_fam[fam]["mean_nauc"]) - float(inc_fam[fam]["mean_nauc"]), 6
            )
    worst_fam_delta = min(family_deltas.values()) if family_deltas else 0.0

    pair_ci95 = _bootstrap_ci(deltas, alpha=0.05, resamples=resamples, seed=seed)
    pair_ci98 = _bootstrap_ci(deltas, alpha=alpha_pair, resamples=resamples, seed=seed + 1)
    task_ci95 = _bootstrap_ci(task_means, alpha=alpha_task, resamples=resamples, seed=seed + 2)
    cluster_ci95 = _cluster_bootstrap_ci(by_task, alpha=alpha_task, resamples=resamples, seed=seed + 3)

    return {
        "suite_digest": c_digest,
        "n_pairs": len(deltas),
        "n_tasks": len(task_means),
        "mean_delta": round(sum(deltas) / len(deltas), 6),
        "median_pair_delta": round(float(statistics.median(deltas)), 6),
        "median_task_delta": round(float(statistics.median(task_means)), 6),
        "pair_ci95": [round(pair_ci95[0], 6), round(pair_ci95[1], 6)],
        "pair_ci98": [round(pair_ci98[0], 6), round(pair_ci98[1], 6)],
        "task_mean_ci95": [round(task_ci95[0], 6), round(task_ci95[1], 6)],
        "cluster_ci95": [round(cluster_ci95[0], 6), round(cluster_ci95[1], 6)],
        "cohens_d_paired": round(_cohens_d_paired(deltas), 4),
        "p_value_paired": round(_paired_two_sided_pvalue(deltas), 8),
        "p_value_tasks": round(_paired_two_sided_pvalue(task_means), 8) if len(task_means) >= 2 else None,
        "task_wins": task_wins,
        "task_ties": task_ties,
        "task_losses": task_losses,
        "worst_family_delta": round(worst_fam_delta, 6),
        "per_family_deltas": family_deltas,
        "alpha_pair_two_sided": float(alpha_pair),
        "alpha_task_cluster_two_sided": float(alpha_task),
    }


def classify_evaluation(
    paired_stats: Mapping[str, Any],
    *,
    structural_ok: bool,
    is_duplicate: bool,
    lineage_ok: bool,
    min_nauc_delta: float,
    max_single_family_regression: float = 0.15,
    lineage_error: str | None = None,
    duplicate_of: str | None = None,
) -> dict[str, Any]:
    """Classify an evaluation into one of the four frozen Alpha-r3 outcomes."""
    reasons: list[str] = []
    if not structural_ok:
        reasons.append("structural_checks_failed")
        return {
            "classification": "rejected_invalid",
            "advances_incumbent": False,
            "eligible_for_research_archive": False,
            "reasons": reasons,
        }
    if not lineage_ok:
        reasons.append(lineage_error or "invalid_or_circular_lineage")
        return {
            "classification": "rejected_invalid",
            "advances_incumbent": False,
            "eligible_for_research_archive": False,
            "reasons": reasons,
        }
    if is_duplicate:
        reasons.append(f"duplicate_sbean_sha256:{duplicate_of or 'existing'}")
        return {
            "classification": "rejected_non_improving",
            "advances_incumbent": False,
            "eligible_for_research_archive": False,
            "reasons": reasons,
        }

    mean_d = float(paired_stats.get("mean_delta") or 0.0)
    median_td = float(paired_stats.get("median_task_delta") or 0.0)
    worst_fd = float(paired_stats.get("worst_family_delta") or 0.0)
    n_tasks = int(paired_stats.get("n_tasks") or 0)
    ci95 = paired_stats.get("pair_ci95") or [0.0, 0.0]
    ci98 = paired_stats.get("pair_ci98") or [0.0, 0.0]
    t_ci95 = paired_stats.get("task_mean_ci95") or [0.0, 0.0]

    if mean_d <= 0.0:
        reasons.append(f"mean_delta_non_positive:{mean_d:+.6f}")
        return {
            "classification": "rejected_non_improving",
            "advances_incumbent": False,
            "eligible_for_research_archive": False,
            "reasons": reasons,
        }

    failed_confirm: list[str] = []
    if mean_d < float(min_nauc_delta):
        failed_confirm.append(f"below_min_nauc_delta:{mean_d:+.6f}<{min_nauc_delta:.6f}")
    if float(ci98[0]) <= 0.0:
        failed_confirm.append(f"pair_ci98_crosses_zero:[{float(ci98[0]):+.6f},{float(ci98[1]):+.6f}]")
    if n_tasks >= 4:
        if float(t_ci95[0]) <= 0.0:
            failed_confirm.append(f"task_mean_ci95_crosses_zero:[{float(t_ci95[0]):+.6f},{float(t_ci95[1]):+.6f}]")
    elif float(ci95[0]) <= 0.0:
        failed_confirm.append(f"pair_ci95_crosses_zero:[{float(ci95[0]):+.6f},{float(ci95[1]):+.6f}]")
    if median_td < 0.0:
        failed_confirm.append(f"median_task_delta_negative:{median_td:+.6f}")
    if worst_fd < -float(max_single_family_regression):
        failed_confirm.append(f"family_regression:{worst_fd:+.6f}<-{max_single_family_regression:.6f}")

    if not failed_confirm:
        return {
            "classification": "confirmed_improvement",
            "advances_incumbent": True,
            "eligible_for_research_archive": True,
            "reasons": ["all_confirmation_criteria_met"],
        }
    return {
        "classification": "archived_inconclusive",
        "advances_incumbent": False,
        "eligible_for_research_archive": True,
        "reasons": failed_confirm,
    }


def _safe_resolve_candidate_path(
    submissions_root: Path,
    race_id: str,
    spec_version: int,
    optimiser_id: str,
) -> Path:
    prefix = f"{race_id.lower()}-"
    sub_id = optimiser_id[len(prefix):] if optimiser_id.lower().startswith(prefix) else optimiser_id
    if not _OPT_RACE_RE.fullmatch(race_id) or not _SUB_DIR_RE.fullmatch(sub_id):
        raise ValueError(f"Unsafe incumbent archive path tokens: race={race_id!r}, id={optimiser_id!r}")
    root_resolved = submissions_root.resolve()
    cand = (root_resolved / "submissions" / race_id / f"v{spec_version}" / sub_id / "candidate.sbean")
    if not cand.exists() or cand.is_symlink() or not cand.is_file():
        # Fallback if caller passed submissions/ directly rather than repo root.
        alt = (root_resolved / race_id / f"v{spec_version}" / sub_id / "candidate.sbean")
        if alt.exists() and not alt.is_symlink() and alt.is_file():
            cand = alt
            alt_ok = cand.resolve().is_relative_to(root_resolved)
            if not alt_ok:
                raise ValueError(f"Incumbent artifact escapes submissions_root: {cand}")
            return cand
        raise FileNotFoundError(f"Confirmed incumbent artifact missing or symlink: {cand}")
    if not cand.resolve().is_relative_to(root_resolved):
        raise ValueError(f"Incumbent artifact escapes submissions_root: {cand}")
    return cand


def _project_ledger_state(
    ledger_events: Sequence[Mapping[str, Any]],
) -> tuple[set[str], dict[str, dict[str, Any]], dict[str, dict[str, Any]]]:
    """Project revoked IDs, registered entries, and effective evaluation classifications."""
    revoked: set[str] = set()
    registered: dict[str, dict[str, Any]] = {}
    evaluations: dict[str, dict[str, Any]] = {}

    for ev in ledger_events:
        t = str(ev.get("type") or "")
        oid = str(ev.get("optimiser_id") or "").strip()
        if not oid:
            continue
        if t == "optimiser_revoked":
            revoked.add(oid)
        elif t == "optimiser_registered":
            if oid not in registered:
                registered[oid] = dict(ev)
        elif t == "optimiser_evaluated":
            # Legacy events emitted prior to Alpha-r3 lack `classification`; fail conservative
            # so unconfirmed legacy records never silently masquerade as confirmed incumbents.
            cls = str(ev.get("classification") or "archived_inconclusive")
            adv = bool(ev.get("advances_incumbent", False)) and (cls == "confirmed_improvement")
            evaluations[oid] = {
                **dict(ev),
                "effective_classification": cls,
                "effective_advances_incumbent": adv,
            }
        elif t == "optimiser_classification_reconciled":
            new_cls = str(ev.get("new_classification") or "archived_inconclusive")
            new_adv = bool(ev.get("advances_incumbent", False)) and (new_cls == "confirmed_improvement")
            prev = evaluations.get(oid) or {"optimiser_id": oid, "race_id": ev.get("race_id"), "spec_version": ev.get("spec_version", 1)}
            evaluations[oid] = {
                **prev,
                "effective_classification": new_cls,
                "effective_advances_incumbent": new_adv,
                "reconciled_reason": ev.get("reason"),
                "reconciled_event_id": ev.get("event_id"),
                "reconciled_at": ev.get("recorded_at"),
            }
    return revoked, registered, evaluations


def resolve_race_incumbent(
    ledger_events: Sequence[Mapping[str, Any]],
    race_id: str,
    spec_version: int = 1,
    *,
    submissions_root: Path | None = None,
    contracts: Mapping[str, Any] | None = None,
) -> dict[str, Any]:
    """Resolve and validate the active competitive incumbent for `(race_id, spec_version)`."""
    from optimisers import obean, verify

    rid = str(race_id).strip().upper()
    sv = int(spec_version)
    revoked, registered, evaluations = _project_ledger_state(ledger_events)

    # Walk events in chronological order to pick the latest confirmed non-revoked incumbent.
    confirmed_order: list[str] = []
    seen_confirmed: set[str] = set()
    for ev in ledger_events:
        if ev.get("type") not in ("optimiser_evaluated", "optimiser_classification_reconciled"):
            continue
        oid = str(ev.get("optimiser_id") or "").strip()
        if not oid or oid in revoked:
            continue
        cur = evaluations.get(oid)
        if not cur:
            continue
        if str(cur.get("race_id") or "").upper() != rid or int(cur.get("spec_version") or 1) != sv:
            continue
        if cur.get("effective_advances_incumbent") is True and oid not in seen_confirmed:
            seen_confirmed.add(oid)
            confirmed_order.append(oid)

    if not confirmed_order:
        boot_name = str((contracts or {}).get("bootstrap_incumbent") or BOOTSTRAP_INCUMBENT_DEFAULT)
        src = obean.BUILTIN_SBEAN_OPT_PROGRAMS[boot_name]
        prog = obean.parse_optimiser_source(src, allow_legacy_obean=False)
        return {
            "incumbent_id": boot_name,
            "incumbent_source": "bootstrap_reference",
            "generation": 0,
            "sbean_text": prog.canonical_text,
            "sbean_sha256": prog.sha256,
            "race_id": rid,
            "spec_version": sv,
            "receipt_sha256": None,
        }

    # Pick the highest-generation (then latest chronological) confirmed incumbent.
    inc_id = max(
        confirmed_order,
        key=lambda oid: (
            int(evaluations[oid].get("generation") or registered.get(oid, {}).get("generation") or 1),
            confirmed_order.index(oid),
        ),
    )
    ev_row = evaluations[inc_id]
    reg_row = registered.get(inc_id, {})
    expected_sha = str(ev_row.get("sbean_sha256") or reg_row.get("sbean_sha256") or "").lower()
    inc_gen = int(ev_row.get("generation") or reg_row.get("generation") or 1)

    if submissions_root is None:
        raise ValueError(f"submissions_root required to validate confirmed incumbent {inc_id!r}.")
    cand_path = _safe_resolve_candidate_path(submissions_root, rid, sv, inc_id)
    raw_text = cand_path.read_text(encoding="utf-8")
    raw_sha = hashlib.sha256(raw_text.encode("utf-8")).hexdigest()
    prog = obean.parse_optimiser_source(raw_text, allow_legacy_obean=False)
    if expected_sha and expected_sha not in (raw_sha, prog.sha256):
        raise ValueError(
            f"Incumbent {inc_id!r} SHA-256 mismatch: ledger={expected_sha}, raw={raw_sha}, canonical={prog.sha256}"
        )
    vrep = verify.verify_optimiser_submission(raw_text, replay_lean=False, allow_legacy_obean=False)
    if not vrep.get("structural_checks_passed"):
        raise ValueError(f"Confirmed incumbent {inc_id!r} failed structural re-validation.")

    return {
        "incumbent_id": inc_id,
        "incumbent_source": "confirmed_archive",
        "generation": inc_gen,
        "sbean_text": prog.canonical_text,
        "sbean_sha256": prog.sha256,
        "race_id": rid,
        "spec_version": sv,
        "receipt_sha256": ev_row.get("receipt_sha256"),
        "pr_number": ev_row.get("pr_number") or reg_row.get("pr_number"),
    }


def derive_and_validate_lineage(
    ledger_events: Sequence[Mapping[str, Any]],
    *,
    race_id: str,
    spec_version: int,
    parent_id: str | None,
    candidate_sbean_sha256: str,
    candidate_optimiser_id: str,
) -> dict[str, Any]:
    """Derive generation from validated parent and reject cycles or duplicate candidate SHA-256."""
    from optimisers import obean

    rid = str(race_id).strip().upper()
    sv = int(spec_version)
    revoked, registered, evaluations = _project_ledger_state(ledger_events)
    builtins = set(obean.BUILTIN_SBEAN_OPT_PROGRAMS.keys())
    cand_sha = str(candidate_sbean_sha256).strip().lower()

    # Check duplicate sbean_sha256 in the same (race_id, spec_version).
    duplicate_of: str | None = None
    for oid, reg in registered.items():
        if oid in revoked or oid == candidate_optimiser_id:
            continue
        ev = evaluations.get(oid, {})
        if str(ev.get("race_id") or "").upper() != rid or int(ev.get("spec_version") or sv) != sv:
            continue
        existing_sha = str(ev.get("sbean_sha256") or reg.get("sbean_sha256") or "").lower()
        if existing_sha and existing_sha == cand_sha:
            duplicate_of = oid
            break

    pid = (parent_id or "").strip()
    if not pid or pid.lower() in ("none", "baseline") or pid in builtins:
        return {
            "lineage_ok": True,
            "lineage_error": None,
            "parent_id": pid if pid in builtins else (BOOTSTRAP_INCUMBENT_DEFAULT if not pid or pid.lower() in ("none", "baseline") else pid),
            "generation": 1,
            "is_duplicate": duplicate_of is not None,
            "duplicate_of": duplicate_of,
        }

    # Self-parenting check.
    if pid == candidate_optimiser_id:
        return {
            "lineage_ok": False,
            "lineage_error": "circular_lineage:self_parent",
            "parent_id": pid,
            "generation": 0,
            "is_duplicate": duplicate_of is not None,
            "duplicate_of": duplicate_of,
        }

    if pid in revoked or pid not in registered:
        return {
            "lineage_ok": False,
            "lineage_error": f"unknown_or_revoked_parent:{pid}",
            "parent_id": pid,
            "generation": 0,
            "is_duplicate": duplicate_of is not None,
            "duplicate_of": duplicate_of,
        }

    # Walk parent chain to reject any cycle.
    visited: set[str] = {candidate_optimiser_id}
    cursor: str | None = pid
    parent_gen: int | None = None
    depth = 0
    while cursor and cursor not in builtins and cursor.lower() not in ("none", "baseline"):
        if cursor in visited:
            return {
                "lineage_ok": False,
                "lineage_error": f"circular_lineage:cycle_at_{cursor}",
                "parent_id": pid,
                "generation": 0,
                "is_duplicate": duplicate_of is not None,
                "duplicate_of": duplicate_of,
            }
        visited.add(cursor)
        reg = registered.get(cursor)
        if reg is None or cursor in revoked:
            return {
                "lineage_ok": False,
                "lineage_error": f"broken_ancestry:{cursor}",
                "parent_id": pid,
                "generation": 0,
                "is_duplicate": duplicate_of is not None,
                "duplicate_of": duplicate_of,
            }
        if parent_gen is None:
            parent_gen = int(reg.get("generation") or 1)
        depth += 1
        if depth > 64:
            return {
                "lineage_ok": False,
                "lineage_error": "lineage_depth_exceeded",
                "parent_id": pid,
                "generation": 0,
                "is_duplicate": duplicate_of is not None,
                "duplicate_of": duplicate_of,
            }
        nxt = reg.get("parent_id")
        cursor = str(nxt).strip() if nxt else None

    return {
        "lineage_ok": True,
        "lineage_error": None,
        "parent_id": pid,
        "generation": int((parent_gen or 0) + 1),
        "is_duplicate": duplicate_of is not None,
        "duplicate_of": duplicate_of,
    }


def load_ledger_events(ledger_path: Path) -> list[dict[str, Any]]:
    """Read JSONL ledger events safely (returns empty list when absent or empty)."""
    p = Path(ledger_path)
    if not p.is_file():
        return []
    out: list[dict[str, Any]] = []
    for line in p.read_text(encoding="utf-8").splitlines():
        s = line.strip()
        if not s:
            continue
        ev = json.loads(s)
        if isinstance(ev, dict):
            out.append(ev)
    return out


__all__ = [
    "BOOTSTRAP_INCUMBENT_DEFAULT",
    "BOOTSTRAP_RESAMPLES_DEFAULT",
    "CLASSIFICATIONS",
    "DEFAULT_CONTRACTS_PATH",
    "classify_evaluation",
    "compute_paired_statistics",
    "compute_receipt_sha256",
    "derive_and_validate_lineage",
    "get_race_contract",
    "load_ledger_events",
    "load_rsi_contracts",
    "resolve_race_incumbent",
]
