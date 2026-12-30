#!/usr/bin/env python3
# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Derive, independently verify, and emit exact rational optimality certificates
for ML061 (v1) and ML062 (v1) under the frozen CertifiedPolyApprox contract:
`oddOnly = true`, `maxDegree = 9`, sequential composition over exact rationals.

Method:
  Exact rational Lagrange annihilation nodes x_i = a_i / xScale in [r, 1] with
  exact homogeneous integer weights w_i proportional to
      1 / (x_i * prod_{j != i} (x_i^2 - x_j^2)),
  annihilating every odd monomial x^(2j+1) for j = 0..k-1 (degrees 1..2k-1).
  Let L = |sum_i w_i| / sum_i |w_i|. Any positive (or strictly negative) odd
  polynomial of degree <= 2k-1 on [r, 1] satisfies m/M <= (1 - L) / (1 + L).
  An exact outward-rounded interval-ratio DP R(b) over budgets b = 0..B proves
  R(B) < (1 - eps) / (1 + eps), ruling out every valid schedule of cost <= B.

Usage:
  python3 tools/certify_poly_optimality.py --write
  python3 tools/certify_poly_optimality.py --verify
  python3 tools/certify_poly_optimality.py --emit-lean-certs
"""

from __future__ import annotations

import argparse
import decimal
from fractions import Fraction
from functools import reduce
import hashlib
import json
import math
from pathlib import Path
import subprocess
import sys
from typing import Any

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from checkers.bean.sbean import AlgPolyApproxDecl, lower_alg_decl_to_ir, parse_sbean_alg  # noqa: E402
from checkers.families.certified_poly_approx import (  # noqa: E402
    CertifiedPolyApproxChecker,
    PolyApproxCase,
    total_matmuls,
)

DEFAULT_OUTPUT = REPO_ROOT / "challenges" / "lower_bounds" / "ml061_ml062_poly_optimality.json"
DEFAULT_SUBMISSIONS_REPO = REPO_ROOT.parent / "open-algorithm-agents"
LEAN_DIR = REPO_ROOT / "checkers" / "lean"
LEAN_MODULE_PATH = LEAN_DIR / "RaceToZero" / "Families" / "PolyApproxLowerBound.lean"

X_SCALE = 10_000
R_SCALE = 1_000_000
ALLOWED_STEP_COSTS = (2, 3, 4, 5)  # odd degrees 3, 5, 7, 9; degree 1 costs 0

# Incumbent metadata from merged PRs #1033-#1038 in open-algorithm-agents.
CASE_INCUMBENTS: tuple[dict[str, Any], ...] = (
    {
        "race_id": "ML061",
        "case_id": "ML061-1",
        "pr_number": 1033,
        "submission_dir": "submissions/ML061/v1/ml061-v1-case1-opt-5",
        "incumbent_cost": 5,
        "cheaper_budget": 4,
        "lean_spec_name": "ml061_1_spec",
        "lean_cert_name": "ml061_1_cert",
        "lean_valid_name": "ml061_1_cert_valid",
        "lean_theorem_name": "ml061_1_lower_bound_5",
    },
    {
        "race_id": "ML061",
        "case_id": "ML061-2",
        "pr_number": 1036,
        "submission_dir": "submissions/ML061/v1/ml061-v1-case2-opt-5",
        "incumbent_cost": 5,
        "cheaper_budget": 4,
        "lean_spec_name": "ml061_2_spec",
        "lean_cert_name": "ml061_2_cert",
        "lean_valid_name": "ml061_2_cert_valid",
        "lean_theorem_name": "ml061_2_lower_bound_5",
    },
    {
        "race_id": "ML061",
        "case_id": "ML061-3",
        "pr_number": 1034,
        "submission_dir": "submissions/ML061/v1/ml061-v1-case3-opt-7",
        "incumbent_cost": 7,
        "cheaper_budget": 6,
        "lean_spec_name": "ml061_3_spec",
        "lean_cert_name": "ml061_3_cert",
        "lean_valid_name": "ml061_3_cert_valid",
        "lean_theorem_name": "ml061_3_lower_bound_7",
    },
    {
        "race_id": "ML062",
        "case_id": "ML062-1",
        "pr_number": 1035,
        "submission_dir": "submissions/ML062/v1/ml062-v1-case1-opt-6",
        "incumbent_cost": 6,
        "cheaper_budget": 5,
        "lean_spec_name": "ml062_1_spec",
        "lean_cert_name": "ml062_1_cert",
        "lean_valid_name": "ml062_1_cert_valid",
        "lean_theorem_name": "ml062_1_lower_bound_6",
    },
    {
        "race_id": "ML062",
        "case_id": "ML062-2",
        "pr_number": 1037,
        "submission_dir": "submissions/ML062/v1/ml062-v1-case2-opt-7",
        "incumbent_cost": 7,
        "cheaper_budget": 6,
        "lean_spec_name": "ml062_2_spec",
        "lean_cert_name": "ml062_2_cert",
        "lean_valid_name": "ml062_2_cert_valid",
        "lean_theorem_name": "ml062_2_lower_bound_7",
    },
    {
        "race_id": "ML062",
        "case_id": "ML062-3",
        "pr_number": 1038,
        "submission_dir": "submissions/ML062/v1/ml062-v1-case3-opt-8",
        "incumbent_cost": 8,
        "cheaper_budget": 7,
        "lean_spec_name": "ml062_3_spec",
        "lean_cert_name": "ml062_3_cert",
        "lean_valid_name": "ml062_3_cert_valid",
        "lean_theorem_name": "ml062_3_lower_bound_8",
    },
)

SCOPE_NOTE = (
    "Optimality holds strictly over the frozen exact-rational continuous-domain "
    "CertifiedPolyApprox contract with oddOnly=true, maxDegree=9, target=1, and "
    "sequential polynomial composition F = p_T o ... o p_1 (where deg 1 costs 0 "
    "matmuls and deg 2k-1 for k in {2,3,4,5} costs k matmuls), for arbitrary "
    "positive polyScale and arbitrary coefficient magnitudes. It does NOT cover "
    "even or general polynomials, maxDegree > 9, non-sequential DAGs / shared "
    "intermediates (Paterson-Stockmeyer or rational steps), or BF16/FP16 "
    "hardware rounding."
)


def _sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def _canonical_json_sha256(obj: Any) -> str:
    payload = json.dumps(obj, sort_keys=True, separators=(",", ":")).encode("utf-8")
    return _sha256_bytes(payload)


def _solve_linear(A: list[list[decimal.Decimal]], b: list[decimal.Decimal]) -> list[decimal.Decimal]:
    n = len(b)
    mat = [row[:] + [b[i]] for i, row in enumerate(A)]
    for col in range(n):
        piv = max(range(col, n), key=lambda r: abs(mat[r][col]))
        mat[col], mat[piv] = mat[piv], mat[col]
        p = mat[col][col]
        if p == 0:
            raise ValueError("Singular matrix in Remez solve")
        for j in range(col, n + 1):
            mat[col][j] /= p
        for r in range(n):
            if r != col:
                f = mat[r][col]
                for j in range(col, n + 1):
                    mat[r][j] -= f * mat[col][j]
    return [mat[i][n] for i in range(n)]


def _eval_odd_decimal(cs: list[decimal.Decimal], x: decimal.Decimal) -> decimal.Decimal:
    x2 = x * x
    xp = x
    acc = decimal.Decimal(0)
    for c in cs:
        acc += c * xp
        xp *= x2
    return acc


def _eval_dodd_decimal(cs: list[decimal.Decimal], x: decimal.Decimal) -> decimal.Decimal:
    x2 = x * x
    xp = decimal.Decimal(1)
    acc = decimal.Decimal(0)
    for j, c in enumerate(cs):
        acc += decimal.Decimal(2 * j + 1) * c * xp
        xp *= x2
    return acc


def _remez_odd_nodes(r_frac: Fraction, k: int) -> list[decimal.Decimal]:
    """High-precision Remez exchange finding near-optimal equioscillation nodes in [r, 1].

    The resulting nodes are only an untrusted proposal: they are rounded into exact
    rationals a_i / xScale in [r, 1], and exact integer Lagrange weights are checked
    by exact integer arithmetic with zero rounding error.
    """
    with decimal.localcontext() as ctx:
        ctx.prec = 80
        dec = decimal.Decimal
        r = dec(r_frac.numerator) / dec(r_frac.denominator)
        r2 = r * r
        xs = [
            (r2 + (dec(1) - r2) * dec(0.5 * (1.0 - math.cos(math.pi * i / k)))).sqrt()
            for i in range(k + 1)
        ]
        xs[0] = r
        xs[-1] = dec(1)
        for _ in range(60):
            mat = [
                [xs[i] ** (2 * j + 1) for j in range(k)] + [dec((-1) ** i)]
                for i in range(k + 1)
            ]
            sol = _solve_linear(mat, [dec(1)] * (k + 1))
            cs, err_val = sol[:k], sol[k]
            nscan = 800
            roots: list[decimal.Decimal] = []
            prev_x = r
            prev_v = _eval_dodd_decimal(cs, prev_x)
            for s in range(1, nscan + 1):
                cur_x = r + (dec(1) - r) * dec(s) / dec(nscan)
                cur_v = _eval_dodd_decimal(cs, cur_x)
                if prev_v == 0:
                    roots.append(prev_x)
                elif prev_v * cur_v < 0:
                    a0, b0, fa0 = prev_x, cur_x, prev_v
                    for _ in range(150):
                        mid = (a0 + b0) / 2
                        fm = _eval_dodd_decimal(cs, mid)
                        if fa0 * fm <= 0:
                            b0 = mid
                        else:
                            a0, fa0 = mid, fm
                    roots.append((a0 + b0) / 2)
                prev_x, prev_v = cur_x, cur_v
            if len(roots) != k - 1:
                raise RuntimeError(f"Expected {k - 1} derivative roots for r={r_frac}, k={k}, got {len(roots)}")
            new_xs = [r] + roots + [dec(1)]
            if max(abs(new_xs[i] - xs[i]) for i in range(k + 1)) < dec("1e-50"):
                xs = new_xs
                break
            xs = new_xs
        max_e = max(
            abs(_eval_odd_decimal(cs, r + (dec(1) - r) * dec(s) / dec(1000)) - dec(1))
            for s in range(1001)
        )
        if abs(max_e - abs(err_val)) >= dec("1e-5"):
            raise RuntimeError(f"Remez failed equioscillation check for r={r_frac}, k={k}")
        return xs


def _exact_lagrange_int_weights(node_nums: list[int]) -> tuple[list[int], Fraction]:
    """Compute exact primitive integer weights w_i proportional to
    1 / (a_i * prod_{j != i} (a_i^2 - a_j^2)) and exact ratio bound (1-L)/(1+L)."""
    denoms: list[int] = []
    for i, ai in enumerate(node_nums):
        d = ai
        for j, aj in enumerate(node_nums):
            if i != j:
                d *= ai * ai - aj * aj
        if d == 0:
            raise ValueError("Duplicate or zero node in Lagrange weights")
        denoms.append(d)
    fracs = [Fraction(1, d) for d in denoms]
    lcm_d = reduce(math.lcm, (f.denominator for f in fracs))
    weights = [f.numerator * (lcm_d // f.denominator) for f in fracs]
    gcd_w = reduce(math.gcd, (abs(w) for w in weights))
    weights = [w // gcd_w for w in weights]
    sum_w = sum(weights)
    sum_abs = sum(abs(w) for w in weights)
    ratio = Fraction(sum_abs - abs(sum_w), sum_abs + abs(sum_w))
    return weights, ratio


def _ceil_scaled(f: Fraction, scale: int) -> int:
    num = f.numerator * scale
    den = f.denominator
    return (num + den - 1) // den


def load_case_specs() -> dict[str, dict[str, Any]]:
    result: dict[str, dict[str, Any]] = {}
    for race_id in ("ML061", "ML062"):
        cases_path = REPO_ROOT / "challenges" / race_id / "v1" / "cases.json"
        raw = cases_path.read_bytes()
        data = json.loads(raw.decode("utf-8"))
        cases_sha = _sha256_bytes(raw)
        spec_version = int(data["spec_version"])
        for entry in data["cases"]:
            cid = entry["case_id"]
            result[cid] = {
                "race_id": race_id,
                "case_id": cid,
                "spec_version": spec_version,
                "cases_json_path": str(cases_path.relative_to(REPO_ROOT)),
                "cases_json_sha256": cases_sha,
                "baseline_cost": int(entry["baseline_cost"]),
                "reference_cost": int(entry["reference_cost"]),
                "spec_data": dict(entry["spec_data"]),
            }
    return result


def build_certificate(
    case_meta: dict[str, Any],
    spec_entry: dict[str, Any],
    *,
    x_scale: int = X_SCALE,
    r_scale: int = R_SCALE,
) -> dict[str, Any]:
    sd = spec_entry["spec_data"]
    dom_lo = int(sd["domain_lo"])
    dom_hi = int(sd["domain_hi"])
    dom_scale = int(sd["domain_scale"])
    eps_num = int(sd["eps_num"])
    eps_den = int(sd["eps_den"])
    cheaper_budget = int(case_meta["cheaper_budget"])

    if not (0 < dom_lo <= dom_hi and dom_scale > 0):
        raise ValueError(f"Invalid domain for {case_meta['case_id']}")
    if not (0 <= eps_num < eps_den):
        raise ValueError(f"Invalid epsilon for {case_meta['case_id']}")
    if not (sd["odd_only"] is True and int(sd["max_degree"]) == 9):
        raise ValueError(f"Unsupported contract for {case_meta['case_id']}")
    if not (int(sd["target_scale"]) == 1 and sd["target_coeffs"] == [1]):
        raise ValueError(f"Unsupported target polynomial for {case_meta['case_id']}")

    r0_exact = Fraction(dom_lo, dom_hi)
    r0_scaled = _ceil_scaled(r0_exact, r_scale)
    r_bounds = [r0_scaled]
    if cheaper_budget >= 1:
        r_bounds.append(r0_scaled)

    transitions: list[dict[str, Any]] = []
    for b in range(2, cheaper_budget + 1):
        best_frac = Fraction(r_bounds[b - 1], r_scale)
        best_k = 0
        for k in ALLOWED_STEP_COSTS:
            if k > b:
                continue
            r_prev = Fraction(r_bounds[b - k], r_scale)
            xs = _remez_odd_nodes(r_prev, k)
            lo_node = _ceil_scaled(r_prev, x_scale)
            node_nums = [lo_node] + [round(float(x) * x_scale) for x in xs[1:-1]] + [x_scale]
            # Repair any rare rounding tie strictly monotonically inside [lo_node, x_scale]
            for i in range(1, k):
                if node_nums[i] <= node_nums[i - 1]:
                    node_nums[i] = node_nums[i - 1] + 1
            for i in range(k - 1, 0, -1):
                if node_nums[i] >= node_nums[i + 1]:
                    node_nums[i] = node_nums[i + 1] - 1
            weights, ratio = _exact_lagrange_int_weights(node_nums)
            sum_w = sum(weights)
            sum_abs = sum(abs(w) for w in weights)
            if ratio > best_frac:
                best_frac = ratio
                best_k = k
            transitions.append(
                {
                    "budget": b,
                    "step_cost": k,
                    "step_degree": 2 * k - 1,
                    "x_scale": x_scale,
                    "node_nums": node_nums,
                    "weights": [str(w) for w in weights],
                    "exact_L_num": str(abs(sum_w)),
                    "exact_L_den": str(sum_abs),
                    "exact_ratio_num": str(ratio.numerator),
                    "exact_ratio_den": str(ratio.denominator),
                    "ratio_decimal": f"{float(ratio):.10f}",
                }
            )
        r_b = _ceil_scaled(best_frac, r_scale)
        r_bounds.append(r_b)
        _ = best_k

    # Annotate exact per-budget rational summaries
    r_bound_frac = Fraction(r_bounds[cheaper_budget], r_scale)
    target_frac = Fraction(eps_den - eps_num, eps_den + eps_num)
    min_eps_frac = (Fraction(1, 1) - r_bound_frac) / (Fraction(1, 1) + r_bound_frac)
    eps_frac = Fraction(eps_num, eps_den)
    margin_frac = min_eps_frac - eps_frac
    ratio_gap_frac = target_frac - r_bound_frac

    cert = {
        "race_id": case_meta["race_id"],
        "case_id": case_meta["case_id"],
        "spec_version": spec_entry["spec_version"],
        "domain_scale": dom_scale,
        "domain_lo": dom_lo,
        "domain_hi": dom_hi,
        "target_scale": int(sd["target_scale"]),
        "target_coeffs": list(sd["target_coeffs"]),
        "eps_num": eps_num,
        "eps_den": eps_den,
        "odd_only": True,
        "max_degree": 9,
        "cheaper_budget": cheaper_budget,
        "proven_lower_bound": cheaper_budget + 1,
        "r_scale": r_scale,
        "r_bounds": r_bounds,
        "transitions": transitions,
        "bounds_summary": {
            "initial_ratio": f"{r0_exact.numerator}/{r0_exact.denominator}",
            "r_bound_at_budget": f"{r_bound_frac.numerator}/{r_bound_frac.denominator}",
            "r_bound_decimal": f"{float(r_bound_frac):.10f}",
            "target_ratio": f"{target_frac.numerator}/{target_frac.denominator}",
            "target_ratio_decimal": f"{float(target_frac):.10f}",
            "ratio_gap": f"{ratio_gap_frac.numerator}/{ratio_gap_frac.denominator}",
            "ratio_gap_decimal": f"{float(ratio_gap_frac):.10f}",
            "min_achievable_error": f"{min_eps_frac.numerator}/{min_eps_frac.denominator}",
            "min_achievable_error_decimal": f"{float(min_eps_frac):.10f}",
            "allowed_error": f"{eps_frac.numerator}/{eps_frac.denominator}",
            "allowed_error_decimal": f"{float(eps_frac):.10f}",
            "error_margin": f"{margin_frac.numerator}/{margin_frac.denominator}",
            "error_margin_decimal": f"{float(margin_frac):.10f}",
        },
        "lean_bindings": {
            "module": "RaceToZero.Families.PolyApproxLowerBound",
            "spec_name": case_meta["lean_spec_name"],
            "cert_name": case_meta["lean_cert_name"],
            "valid_theorem": f"RaceToZero.Families.PolyApproxLowerBound.{case_meta['lean_valid_name']}",
            "lower_bound_theorem": f"RaceToZero.Families.PolyApproxLowerBound.{case_meta['lean_theorem_name']}",
        },
    }
    return cert


def verify_certificate(spec_entry: dict[str, Any], cert: dict[str, Any]) -> tuple[bool, str]:
    """Independent exact-integer verifier mirroring Lean `checkPolyOptLowerBoundFor`."""
    sd = spec_entry["spec_data"]
    if cert.get("race_id") != spec_entry["race_id"]:
        return False, "race_id mismatch"
    if cert.get("case_id") != spec_entry["case_id"]:
        return False, "case_id mismatch"
    if cert.get("spec_version") != spec_entry["spec_version"]:
        return False, "spec_version mismatch"

    if cert.get("odd_only") is not True or sd.get("odd_only") is not True:
        return False, "odd_only must be true"
    if cert.get("max_degree") != 9 or int(sd.get("max_degree", -1)) != 9:
        return False, "max_degree must be 9"
    if cert.get("target_scale") != 1 or int(sd.get("target_scale", -1)) != 1:
        return False, "target_scale must be 1"
    if cert.get("target_coeffs") != [1] or sd.get("target_coeffs") != [1]:
        return False, "target_coeffs must be [1]"

    for key in ("domain_scale", "domain_lo", "domain_hi", "eps_num", "eps_den"):
        if not isinstance(cert.get(key), int) or isinstance(cert.get(key), bool):
            return False, f"{key} must be strict int"
        if cert[key] != int(sd[key]):
            return False, f"{key} mismatch vs spec"

    dom_scale = cert["domain_scale"]
    dom_lo = cert["domain_lo"]
    dom_hi = cert["domain_hi"]
    eps_num = cert["eps_num"]
    eps_den = cert["eps_den"]
    if not (dom_scale > 0 and 0 < dom_lo <= dom_hi):
        return False, "invalid domain"
    if not (eps_den > 0 and 0 <= eps_num < eps_den):
        return False, "invalid epsilon"

    r_scale = cert.get("r_scale")
    cheaper_budget = cert.get("cheaper_budget")
    r_bounds = cert.get("r_bounds")
    if not isinstance(r_scale, int) or isinstance(r_scale, bool) or r_scale <= 0:
        return False, "invalid r_scale"
    if not isinstance(cheaper_budget, int) or isinstance(cheaper_budget, bool) or cheaper_budget < 0:
        return False, "invalid cheaper_budget"
    if not isinstance(r_bounds, list) or len(r_bounds) != cheaper_budget + 1:
        return False, "r_bounds length must equal cheaper_budget + 1"
    for idx, rb in enumerate(r_bounds):
        if not isinstance(rb, int) or isinstance(rb, bool) or not (0 < rb <= r_scale):
            return False, f"invalid r_bounds[{idx}]"
    if dom_lo * r_scale > r_bounds[0] * dom_hi:
        return False, "r_bounds[0] below domain_lo / domain_hi"
    for b in range(cheaper_budget):
        if r_bounds[b] > r_bounds[b + 1]:
            return False, f"r_bounds not monotone at {b}"

    transitions = cert.get("transitions")
    if not isinstance(transitions, list):
        return False, "transitions must be a list"

    covered: set[tuple[int, int]] = set()
    for ti, tr in enumerate(transitions):
        b = tr.get("budget")
        k = tr.get("step_cost")
        x_scale = tr.get("x_scale")
        nodes = tr.get("node_nums")
        raw_weights = tr.get("weights")
        if not (isinstance(b, int) and not isinstance(b, bool) and 2 <= b <= cheaper_budget):
            return False, f"transitions[{ti}] invalid budget"
        if not (isinstance(k, int) and not isinstance(k, bool) and k in ALLOWED_STEP_COSTS and k <= b):
            return False, f"transitions[{ti}] invalid step_cost"
        if not (isinstance(x_scale, int) and not isinstance(x_scale, bool) and x_scale > 0):
            return False, f"transitions[{ti}] invalid x_scale"
        if not isinstance(nodes, list) or len(nodes) != k + 1:
            return False, f"transitions[{ti}] node_nums must have length k + 1"
        if not isinstance(raw_weights, list) or len(raw_weights) != k + 1:
            return False, f"transitions[{ti}] weights must have length k + 1"
        for ni in nodes:
            if not isinstance(ni, int) or isinstance(ni, bool):
                return False, f"transitions[{ti}] non-integer node"
        weights: list[int] = []
        for wi in raw_weights:
            if isinstance(wi, int) and not isinstance(wi, bool):
                weights.append(wi)
            elif isinstance(wi, str):
                try:
                    weights.append(int(wi, 10))
                except ValueError:
                    return False, f"transitions[{ti}] invalid weight string"
            else:
                return False, f"transitions[{ti}] invalid weight type"

        if r_bounds[b - k] * x_scale > nodes[0] * r_scale:
            return False, f"transitions[{ti}] first node below r_bounds[{b - k}]"
        for i in range(k):
            if not (nodes[i] < nodes[i + 1]):
                return False, f"transitions[{ti}] nodes not strictly increasing"
        if nodes[k] > x_scale:
            return False, f"transitions[{ti}] last node exceeds 1"

        for j in range(k):
            exp = 2 * j + 1
            ann = sum(w * (a ** exp) for w, a in zip(weights, nodes))
            if ann != 0:
                return False, f"transitions[{ti}] failed annihilation for degree {exp}"

        sum_w = sum(weights)
        sum_abs = sum(abs(w) for w in weights)
        abs_sum_w = abs(sum_w)
        if sum_abs <= 0:
            return False, f"transitions[{ti}] zero weights"
        if r_bounds[b] * (sum_abs + abs_sum_w) < r_scale * (sum_abs - abs_sum_w):
            return False, f"transitions[{ti}] r_bounds[{b}] too small for Lagrange bound"
        covered.add((b, k))

    for b in range(2, cheaper_budget + 1):
        for k in ALLOWED_STEP_COSTS:
            if k <= b and (b, k) not in covered:
                return False, f"missing transition for budget={b}, step_cost={k}"

    if r_bounds[cheaper_budget] * (eps_den + eps_num) >= r_scale * (eps_den - eps_num):
        return False, "final ratio bound does not strictly beat (1-eps)/(1+eps)"

    return True, "ok"


def _git_show_bytes(repo_path: Path, ref_path: str) -> bytes:
    proc = subprocess.run(
        ["git", "-C", str(repo_path), "show", ref_path],
        check=True,
        capture_output=True,
    )
    return proc.stdout


def verify_incumbent_submission(
    case_meta: dict[str, Any],
    spec_entry: dict[str, Any],
    submissions_repo: Path,
) -> dict[str, Any]:
    sub_dir = case_meta["submission_dir"]
    meta_bytes = _git_show_bytes(submissions_repo, f"origin/main:{sub_dir}/metadata.json")
    sbean_bytes = _git_show_bytes(submissions_repo, f"origin/main:{sub_dir}/candidate.sbean")
    meta = json.loads(meta_bytes.decode("utf-8"))
    sbean_text = sbean_bytes.decode("utf-8")
    actual_sha = _sha256_bytes(sbean_bytes)
    if meta.get("candidate_sha256") != actual_sha:
        raise ValueError(f"candidate_sha256 mismatch for {sub_dir}")

    mod = parse_sbean_alg(sbean_text)
    pblocks = [d for d in mod.decls if isinstance(d, AlgPolyApproxDecl)]
    if len(pblocks) != 1 or len(mod.decls) != 1:
        raise ValueError(f"Expected exactly 1 poly_approx declaration in {sub_dir}")
    pa_ir = lower_alg_decl_to_ir(pblocks[0])
    steps = [tuple(int(c) for c in step) for step in pa_ir["steps"]]
    poly_scale = int(pa_ir["scale"])
    sd = spec_entry["spec_data"]
    case_obj = PolyApproxCase(
        race_id=spec_entry["race_id"],
        case_id=spec_entry["case_id"],
        domain_scale=int(sd["domain_scale"]),
        domain_lo=int(sd["domain_lo"]),
        domain_hi=int(sd["domain_hi"]),
        target_scale=int(sd["target_scale"]),
        target_coeffs=tuple(int(c) for c in sd["target_coeffs"]),
        eps_num=int(sd["eps_num"]),
        eps_den=int(sd["eps_den"]),
        odd_only=bool(sd["odd_only"]),
        max_steps=int(sd["max_steps"]),
        max_degree=int(sd["max_degree"]),
        max_matmuls=int(sd["max_matmuls"]),
        max_coeff_abs=int(sd["max_coeff_abs"]),
        work_scale=int(sd["work_scale"]),
        max_intervals=int(sd["max_intervals"]),
    )
    res = CertifiedPolyApproxChecker().verify_case(
        case_obj,
        {"scale": poly_scale, "steps": [list(s) for s in steps]},
        claimed_cost=int(meta["claimed_cost"]),
    )
    derived_cost = total_matmuls(True, list(steps))
    if not res.valid or derived_cost != case_meta["incumbent_cost"]:
        raise RuntimeError(
            f"Incumbent verification failed for {case_meta['case_id']}: valid={res.valid} "
            f"cost={derived_cost} expected={case_meta['incumbent_cost']} err={res.error}"
        )
    return {
        "pr_number": case_meta["pr_number"],
        "submission_id": meta["submission_id"],
        "submission_dir": sub_dir,
        "git_ref": f"origin/main:{sub_dir}/candidate.sbean",
        "candidate_sha256": actual_sha,
        "metadata_sha256": _sha256_bytes(meta_bytes),
        "contract_sha256": meta["contract_sha256"],
        "verified": True,
        "verified_cost": derived_cost,
        "step_degrees": [len(s) - 1 for s in steps],
        "num_intervals": res.details.get("num_intervals"),
        "max_certified_error": res.details.get("max_certified_error"),
        "poly_scale": poly_scale,
    }


def build_bundle(submissions_repo: Path | None = DEFAULT_SUBMISSIONS_REPO) -> dict[str, Any]:
    specs = load_case_specs()
    cases_out: list[dict[str, Any]] = []
    for cm in CASE_INCUMBENTS:
        spec_entry = specs[cm["case_id"]]
        cert = build_certificate(cm, spec_entry)
        ok, msg = verify_certificate(spec_entry, cert)
        if not ok:
            raise RuntimeError(f"Generated certificate failed self-check for {cm['case_id']}: {msg}")
        incumbent_info: dict[str, Any] | None = None
        if submissions_repo is not None and (submissions_repo / ".git").exists():
            incumbent_info = verify_incumbent_submission(cm, spec_entry, submissions_repo)
        cert_digest = _canonical_json_sha256(cert)
        cases_out.append(
            {
                "race_id": cm["race_id"],
                "case_id": cm["case_id"],
                "spec_version": spec_entry["spec_version"],
                "cases_json_path": spec_entry["cases_json_path"],
                "cases_json_sha256": spec_entry["cases_json_sha256"],
                "baseline_cost": spec_entry["baseline_cost"],
                "reference_cost": spec_entry["reference_cost"],
                "incumbent": incumbent_info,
                "incumbent_cost": cm["incumbent_cost"],
                "lower_bound": cm["cheaper_budget"] + 1,
                "lower_bound_equals_incumbent": (cm["cheaper_budget"] + 1) == cm["incumbent_cost"],
                "classification": "PROVEN_OPTIMAL",
                "scope_classification": "restricted_poly_contract",
                "cost_model": {
                    "checker_family": "CertifiedPolyApprox",
                    "odd_only": True,
                    "max_degree": 9,
                    "composition": "sequential",
                    "step_cost_table": {"1": 0, "3": 2, "5": 3, "7": 4, "9": 5},
                },
                "certificate_sha256": cert_digest,
                "certificate": cert,
            }
        )

    bundle: dict[str, Any] = {
        "schema_version": "rtz-poly-optimality-bundle-v1",
        "method": "exact_rational_lagrange_annihilation_interval_ratio_dp",
        "lean_toolchain": "leanprover/lean4:v4.14.0",
        "lean_module": "RaceToZero.Families.PolyApproxLowerBound",
        "lean_soundness_theorem": "RaceToZero.Families.PolyApproxLowerBound.checkPolyOptLowerBound_sound",
        "reproducible_lean_command": (
            "cd checkers/lean && lake env lean RaceToZero/Families/PolyApproxLowerBound.lean"
        ),
        "reproducible_python_command": "python3 tools/certify_poly_optimality.py --verify",
        "scope_note": SCOPE_NOTE,
        "parameters": {
            "x_scale": X_SCALE,
            "r_scale": R_SCALE,
            "allowed_step_costs": list(ALLOWED_STEP_COSTS),
        },
        "cases": cases_out,
    }
    bundle["bundle_sha256"] = _canonical_json_sha256(bundle["cases"])
    return bundle


def verify_bundle(bundle: dict[str, Any]) -> tuple[bool, list[str]]:
    errors: list[str] = []
    if bundle.get("schema_version") != "rtz-poly-optimality-bundle-v1":
        errors.append("Unexpected schema_version")
    if bundle.get("bundle_sha256") != _canonical_json_sha256(bundle.get("cases", [])):
        errors.append("bundle_sha256 mismatch")
    specs = load_case_specs()
    seen: set[str] = set()
    for entry in bundle.get("cases", []):
        cid = entry.get("case_id")
        if cid not in specs:
            errors.append(f"Unknown case_id: {cid}")
            continue
        seen.add(cid)
        spec_entry = specs[cid]
        if entry.get("cases_json_sha256") != spec_entry["cases_json_sha256"]:
            errors.append(f"{cid}: cases_json_sha256 mismatch")
        cert = entry.get("certificate", {})
        if entry.get("certificate_sha256") != _canonical_json_sha256(cert):
            errors.append(f"{cid}: certificate_sha256 mismatch")
        ok, msg = verify_certificate(spec_entry, cert)
        if not ok:
            errors.append(f"{cid}: {msg}")
        if entry.get("lower_bound") != cert.get("cheaper_budget", -1) + 1:
            errors.append(f"{cid}: lower_bound mismatch vs cheaper_budget + 1")
    expected = {cm["case_id"] for cm in CASE_INCUMBENTS}
    if seen != expected:
        errors.append(f"Case set mismatch: got {sorted(seen)} expected {sorted(expected)}")
    return (len(errors) == 0), errors


def _format_lean_int(v: int) -> str:
    return f"({v})" if v < 0 else str(v)


def _format_lean_int_list(vals: list[int]) -> str:
    return "[" + ", ".join(_format_lean_int(v) for v in vals) + "]"


def emit_lean_certs(bundle: dict[str, Any]) -> str:
    specs = load_case_specs()
    blocks: list[str] = []
    for entry, cm in zip(bundle["cases"], CASE_INCUMBENTS):
        cid = cm["case_id"]
        sd = specs[cid]["spec_data"]
        cert = entry["certificate"]
        lines = [
            f"def {cm['lean_spec_name']} : PolyApproxSpec :=",
            "  { domainScale := " + str(sd["domain_scale"]),
            "    domainLo := " + _format_lean_int(int(sd["domain_lo"])),
            "    domainHi := " + _format_lean_int(int(sd["domain_hi"])),
            "    targetScale := " + str(sd["target_scale"]),
            "    targetCoeffs := " + _format_lean_int_list([int(c) for c in sd["target_coeffs"]]),
            "    epsNum := " + str(sd["eps_num"]),
            "    epsDen := " + str(sd["eps_den"]),
            "    oddOnly := true",
            "    maxSteps := " + str(sd["max_steps"]),
            "    maxDegree := " + str(sd["max_degree"]),
            "    maxMatmuls := " + str(sd["max_matmuls"]),
            "    maxCoeffAbs := " + str(sd["max_coeff_abs"]),
            "    workScale := " + str(sd["work_scale"]),
            "    maxIntervals := " + str(sd["max_intervals"]) + " }",
            "",
            f"def {cm['lean_cert_name']} : PolyOptLowerBoundCert :=",
            f"  {{ raceId := \"{cert['race_id']}\"",
            f"    caseId := \"{cert['case_id']}\"",
            f"    specVersion := {cert['spec_version']}",
            f"    domainScale := {cert['domain_scale']}",
            f"    domainLo := {_format_lean_int(cert['domain_lo'])}",
            f"    domainHi := {_format_lean_int(cert['domain_hi'])}",
            f"    targetScale := {cert['target_scale']}",
            f"    targetCoeffs := {_format_lean_int_list(cert['target_coeffs'])}",
            f"    epsNum := {cert['eps_num']}",
            f"    epsDen := {cert['eps_den']}",
            "    oddOnly := true",
            "    maxDegree := 9",
            f"    cheaperBudget := {cert['cheaper_budget']}",
            f"    rScale := {cert['r_scale']}",
            "    rBounds := [" + ", ".join(str(x) for x in cert["r_bounds"]) + "]",
            "    transitions := [",
        ]
        for ti, tr in enumerate(cert["transitions"]):
            comma = "," if ti + 1 < len(cert["transitions"]) else ""
            w_ints = [int(w, 10) for w in tr["weights"]]
            lines.append(
                f"      {{ budget := {tr['budget']}, stepCost := {tr['step_cost']}, "
                f"xScale := {tr['x_scale']}, "
                f"nodeNums := {_format_lean_int_list(tr['node_nums'])}, "
                f"weights := {_format_lean_int_list(w_ints)} }}{comma}"
            )
        lines.append("    ] }")
        blocks.append("\n".join(lines))
    return "\n\n".join(blocks) + "\n"


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=DEFAULT_OUTPUT)
    parser.add_argument("--submissions-repo", type=Path, default=DEFAULT_SUBMISSIONS_REPO)
    parser.add_argument("--write", action="store_true", help="Generate and write certificate JSON bundle")
    parser.add_argument("--verify", action="store_true", help="Verify existing certificate JSON bundle")
    parser.add_argument("--emit-lean-certs", action="store_true", help="Print Lean certificate definitions")
    args = parser.parse_args(argv)

    if args.write:
        bundle = build_bundle(args.submissions_repo)
        ok, errs = verify_bundle(bundle)
        if not ok:
            print("ERROR: self-verification failed:", file=sys.stderr)
            for e in errs:
                print(f"  - {e}", file=sys.stderr)
            return 1
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(json.dumps(bundle, indent=2) + "\n", encoding="utf-8")
        print(f"Wrote {args.output} (bundle_sha256={bundle['bundle_sha256']})")
        for entry in bundle["cases"]:
            bs = entry["certificate"]["bounds_summary"]
            inc = entry["incumbent"]
            inc_msg = f"inc={inc['verified_cost']} (PR #{inc['pr_number']}, ok)" if inc else f"inc={entry['incumbent_cost']} (not checked)"
            print(
                f"  {entry['case_id']}: {inc_msg}, LB={entry['lower_bound']}, "
                f"R({entry['certificate']['cheaper_budget']})={bs['r_bound_decimal']} < {bs['target_ratio_decimal']}, "
                f"min_eps={bs['min_achievable_error_decimal']} > {bs['allowed_error_decimal']} "
                f"(margin=+{bs['error_margin_decimal']})"
            )
        if args.emit_lean_certs:
            print()
            print(emit_lean_certs(bundle))
        return 0

    if args.emit_lean_certs:
        bundle = json.loads(args.output.read_text(encoding="utf-8")) if args.output.exists() else build_bundle(args.submissions_repo)
        print(emit_lean_certs(bundle), end="")
        return 0

    if args.verify or True:
        if not args.output.exists():
            print(f"ERROR: missing bundle {args.output}", file=sys.stderr)
            return 1
        bundle = json.loads(args.output.read_text(encoding="utf-8"))
        ok, errs = verify_bundle(bundle)
        if not ok:
            print("ERROR: verification failed:", file=sys.stderr)
            for e in errs:
                print(f"  - {e}", file=sys.stderr)
            return 1
        print(f"Verified {args.output} ({len(bundle['cases'])} cases, bundle_sha256={bundle['bundle_sha256']})")
        return 0


if __name__ == "__main__":
    raise SystemExit(main())
