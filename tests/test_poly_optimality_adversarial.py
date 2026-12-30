# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Independent adversarial falsification tests for ML061/ML062 optimality claims.

Reconstructs the interval-ratio + Lagrange-annihilation lower bound AND exact
rational Bernstein polynomial verification completely from scratch using only
primary specifications (`challenges/ML061/v1/cases.json`,
`challenges/ML062/v1/cases.json`), primary checkers (`checkers/bean/sbean.py`,
`checkers/families/certified_poly_approx.py`), and the 6 submitted `.sbean`
files in sibling repo `open-algorithm-agents` (`origin/main`).
"""

from __future__ import annotations

from decimal import Decimal, getcontext
from fractions import Fraction
import hashlib
import json
import math
from pathlib import Path
import subprocess
import unittest

from checkers.bean.sbean import (
    AlgPolyApproxDecl,
    SBeanError,
    parse_sbean,
    parse_sbean_alg,
)
from checkers.families.certified_poly_approx import (
    CertifiedPolyApproxChecker,
    PolyApproxCase,
    check_subinterval,
    total_matmuls,
)

REPO_ROOT = Path(__file__).resolve().parent.parent
OPEN_ALGO_REPO = REPO_ROOT.parent / "open-algorithm-agents"

# (race_id, case_id, submission_relpath, cheaper_budget_B, incumbent_cost, claimed_lb_float)
CASES_SPEC: tuple[tuple[str, str, str, int, int, float], ...] = (
    ("ML061", "ML061-1", "submissions/ML061/v1/ml061-v1-case1-opt-5", 4, 5, 0.068547),
    ("ML061", "ML061-2", "submissions/ML061/v1/ml061-v1-case2-opt-5", 4, 5, 0.182802),
    ("ML061", "ML061-3", "submissions/ML061/v1/ml061-v1-case3-opt-7", 6, 7, 0.101261),
    ("ML062", "ML062-1", "submissions/ML062/v1/ml062-v1-case1-opt-6", 5, 6, 0.035357),
    ("ML062", "ML062-2", "submissions/ML062/v1/ml062-v1-case2-opt-7", 6, 7, 0.039393),
    ("ML062", "ML062-3", "submissions/ML062/v1/ml062-v1-case3-opt-8", 7, 8, 0.073364),
)

# ---------------------------------------------------------------------------
# Exact rational polynomial & Bernstein helpers (pure stdlib Fractions)
# ---------------------------------------------------------------------------


def _poly_trim(p: list[Fraction]) -> list[Fraction]:
    out = list(p)
    while len(out) > 1 and out[-1] == 0:
        out.pop()
    return out


def _poly_add(p: list[Fraction], q: list[Fraction]) -> list[Fraction]:
    n = max(len(p), len(q))
    zero = Fraction(0)
    return _poly_trim(
        [(p[i] if i < len(p) else zero) + (q[i] if i < len(q) else zero) for i in range(n)]
    )


def _poly_mul(p: list[Fraction], q: list[Fraction]) -> list[Fraction]:
    pt = _poly_trim(p)
    qt = _poly_trim(q)
    zero = Fraction(0)
    if pt == [zero] or qt == [zero]:
        return [zero]
    out = [zero] * (len(pt) + len(qt) - 1)
    for i, a in enumerate(pt):
        if a == 0:
            continue
        for j, b in enumerate(qt):
            if b == 0:
                continue
            out[i + j] += a * b
    return _poly_trim(out)


def _poly_compose(outer: list[Fraction], inner: list[Fraction]) -> list[Fraction]:
    res = [Fraction(0)]
    for c in reversed(_poly_trim(outer)):
        res = _poly_add(_poly_mul(res, inner), [c])
    return _poly_trim(res)


def _poly_eval(p: list[Fraction], x: Fraction) -> Fraction:
    res = Fraction(0)
    for c in reversed(p):
        res = res * x + c
    return res


def _poly_shift_scale(p: list[Fraction], a: Fraction, w: Fraction) -> list[Fraction]:
    """Return exact power-basis coefficients of q(t) = p(a + w * t) for t in [0, 1]."""
    lin = [a, w]
    res = [Fraction(0)]
    for c in reversed(_poly_trim(p)):
        res = _poly_add(_poly_mul(res, lin), [c])
    return _poly_trim(res)


def _power_to_bernstein_unit(p: list[Fraction]) -> list[Fraction]:
    """Convert power basis p(t) on [0, 1] to exact Bernstein control points."""
    pt = _poly_trim(p)
    n = len(pt) - 1
    out: list[Fraction] = []
    for j in range(n + 1):
        acc = Fraction(0)
        for k in range(j + 1):
            acc += pt[k] * Fraction(math.comb(j, k), math.comb(n, k))
        out.append(acc)
    return out


def _bernstein_split_half(ctrl: list[Fraction]) -> tuple[list[Fraction], list[Fraction]]:
    """Exact de Casteljau subdivision at t = 1/2."""
    n = len(ctrl) - 1
    left = [ctrl[0]]
    right = [ctrl[-1]]
    cur = list(ctrl)
    for _ in range(n):
        cur = [(cur[i] + cur[i + 1]) / 2 for i in range(len(cur) - 1)]
        left.append(cur[0])
        right.append(cur[-1])
    right.reverse()
    return left, right


def _verify_bernstein_stepwise(
    steps_q: list[list[Fraction]],
    dom_lo: Fraction,
    dom_hi: Fraction,
    eps: Fraction,
    *,
    max_depth: int = 24,
    max_leaves: int = 5000,
) -> tuple[bool, Fraction, Fraction, int]:
    """Prove |F(s) - 1| <= eps for all s in [dom_lo, dom_hi] via sequential Bernstein bounds."""
    stack = [(dom_lo, dom_hi, 0)]
    max_ub = Fraction(0)
    max_lb = Fraction(0)
    leaves = 0
    for s in (dom_lo, dom_hi):
        v = s
        for p in steps_q:
            v = _poly_eval(p, v)
        max_lb = max(max_lb, abs(v - 1))
    while stack:
        lo, hi, depth = stack.pop()
        cur_lo, cur_hi = lo, hi
        for p in steps_q:
            b = _power_to_bernstein_unit(_poly_shift_scale(p, cur_lo, cur_hi - cur_lo))
            cur_lo, cur_hi = min(b), max(b)
        ub = max(abs(cur_lo - 1), abs(cur_hi - 1))
        if ub <= eps:
            leaves += 1
            if ub > max_ub:
                max_ub = ub
            continue
        mid = (lo + hi) / 2
        v = mid
        for p in steps_q:
            v = _poly_eval(p, v)
        max_lb = max(max_lb, abs(v - 1))
        if max_lb > eps or depth >= max_depth or leaves >= max_leaves:
            return False, ub, max_lb, leaves
        stack.append((mid, hi, depth + 1))
        stack.append((lo, mid, depth + 1))
    return True, max_ub, max_lb, leaves


def _verify_bernstein_expanded(
    steps_q: list[list[Fraction]],
    dom_lo: Fraction,
    dom_hi: Fraction,
    eps: Fraction,
    *,
    max_boxes: int = 256,
) -> tuple[bool, int, Fraction, Fraction, int]:
    """Expand F(s) = p_T(...(p_1(s))) exactly and verify via de Casteljau subdivision."""
    poly = [Fraction(0), Fraction(1)]
    for p in steps_q:
        poly = _poly_compose(p, poly)
    deg = len(poly) - 1
    shifted = _poly_shift_scale(poly, dom_lo, dom_hi - dom_lo)
    err_ctrl = [c - 1 for c in _power_to_bernstein_unit(shifted)]
    stack = [err_ctrl]
    leaves = 0
    max_ub = Fraction(0)
    max_lb = Fraction(0)
    while stack:
        ctrl = stack.pop()
        max_lb = max(max_lb, abs(ctrl[0]), abs(ctrl[-1]))
        if max_lb > eps:
            return False, deg, Fraction(-1), max_lb, leaves
        ub = max(abs(x) for x in ctrl)
        if ub <= eps:
            leaves += 1
            if ub > max_ub:
                max_ub = ub
            continue
        if leaves + len(stack) >= max_boxes:
            return False, deg, ub, max_lb, leaves
        left, right = _bernstein_split_half(ctrl)
        stack.append(right)
        stack.append(left)
    return True, deg, max_ub, max_lb, leaves


# ---------------------------------------------------------------------------
# Independent Lagrange-annihilation + interval-ratio lower bound helpers
# ---------------------------------------------------------------------------


def _lagrange_annihilation_lb(
    a: Fraction, degree: int, nodes: list[Fraction]
) -> Fraction:
    """Exact rational lower bound for odd polynomials of degree <= `degree` on [a, 1].

    Explicitly checks the annihilation identity sum_i alpha_i * x_i^(2r+1) == 0
    for every odd basis power r = 0..m where degree = 2m + 1.
    """
    if degree % 2 != 1 or degree < 1:
        raise ValueError("degree must be positive odd")
    m = (degree - 1) // 2
    if len(nodes) != m + 2:
        raise ValueError("nodes must have length m + 2")
    for idx, x in enumerate(nodes):
        if x < a or x > 1:
            raise ValueError("node outside [a, 1]")
        if idx > 0 and nodes[idx - 1] >= x:
            raise ValueError("nodes must be strictly increasing")
    u = [x * x for x in nodes]
    alphas: list[Fraction] = []
    for i in range(m + 2):
        denom = Fraction(1)
        for j in range(m + 2):
            if i != j:
                denom *= u[i] - u[j]
        alphas.append(Fraction(1) / (denom * nodes[i]))
    for r in range(m + 1):
        moment = sum(alphas[i] * (nodes[i] ** (2 * r + 1)) for i in range(m + 2))
        if moment != 0:
            raise AssertionError(f"Lagrange annihilation identity failed for r={r}")
    return abs(sum(alphas)) / sum(abs(al) for al in alphas)


def _ceil_fraction(q: Fraction, den: int) -> Fraction:
    return Fraction((q.numerator * den + q.denominator - 1) // q.denominator, den)


def _remez_nodes_decimal(a_dec: Decimal, degree: int, iters: int = 45) -> list[Decimal]:
    """High-precision (60-digit) odd Remez to propose near-optimal rational node candidates."""
    m = (degree - 1) // 2
    n = m + 2
    u_lo = a_dec * a_dec
    u_hi = Decimal(1)
    xs = [
        (
            (u_lo + u_hi) / 2
            - (u_hi - u_lo) / 2 * Decimal(str(math.cos(math.pi * i / (n - 1))))
        ).sqrt()
        for i in range(n)
    ]
    xs[0] = a_dec
    xs[-1] = Decimal(1)

    def solve_lin(mat: list[list[Decimal]], rhs: list[Decimal]) -> list[Decimal]:
        k = len(rhs)
        aug = [row[:] + [b] for row, b in zip(mat, rhs)]
        for col in range(k):
            piv = max(range(col, k), key=lambda r: abs(aug[r][col]))
            aug[col], aug[piv] = aug[piv], aug[col]
            pv = aug[col][col]
            for j in range(col, k + 1):
                aug[col][j] /= pv
            for r in range(k):
                if r != col:
                    fac = aug[r][col]
                    for j in range(col, k + 1):
                        aug[r][j] -= fac * aug[col][j]
        return [aug[r][k] for r in range(k)]

    def eval_p(cs: list[Decimal], x: Decimal) -> Decimal:
        u = x * x
        val = Decimal(0)
        for c in reversed(cs):
            val = val * u + c
        return val * x

    def eval_dp(cs: list[Decimal], x: Decimal) -> Decimal:
        u = x * x
        val = Decimal(0)
        for j in range(len(cs) - 1, -1, -1):
            val = val * u + Decimal(2 * j + 1) * cs[j]
        return val

    def bisect_root(cs: list[Decimal], lo: Decimal, hi: Decimal) -> Decimal:
        glo = eval_dp(cs, lo)
        for _ in range(150):
            mid = (lo + hi) / 2
            gm = eval_dp(cs, mid)
            if gm == 0:
                return mid
            if (gm > 0) == (glo > 0):
                lo, glo = mid, gm
            else:
                hi = mid
        return (lo + hi) / 2

    for _ in range(iters):
        mat = [
            [x ** (2 * j + 1) for j in range(m + 1)] + [Decimal((-1) ** i)]
            for i, x in enumerate(xs)
        ]
        sol = solve_lin(mat, [Decimal(1)] * n)
        cs = sol[:-1]
        steps = 400
        grid = [a_dec + (Decimal(1) - a_dec) * i / steps for i in range(steps + 1)]
        dps = [eval_dp(cs, x) for x in grid]
        cand = [a_dec]
        for i in range(steps):
            if (dps[i] < 0 < dps[i + 1]) or (dps[i] > 0 > dps[i + 1]):
                cand.append(bisect_root(cs, grid[i], grid[i + 1]))
        cand.append(Decimal(1))
        errs = [eval_p(cs, x) - 1 for x in cand]
        filt: list[int] = []
        for idx in range(len(cand)):
            if not filt:
                filt.append(idx)
            elif (errs[idx] >= 0) == (errs[filt[-1]] >= 0):
                if abs(errs[idx]) > abs(errs[filt[-1]]):
                    filt[-1] = idx
            else:
                filt.append(idx)
        while len(filt) > n:
            if abs(errs[filt[0]]) < abs(errs[filt[-1]]):
                filt.pop(0)
            else:
                filt.pop()
        if len(filt) != n:
            break
        new_xs = [cand[i] for i in filt]
        if max(abs(x1 - x2) for x1, x2 in zip(xs, new_xs)) < Decimal("1e-35"):
            xs = new_xs
            break
        xs = new_xs
    return xs


def _degree_sequences(budget: int) -> list[tuple[int, ...]]:
    """Enumerate ALL ordered degree sequences from {3, 5, 7, 9} with cost <= budget."""
    degs = ((3, 2), (5, 3), (7, 4), (9, 5))
    out: list[tuple[int, ...]] = [()]

    def dfs(seq: tuple[int, ...], cost: int) -> None:
        for d, c in degs:
            if cost + c <= budget:
                nxt = seq + (d,)
                out.append(nxt)
                dfs(nxt, cost + c)

    dfs((), 0)
    return out


def _load_case(race_id: str, case_id: str) -> tuple[PolyApproxCase, dict, str]:
    path = REPO_ROOT / "challenges" / race_id / "v1" / "cases.json"
    raw = path.read_bytes()
    data = json.loads(raw.decode("utf-8"))
    for entry in data["cases"]:
        if entry["case_id"] == case_id:
            sp = entry["spec_data"]
            pcase = PolyApproxCase(
                race_id=race_id,
                case_id=case_id,
                domain_scale=sp["domain_scale"],
                domain_lo=sp["domain_lo"],
                domain_hi=sp["domain_hi"],
                target_scale=sp["target_scale"],
                target_coeffs=tuple(sp["target_coeffs"]),
                eps_num=sp["eps_num"],
                eps_den=sp["eps_den"],
                odd_only=sp["odd_only"],
                max_steps=sp["max_steps"],
                max_degree=sp["max_degree"],
                max_matmuls=sp["max_matmuls"],
                max_coeff_abs=sp["max_coeff_abs"],
                work_scale=sp["work_scale"],
                max_intervals=sp["max_intervals"],
            )
            return pcase, sp, hashlib.sha256(raw).hexdigest()
    raise KeyError(f"Case {case_id} not found in {path}")


def _make_sbean(body_steps: str, *, scale: str = "10000") -> str:
    return (
        "#@sbean version=2\n"
        "#@kind alg\n"
        "#@race ML061\n"
        "#@spec_version 1\n"
        "#@case ML061-1\n"
        "#@parent baseline\n"
        "alg adversarial_test {\n"
        f"  poly_approx p(scale: {scale}) {{\n"
        f"    {body_steps}\n"
        "  }\n"
        "}\n"
    )


class TestPolyOptimalityAdversarial(unittest.TestCase):
    """Independent adversarial audit tests for ML061 and ML062 optimality."""

    def test_all_six_incumbents_exact_bernstein_and_digests(self) -> None:
        if not OPEN_ALGO_REPO.is_dir():
            self.skipTest("Sibling repo open-algorithm-agents not present")
        checker = CertifiedPolyApproxChecker()
        for race_id, case_id, sub_rel, _budget, inc_cost, _claimed in CASES_SPEC:
            with self.subTest(case_id=case_id):
                pcase, sp, contract_sha = _load_case(race_id, case_id)
                raw_sb = subprocess.check_output(
                    ["git", "-C", str(OPEN_ALGO_REPO), "show", f"origin/main:{sub_rel}/candidate.sbean"]
                )
                raw_md = subprocess.check_output(
                    ["git", "-C", str(OPEN_ALGO_REPO), "show", f"origin/main:{sub_rel}/metadata.json"]
                )
                md = json.loads(raw_md.decode("utf-8"))
                self.assertEqual(hashlib.sha256(raw_sb).hexdigest(), md["candidate_sha256"])
                if contract_sha != md["contract_sha256"]:
                    # After PROVEN_OPTIMAL closure, audit_headroom updates lifecycle metadata in cases.json;
                    # verify the pre-closure git HEAD bytes match metadata.json AND frozen spec_data is unchanged.
                    pre_raw = subprocess.check_output(
                        ["git", "-C", str(REPO_ROOT), "show", f"HEAD:challenges/{race_id}/v1/cases.json"]
                    )
                    self.assertEqual(hashlib.sha256(pre_raw).hexdigest(), md["contract_sha256"])
                    pre_doc = json.loads(pre_raw.decode("utf-8"))
                    pre_case = next(c for c in pre_doc["cases"] if c["case_id"] == case_id)
                    cur_doc = json.loads((REPO_ROOT / "challenges" / race_id / "v1" / "cases.json").read_text(encoding="utf-8"))
                    cur_case = next(c for c in cur_doc["cases"] if c["case_id"] == case_id)
                    for immutable_key in ("spec_data", "baseline_cost", "reference_cost", "shape"):
                        self.assertEqual(cur_case[immutable_key], pre_case[immutable_key])

                doc = parse_sbean(raw_sb.decode("utf-8"))
                mod = parse_sbean_alg(doc)
                decls = [d for d in mod.decls if isinstance(d, AlgPolyApproxDecl)]
                self.assertEqual(len(decls), 1)
                decl = decls[0]
                steps_int = [tuple(st.coeffs) for st in decl.steps]
                cost = total_matmuls(sp["odd_only"], steps_int)
                self.assertEqual(cost, inc_cost)
                self.assertEqual(cost, md["claimed_cost"])

                steps_q = [[Fraction(c, decl.scale) for c in st] for st in steps_int]
                dom_lo = Fraction(sp["domain_lo"], sp["domain_scale"])
                dom_hi = Fraction(sp["domain_hi"], sp["domain_scale"])
                eps = Fraction(sp["eps_num"], sp["eps_den"])

                ok_sw, ub_sw, lb_sw, _leaves = _verify_bernstein_stepwise(
                    steps_q, dom_lo, dom_hi, eps
                )
                self.assertTrue(ok_sw, f"Stepwise Bernstein failed for {case_id}")
                self.assertLessEqual(lb_sw, ub_sw)
                self.assertLessEqual(ub_sw, eps)

                total_deg = math.prod(len(st) - 1 for st in steps_int)
                if total_deg <= 45:
                    ok_ex, deg_ex, ub_ex, lb_ex, _ex_leaves = _verify_bernstein_expanded(
                        steps_q, dom_lo, dom_hi, eps
                    )
                    self.assertTrue(ok_ex, f"Expanded Bernstein failed for {case_id}")
                    self.assertEqual(deg_ex, total_deg)
                    self.assertLessEqual(lb_ex, ub_ex)
                    self.assertLessEqual(ub_ex, eps)

                res = checker.verify_case(
                    pcase,
                    {"scale": decl.scale, "steps": [list(s) for s in steps_int]},
                    claimed_cost=inc_cost,
                )
                self.assertTrue(res.valid, res.error)
                self.assertEqual(res.cost, inc_cost)

    def test_independent_exact_dp_lower_bounds_all_partitions(self) -> None:
        getcontext().prec = 60
        expected_counts = {4: 5, 5: 8, 6: 12, 7: 19}
        for race_id, case_id, _sub_rel, budget, _inc_cost, claimed_lb in CASES_SPEC:
            with self.subTest(case_id=case_id):
                _pcase, sp, _sha = _load_case(race_id, case_id)
                a = Fraction(sp["domain_lo"], sp["domain_scale"])
                eps = Fraction(sp["eps_num"], sp["eps_den"])
                seqs = _degree_sequences(budget)
                self.assertEqual(len(seqs), expected_counts[budget])

                min_lb: Fraction | None = None
                for seq in seqs:
                    if not seq:
                        lb = _lagrange_annihilation_lb(a, 1, [a, Fraction(1)])
                    else:
                        rho = a
                        for d in seq:
                            rho_dec = Decimal(rho.numerator) / Decimal(rho.denominator)
                            xs_d = _remez_nodes_decimal(rho_dec, d)
                            node_den = 10**10
                            nodes = [rho]
                            for xd in xs_d[1:-1]:
                                rx = Fraction(int((xd * node_den).to_integral_value()), node_den)
                                nodes.append(rx)
                            nodes.append(Fraction(1))
                            lb = _lagrange_annihilation_lb(rho, d, nodes)
                            rho = _ceil_fraction((1 - lb) / (1 + lb), 10**12)
                    self.assertGreater(
                        lb, eps, f"{case_id} seq={seq} lb={float(lb)} did not exceed eps={float(eps)}"
                    )
                    if min_lb is None or lb < min_lb:
                        min_lb = lb
                assert min_lb is not None
                self.assertGreater(float(min_lb), claimed_lb)
                if case_id == "ML061-3":
                    # Extra scrutiny on the narrowest margin (ML061-3 at B=6, seq=(5, 5))
                    self.assertGreater(min_lb, Fraction(101296, 1_000_000))
                    self.assertGreater(min_lb - eps, Fraction(1296, 1_000_000))

    def test_d1_invariance_sign_flip_and_zero_crossing_lemma(self) -> None:
        # 1. Exact invariance of interval ratio under any nonzero linear scaling p(x) = alpha * x.
        a = Fraction(8, 100)
        b = Fraction(1)
        for alpha in (Fraction(1), Fraction(-1), Fraction(10**12), Fraction(-1, 10**9)):
            lo = min(abs(alpha * a), abs(alpha * b))
            hi = max(abs(alpha * a), abs(alpha * b))
            self.assertEqual(lo / hi, a / b)

        # 2. Zero-crossing lemma: if an odd composition hits 0, all subsequent odd steps stay at 0.
        p1 = [Fraction(0), Fraction(1), Fraction(0), Fraction(-2)]  # x - 2x^3
        p2 = [Fraction(0), Fraction(3), Fraction(0), Fraction(-2)]
        p3 = [Fraction(0), Fraction(5), Fraction(0), Fraction(-10), Fraction(0), Fraction(6)]
        # Verify p1(0.5) > 0 and p1(1) < 0 so by IVT a root exists in (0.5, 1), and check p2(p3(0)) = 0.
        self.assertGreater(_poly_eval(p1, Fraction(1, 2)), 0)
        self.assertLess(_poly_eval(p1, Fraction(1)), 0)
        self.assertEqual(_poly_eval(p3, _poly_eval(p2, Fraction(0))), 0)

        # 3. Checker accepts sign-flipped intermediate steps and 14x(-x) padding (16 steps, cost 5).
        pcase, _sp, _sha = _load_case("ML061", "ML061-1")
        chk = CertifiedPolyApproxChecker()
        inc = [[0, 22678, 0, -17278], [0, 25665, 0, -29755, 0, 14262]]
        neg_inc = [[-c for c in st] for st in inc]
        r_flip = chk.verify_case(pcase, {"scale": 10000, "steps": neg_inc}, claimed_cost=5)
        self.assertTrue(r_flip.valid, r_flip.error)
        self.assertEqual(r_flip.cost, 5)

        r_pad16 = chk.verify_case(pcase, {"scale": 10000, "steps": [[0, -10000]] * 14 + inc})
        self.assertTrue(r_pad16.valid, r_pad16.error)
        self.assertEqual(r_pad16.cost, 5)

        r_pad17 = chk.verify_case(pcase, {"scale": 10000, "steps": [[0, -10000]] * 15 + inc})
        self.assertFalse(r_pad17.valid)

        r_odd_neg = chk.verify_case(pcase, {"scale": 10000, "steps": [[0, -10000]] + inc})
        self.assertFalse(r_odd_neg.valid)

    def test_adversarial_edge_cases_parser_and_checker(self) -> None:
        pcase, _sp, _sha = _load_case("ML061", "ML061-1")
        chk = CertifiedPolyApproxChecker()

        # Checker rejections
        invalid_plans = [
            {"scale": 10000, "steps": [[0]]},  # zero polynomial
            {"scale": 10000, "steps": [[10000]]},  # d=0 constant
            {"scale": 10000, "steps": [[0, 10000, 0, 0]]},  # trailing zeros
            {"scale": 10000, "steps": [[0, 0, 10000]]},  # even degree
            {"scale": -10000, "steps": [[0, 10000]]},  # negative scale
            {"scale": 0, "steps": [[0, 10000]]},  # zero scale
            {"scale": 10**9 + 1, "steps": [[0, 10**9 + 1]]},  # scale > ceiling
            {"scale": 10**9, "steps": [[0, 10**12 + 1]]},  # coeff > max_coeff_abs
            {"scale": 10000, "steps": [[0, 10000]] * 17},  # > max_steps=16
            {"scale": 10000, "steps": [[0] * 11 + [1]]},  # deg 11 > max_degree=9
            {"scale": 10000, "steps": [[0, 10000]] * 16},  # cost 0, fails error bound
            {"scale": 1, "steps": [[0, 10**12], [0, 10**12]]},  # huge d=1 scaling chain
            {"scale": 10000, "steps": [[0, 0, 0, 10000]]},  # pure monomial x^3
            {"scale": 10000, "steps": [[0, 10000, 0, -20000], [0, 25665, 0, -29755, 0, 14262]]},
        ]
        for plan in invalid_plans:
            with self.subTest(plan=plan):
                self.assertFalse(chk.verify_case(pcase, plan).valid)

        # Degenerate and reversed subintervals
        self.assertEqual(check_subinterval(pcase, 10000, [(0, 10000)], 10**8, 10**8), (True, 0))
        self.assertEqual(check_subinterval(pcase, 10000, [(0, 10000)], 5 * 10**7, 4 * 10**7), (False, -1))

        # Non-monotonic step 1 of ML061-1 incumbent (peaks near 0.9996 inside [0.25, 1] and drops to 0.54)
        p1 = [Fraction(0), Fraction(22678, 10000), Fraction(0), Fraction(-17278, 10000)]
        self.assertGreater(_poly_eval(p1, Fraction(65, 100)), _poly_eval(p1, Fraction(1)))

        # sbean parser rejects trailing zeros, zero poly, negative scale, and zero scale
        for bad_src in (
            _make_sbean("step(0, 10000, 0, 0);"),
            _make_sbean("step(0);"),
            _make_sbean("step(0, 10000);", scale="-10000"),
            _make_sbean("step(0, 10000);", scale="0"),
        ):
            with self.subTest(bad_src=bad_src):
                with self.assertRaises(SBeanError):
                    parse_sbean_alg(parse_sbean(bad_src))

        # sbean parser permits even_deg and d=0 syntactically, but checker rejects them
        for deferred_src in (
            _make_sbean("step(0, 0, 10000);"),
            _make_sbean("step(10000);"),
        ):
            mod = parse_sbean_alg(parse_sbean(deferred_src))
            decl = mod.decls[0]
            assert isinstance(decl, AlgPolyApproxDecl)
            res = chk.verify_case(
                pcase, {"scale": decl.scale, "steps": [list(st.coeffs) for st in decl.steps]}
            )
            self.assertFalse(res.valid)

    def test_ml061_1_outside_contract_paterson_stockmeyer_note(self) -> None:
        # Single odd degree-9 polynomial costs 5 inside the contract (d+1)/2 = 5,
        # but outside the contract evaluates in 4 matmuls via Paterson-Stockmeyer:
        # A = X^T X, B = A^2, C = B (c5 I + c7 A + c9 B), Y = X (c1 I + c3 A + C).
        step9_int = (0, 50213, 0, -223348, 0, 532249, 0, -569240, 0, 220576)
        step9_q = [Fraction(c, 10000) for c in step9_int]
        ok, deg, ub, lb, _leaves = _verify_bernstein_expanded(
            [step9_q], Fraction(1, 4), Fraction(1), Fraction(1, 20)
        )
        self.assertTrue(ok)
        self.assertEqual(deg, 9)
        self.assertLessEqual(lb, ub)
        self.assertLessEqual(ub, Fraction(1, 20))
        pcase, _sp, _sha = _load_case("ML061", "ML061-1")
        res = CertifiedPolyApproxChecker().verify_case(
            pcase, {"scale": 10000, "steps": [list(step9_int)]}
        )
        self.assertTrue(res.valid, res.error)
        self.assertEqual(res.cost, 5)  # Contract prices degree-9 at (9+1)/2 = 5


if __name__ == "__main__":
    unittest.main()
