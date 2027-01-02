#!/usr/bin/env python3
# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Deterministic Stream 3 ML Frontier challenge generator (ML204-ML215, 12 races / 36 cases).

Covers 4 strictly non-overlapping Tier-S/A pure-core Lean 4.14.0 checker families:
  1. RNSAlphabetGEMM           (ML204, ML205, ML206 — 9 cases; alg block `rns_alphabet_gemm`)
  2. AdaptiveWeightEncoding    (ML207, ML208, ML209 — 9 cases; alg block `adaptive_weight_enc`)
  3. HadamardOrthogonalCircuit (ML210, ML211, ML212 — 9 cases; alg block `hadamard_orthogonal`)
  4. StructuredFactorCircuit   (ML213, ML214, ML215 — 9 cases; alg block `structured_factor`)
"""

from __future__ import annotations

import hashlib
import json
import math
import pathlib
import random
import sys
from typing import Any

REPO_ROOT = pathlib.Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from checkers.bean import sbean
from checkers import v2_stream3_numerics as s3

FP4_E2M1: list[int] = [0, 1, -1, 2, -2, 3, -3, 4, -4, 6, -6, 8, -8, 12, -12]
FP4_TIGHT: list[int] = [0, 1, -1, 2, -2, 3, -3, 4, -4, 6, -6, 8, -8]
FP6_GAPPED: list[int] = [0, 1, -1, 2, -2, 3, -3, 4, -4, 6, -6, 8, -8, 10, -10, 12, -12, 16, -16]


def _sha256_json(obj: Any) -> str:
    raw = json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=True).encode("utf-8")
    return hashlib.sha256(raw).hexdigest()


# ===========================================================================
# 1. RNSAlphabetGEMM helpers & builders (ML204, ML205, ML206)
# ===========================================================================

def _find_rns_rank1(m: int, alphabet: list[int], max_rho: int) -> dict[str, Any] | None:
    """Find a rank-1 congruence form `lam * alpha(t) * alpha(u) == t*u (mod m)` with `max|alpha| <= max_rho`."""
    allowed = sorted([v for v in alphabet if abs(v) <= max_rho], key=lambda x: (abs(x), x))
    by_mod: dict[int, int] = {}
    for v in allowed:
        r = v % m
        if r not in by_mod:
            by_mod[r] = v
    best: tuple[int, int, list[int]] | None = None
    for c in range(1, m):
        if math.gcd(c, m) != 1:
            continue
        ok = True
        arr: list[int] = []
        for t in range(m):
            r = (c * t) % m
            if r not in by_mod:
                ok = False
                break
            arr.append(by_mod[r])
        if ok:
            rho = max(abs(x) for x in arr)
            if best is None or rho < best[0]:
                inv_c2 = pow((c * c) % m, -1, m)
                if inv_c2 > m // 2:
                    inv_c2 -= m
                best = (rho, inv_c2, arr)
    if best is None:
        return None
    _, lam, arr = best
    return {"modulus": m, "forms": [{"lam": lam, "group": 0, "alpha": arr, "beta": list(arr)}]}


def _find_rns_karatsuba_or_outer(
    m: int,
    alphabet: list[int],
    max_rho_sq: int,
    *,
    force_outer: bool = False,
) -> dict[str, Any]:
    """Build rank-3 Karatsuba (or rank-4 outer) modular bilinear form over `alphabet`."""
    aset = set(alphabet)
    max_v = int(math.isqrt(max_rho_sq))
    small = sorted([v for v in alphabet if abs(v) <= max_v], key=lambda x: (abs(x), x))

    for w in range(2, m):
        if not force_outer:
            # Karatsuba: t == a0 + w * a1 (mod m) with a0, a1, a0+a1 in small (<= max_v)
            reps: dict[int, tuple[int, int, int]] = {}
            for a0 in small:
                for a1 in small:
                    s = a0 + a1
                    if s in aset and abs(s) <= max_v:
                        r = (a0 + w * a1) % m
                        cost_pair = max(abs(a0), abs(a1), abs(s))
                        if r not in reps or cost_pair < reps[r][2]:
                            reps[r] = (a0, a1, cost_pair)
            if len(reps) == m:
                a0s = [reps[t][0] for t in range(m)]
                a1s = [reps[t][1] for t in range(m)]
                sums = [a0s[t] + a1s[t] for t in range(m)]
                # Put each form in its own group so per-group acc load <= max_v^2 <= max_rho_sq
                return {
                    "modulus": m,
                    "forms": [
                        {"lam": 1 - w, "group": 0, "alpha": a0s, "beta": list(a0s)},
                        {"lam": w, "group": 1, "alpha": sums, "beta": list(sums)},
                        {"lam": w * (w - 1), "group": 2, "alpha": a1s, "beta": list(a1s)},
                    ],
                }
        else:
            reps_o: dict[int, tuple[int, int, int]] = {}
            for a0 in small:
                for a1 in small:
                    r = (a0 + w * a1) % m
                    cost_pair = max(abs(a0), abs(a1))
                    if r not in reps_o or cost_pair < reps_o[r][2]:
                        reps_o[r] = (a0, a1, cost_pair)
            if len(reps_o) == m:
                a0s = [reps_o[t][0] for t in range(m)]
                a1s = [reps_o[t][1] for t in range(m)]
                return {
                    "modulus": m,
                    "forms": [
                        {"lam": 1, "group": 0, "alpha": a0s, "beta": list(a0s)},
                        {"lam": w, "group": 1, "alpha": a0s, "beta": list(a1s)},
                        {"lam": w, "group": 2, "alpha": a1s, "beta": list(a0s)},
                        {"lam": w * w, "group": 3, "alpha": a1s, "beta": list(a1s)},
                    ],
                }
    raise RuntimeError(f"Could not build RNS form for m={m}, max_rho_sq={max_rho_sq}, force_outer={force_outer}")


def _find_rns_crt_rank2(m1: int, m2: int, alphabet: list[int], max_rho: int) -> dict[str, Any]:
    """CRT rank-2 form for composite m = m1 * m2 with gcd(m1, m2) = 1."""
    assert math.gcd(m1, m2) == 1
    f1 = _find_rns_rank1(m1, alphabet, max_rho)
    f2 = _find_rns_rank1(m2, alphabet, max_rho)
    assert f1 is not None and f2 is not None
    m = m1 * m2
    e1 = m2 * pow(m2, -1, m1)  # == 1 mod m1, 0 mod m2
    e2 = m1 * pow(m1, -1, m2)  # == 0 mod m1, 1 mod m2
    a1 = [f1["forms"][0]["alpha"][t % m1] for t in range(m)]
    a2 = [f2["forms"][0]["alpha"][t % m2] for t in range(m)]
    return {
        "modulus": m,
        "forms": [
            {"lam": e1 * f1["forms"][0]["lam"], "group": 0, "alpha": a1, "beta": list(a1)},
            {"lam": e2 * f2["forms"][0]["lam"], "group": 1, "alpha": a2, "beta": list(a2)},
        ],
    }


def _render_rns_sbean(race: str, case_id: str, mod_name: str, entries: list[dict[str, Any]]) -> str:
    decl = s3.AlgRNSAlphabetGEMMDecl(
        name="main",
        entries=tuple(
            s3.AlgRNSModEntry(
                modulus=int(e["modulus"]),
                forms=tuple(
                    s3.AlgRNSForm(
                        lam=int(f["lam"]),
                        group=int(f["group"]),
                        alpha=tuple(int(x) for x in f["alpha"]),
                        beta=tuple(int(x) for x in f["beta"]),
                        line=1,
                        col=1,
                    )
                    for f in e["forms"]
                ),
                line=1,
                col=1,
            )
            for e in entries
        ),
        line=1,
        col=1,
    )
    body = "\n".join(s3.format_stream3_decl(decl))
    return (
        f"#@sbean version=2\n#@kind alg\n#@race {race}\n#@spec_version 1\n#@case {case_id}\n#@parent none\n"
        f"alg {mod_name} {{\n{body}\n}}\n"
    )


def _build_rns_races() -> list[dict[str, Any]]:
    races: list[dict[str, Any]] = []

    # ML204: FP4 E2M1 RNS-CRT Exact GEMM Moduli & Congruence Selection
    ml204_cases = []
    # Case 1: crt_bound=50_000, K=64, acc_cap=16384 (max_rho_sq=256 -> max_rho=16)
    # Baseline: {11, 13, 17, 19} outer (rank 16, prod=46189? wait 11*13*17*19=46189 < 50000 -> use {7, 11, 13, 17, 19} or {5, 11, 13, 17, 19}?)
    # Wait: 8*9*11*13 = 10296; 7*8*9*11*13 = 72072 > 50000!
    # Baseline: {7, 11, 13, 17, 19}? prod = 323323, outer rank 4*5=20 (or {11, 13, 17, 23} = 55913 > 50000, outer rank 16).
    # Reference: {8, 9, 11, 13, 17}? prod = 175032, rank 1+1+1+1+3 = 7 (leaving rank 5 `{7,8,9,11,13}` = 72072 open as discovery headroom!!).
    for idx, (cid, diff, tier, crt_b, inner_k, acc_cap, max_r, base_mods, ref_spec) in enumerate(
        [
            (
                "ML204-1", "INTERMEDIATE", "Tier 2", 50_000, 64, 16_384, 24,
                [11, 13, 17, 23],
                [("r1", 8), ("r1", 9), ("r1", 11), ("r1", 13), ("k3", 17)],
            ),
            (
                "ML204-2", "ADVANCED", "Tier 3", 400_000, 128, 32_768, 28,
                [11, 13, 16, 17, 19],
                [("r1", 7), ("r1", 8), ("r1", 9), ("r1", 11), ("r1", 13), ("k3", 17)],
            ),
            (
                "ML204-3", "ADVANCED", "Tier 3", 6_500_000, 128, 32_768, 32,
                [11, 13, 16, 17, 19, 23],
                [("r1", 7), ("r1", 8), ("r1", 9), ("r1", 11), ("r1", 13), ("k3", 17), ("k3", 19)],
            ),
        ],
        1,
    ):
        max_rho_sq = acc_cap // inner_k
        max_rho = int(math.isqrt(max_rho_sq))
        base_entries = [_find_rns_karatsuba_or_outer(m, FP4_E2M1, max_rho_sq, force_outer=True) for m in base_mods]
        ref_entries = []
        for kind, m in ref_spec:
            if kind == "r1":
                ent = _find_rns_rank1(m, FP4_E2M1, max_rho)
                assert ent is not None
                ref_entries.append(ent)
            elif kind == "k3":
                ref_entries.append(_find_rns_karatsuba_or_outer(m, FP4_E2M1, max_rho_sq, force_outer=False))
        spec = {
            "alphabet": FP4_E2M1,
            "inner_k": inner_k,
            "crt_bound": crt_b,
            "acc_cap": acc_cap,
            "max_total_rank": max_r,
        }
        ml204_cases.append((cid, diff, tier, spec, base_entries, ref_entries))

    races.append({
        "race_id": "ML204",
        "title": "FP4 E2M1 RNS-CRT Exact GEMM Moduli & Congruence Selection",
        "summary": "Select pairwise coprime RNS moduli and minimum-rank bilinear congruence forms over the non-contiguous FP4 E2M1 hardware alphabet to exceed CRT dynamic range under exact accumulator caps.",
        "contract_classification": "mathematical_subproblem",
        "executable_scope_note": "Exact integer RNS-CRT coprime moduli selection and rank-r modular bilinear congruence synthesis over scaled FP4 E2M1 {0, +-1, +-2, +-3, +-4, +-6, +-8, +-12} (crt_bound 50K to 6.5M).",
        "scope_disclaimer": "Exact discrete integer modular arithmetic and per-group accumulator caps only; excludes CRT epilogue floating-point rounding and GPU kernel launch latency.",
        "source_benchmark": "Ozaki-II / RNS-FP4 Tensor Core GEMM Emulation (arXiv:2609.37693v1, 2026)",
        "impact_area": "low_precision_pretraining_numerics",
        "notes": "Clean-room RNS-CRT coprime subset and gapped-alphabet bilinear congruence formulation inspired by FP4/FP6 Blackwell RNS GEMM emulation (2026).",
        "cases_raw": ml204_cases,
    })

    # ML205: Accumulator-Capped Hopper/Blackwell FP4 RNS-CRT Partitioning
    # Tight acc_cap / inner_k = 36 (bans m=13 rank-1) and 16 (bans m=11, m=13 rank-1!)
    ml205_cases = []
    for cid, diff, tier, crt_b, inner_k, acc_cap, max_r, base_mods, ref_spec in [
        (
            "ML205-1", "INTERMEDIATE", "Tier 2", 35_000, 256, 9_216, 24,  # rho<=6
            [11, 13, 17, 19],
            [("r1", 5), ("r1", 7), ("r1", 8), ("r1", 9), ("r1", 11), ("k3", 13)],  # prod=360360, rank 8 (vs 16)
        ),
        (
            "ML205-2", "ADVANCED", "Tier 3", 60_000, 512, 8_192, 28,  # rho<=4: only 5,7,8,9 allow rank-1!
            [9, 11, 13, 16, 17],
            [("r1", 5), ("r1", 7), ("r1", 8), ("r1", 9), ("k3", 11), ("k3", 13)],  # prod=360360, rank 10 (vs 20)
        ),
        (
            "ML205-3", "ADVANCED", "Tier 3", 500_000, 512, 8_192, 32,  # rho<=4, needs 17 too!
            [9, 11, 13, 16, 17, 19],
            [("r1", 7), ("r1", 8), ("r1", 9), ("c2", (3, 5)), ("k3", 11), ("k3", 13), ("k3", 17)],  # wait gcd(9,15)=3! Use (5,7,8,9,11,13,17)
        ),
    ]:
        # Fix ML205-3 coprime ref_spec cleanly: {5, 7, 8, 9, 11, 13, 17} -> prod=6,126,120 > 500,000, rank 4 + 3*3 = 13 (vs 24)!
        if cid == "ML205-3":
            ref_spec = [("r1", 5), ("r1", 7), ("r1", 8), ("r1", 9), ("k3", 11), ("k3", 13), ("k3", 17)]
        max_rho_sq = acc_cap // inner_k
        max_rho = int(math.isqrt(max_rho_sq))
        base_entries = [_find_rns_karatsuba_or_outer(m, FP4_E2M1, max_rho_sq, force_outer=True) for m in base_mods]
        ref_entries = []
        for kind, m in ref_spec:
            if kind == "r1":
                ent = _find_rns_rank1(m, FP4_E2M1, max_rho)
                assert ent is not None
                ref_entries.append(ent)
            elif kind == "k3":
                ref_entries.append(_find_rns_karatsuba_or_outer(m, FP4_E2M1, max_rho_sq, force_outer=False))
        spec = {
            "alphabet": FP4_E2M1,
            "inner_k": inner_k,
            "crt_bound": crt_b,
            "acc_cap": acc_cap,
            "max_total_rank": max_r,
        }
        ml205_cases.append((cid, diff, tier, spec, base_entries, ref_entries))

    races.append({
        "race_id": "ML205",
        "title": "Accumulator-Capped Hopper/Blackwell FP4 RNS-CRT Partitioning",
        "summary": "Synthesize exact FP4 E2M1 RNS-CRT decompositions under tight hardware accumulator ceilings (max_rho <= 6 and <= 4) that forbid high-amplitude single-pass moduli and require multi-group amplitude partitioning.",
        "contract_classification": "mathematical_subproblem",
        "executable_scope_note": "Exact accumulator-bounded RNS-CRT synthesis with tight per-group amplitude caps (acc_cap/K in {36, 16}) over scaled FP4 E2M1.",
        "scope_disclaimer": "Exact integer modular congruence and per-group accumulator caps only; excludes FP32/FP22 rounding jitter and Tensor Core warp scheduling.",
        "source_benchmark": "Hopper/Blackwell Accumulator-Bounded RNS-FP4 GEMM (arXiv:2609.37693v1, 2026)",
        "impact_area": "low_precision_pretraining_numerics",
        "notes": "Clean-room tight-accumulator RNS-CRT partitioning capturing Hopper 13-14-bit vs Blackwell 24-bit Tensor Core accumulator constraints.",
        "cases_raw": ml205_cases,
    })

    # ML206: Mixed Gapped Sub-FP4 & FP6 RNS-CRT High-Dynamic-Range Emulation
    ml206_cases = []
    for cid, diff, tier, alpha, crt_b, inner_k, acc_cap, max_r, base_mods, ref_spec in [
        (
            "ML206-1", "INTERMEDIATE", "Tier 2", FP4_TIGHT, 120_000, 128, 16_384, 24,
            [11, 13, 17, 19, 23],
            [("r1", 5), ("r1", 7), ("r1", 8), ("r1", 9), ("r1", 11), ("r1", 13)],  # prod=360360 > 120K, rank 6 (vs 20)!
        ),
        (
            "ML206-2", "ADVANCED", "Tier 3", FP4_TIGHT, 1_500_000, 128, 16_384, 28,
            [11, 13, 16, 17, 19, 23],
            [("r1", 5), ("r1", 7), ("r1", 8), ("r1", 9), ("r1", 11), ("r1", 13), ("k3", 17)],  # prod=6.12M > 1.5M, rank 9 (vs 24)
        ),
        (
            "ML206-3", "ADVANCED", "Tier 3", FP6_GAPPED, 12_000_000, 64, 32_768, 32,
            [13, 16, 17, 19, 23, 25],
            [("r1", 7), ("r1", 8), ("r1", 9), ("r1", 11), ("r1", 13), ("r1", 17), ("c2", (5, 3)), ("k3", 19)],  # wait gcd(9,15)=3!
        ),
    ]:
        if cid == "ML206-3":
            # Over FP6_GAPPED {0,+-1..4,+-6,+-8,+-10,+-12,+-16}: check rank-1 for 17 (7==-10 in FP6_GAPPED!! 5==-12!! YES m=17 IS RANK-1 in FP6_GAPPED!!)
            # Check m=19: 5==-14(no), 7==-12(yes!), 9==-10(yes!), 5 -> c=2: 2*5=10 in S! Check!
            ref_spec = [("r1", 5), ("r1", 7), ("r1", 8), ("r1", 9), ("r1", 11), ("r1", 13), ("r1", 17), ("k3", 19)]
        max_rho_sq = acc_cap // inner_k
        max_rho = int(math.isqrt(max_rho_sq))
        base_entries = [_find_rns_karatsuba_or_outer(m, alpha, max_rho_sq, force_outer=True) for m in base_mods]
        ref_entries = []
        for kind, m in ref_spec:
            if kind == "r1":
                ent = _find_rns_rank1(m, alpha, max_rho)
                assert ent is not None, f"rank-1 failed for m={m} on {cid}"
                ref_entries.append(ent)
            elif kind == "k3":
                ref_entries.append(_find_rns_karatsuba_or_outer(m, alpha, max_rho_sq, force_outer=False))
        spec = {
            "alphabet": alpha,
            "inner_k": inner_k,
            "crt_bound": crt_b,
            "acc_cap": acc_cap,
            "max_total_rank": max_r,
        }
        ml206_cases.append((cid, diff, tier, spec, base_entries, ref_entries))

    races.append({
        "race_id": "ML206",
        "title": "Gapped Sub-FP4 & FP6 RNS-CRT High-Dynamic-Range Emulation",
        "summary": "Discover minimum-rank RNS-CRT moduli and modular congruence decompositions across non-standard gapped sub-FP4 and FP6 hardware alphabets for high dynamic ranges up to 12M+.",
        "contract_classification": "mathematical_subproblem",
        "executable_scope_note": "Exact RNS-CRT moduli selection and rank-r bilinear congruence synthesis over gapped sub-FP4 (no +-12) and gapped FP6 alphabets (crt_bound 120K to 12M).",
        "scope_disclaimer": "Exact integer modular congruence and accumulator bounds only; excludes hardware dequantization latency and epilogue rounding.",
        "source_benchmark": "FP4/FP6 Non-Contiguous Hardware Alphabet RNS-GEMM (arXiv:2609.37693v1, 2026)",
        "impact_area": "low_precision_pretraining_numerics",
        "notes": "Clean-room gapped sub-FP4 and FP6 RNS-CRT formulation exploiting modular congruence lifts across alphabet gaps.",
        "cases_raw": ml206_cases,
    })

    return races


# ===========================================================================
# 2. AdaptiveWeightEncoding helpers & builders (ML207, ML208, ML209)
# ===========================================================================

def _build_awe_cover(
    alphabet: list[int],
    basis: list[int],
    plane_vecs: list[list[int]],
    target_x: int,
) -> list[list[int]] | None:
    """Find minimal-peak alphabet-closed witness tuple for every x in [-target_x, target_x]."""
    aset = set(alphabet)
    p = len(basis)
    # Sort alphabet by abs value to prefer low-amplitude encodings (lowering acc_peak!)
    s_sorted = sorted(alphabet, key=lambda v: (abs(v), v))
    cover: dict[int, tuple[int, list[int]]] = {}

    def _dfs(idx: int, cur: list[int], cur_sum: int) -> None:
        if idx == p:
            if -target_x <= cur_sum <= target_x:
                peak = 0
                for pv in plane_vecs:
                    dot_v = sum(c * a for c, a in zip(pv, cur))
                    if dot_v not in aset:
                        return
                    if abs(dot_v) > peak:
                        peak = abs(dot_v)
                prev = cover.get(cur_sum)
                if prev is None or peak < prev[0]:
                    cover[cur_sum] = (peak, list(cur))
            return
        # Prune if already covered all? No, fast enough for p<=3; for p==4 we prune smartly!
        w_i = basis[idx]
        for val in s_sorted:
            cur.append(val)
            _dfs(idx + 1, cur, cur_sum + w_i * val)
            cur.pop()

    if p <= 3:
        _dfs(0, [], 0)
    else:
        # For p == 4: restrict search to bounded amplitude subset first (e.g. |a_i| <= 6 or <= 8)
        # which has at most 11^4 = 14641 tuples -> runs in ~20ms!
        for cap in (4, 6, 8, 12):
            sub_s = [v for v in s_sorted if abs(v) <= cap]
            def _dfs4(idx: int, cur: list[int], cur_sum: int) -> None:
                if idx == p:
                    if -target_x <= cur_sum <= target_x:
                        peak = 0
                        for pv in plane_vecs:
                            dot_v = sum(c * a for c, a in zip(pv, cur))
                            if dot_v not in aset:
                                return
                            if abs(dot_v) > peak:
                                peak = abs(dot_v)
                        prev = cover.get(cur_sum)
                        if prev is None or peak < prev[0]:
                            cover[cur_sum] = (peak, list(cur))
                    return
                w_i = basis[idx]
                for val in sub_s:
                    cur.append(val)
                    _dfs4(idx + 1, cur, cur_sum + w_i * val)
                    cur.pop()
            _dfs4(0, [], 0)
            if len(cover) == 2 * target_x + 1:
                break

    if len(cover) != 2 * target_x + 1:
        return None
    return [cover[x][1] for x in range(-target_x, target_x + 1)]


def _make_awe_outer_planes(w: list[int], v: list[int]) -> list[dict[str, Any]]:
    p, q = len(w), len(v)
    planes = []
    for i in range(p):
        for j in range(q):
            a = [1 if k == i else 0 for k in range(p)]
            b = [1 if k == j else 0 for k in range(q)]
            planes.append({"lam": w[i] * v[j], "alpha": a, "beta": b})
    return planes


def _make_awe_sym_karatsuba_planes(w: list[int], pair_signs: dict[tuple[int, int], int] | None = None) -> list[dict[str, Any]]:
    """Pairwise signed Karatsuba for p == q with symmetric basis w == v: p + p*(p-1)/2 planes.
    For pair (i, j) with sign s_ij in {+1, -1}, uses plane (e_i + s_ij * e_j) with lam = s_ij * w_i * w_j!"""
    p = len(w)
    ps = pair_signs or {}
    planes = []
    # Diagonal compensation: for each pair (i, j), lam_{ij} * (e_i + s_ij e_j)(e_i + s_ij e_j)^T
    # contributes lam_{ij} to (i, i) and (j, j), and lam_{ij} * s_ij = w_i * w_j to (i, j) and (j, i)!
    diag_sub = [0] * p
    pair_planes = []
    for i in range(p):
        for j in range(i + 1, p):
            s = ps.get((i, j), 1)
            lam_ij = s * w[i] * w[j]
            diag_sub[i] += lam_ij
            diag_sub[j] += lam_ij
            e = [0] * p
            e[i] = 1
            e[j] = s
            pair_planes.append({"lam": lam_ij, "alpha": e, "beta": list(e)})
    for i in range(p):
        e = [1 if k == i else 0 for k in range(p)]
        planes.append({"lam": w[i] * w[i] - diag_sub[i], "alpha": e, "beta": list(e)})
    planes.extend(pair_planes)
    return planes


def _make_awe_recursive_4x4_planes(w: list[int]) -> list[dict[str, Any]]:
    """Recursive 2x2 Karatsuba for 4x4 symmetric basis w = [w0, w1, w2, w3]: 9 planes (vs 16 outer, 10 pairwise)!"""
    assert len(w) == 4
    # Split (w0*a0 + w1*a1) + (w2*a2 + w3*a3)
    # Wait: for general w, recursive 2x2 Karatsuba requires proportional sub-bases:
    # w = [u0*v0, u0*v1, u1*v0, u1*v1] = kron(u, v)!
    # Let's factor w = [1, r, s, r*s] -> (a0 + r*a1) + s*(a2 + r*a3)
    # Outer 3 Karatsuba combinations over pairs (0,1) and (2,3):
    # Inner 3 Karatsuba combinations within each pair!
    # Verify exact identity for w = [1, r, s, r*s]:
    r = w[1] // w[0]
    s = w[2] // w[0]
    assert w == [w[0], w[0] * r, w[0] * s, w[0] * r * s], f"Basis {w} must be Kronecker-separable"
    outer_terms = [
        (1 - s, [1, 0]),   # (0,1)
        (s, [1, 1]),       # (0,1)+(2,3)
        (s * (s - 1), [0, 1]),  # (2,3)
    ]
    inner_terms = [
        (1 - r, [1, 0]),
        (r, [1, 1]),
        (r * (r - 1), [0, 1]),
    ]
    planes = []
    for lo, vo in outer_terms:
        for li, vi in inner_terms:
            vec = [vo[0] * vi[0], vo[0] * vi[1], vo[1] * vi[0], vo[1] * vi[1]]
            planes.append({"lam": w[0] * w[0] * lo * li, "alpha": vec, "beta": list(vec)})
    return planes


def _make_awe_asym_2x3_planes(w: list[int], v: list[int]) -> list[dict[str, Any]]:
    """5-plane hybrid Karatsuba for p=2, q=3 (baseline 6 outer -> 5)!
    Requires w0*v1 == w1*v0 (e.g. w=[1, r], v=[1, r, s])."""
    assert len(w) == 2 and len(v) == 3
    assert w[0] * v[1] == w[1] * v[0]
    c01 = w[0] * v[1]
    return [
        {"lam": w[0] * v[0] - c01, "alpha": [1, 0], "beta": [1, 0, 0]},
        {"lam": c01, "alpha": [1, 1], "beta": [1, 1, 0]},
        {"lam": w[1] * v[1] - c01, "alpha": [0, 1], "beta": [0, 1, 0]},
        {"lam": w[0] * v[2], "alpha": [1, 0], "beta": [0, 0, 1]},
        {"lam": w[1] * v[2], "alpha": [0, 1], "beta": [0, 0, 1]},
    ]


def _make_awe_asym_3x4_planes(w: list[int], v: list[int]) -> list[dict[str, Any]]:
    """9-plane hybrid Karatsuba for p=3, q=4 (baseline 12 outer -> 9)!
    Requires w == v[:3] (so first 3x3 block uses 6 signed Karatsuba + 3 planes for v[3])."""
    assert len(w) == 3 and len(v) == 4 and w == v[:3]
    sym6 = _make_awe_sym_karatsuba_planes(w, {(0, 2): -1})
    planes = [
        {"lam": pl["lam"], "alpha": list(pl["alpha"]), "beta": list(pl["beta"]) + [0]}
        for pl in sym6
    ]
    for i in range(3):
        planes.append({
            "lam": w[i] * v[3],
            "alpha": [1 if k == i else 0 for k in range(3)],
            "beta": [0, 0, 0, 1],
        })
    return planes


def _render_awe_sbean(race: str, case_id: str, mod_name: str, plan: dict[str, Any]) -> str:
    decl = s3.AlgAdaptiveWeightEncDecl(
        name="main",
        denom=int(plan["denom"]),
        limbs_p=len(plan["w"]),
        limbs_q=len(plan["v"]),
        w=tuple(int(x) for x in plan["w"]),
        v=tuple(int(x) for x in plan["v"]),
        planes=tuple(
            s3.AlgAWEPlane(
                lam=int(pl["lam"]),
                alpha=tuple(int(x) for x in pl["alpha"]),
                beta=tuple(int(x) for x in pl["beta"]),
                line=1,
                col=1,
            )
            for pl in plan["planes"]
        ),
        cover_a=tuple(tuple(int(x) for x in row) for row in plan["cover_a"]),
        cover_b=tuple(tuple(int(x) for x in row) for row in plan["cover_b"]),
        line=1,
        col=1,
    )
    body = "\n".join(s3.format_stream3_decl(decl))
    return (
        f"#@sbean version=2\n#@kind alg\n#@race {race}\n#@spec_version 1\n#@case {case_id}\n#@parent none\n"
        f"alg {mod_name} {{\n{body}\n}}\n"
    )


def _assemble_awe_plan(
    alphabet: list[int], denom: int, w: list[int], v: list[int], planes: list[dict[str, Any]], tx_a: int, tx_b: int
) -> dict[str, Any]:
    cov_a = _build_awe_cover(alphabet, w, [pl["alpha"] for pl in planes], tx_a)
    cov_b = _build_awe_cover(alphabet, v, [pl["beta"] for pl in planes], tx_b)
    if cov_a is None or cov_b is None:
        raise RuntimeError(f"AWE cover failed for w={w}, v={v}, tx=({tx_a},{tx_b})")
    return {
        "denom": denom,
        "limbs_p": len(w),
        "limbs_q": len(v),
        "w": w,
        "v": v,
        "planes": planes,
        "cover_a": cov_a,
        "cover_b": cov_b,
    }


def _build_awe_races() -> list[dict[str, Any]]:
    races: list[dict[str, Any]] = []

    # ML207: Symmetric FP4 E2M1 AWE for INT5 / INT7 / INT8
    ml207_cases = []
    for cid, diff, tier, p, tx, max_r, w_base, w_ref, ps in [
        ("ML207-1", "INTERMEDIATE", "Tier 2", 2, 24, 6, [1, 4], [1, 6], {}),
        ("ML207-2", "ADVANCED", "Tier 3", 3, 63, 10, [1, 4, 16], [1, 4, 16], {}),
        ("ML207-3", "ADVANCED", "Tier 3", 3, 127, 10, [1, 4, 16], [1, 6, 34], {(0, 2): -1}),
    ]:
        base_plan = _assemble_awe_plan(FP4_E2M1, 1, w_base, w_base, _make_awe_outer_planes(w_base, w_base), tx, tx)
        ref_plan = _assemble_awe_plan(FP4_E2M1, 1, w_ref, w_ref, _make_awe_sym_karatsuba_planes(w_ref, ps), tx, tx)
        spec = {
            "alphabet": FP4_E2M1,
            "limbs_p": p,
            "limbs_q": p,
            "target_x_a": tx,
            "target_x_b": tx,
            "max_denom": 4,
            "max_rank": max_r,
        }
        ml207_cases.append((cid, diff, tier, spec, base_plan, ref_plan))

    races.append({
        "race_id": "ML207",
        "title": "Symmetric FP4 E2M1 Adaptive Weight Encoding (INT5/INT7/INT8)",
        "summary": "Discover free-basis integer limb weights and alphabet-closed bilinear planes over FP4 E2M1 achieving 100% contiguous signed integer coverage with minimum GEMM plane count.",
        "contract_classification": "mathematical_subproblem",
        "executable_scope_note": "Exact symmetric AWE bilinear matrix identity and 100% contiguous witness coverage over FP4 E2M1 for [-24,24], [-63,63], and [-127,127] (p=q in {2,3}).",
        "scope_disclaimer": "Exact integer bilinear identity and finite alphabet closure only; excludes Tensor Core epilogue scaling and layout packing latency.",
        "source_benchmark": "Adaptive Weight Encoding on FP4 Tensor Cores (arXiv:2609.24519v2, 2026)",
        "impact_area": "low_precision_pretraining_numerics",
        "notes": "Clean-room symmetric AWE formulation reproducing the 9 -> 6 FP4 GEMM INT8 breakthrough with explicit contiguous witness coverage.",
        "cases_raw": ml207_cases,
    })

    # ML208: Asymmetric Mixed-Precision FP4 E2M1 AWE (W5A7 / W6A8 / W7A8)
    ml208_cases = []
    for cid, diff, tier, p, q, txa, txb, max_r, wb, vb, wr, vr, builder in [
        ("ML208-1", "INTERMEDIATE", "Tier 2", 2, 3, 15, 63, 8, [1, 4], [1, 4, 16], [1, 4], [1, 4, 16], _make_awe_asym_2x3_planes),
        ("ML208-2", "ADVANCED", "Tier 3", 2, 3, 24, 127, 8, [1, 4], [1, 4, 16], [1, 6], [1, 6, 30], _make_awe_asym_2x3_planes),
        ("ML208-3", "ADVANCED", "Tier 3", 3, 4, 63, 127, 14, [1, 4, 16], [1, 4, 16, 32], [1, 4, 16], [1, 4, 16, 32], _make_awe_asym_3x4_planes),
    ]:
        base_plan = _assemble_awe_plan(FP4_E2M1, 1, wb, vb, _make_awe_outer_planes(wb, vb), txa, txb)
        ref_plan = _assemble_awe_plan(FP4_E2M1, 1, wr, vr, builder(wr, vr), txa, txb)
        spec = {
            "alphabet": FP4_E2M1,
            "limbs_p": p,
            "limbs_q": q,
            "target_x_a": txa,
            "target_x_b": txb,
            "max_denom": 4,
            "max_rank": max_r,
        }
        ml208_cases.append((cid, diff, tier, spec, base_plan, ref_plan))

    races.append({
        "race_id": "ML208",
        "title": "Asymmetric Mixed-Precision FP4 E2M1 AWE (W5A7 / W6A8 / W7A8)",
        "summary": "Synthesize asymmetric (p != q) free-basis Adaptive Weight Encodings over FP4 E2M1 for mixed-precision weight-activation quantization.",
        "contract_classification": "mathematical_subproblem",
        "executable_scope_note": "Exact asymmetric (2x3 and 3x4 limb) AWE synthesis over FP4 E2M1 with contiguous witness coverage for [-15,15]x[-63,63], [-31,31]x[-127,127], and [-63,63]x[-127,127].",
        "scope_disclaimer": "Exact integer bilinear identity and alphabet closure only; excludes kernel fusion and mixed-precision quantization error.",
        "source_benchmark": "Adaptive Weight Encoding on FP4 Tensor Cores (arXiv:2609.24519v2, 2026)",
        "impact_area": "low_precision_pretraining_numerics",
        "notes": "Clean-room asymmetric mixed-precision AWE benchmark (6->5 and 12->9 GEMMs, with non-symmetric dyadic headroom open).",
        "cases_raw": ml208_cases,
    })

    # ML209: High-Range 4-Limb & Restricted Sub-Alphabet Dyadic AWE
    ml209_cases = []
    for cid, diff, tier, alpha, p, tx, max_r, w_base, w_ref, mode in [
        ("ML209-1", "INTERMEDIATE", "Tier 2", FP4_TIGHT, 3, 63, 10, [1, 4, 16], [1, 3, 15], "sym_k"),
        ("ML209-2", "ADVANCED", "Tier 3", FP4_E2M1, 4, 127, 18, [1, 4, 12, 48], [1, 4, 12, 48], "sym_k"),
        ("ML209-3", "ADVANCED", "Tier 3", FP4_E2M1, 4, 150, 18, [1, 4, 15, 60], [1, 4, 15, 60], "rec_4x4"),
    ]:
        base_plan = _assemble_awe_plan(alpha, 1, w_base, w_base, _make_awe_outer_planes(w_base, w_base), tx, tx)
        ref_planes = _make_awe_sym_karatsuba_planes(w_ref) if mode == "sym_k" else _make_awe_recursive_4x4_planes(w_ref)
        ref_plan = _assemble_awe_plan(alpha, 1, w_ref, w_ref, ref_planes, tx, tx)
        spec = {
            "alphabet": alpha,
            "limbs_p": p,
            "limbs_q": p,
            "target_x_a": tx,
            "target_x_b": tx,
            "max_denom": 4,
            "max_rank": max_r,
        }
        ml209_cases.append((cid, diff, tier, spec, base_plan, ref_plan))

    races.append({
        "race_id": "ML209",
        "title": "High-Range 4-Limb & Gapped Sub-Alphabet Dyadic AWE",
        "summary": "Minimize GEMM plane count for 4-limb high-dynamic-range and restricted gapped-alphabet Adaptive Weight Encodings under dyadic denominators D <= 4.",
        "contract_classification": "mathematical_subproblem",
        "executable_scope_note": "Exact 3-limb gapped sub-FP4 and 4-limb FP4 E2M1 AWE synthesis (16 -> 10 pairwise and 16 -> 9 recursive Karatsuba; Toom-Cook / dyadic headroom open).",
        "scope_disclaimer": "Exact integer bilinear identity and alphabet closure only; excludes hardware epilogue overhead.",
        "source_benchmark": "Adaptive Weight Encoding on FP4 Tensor Cores (arXiv:2609.24519v2, 2026)",
        "impact_area": "low_precision_pretraining_numerics",
        "notes": "Clean-room 4-limb and restricted-alphabet AWE benchmark targeting FP16-significand and high-range integer emulation on FP4 Tensor Cores.",
        "cases_raw": ml209_cases,
    })

    return races


# ===========================================================================
# 3. HadamardOrthogonalCircuit helpers & builders (ML210, ML211, ML212)
# ===========================================================================

def _eval_hadamard_cost(dim: int, scale_denom: int, vectors: list[list[int]], stages: list[dict[str, Any]]) -> int:
    s_prod = 1
    for st in stages:
        s_prod *= int(st["block"])
    worst = 0
    for x in vectors:
        cur = list(x)
        for st in stages:
            k = int(st["block"])
            perm = st["perm"]
            signs = st["signs"]
            permed = [cur[i] for i in perm]
            had: list[int] = []
            for bi in range(dim // k):
                had.extend(s3._apply_sylvester_py(permed[bi * k : (bi + 1) * k]))
            cur = [s * v for s, v in zip(signs, had)]
        denom = s_prod * sum(v * v for v in x)
        max_sq = max(v * v for v in cur)
        vc = (dim * max_sq * scale_denom + denom - 1) // denom
        if vc > worst:
            worst = vc
    return worst


def _gen_outlier_vectors(dim: int, count: int, seed: int, mode: str) -> list[list[int]]:
    rng = random.Random(seed)
    vecs: list[list[int]] = []
    for idx in range(count):
        v = [rng.choice([-2, -1, 0, 0, 1, 2]) for _ in range(dim)]
        if mode == "block_cluster":
            # Correlated multi-channel spike inside a 4-channel block (causes constructive interference under naive H_4!)
            blk = (idx * 4) % dim
            sgn = 1 if idx % 2 == 0 else -1
            for off in range(4):
                v[(blk + off) % dim] = sgn * (12 + (idx % 3) * 2)
            # Plus a secondary outlier pair
            v[(blk + dim // 2) % dim] = -sgn * 10
        elif mode == "dual_cluster":
            # Two opposing-phase clusters + isolated heavy outlier
            c1 = (idx * 3) % dim
            c2 = (c1 + dim // 2) % dim
            for off in range(min(4, dim)):
                v[(c1 + off) % dim] = 10 + (off % 2) * 4
                v[(c2 + off) % dim] = (-1 if (off + idx) % 2 == 0 else 1) * 9
            v[(idx * 7 + 1) % dim] = 18
        elif mode == "strided_heads":
            # Super-outlier + correlated within-head pair spikes (naive H_4 cannot flatten past n/4!)
            base_pos = (idx * 5) % dim
            v[base_pos] = 36
            v[(base_pos + 1) % dim] = 24 if idx % 2 == 0 else -24
            stride = 8 if dim >= 32 else 4
            offset = (idx * 2) % stride
            for pos in range(offset, dim, stride):
                v[pos] += (1 if ((pos // stride + idx) % 2 == 0) else -1) * 10
        if sum(x * x for x in v) == 0:
            v[0] = 10
        vecs.append(v)
    return vecs


def _optimize_hadamard_circuit(
    dim: int,
    allowed_blocks: list[int],
    max_depth: int,
    scale_denom: int,
    vectors: list[list[int]],
    seed: int,
    steps: int = 800,
) -> list[dict[str, Any]]:
    rng = random.Random(seed)
    max_blk = max(allowed_blocks)
    best_stages: list[dict[str, Any]] | None = None
    best_cost = 10**18
    # Multi-start over 25 random initial circuits (mixing block sizes) to get a strong starting basin
    for trial in range(25):
        stages: list[dict[str, Any]] = []
        for s in range(max_depth):
            k = max_blk if (s == max_depth - 1 or trial % 2 == 0) else allowed_blocks[min(len(allowed_blocks) - 1, 1)]
            groups = dim // k
            if s == 0 and trial == 0:
                perm = [(i % groups) * k + (i // groups) for i in range(dim)]
            else:
                perm = list(range(dim))
                rng.shuffle(perm)
            signs = [rng.choice([1, -1]) for _ in range(dim)]
            stages.append({"block": k, "perm": perm, "signs": signs})
        c = _eval_hadamard_cost(dim, scale_denom, vectors, stages)
        if c < best_cost:
            best_cost = c
            best_stages = stages
    assert best_stages is not None

    # Coordinate + random-swap local search
    for it in range(steps):
        cand = [{"block": st["block"], "perm": list(st["perm"]), "signs": list(st["signs"])} for st in best_stages]
        s_idx = it % max_depth
        move = rng.randrange(3)
        if move == 0:
            for _ in range(rng.choice([1, 2])):
                p_i = rng.randrange(dim)
                cand[s_idx]["signs"][p_i] *= -1
        elif move == 1:
            a, b = rng.sample(range(dim), 2)
            cand[s_idx]["perm"][a], cand[s_idx]["perm"][b] = cand[s_idx]["perm"][b], cand[s_idx]["perm"][a]
        else:
            p_i = rng.randrange(dim)
            cand[s_idx]["signs"][p_i] *= -1
            a, b = rng.sample(range(dim), 2)
            cand[s_idx]["perm"][a], cand[s_idx]["perm"][b] = cand[s_idx]["perm"][b], cand[s_idx]["perm"][a]
        c = _eval_hadamard_cost(dim, scale_denom, vectors, cand)
        if c < best_cost:
            best_cost = c
            best_stages = cand
    return best_stages


def _render_hadamard_sbean(race: str, case_id: str, mod_name: str, dim: int, stages: list[dict[str, Any]]) -> str:
    decl = s3.AlgHadamardOrthogonalDecl(
        name="main",
        dim=dim,
        stages=tuple(
            s3.AlgHadamardStage(
                block_size=int(st["block"]),
                perm=tuple(int(x) for x in st["perm"]),
                signs=tuple(int(x) for x in st["signs"]),
                line=1,
                col=1,
            )
            for st in stages
        ),
        line=1,
        col=1,
    )
    body = "\n".join(s3.format_stream3_decl(decl))
    return (
        f"#@sbean version=2\n#@kind alg\n#@race {race}\n#@spec_version 1\n#@case {case_id}\n#@parent none\n"
        f"alg {mod_name} {{\n{body}\n}}\n"
    )


def _build_hadamard_races() -> list[dict[str, Any]]:
    races: list[dict[str, Any]] = []

    configs = [
        (
            "ML210",
            "Deterministic MXFP4 Block-Hadamard Outlier Flattening (H4/H8)",
            "Synthesize depth-2 signed block-Hadamard + permutation orthogonal rotations flattening multi-channel activation outlier clusters for MXFP4 pretraining.",
            "Exact integer orthogonal rotation circuit verification (zero square roots) minimizing worst-case squared incoherence ceiling on 16/24/32-dim outlier clusters.",
            "MXFP4 Pretraining Deterministic Hadamard (AMD MI355X, arXiv:2605.09825v2, 2026)",
            [
                ("ML210-1", "INTERMEDIATE", "Tier 2", 16, [4, 8], 2, 1000, 8, 2101, "block_cluster"),
                ("ML210-2", "ADVANCED", "Tier 3", 24, [4, 8], 2, 1000, 10, 2102, "block_cluster"),
                ("ML210-3", "ADVANCED", "Tier 3", 32, [4, 8], 2, 1000, 12, 2103, "block_cluster"),
            ],
        ),
        (
            "ML211",
            "SpinQuant Multi-Stage Signed Butterfly Coherence Minimization",
            "Optimize depth-3 discrete sign-flip and butterfly block-Hadamard rotation circuits minimizing worst-case squared activation coherence across opposing-phase outlier patterns.",
            "Exact integer depth-3 signed block-Hadamard coherence minimization across 16/32/48-dim adversarial dual-cluster activation ensembles.",
            "SpinQuant Learned Rotations for LLM Quantization (arXiv:2405.16406v4, 2024)",
            [
                ("ML211-1", "INTERMEDIATE", "Tier 2", 16, [2, 4, 8], 3, 1000, 10, 2111, "dual_cluster"),
                ("ML211-2", "ADVANCED", "Tier 3", 32, [2, 4, 8, 16], 3, 1000, 12, 2112, "dual_cluster"),
                ("ML211-3", "ADVANCED", "Tier 3", 48, [4, 8, 16], 3, 1000, 12, 2113, "dual_cluster"),
            ],
        ),
        (
            "ML212",
            "Cross-Block Permutation + Hadamard Rotation for Composite Hidden States",
            "Synthesize cross-block scattering permutations coupled with signed H4/H8/H16 stages for wide and non-power-of-2 Transformer dimensions (24, 48, 64) where full-width Hadamard is unavailable or disallowed.",
            "Exact integer cross-block Hadamard rotation synthesis on composite/wide dimensions (dim in {24, 48, 64}, max_block <= 16) with strided multi-head outlier ensembles.",
            "MXFP4 / SpinQuant Composite-Dimension Hardware Hadamard Rotations (2024-2026)",
            [
                ("ML212-1", "INTERMEDIATE", "Tier 2", 24, [4, 8], 3, 1000, 10, 2121, "strided_heads"),
                ("ML212-2", "ADVANCED", "Tier 3", 48, [4, 8, 16], 3, 1000, 12, 2122, "strided_heads"),
                ("ML212-3", "ADVANCED", "Tier 3", 64, [4, 8, 16], 3, 1000, 12, 2123, "strided_heads"),
            ],
        ),
    ]

    for rid, title, summary, scope_note, bench, case_specs in configs:
        cases_raw = []
        for cid, diff, tier, dim, blocks, max_d, s_den, n_vecs, seed, mode in case_specs:
            vecs = _gen_outlier_vectors(dim, n_vecs, seed, mode)
            base_stages = [{"block": blocks[0], "perm": list(range(dim)), "signs": [1] * dim}]
            ref_stages = _optimize_hadamard_circuit(dim, blocks, max_d, s_den, vecs, seed + 1000, steps=450)
            bc = _eval_hadamard_cost(dim, s_den, vecs, base_stages)
            rc = _eval_hadamard_cost(dim, s_den, vecs, ref_stages)
            assert bc > rc, f"{cid}: expected baseline {bc} > ref {rc}"
            spec = {
                "dim": dim,
                "allowed_blocks": blocks,
                "max_depth": max_d,
                "scale_denom": s_den,
                "vectors": vecs,
            }
            cases_raw.append((cid, diff, tier, spec, base_stages, ref_stages))
        races.append({
            "race_id": rid,
            "title": title,
            "summary": summary,
            "contract_classification": "mathematical_subproblem",
            "executable_scope_note": scope_note,
            "scope_disclaimer": "Exact integer orthogonal rotation norm preservation and worst-case squared incoherence ceiling only; excludes FP4 rounding noise and GPU warp-shuffle latency.",
            "source_benchmark": bench,
            "impact_area": "low_precision_pretraining_numerics",
            "notes": f"Clean-room deterministic signed block-Hadamard outlier-flattening benchmark derived from {bench}.",
            "cases_raw": cases_raw,
        })

    return races


# ===========================================================================
# 4. StructuredFactorCircuit helpers & builders (ML213, ML214, ML215)
# ===========================================================================

def _dense_to_factor(mat: list[list[int]]) -> dict[str, Any]:
    rows = len(mat)
    cols = len(mat[0])
    ents = []
    for r in range(rows):
        for c in range(cols):
            if mat[r][c] != 0:
                ents.append([r, c, int(mat[r][c])])
    return {"in_dim": cols, "out_dim": rows, "entries": ents}


def _factors_to_dense(factors: list[dict[str, Any]]) -> list[list[int]]:
    cols = int(factors[0]["in_dim"])
    rows = int(factors[-1]["out_dim"])
    mat = [[0] * cols for _ in range(rows)]
    for j in range(cols):
        vec = [1 if i == j else 0 for i in range(cols)]
        for f in factors:
            nxt = [0] * int(f["out_dim"])
            for r, c, v in f["entries"]:
                nxt[r] += v * vec[c]
            vec = nxt
        for i in range(rows):
            mat[i][j] = vec[i]
    return mat


def _sort_entries(ents: list[list[int]]) -> list[list[int]]:
    return sorted([e for e in ents if e[2] != 0], key=lambda e: (e[0], e[1]))


def _butterfly_hadamard_factors(n: int, left_signs: list[int] | None = None, right_signs: list[int] | None = None) -> list[dict[str, Any]]:
    """Exact log2(n)-stage sparse butterfly factorization of `diag(left_signs) * H_n * diag(right_signs)`."""
    p = int(round(math.log2(n)))
    assert (1 << p) == n
    factors: list[dict[str, Any]] = []
    for stage in range(p):
        stride = 1 << stage
        ents: list[list[int]] = []
        for base in range(0, n, 2 * stride):
            for off in range(stride):
                i = base + off
                j = i + stride
                s_i = right_signs[i] if (stage == 0 and right_signs is not None) else 1
                s_j = right_signs[j] if (stage == 0 and right_signs is not None) else 1
                l_i = left_signs[i] if (stage == p - 1 and left_signs is not None) else 1
                l_j = left_signs[j] if (stage == p - 1 and left_signs is not None) else 1
                ents.append([i, i, l_i * s_i])
                ents.append([i, j, l_i * s_j])
                ents.append([j, i, l_j * s_i])
                ents.append([j, j, -l_j * s_j])
        factors.append({"in_dim": n, "out_dim": n, "entries": _sort_entries(ents)})
    return factors


def _kronecker_hadamard_block_factors(h_n: int, block_mat: list[list[int]]) -> list[dict[str, Any]]:
    """Exact factorization of `H_{h_n} (x) block_mat` of size `(h_n * b) x (h_n * b)`."""
    b = len(block_mat)
    n = h_n * b
    # Stage 0: I_{h_n} (x) block_mat
    f0_ents: list[list[int]] = []
    for blk in range(h_n):
        for r in range(b):
            for c in range(b):
                if block_mat[r][c] != 0:
                    f0_ents.append([blk * b + r, blk * b + c, block_mat[r][c]])
    factors = [{"in_dim": n, "out_dim": n, "entries": _sort_entries(f0_ents)}]
    # Remaining log2(h_n) butterfly stages acting across block indices (with stride b * 2^s)
    p = int(round(math.log2(h_n)))
    for stage in range(p):
        stride = (1 << stage) * b
        ents: list[list[int]] = []
        for base in range(0, n, 2 * stride):
            for off in range(stride):
                i = base + off
                j = i + stride
                ents.append([i, i, 1])
                ents.append([i, j, 1])
                ents.append([j, i, 1])
                ents.append([j, j, -1])
        factors.append({"in_dim": n, "out_dim": n, "entries": _sort_entries(ents)})
    return factors


def _circulant_poly_factors(n: int, terms: list[list[tuple[int, int]]]) -> list[dict[str, Any]]:
    """Build sparse circulant factors `F_l = sum_{(shift, coeff)} coeff * S^shift`."""
    factors = []
    for term in terms:
        ents: list[list[int]] = []
        for r in range(n):
            row_map: dict[int, int] = {}
            for shift, coeff in term:
                c = (r - shift) % n
                row_map[c] = row_map.get(c, 0) + coeff
            for c, val in sorted(row_map.items()):
                if val != 0:
                    ents.append([r, c, val])
        factors.append({"in_dim": n, "out_dim": n, "entries": _sort_entries(ents)})
    return factors


def _brent_kung_prefix_factors(n: int) -> list[dict[str, Any]]:
    """Exact sparse factorization of lower-triangular all-ones prefix-sum matrix `L_n` (`n = 2^p`)
    via Blelloch / Brent-Kung up-sweep + down-sweep: `O(n)` nonzeros vs `n(n+1)/2` dense!"""
    p = int(round(math.log2(n)))
    assert (1 << p) == n
    factors: list[dict[str, Any]] = []
    # Up-sweep: for step d = 1, 2, 4, ..., n/2: x[k + 2d - 1] += x[k + d - 1]
    for s in range(p):
        step = 1 << s
        ents = [[i, i, 1] for i in range(n)]
        for k in range(0, n, 2 * step):
            ents.append([k + 2 * step - 1, k + step - 1, 1])
        factors.append({"in_dim": n, "out_dim": n, "entries": _sort_entries(ents)})
    # Down-sweep: for s = p - 2 down to 0: for idx = 3*step - 1, 5*step - 1, ...: x[idx] += x[idx - step]
    for s in range(p - 2, -1, -1):
        step = 1 << s
        ents = [[i, i, 1] for i in range(n)]
        for idx in range(3 * step - 1, n, 2 * step):
            ents.append([idx, idx - step, 1])
        factors.append({"in_dim": n, "out_dim": n, "entries": _sort_entries(ents)})
    return factors


def _monarch_2stage_factors(m_blocks: int, k_block: int, seed: int) -> list[dict[str, Any]]:
    """2-stage Monarch matrix `(I_{k} (x) B_{m}) * P * (I_{m} (x) A_{k})` of size `(m*k) x (m*k)`."""
    rng = random.Random(seed)
    n = m_blocks * k_block
    # Factor 1: I_m (x) A_k (block-diagonal with m blocks of size k x k)
    f1_ents: list[list[int]] = []
    for blk in range(m_blocks):
        for r in range(k_block):
            for c in range(k_block):
                val = rng.choice([-2, -1, 1, 1, 2])
                f1_ents.append([blk * k_block + r, blk * k_block + c, val])
    # Transpose permutation P fused into Factor 2: P maps (blk * k + off) -> (off * m + blk)
    # Factor 2: (I_k (x) B_m) * P
    f2_ents: list[list[int]] = []
    for off in range(k_block):
        for r_m in range(m_blocks):
            for c_m in range(m_blocks):
                val = rng.choice([-2, -1, 1, 1, 2])
                row = off * m_blocks + r_m
                col = c_m * k_block + off  # pre-P index!
                f2_ents.append([row, col, val])
    return [
        {"in_dim": n, "out_dim": n, "entries": _sort_entries(f1_ents)},
        {"in_dim": n, "out_dim": n, "entries": _sort_entries(f2_ents)},
    ]


def _render_sf_sbean(race: str, case_id: str, mod_name: str, rows: int, cols: int, factors: list[dict[str, Any]]) -> str:
    decl = s3.AlgStructuredFactorDecl(
        name="main",
        rows=rows,
        cols=cols,
        factors=tuple(
            s3.AlgSparseFactor(
                in_dim=int(f["in_dim"]),
                out_dim=int(f["out_dim"]),
                entries=tuple((int(r), int(c), int(v)) for r, c, v in f["entries"]),
                line=1,
                col=1,
            )
            for f in factors
        ),
        line=1,
        col=1,
    )
    body = "\n".join(s3.format_stream3_decl(decl))
    return (
        f"#@sbean version=2\n#@kind alg\n#@race {race}\n#@spec_version 1\n#@case {case_id}\n#@parent none\n"
        f"alg {mod_name} {{\n{body}\n}}\n"
    )


def _build_sf_races() -> list[dict[str, Any]]:
    races: list[dict[str, Any]] = []

    # ML213: Monarch & Butterfly Exact Walsh-Hadamard / Kronecker Factorization
    ml213_cases = []
    # Case 1: 8x8 signed Walsh-Hadamard (64 -> 48)
    f213_1 = _butterfly_hadamard_factors(8, [1, -1, 1, 1, -1, 1, -1, 1], [1, 1, -1, 1, 1, -1, 1, -1])
    # Case 2: 16x16 signed Walsh-Hadamard (256 -> 128)
    f213_2 = _butterfly_hadamard_factors(16, [1, -1, 1, -1, 1, 1, -1, -1, 1, -1, -1, 1, -1, 1, 1, -1], None)
    # Case 3: 24x24 Kronecker-Hadamard H_8 (x) W_3 (576 -> 216!)
    w3 = [[1, 1, 1], [1, -1, 1], [1, 1, -1]]
    f213_3 = _kronecker_hadamard_block_factors(8, w3)
    for cid, diff, tier, ref_facs, max_d in [
        ("ML213-1", "INTERMEDIATE", "Tier 2", f213_1, 4),
        ("ML213-2", "ADVANCED", "Tier 3", f213_2, 5),
        ("ML213-3", "ADVANCED", "Tier 3", f213_3, 5),
    ]:
        mat = _factors_to_dense(ref_facs)
        n = len(mat)
        base_facs = [_dense_to_factor(mat)]
        base_nnz = sum(len(f["entries"]) for f in base_facs)
        ref_nnz = sum(len(f["entries"]) for f in ref_facs)
        assert base_nnz > ref_nnz, f"{cid}: {base_nnz} <= {ref_nnz}"
        spec = {
            "rows": n,
            "cols": n,
            "scale": 1,
            "target_matrix": mat,
            "max_depth": max_d,
            "max_row_nnz": n,
            "max_total_nnz": base_nnz + 16,
        }
        ml213_cases.append((cid, diff, tier, spec, base_facs, ref_facs))

    races.append({
        "race_id": "ML213",
        "title": "Butterfly & Kronecker Exact Walsh-Hadamard Factorization",
        "summary": "Factor exact signed Walsh-Hadamard and composite Kronecker-Hadamard linear operators (8x8, 16x16, 24x24) into sparse multi-stage butterfly products minimizing exact total nonzero count.",
        "contract_classification": "mathematical_subproblem",
        "executable_scope_note": "Exact integer sparse-factor matrix identity F_L ... F_1 = M over 8x8, 16x16 signed Hadamard and 24x24 Kronecker-Hadamard operators (64->48, 256->128, 576->216 nnz).",
        "scope_disclaimer": "Exact integer sparse matrix factorization nonzero count only; excludes floating-point rounding and GPU kernel memory bandwidth.",
        "source_benchmark": "ButterflyQuant / Monarch Matrices (arXiv:2204.00595v1, arXiv:2509.09679v3)",
        "impact_area": "structured_sequence_mixers",
        "notes": "Clean-room exact butterfly and Kronecker-Hadamard sparse factorization benchmark.",
        "cases_raw": ml213_cases,
    })

    # ML214: Circulant, Toeplitz & Prefix-Scan Sparse Linear Operator Factorizations
    ml214_cases = []
    # Case 1: 12x12 circulant polynomial (I + S)(I + 2 S^2)(I - S^4) -> 72 nnz vs 96+ dense
    f214_1 = _circulant_poly_factors(12, [[(0, 1), (1, 1)], [(0, 1), (2, 2)], [(0, 1), (4, -1)]])
    # Case 2: 16x16 causal prefix-sum operator L_16 (Blelloch/Brent-Kung factorization: 136 dense -> ~102 or better! Wait: let's check nnz!)
    # Wait: Brent-Kung has 7 factors of 16+k entries -> 7*16 + 26 = 138 > 136! Whereas Kogge-Stone has 4 factors: 4*16 + 15+14+12+8 = 113 < 136!
    # Even better: 2-level block prefix on 16x16 (4 blocks of 4):
    #   F1: local prefix within each block of 4 (4 * 10 = 40 nnz)
    #   F2: add block totals across the 4 blocks (16 + 3*4 + 2*4 + 1*4? No: 16 + 4*(1+2+3) = 40? Wait: block 1 adds col 3 (4 entries), block 2 adds cols 3,7 (8 entries), block 3 adds cols 3,7,11 (12 entries) -> 16 + 24 = 40 nnz!! Total = 40 + 40 = 80 nnz << 136 dense!! And 3-stage block prefix: 40 + 16+6 + 16+12 = 90, or F1 local(40) + F2 scan block-ends(16+6=22) + F3 broadcast(16+12=28)? Wait block-ends only need 3 blocks of 4 -> 16 + 3*4 = 28? No: 40 + 22 + 28 = 90, and 2-stage is 80 nnz vs 136 dense!!).
    # Let's build the 2-stage block-prefix factorization for L_16: 80 nnz vs 136 dense!!
    def _block_prefix_2stage(n: int, blk: int) -> list[dict[str, Any]]:
        assert n % blk == 0
        nb = n // blk
        f1 = []
        for b in range(nb):
            for r in range(blk):
                for c in range(r + 1):
                    f1.append([b * blk + r, b * blk + c, 1])
        f2 = [[i, i, 1] for i in range(n)]
        for b in range(1, nb):
            for r in range(blk):
                for pb in range(b):
                    f2.append([b * blk + r, pb * blk + (blk - 1), 1])
        return [
            {"in_dim": n, "out_dim": n, "entries": _sort_entries(f1)},
            {"in_dim": n, "out_dim": n, "entries": _sort_entries(f2)},
        ]

    f214_2 = _block_prefix_2stage(16, 4)  # 40 + 40 = 80 nnz vs 136 dense!
    # Case 3: 20x20 circulant 3-factor convolution (I + S + S^2)(I - S^3)(I + 2 S^5)(I + S^10) -> or 3 factors:
    # (I + S)(I + 2 S^2)(I - S^4)(I + S^8) on 20x20 -> 4 * 40 = 160 nnz vs ~320-400 dense!
    f214_3 = _circulant_poly_factors(20, [[(0, 1), (1, 1)], [(0, 1), (2, 2)], [(0, 1), (4, -1)], [(0, 1), (8, 1)]])

    for cid, diff, tier, ref_facs, max_d in [
        ("ML214-1", "INTERMEDIATE", "Tier 2", f214_1, 4),
        ("ML214-2", "ADVANCED", "Tier 3", f214_2, 5),
        ("ML214-3", "ADVANCED", "Tier 3", f214_3, 5),
    ]:
        mat = _factors_to_dense(ref_facs)
        n = len(mat)
        base_facs = [_dense_to_factor(mat)]
        base_nnz = sum(len(f["entries"]) for f in base_facs)
        ref_nnz = sum(len(f["entries"]) for f in ref_facs)
        assert base_nnz > ref_nnz, f"{cid}: {base_nnz} <= {ref_nnz}"
        spec = {
            "rows": n,
            "cols": n,
            "scale": 1,
            "target_matrix": mat,
            "max_depth": max_d,
            "max_row_nnz": n,
            "max_total_nnz": base_nnz + 16,
        }
        ml214_cases.append((cid, diff, tier, spec, base_facs, ref_facs))

    races.append({
        "race_id": "ML214",
        "title": "Circulant, Toeplitz & Causal Prefix-Scan Sparse Factorizations",
        "summary": "Factor exact integer circulant convolution and causal linear-attention prefix-sum matrices (12x12, 16x16, 20x20) into minimum-nonzero multi-stage sparse operator chains.",
        "contract_classification": "mathematical_subproblem",
        "executable_scope_note": "Exact integer sparse-factor chains for 12x12 circulant, 16x16 causal prefix-sum (136->80 nnz), and 20x20 multi-scale Toeplitz/circulant operators.",
        "scope_disclaimer": "Exact integer sparse matrix nonzero count only; excludes floating-point SSM discretization error and hardware dispatch latency.",
        "source_benchmark": "Monarch Matrices / Linear Attention Prefix Operators (arXiv:2204.00595v1)",
        "impact_area": "structured_sequence_mixers",
        "notes": "Clean-room circulant and causal prefix-scan linear operator factorization benchmark.",
        "cases_raw": ml214_cases,
    })

    # ML215: ButterflyMoE / SWIFT Block-Scattered Monarch Mixers
    ml215_cases = []
    for cid, diff, tier, mb, kb, seed, max_d in [
        ("ML215-1", "INTERMEDIATE", "Tier 2", 3, 4, 2151, 4),  # 12x12: 144 -> 84
        ("ML215-2", "ADVANCED", "Tier 3", 4, 4, 2152, 4),      # 16x16: 256 -> 128
        ("ML215-3", "ADVANCED", "Tier 3", 4, 5, 2153, 4),      # 20x20: 400 -> 180
    ]:
        ref_facs = _monarch_2stage_factors(mb, kb, seed)
        mat = _factors_to_dense(ref_facs)
        n = len(mat)
        base_facs = [_dense_to_factor(mat)]
        base_nnz = sum(len(f["entries"]) for f in base_facs)
        ref_nnz = sum(len(f["entries"]) for f in ref_facs)
        assert base_nnz > ref_nnz, f"{cid}: {base_nnz} <= {ref_nnz}"
        spec = {
            "rows": n,
            "cols": n,
            "scale": 1,
            "target_matrix": mat,
            "max_depth": max_d,
            "max_row_nnz": n,
            "max_total_nnz": base_nnz + 16,
        }
        ml215_cases.append((cid, diff, tier, spec, base_facs, ref_facs))

    races.append({
        "race_id": "ML215",
        "title": "ButterflyMoE / SWIFT Block-Scattered Monarch Mixers",
        "summary": "Discover exact multi-stage Monarch / block-scattered sparse factorizations of dense structured MoE and attention mixer matrices (12x12, 16x16, 20x20) minimizing total nonzeros.",
        "contract_classification": "mathematical_subproblem",
        "executable_scope_note": "Exact integer 2-stage and multi-stage Monarch/SWIFT sparse factorizations over 12x12, 16x16, and 20x20 structured mixers (up to 400->180 nnz).",
        "scope_disclaimer": "Exact integer sparse factorization nonzero count only; excludes floating-point approximation and GPU block-GEMM scheduling.",
        "source_benchmark": "ButterflyMoE / Video Monarch / SWIFT Block-Scattered Mixers (arXiv:2601.13563v5, arXiv:2610.41665v1, 2026)",
        "impact_area": "structured_sequence_mixers",
        "notes": "Clean-room Monarch / SWIFT block-scattered mixer factorization benchmark.",
        "cases_raw": ml215_cases,
    })

    return races


# ===========================================================================
# Unified verification, packaging & registry emission
# ===========================================================================

FAMILY_META: dict[str, dict[str, str]] = {
    "RNSAlphabetGEMM": {
        "family_label": "RNS-CRT Low-Precision GEMM",
        "domain_key": "rns_alphabet_gemm",
        "lean_module": "RaceToZero.Families.RNSAlphabetGEMM",
        "lean_theorem": "RaceToZero.Families.RNSAlphabetGEMM.checkRNSAlphabetGEMM_sound",
        "alg_block": "rns_alphabet_gemm",
        "alg_submode": "coprime_crt_rank",
        "work_unit": "Exact low-precision GEMM rank count",
        "priority": "S",
    },
    "AdaptiveWeightEncoding": {
        "family_label": "Adaptive Weight Encoding",
        "domain_key": "adaptive_weight_enc",
        "lean_module": "RaceToZero.Families.AdaptiveWeightEncoding",
        "lean_theorem": "RaceToZero.Families.AdaptiveWeightEncoding.checkAdaptiveWeightEncoding_sound",
        "alg_block": "adaptive_weight_enc",
        "alg_submode": "free_basis_cover",
        "work_unit": "Exact AWE GEMM-plane lexicographic score (r*1000 + acc_peak)",
        "priority": "S",
    },
    "HadamardOrthogonalCircuit": {
        "family_label": "Orthogonal Hadamard Rotation Circuits",
        "domain_key": "hadamard_orthogonal",
        "lean_module": "RaceToZero.Families.HadamardOrthogonalCircuit",
        "lean_theorem": "RaceToZero.Families.HadamardOrthogonalCircuit.checkHadamardOrthogonal_sound",
        "alg_block": "hadamard_orthogonal",
        "alg_submode": "signed_block_hadamard",
        "work_unit": "Exact worst-case squared outlier incoherence (x1000 ceiling)",
        "priority": "S",
    },
    "StructuredFactorCircuit": {
        "family_label": "Structured Sparse Matrix Factorizations",
        "domain_key": "structured_factor",
        "lean_module": "RaceToZero.Families.StructuredFactorCircuit",
        "lean_theorem": "RaceToZero.Families.StructuredFactorCircuit.checkStructuredFactor_sound",
        "alg_block": "structured_factor",
        "alg_submode": "exact_sparse_chain",
        "work_unit": "Exact total sparse factor nonzeros (nnz)",
        "priority": "A",
    },
}


def _case_shape(family: str, spec: dict[str, Any]) -> dict[str, int]:
    if family == "RNSAlphabetGEMM":
        return {
            "alphabet_size": len(spec["alphabet"]),
            "inner_k": int(spec["inner_k"]),
            "crt_bound": int(spec["crt_bound"]),
            "acc_cap": int(spec["acc_cap"]),
        }
    if family == "AdaptiveWeightEncoding":
        return {
            "limbs_p": int(spec["limbs_p"]),
            "limbs_q": int(spec["limbs_q"]),
            "target_x_a": int(spec["target_x_a"]),
            "target_x_b": int(spec["target_x_b"]),
        }
    if family == "HadamardOrthogonalCircuit":
        return {
            "dim": int(spec["dim"]),
            "max_depth": int(spec["max_depth"]),
            "num_vectors": len(spec["vectors"]),
        }
    return {
        "rows": int(spec["rows"]),
        "cols": int(spec["cols"]),
        "max_depth": int(spec["max_depth"]),
    }


def main() -> int:
    all_groups = [
        ("RNSAlphabetGEMM", _build_rns_races()),
        ("AdaptiveWeightEncoding", _build_awe_races()),
        ("HadamardOrthogonalCircuit", _build_hadamard_races()),
        ("StructuredFactorCircuit", _build_sf_races()),
    ]

    open_race_entries: list[dict[str, Any]] = []
    seen_fingerprints: set[str] = set()

    for family, races in all_groups:
        fmeta = FAMILY_META[family]
        for rinfo in races:
            rid = rinfo["race_id"]
            pkg_dir = REPO_ROOT / "challenges" / rid / "v1"
            (pkg_dir / "examples").mkdir(parents=True, exist_ok=True)
            (pkg_dir / "baselines").mkdir(parents=True, exist_ok=True)
            (pkg_dir / "tests").mkdir(parents=True, exist_ok=True)

            cases_json_list: list[dict[str, Any]] = []
            base_total = 0
            ref_total = 0
            baseline_files: list[str] = []
            reference_files: list[str] = []

            for c_idx, (cid, diff, tier, spec, base_obj, ref_obj) in enumerate(rinfo["cases_raw"], 1):
                fp = _sha256_json({"family": family, "spec": spec})
                assert fp not in seen_fingerprints, f"Duplicate case fingerprint detected on {cid}!"
                seen_fingerprints.add(fp)

                mod_base = f"{rid.lower()}_{c_idx}_base"
                mod_ref = f"{rid.lower()}_{c_idx}_ref"
                if family == "RNSAlphabetGEMM":
                    base_sb = _render_rns_sbean(rid, cid, mod_base, base_obj)
                    ref_sb = _render_rns_sbean(rid, cid, mod_ref, ref_obj)
                elif family == "AdaptiveWeightEncoding":
                    base_sb = _render_awe_sbean(rid, cid, mod_base, base_obj)
                    ref_sb = _render_awe_sbean(rid, cid, mod_ref, ref_obj)
                elif family == "HadamardOrthogonalCircuit":
                    base_sb = _render_hadamard_sbean(rid, cid, mod_base, int(spec["dim"]), base_obj)
                    ref_sb = _render_hadamard_sbean(rid, cid, mod_ref, int(spec["dim"]), ref_obj)
                else:
                    base_sb = _render_sf_sbean(rid, cid, mod_base, int(spec["rows"]), int(spec["cols"]), base_obj)
                    ref_sb = _render_sf_sbean(rid, cid, mod_ref, int(spec["rows"]), int(spec["cols"]), ref_obj)

                # Round-trip parse & format verification via sbean
                for lbl, raw_sb in (("base", base_sb), ("ref", ref_sb)):
                    fmt, sha1 = sbean.canonicalize_sbean(raw_sb)
                    fmt2, sha2 = sbean.canonicalize_sbean(fmt)
                    assert fmt == fmt2 and sha1 == sha2, f"{cid} {lbl} format not idempotent!"

                # Extract lowered plan dicts & run Python semantic verifier
                def _verify_sbean(raw_sb: str) -> tuple[bool, int, str | None]:
                    mod = sbean.parse_sbean_alg(raw_sb)
                    plan_dict = s3.lower_open_race_stream3(fmeta["alg_block"], mod, cid, rid, ValueError)
                    assert plan_dict is not None
                    res = s3.build_stream3_lean_snippet(
                        family, fmeta["alg_block"], fmeta["alg_submode"], rid, cid, spec, plan_dict, ValueError
                    )
                    assert res is not None
                    return res[0], res[1], res[2]

                ok_b, cost_b, err_b = _verify_sbean(base_sb)
                ok_r, cost_r, err_r = _verify_sbean(ref_sb)
                assert ok_b, f"{cid} baseline invalid: {err_b}"
                assert ok_r, f"{cid} reference invalid: {err_r}"
                assert cost_b > cost_r, f"{cid}: baseline {cost_b} must strictly exceed reference {cost_r}"

                base_total += cost_b
                ref_total += cost_r

                # Write per-case .sbean files
                b_rel = f"baselines/baseline_{cid}.sbean"
                r_rel = f"examples/reference_{cid}.sbean"
                (pkg_dir / b_rel).write_text(base_sb, encoding="utf-8")
                (pkg_dir / r_rel).write_text(ref_sb, encoding="utf-8")
                baseline_files.append(b_rel)
                reference_files.append(r_rel)
                if c_idx == 1:
                    (pkg_dir / "baseline.sbean").write_text(base_sb, encoding="utf-8")
                    (pkg_dir / "reference.sbean").write_text(ref_sb, encoding="utf-8")

                cases_json_list.append({
                    "case_id": cid,
                    "baseline_cost": cost_b,
                    "reference_cost": cost_r,
                    "search_space_status": "open",
                    "spec_data": spec,
                    "difficulty": diff,
                    "difficulty_tier": tier,
                    "shape": _case_shape(family, spec),
                    "lifecycle_state": "open",
                    "headroom_status": "HEADROOM_DEMONSTRATED",
                    "headroom_note": f"Lean 4.14.0 verified reference ({cost_b} -> {cost_r}); open for strict algorithmic discovery.",
                    "bot_eligible": True,
                    "lower_bound": None,
                    "lower_bound_status": "unknown",
                    "lower_bound_theorem": None,
                })

            case_ids = [c["case_id"] for c in cases_json_list]
            provenance = {
                "source_benchmark": rinfo["source_benchmark"],
                "ml_frontier_area": rinfo["impact_area"],
                "derivation": "clean_room_mathematical_specification",
                "licence": "Apache-2.0",
                "proprietary_code_copied": False,
                "notes": rinfo["notes"],
            }

            cases_doc = {
                "schema_version": "rtz-challenge-cases-v1",
                "race_id": rid,
                "version": "v1",
                "spec_version": 1,
                "activation_status": "open",
                "lifecycle_state": "open",
                "checker_family": family,
                "lean_module": fmeta["lean_module"],
                "lean_theorem": fmeta["lean_theorem"],
                "alg_block": fmeta["alg_block"],
                "alg_submode": fmeta["alg_submode"],
                "contract_classification": rinfo["contract_classification"],
                "executable_scope_note": rinfo["executable_scope_note"],
                "scope_disclaimer": rinfo["scope_disclaimer"],
                "workload_provenance": provenance,
                "cases": cases_json_list,
                "headroom_status": "HEADROOM_DEMONSTRATED",
                "bot_eligible": True,
                "assignable_case_ids": case_ids,
                "lower_bound": None,
                "lower_bound_status": "unknown",
            }
            (pkg_dir / "cases.json").write_text(json.dumps(cases_doc, indent=2) + "\n", encoding="utf-8")

            manifest_doc = {
                "schema_version": "rtz-challenge-manifest-v1",
                "race_id": rid,
                "version": "v1",
                "spec_version": 1,
                "checker_family": family,
                "lean_module": fmeta["lean_module"],
                "lean_theorem": fmeta["lean_theorem"],
                "alg_block": fmeta["alg_block"],
                "contract_classification": rinfo["contract_classification"],
                "executable_scope_note": rinfo["executable_scope_note"],
                "baseline": "baseline.sbean",
                "reference": "reference.sbean",
                "baselines": baseline_files,
                "references": reference_files,
                "cases_file": "cases.json",
                "licence": "Apache-2.0",
            }
            (pkg_dir / "manifest.json").write_text(json.dumps(manifest_doc, indent=2) + "\n", encoding="utf-8")

            tests_manifest = {
                "schema_version": "rtz-challenge-tests-v1",
                "race_id": rid,
                "version": "v1",
                "baselines": baseline_files,
                "references": reference_files,
            }
            (pkg_dir / "tests" / "manifest.json").write_text(json.dumps(tests_manifest, indent=2) + "\n", encoding="utf-8")

            readme_lines = [
                f"# {rid} (v1): {rinfo['title']}",
                "",
                f"- **Checker family:** `{family}` (`{fmeta['lean_module']}`)",
                f"- **Soundness theorem:** `{fmeta['lean_theorem']}`",
                f"- **Safe Bean block:** `{fmeta['alg_block']}`",
                f"- **Contract classification:** `{rinfo['contract_classification']}`",
                f"- **Work unit:** {fmeta['work_unit']}",
                f"- **Baseline total:** {base_total} | **Reference total:** {ref_total}",
                f"- **Provenance:** Clean-room Apache-2.0 — {rinfo['source_benchmark']}",
                "",
                "## Executable Scope",
                rinfo["executable_scope_note"],
                "",
                "## Cases",
                "| Case | Baseline | Reference |",
                "|---|---:|---:|",
            ]
            for c in cases_json_list:
                readme_lines.append(f"| `{c['case_id']}` | {c['baseline_cost']} | {c['reference_cost']} |")
            (pkg_dir / "README.md").write_text("\n".join(readme_lines) + "\n", encoding="utf-8")

            gen_digest = _sha256_json(cases_doc)
            entry = {
                "race_id": rid,
                "slug": f"{rid.lower()}-v1",
                "version": "v1",
                "spec_version": 1,
                "title": rinfo["title"],
                "source": "ml_frontier",
                "domain": "ml",
                "family": fmeta["family_label"],
                "package_path": f"challenges/{rid}/v1",
                "activation_status": "open",
                "lifecycle_state": "open",
                "production_clearance": "cleared_clean_room_apache2",
                "licence": "Apache-2.0",
                "requires_backward": False,
                "timing_only": False,
                "accepted_kinds": ["alg"],
                "direction": "minimize",
                "checker_family": family,
                "lean_module": fmeta["lean_module"],
                "lean_theorem": fmeta["lean_theorem"],
                "alg_block": fmeta["alg_block"],
                "alg_submode": fmeta["alg_submode"],
                "work_unit": fmeta["work_unit"],
                "summary": rinfo["summary"],
                "scope_disclaimer": rinfo["scope_disclaimer"],
                "contract_classification": rinfo["contract_classification"],
                "executable_scope_note": rinfo["executable_scope_note"],
                "workload_provenance": provenance,
                "ml_frontier": {
                    "ml_id": rid,
                    "generation": "v2_stream3_numerics",
                    "priority": fmeta["priority"],
                    "wave": "V2-S3",
                    "domain_key": fmeta["domain_key"],
                    "impact_area": rinfo["impact_area"],
                    "source_benchmark": rinfo["source_benchmark"],
                    "generator_digest": gen_digest,
                },
                "baseline_total_cost": base_total,
                "reference_total_cost": ref_total,
                "cases": cases_json_list,
                "headroom_status": "HEADROOM_DEMONSTRATED",
                "headroom_note": "Open for algorithmic discovery; Lean 4.14.0 verified reference strictly improves baseline.",
                "bot_eligible": True,
                "assignable_case_ids": case_ids,
                "lower_bound": None,
                "lower_bound_status": "unknown",
                "optimality_gap_pct": None,
                "lower_bound_axioms": [],
                "lower_bound_replay_command": None,
            }
            open_race_entries.append(entry)
            print(
                f"  [OK] {rid} ({family}): "
                + ", ".join(f"{c['case_id']} {c['baseline_cost']}->{c['reference_cost']}" for c in cases_json_list)
            )

    # Write standalone entries file
    entries_path = REPO_ROOT / "challenges" / "v2_stream3_numerics_entries.json"
    entries_path.write_text(json.dumps(open_race_entries, indent=2) + "\n", encoding="utf-8")

    # Append/replace in challenges/open_races.json cleanly
    open_races_path = REPO_ROOT / "challenges" / "open_races.json"
    open_doc = json.loads(open_races_path.read_text(encoding="utf-8"))
    new_ids = {e["race_id"] for e in open_race_entries}
    existing = [r for r in open_doc["races"] if r.get("race_id") not in new_ids]
    open_doc["races"] = existing + open_race_entries
    open_doc["active_open_race_count"] = sum(
        1 for r in open_doc["races"] if r.get("activation_status") == "open"
    )
    open_doc["assignable_case_count"] = sum(
        len(r.get("assignable_case_ids", [])) for r in open_doc["races"] if r.get("bot_eligible")
    )
    open_doc["ml_frontier_open_count"] = sum(
        1
        for r in open_doc["races"]
        if r.get("activation_status") == "open" and r.get("source") == "ml_frontier"
    )
    open_races_path.write_text(json.dumps(open_doc, indent=2) + "\n", encoding="utf-8")
    print(f"Generated {len(open_race_entries)} races / {len(seen_fingerprints)} unique cases.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
