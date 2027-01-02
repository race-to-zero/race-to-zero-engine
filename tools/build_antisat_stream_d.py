#!/usr/bin/env python3
# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Deterministic builder and LIVE Lean 4.14.0 verifier for Anti-Saturation Stream D
(ML260-ML271, 12 Tier 4-5 frontier open races, 36 cases, spec_version=1).

Covers:
  Part 1 — Tier 4-5 Frontier Scale across Stream 3 & 4 v2 families:
    ML260  RNSAlphabetGEMM           (rns_alphabet_gemm)
    ML261  AdaptiveWeightEncoding    (adaptive_weight_enc)
    ML262  HybridRadixCacheEviction  (hybrid_radix_cache)
    ML263  AttnFLOPBinPack           (attn_flop_binpack)
    ML264  PrefixTreeBatchSchedule   (prefix_tree_batch)

  Part 2 — High-Scale Anti-Saturation Gen-IV & Core ML Frontier Races:
    ML265  GraphElimination          (graph_elim)
    ML266  ExactLinearCode           (linear_code)
    ML267  HierarchicalMerge         (merge_tree)
    ML268  BitwiseCodec              (codec / bitpack)
    ML269  PipelineMicrobatchSchedule(pipeline_schedule)
    ML270  MemorySchedule            (memsched)
    ML271  ExactLowPrecArith         (exact_lowprec)

Strictly writes ONLY to owned paths:
  - challenges/ML260/v1/ .. challenges/ML271/v1/
  - challenges/staged_antisat_stream_d.json
Never modifies challenges/open_races.json or any shared repository file.
"""

from __future__ import annotations

import argparse
from concurrent.futures import ProcessPoolExecutor, as_completed
from datetime import datetime, timezone
import hashlib
import json
import math
import os
from pathlib import Path
import random
import sys
import tempfile
import time
import tomllib
from typing import Any, Mapping, Sequence

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from checkers import new_family_adapters as nfa
from checkers import replay as rtz_replay
from checkers import v2_stream3_numerics as s3
from checkers import v2_stream4_data_serving as s4
from checkers.bean import sbean
from checkers.families.memory_schedule import (
    MemNodeSpec,
    MemoryScheduleCase,
    simulate_mem_schedule,
)
from tools.equivalence_audit import fingerprint_case

CHALLENGES_DIR = REPO_ROOT / "challenges"
OPEN_RACES_PATH = CHALLENGES_DIR / "open_races.json"
STAGED_OUT_PATH = CHALLENGES_DIR / "staged_antisat_stream_d.json"

ALLOWED_AXIOMS = frozenset({"Classical.choice", "Quot.sound", "propext"})

FP4_E2M1: list[int] = [0, 1, -1, 2, -2, 3, -3, 4, -4, 6, -6, 8, -8, 12, -12]
FP6_ASYM_GAPPED: list[int] = [
    0, 1, -1, 2, -2, 3, -3, 4, -4, 5, -5, 6, -6, 8, -8, 12, -12, 16, -16,
]
FP6_WIDE_GAPPED: list[int] = [
    0, 1, -1, 2, -2, 3, -3, 4, -4, 6, -6, 8, -8, 10, -10, 12, -12, 14, -14, 16, -16, 20, -20,
]


# ===========================================================================
# Shared formatting & serialization helpers
# ===========================================================================

def _sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def _sha256_text(text: str) -> str:
    return _sha256_bytes(text.encode("utf-8"))


def _sha256_json(obj: Any) -> str:
    raw = json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=True)
    return _sha256_text(raw)


def _assert_pure_ascii(text: str, label: str) -> None:
    raw = text.encode("utf-8")
    for idx, b in enumerate(raw):
        if b == 10:
            continue
        if b < 0x20 or b > 0x7E:
            raise ValueError(f"Non-ASCII byte 0x{b:02x} at offset {idx} in {label}")


def _hdr(race_id: str, case_id: str, parent: str) -> list[str]:
    return [
        "#@sbean version=2",
        "#@kind alg",
        f"#@race {race_id}",
        "#@spec_version 1",
        f"#@case {case_id}",
        f"#@parent {parent}",
    ]


def _toml_scalar(value: Any) -> str:
    if isinstance(value, bool):
        return "true" if value else "false"
    if isinstance(value, int):
        return str(value)
    if isinstance(value, str):
        esc = (
            value.replace("\\", "\\\\")
            .replace('"', '\\"')
            .replace("\n", "\\n")
            .replace("\r", "\\r")
            .replace("\t", "\\t")
        )
        return f'"{esc}"'
    if isinstance(value, list):
        return "[" + ", ".join(_toml_scalar(x) for x in value) + "]"
    raise ValueError(f"Unsupported TOML scalar: {value!r}")


def _render_challenge_toml(race: Mapping[str, Any]) -> str:
    rid = str(race["race_id"])
    fam_slug = str(race["checker_family"]).lower()
    lines = [
        "# Copyright 2026 Race to Zero contributors",
        "# SPDX-License-Identifier: Apache-2.0",
        "",
        f'schema_version = "rtz-challenge-package-v1"',
        f"race_id = {_toml_scalar(rid)}",
        'version = "v1"',
        f"title = {_toml_scalar(race['title'])}",
        'domain = "ml"',
        f"family = {_toml_scalar(fam_slug)}",
        'activation_status = "open"',
        'lifecycle_state = "open"',
        'headroom_status = "HEADROOM_DEMONSTRATED"',
        "maturity_level = 4",
        'maturity_label = "Open Competitive (Lean 4.14.0 Verified)"',
        "target_maturity_level = 4",
        "blockers = []",
        "",
        "[spec]",
        f"task = {_toml_scalar(race['title'])}",
        f"required_result = {_toml_scalar('Exact Lean 4.14.0 verified ' + race['checker_family'] + ' artifact.')}",
        f"contract_ref = {_toml_scalar(race['lean_theorem'])}",
        'cases_file = "cases.json"',
        'agent_brief_file = "agent.txt"',
        f"contract_classification = {_toml_scalar(race['contract_classification'])}",
        f"executable_scope_note = {_toml_scalar(race['executable_scope_note'])}",
        "",
        "[numerical_contract]",
        'model = "exact_discrete_clean_room_v1"',
        "exact_arithmetic = true",
        'error_bound = "0 (exact Lean 4.14.0 formal verification)"',
        "requires_backward = false",
        "required_gradients = []",
        f"notes = {_toml_scalar(race['scope_disclaimer'])}",
        "",
        "[resource_budgets]",
        "max_sbean_bytes = 131072",
        "max_sbean_lines = 2400",
        "max_nesting_depth = 16",
        "max_ast_nodes = 8192",
        "max_capsule_stages = 16",
        "max_expanded_ops = 1000000",
        "max_tensor_elements = 67108864",
        "max_intermediate_bytes = 268435456",
        "max_loop_trip_count = 65536",
        "max_emitted_code_bytes = 262144",
        "max_exec_seconds = 60",
        "",
        "[submission]",
        'accepted_kinds = ["alg"]',
        f"rationale = {_toml_scalar('Native Safe Bean v2 (#@kind alg, block=' + race['alg_block'] + ') verified in Lean 4.14.0.')}",
        "",
        "[cost_metric]",
        f"unit = {_toml_scalar(race['work_unit'])}",
        'direction = "minimize"',
        "timing_only = false",
        f"description = {_toml_scalar('Exact proved work cost in ' + race['work_unit'] + ' verified by ' + race['lean_theorem'] + '.')}",
        "",
        "[verification]",
        'semantic_verifier_status = "lean_4_14_0_verified"',
        f"lean_checker_module = {_toml_scalar(race['lean_module'])}",
        f"unproved_obligations = {_toml_scalar(race['scope_disclaimer'])}",
        "",
        "[benchmark]",
        "required_for_record = false",
        "required_for_reproduced_gain = true",
        "timing_only = false",
        'protocol = "paired-v1"',
        "requires_fresh_confirmation = true",
        "requires_independent_replication = true",
        "",
        "[artifacts]",
        'reference_spec = "reference.sbean"',
        'baseline_spec = "baseline.sbean"',
        'incumbent_ref = "reference.sbean"',
        'contract_lean = ""',
        'checker_lean = ""',
        'tests_manifest = "tests/manifest.json"',
    ]
    out = "\n".join(lines) + "\n"
    tomllib.loads(out)
    return out


def _render_agent_txt(race: Mapping[str, Any]) -> str:
    cases_summary = ", ".join(
        f"{c['case_id']} (base={c['baseline_cost']}, ref={c['reference_cost']})"
        for c in race["cases"]
    )
    lines = [
        f"RACE {race['race_id']} v1: {race['title']}",
        f"FAMILY: {race['checker_family']} ({race['alg_block']})",
        f"THEOREM: {race['lean_theorem']}",
        f"WORK_UNIT: {race['work_unit']}",
        f"SCOPE: {race['executable_scope_note']}",
        f"CASES: {cases_summary}",
        "SUBMIT: Safe Bean v2 (#@sbean version=2, #@kind alg) verified via python3 -m checkers.replay --input <file.sbean>",
    ]
    txt = "\n".join(lines) + "\n"
    _assert_pure_ascii(txt, f"{race['race_id']}/agent.txt")
    return txt


def _render_readme(race: Mapping[str, Any]) -> str:
    base_total = sum(int(c["baseline_cost"]) for c in race["cases"])
    ref_total = sum(int(c["reference_cost"]) for c in race["cases"])
    lines = [
        f"# {race['race_id']} (v1): {race['title']}",
        "",
        f"- **Checker family:** `{race['checker_family']}` (`{race['lean_module']}`)",
        f"- **Soundness theorem:** `{race['lean_theorem']}`",
        f"- **Safe Bean block:** `{race['alg_block']}`",
        f"- **Contract classification:** `{race['contract_classification']}`",
        f"- **Work unit:** {race['work_unit']}",
        f"- **Baseline total:** {base_total} | **Reference total:** {ref_total}",
        f"- **Provenance:** Clean-room Apache-2.0 - {race['source_benchmark']}",
        "",
        "## Executable Scope",
        race["executable_scope_note"],
        "",
        "## Cases",
        "| Case | Tier | Baseline | Reference |",
        "|---|---|---:|---:|",
    ]
    for c in race["cases"]:
        lines.append(
            f"| `{c['case_id']}` | {c['difficulty_tier']} | {c['baseline_cost']} | {c['reference_cost']} |"
        )
    return "\n".join(lines) + "\n"


# ===========================================================================
# 1. ML260 — RNSAlphabetGEMM
# ===========================================================================

def _find_rns_rank1(m: int, alphabet: list[int], max_rho: int) -> dict[str, Any] | None:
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
    aset = set(alphabet)
    max_v = int(math.isqrt(max_rho_sq))
    small = sorted([v for v in alphabet if abs(v) <= max_v], key=lambda x: (abs(x), x))
    for w in range(2, m):
        if not force_outer:
            reps: dict[int, tuple[int, int, int]] = {}
            for a0 in small:
                for a1 in small:
                    s = a0 + a1
                    if s in aset and abs(s) <= max_v:
                        r = (a0 + w * a1) % m
                        cp = max(abs(a0), abs(a1), abs(s))
                        if r not in reps or cp < reps[r][2]:
                            reps[r] = (a0, a1, cp)
            if len(reps) == m:
                a0s = [reps[t][0] for t in range(m)]
                a1s = [reps[t][1] for t in range(m)]
                sums = [a0s[t] + a1s[t] for t in range(m)]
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
                    cp = max(abs(a0), abs(a1))
                    if r not in reps_o or cp < reps_o[r][2]:
                        reps_o[r] = (a0, a1, cp)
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


def _render_rns_sbean(race: str, case_id: str, parent: str, mod_name: str, entries: list[dict[str, Any]]) -> str:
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
    return "\n".join(_hdr(race, case_id, parent)) + f"\nalg {mod_name} {{\n{body}\n}}\n"


def _build_ml260() -> dict[str, Any]:
    cases_out = []
    configs = [
        (
            "ML260-1", "ADVANCED", "Tier 4", FP4_E2M1, 25_000_000, 256, 36_864, 36,
            [11, 13, 16, 17, 19, 23, 25],
            [("r1", 5), ("r1", 7), ("r1", 8), ("r1", 9), ("r1", 11), ("r1", 13), ("k3", 17), ("k3", 19)],
        ),
        (
            "ML260-2", "ADVANCED", "Tier 4", FP6_ASYM_GAPPED, 200_000_000, 512, 32_768, 40,
            [11, 13, 16, 17, 19, 23, 25],
            [("r1", 5), ("r1", 7), ("r1", 8), ("r1", 9), ("r1", 11), ("r1", 13), ("k3", 17), ("k3", 19), ("k3", 23)],
        ),
        (
            "ML260-3", "EXPERT", "Tier 5", FP6_WIDE_GAPPED, 500_000_000, 256, 65_536, 44,
            [13, 16, 17, 19, 23, 25, 29],
            [("r1", 5), ("r1", 7), ("r1", 8), ("r1", 9), ("r1", 11), ("r1", 13), ("r1", 17), ("k3", 19), ("k3", 23)],
        ),
    ]
    invalid_case1_sbean = ""
    for c_idx, (cid, diff, tier, alpha, crt_b, inner_k, acc_cap, max_r, base_mods, ref_spec) in enumerate(configs, 1):
        max_rho_sq = acc_cap // inner_k
        max_rho = int(math.isqrt(max_rho_sq))
        base_entries = [_find_rns_karatsuba_or_outer(m, alpha, max_rho_sq, force_outer=True) for m in base_mods]
        ref_entries = []
        for kind, m in ref_spec:
            if kind == "r1":
                ent = _find_rns_rank1(m, alpha, max_rho)
                assert ent is not None, f"rank-1 failed for m={m} on {cid}"
                ref_entries.append(ent)
            else:
                ref_entries.append(_find_rns_karatsuba_or_outer(m, alpha, max_rho_sq, force_outer=False))
        spec = {
            "alphabet": alpha,
            "inner_k": inner_k,
            "crt_bound": crt_b,
            "acc_cap": acc_cap,
            "max_total_rank": max_r,
        }
        base_sb = _render_rns_sbean("ML260", cid, "none", f"ml260_{c_idx}_base", base_entries)
        ref_sb = _render_rns_sbean("ML260", cid, "baseline", f"ml260_{c_idx}_ref", ref_entries)
        if c_idx == 1:
            bad_entries = json.loads(json.dumps(ref_entries))
            bad_entries[0]["forms"][0]["lam"] += 1
            invalid_case1_sbean = _render_rns_sbean("ML260", cid, "baseline", "ml260_1_invalid", bad_entries)
        base_cost = sum(len(e["forms"]) for e in base_entries)
        ref_cost = sum(len(e["forms"]) for e in ref_entries)
        assert ref_cost < base_cost
        cases_out.append({
            "case_id": cid,
            "difficulty": diff,
            "difficulty_tier": tier,
            "baseline_cost": base_cost,
            "reference_cost": ref_cost,
            "spec_data": spec,
            "shape": {
                "alphabet_size": len(alpha),
                "inner_k": inner_k,
                "crt_bound": crt_b,
                "acc_cap": acc_cap,
            },
            "baseline_sbean": base_sb,
            "reference_sbean": ref_sb,
        })
    return {
        "race_id": "ML260",
        "title": "High-dynamic-range coprime FP4/FP6 RNS modular GEMM with asymmetric residue channels",
        "family_label": "RNS-CRT Low-Precision GEMM",
        "checker_family": "RNSAlphabetGEMM",
        "lean_module": "RaceToZero.Families.RNSAlphabetGEMM",
        "lean_theorem": "RaceToZero.Families.RNSAlphabetGEMM.checkRNSAlphabetGEMM_sound",
        "alg_block": "rns_alphabet_gemm",
        "alg_submode": "coprime_crt_rank",
        "work_unit": "Exact low-precision GEMM rank count",
        "contract_classification": "mathematical_subproblem",
        "executable_scope_note": "Exact integer RNS-CRT coprime moduli selection and rank-r modular bilinear congruence synthesis over scaled FP4 E2M1 and gapped FP6 alphabets at frontier CRT bounds (25M to 500M) under tight asymmetric accumulator ceilings.",
        "scope_disclaimer": "Exact discrete integer modular congruence and per-group accumulator caps only; excludes CRT epilogue floating-point rounding and GPU kernel launch latency.",
        "summary": "Synthesize minimum-rank coprime FP4/FP6 RNS modular GEMM decompositions reaching 25M-500M CRT dynamic ranges under asymmetric channel amplitude caps.",
        "source_benchmark": "Ozaki-II / RNS-FP4/FP6 Blackwell High-Dynamic-Range GEMM (clean-room frontier extension)",
        "impact_area": "low_precision_pretraining_numerics",
        "domain_key": "rns_alphabet_gemm",
        "cases": cases_out,
        "invalid_case1_sbean": invalid_case1_sbean,
    }


# ===========================================================================
# 2. ML261 — AdaptiveWeightEncoding
# ===========================================================================

def _build_awe_cover_fast(
    alphabet: list[int],
    basis: list[int],
    plane_vecs: list[list[int]],
    target_x: int,
) -> list[list[int]]:
    """Fast minimal-peak alphabet-closed witness builder for 4-5 limb bases."""
    aset = set(alphabet)
    p = len(basis)
    s_sorted = sorted(alphabet, key=lambda v: (abs(v), v))
    cover: dict[int, tuple[int, list[int]]] = {}

    for cap in (2, 3, 4, 6):
        sub_s = [v for v in s_sorted if abs(v) <= cap]
        if len(sub_s) ** p > 250_000:
            continue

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
            w_i = basis[idx]
            for val in sub_s:
                cur.append(val)
                _dfs(idx + 1, cur, cur_sum + w_i * val)
                cur.pop()

        _dfs(0, [], 0)
        if len(cover) == 2 * target_x + 1:
            break

    if len(cover) != 2 * target_x + 1:
        raise RuntimeError(f"AWE cover incomplete ({len(cover)}/{2*target_x+1}) for basis={basis}, target_x={target_x}")
    return [cover[x][1] for x in range(-target_x, target_x + 1)]


def _make_awe_outer(w: list[int], v: list[int]) -> list[dict[str, Any]]:
    p, q = len(w), len(v)
    planes = []
    for i in range(p):
        for j in range(q):
            planes.append({
                "lam": w[i] * v[j],
                "alpha": [1 if k == i else 0 for k in range(p)],
                "beta": [1 if k == j else 0 for k in range(q)],
            })
    return planes


def _make_awe_sym_karatsuba(w: list[int], pair_signs: dict[tuple[int, int], int] | None = None) -> list[dict[str, Any]]:
    p = len(w)
    ps = pair_signs or {}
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
    planes = []
    for i in range(p):
        e = [1 if k == i else 0 for k in range(p)]
        planes.append({"lam": w[i] * w[i] - diag_sub[i], "alpha": e, "beta": list(e)})
    planes.extend(pair_planes)
    return planes


def _make_awe_asym_4x5(w: list[int], v: list[int]) -> list[dict[str, Any]]:
    assert len(w) == 4 and len(v) == 5 and w == v[:4]
    sym10 = _make_awe_sym_karatsuba(w)
    planes = [
        {"lam": pl["lam"], "alpha": list(pl["alpha"]), "beta": list(pl["beta"]) + [0]}
        for pl in sym10
    ]
    for i in range(4):
        planes.append({
            "lam": w[i] * v[4],
            "alpha": [1 if k == i else 0 for k in range(4)],
            "beta": [0, 0, 0, 0, 1],
        })
    return planes


def _awe_cost(planes: list[dict[str, Any]], cov_a: list[list[int]], cov_b: list[list[int]]) -> int:
    acc_peak = 0
    for pl in planes:
        al, be = pl["alpha"], pl["beta"]
        ma = max((abs(sum(x * y for x, y in zip(al, a))) for a in cov_a), default=0)
        mb = max((abs(sum(x * y for x, y in zip(be, b))) for b in cov_b), default=0)
        acc_peak = max(acc_peak, ma * mb)
    return len(planes) * 1000 + acc_peak


def _render_awe_sbean(race: str, case_id: str, parent: str, mod_name: str, plan: dict[str, Any]) -> str:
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
    return "\n".join(_hdr(race, case_id, parent)) + f"\nalg {mod_name} {{\n{body}\n}}\n"


def _build_ml261() -> dict[str, Any]:
    cases_out = []
    configs = [
        (
            "ML261-1", "ADVANCED", "Tier 4", FP4_E2M1, 4, 4, 165, 165, 4, 20,
            [1, 4, 16, 64], [1, 4, 16, 64], "sym4",
        ),
        (
            "ML261-2", "ADVANCED", "Tier 4", FP4_E2M1, 4, 5, 140, 175, 4, 24,
            [1, 4, 16, 64], [1, 4, 16, 64, 128], "asym45",
        ),
        (
            "ML261-3", "EXPERT", "Tier 5", FP6_ASYM_GAPPED, 5, 5, 175, 175, 4, 28,
            [1, 4, 16, 64, 128], [1, 4, 16, 64, 128], "sym5",
        ),
    ]
    invalid_case1_sbean = ""
    for c_idx, (cid, diff, tier, alpha, p, q, txa, txb, max_d, max_r, w, v, mode) in enumerate(configs, 1):
        base_planes = _make_awe_outer(w, v)
        if mode == "sym4":
            ref_planes = _make_awe_sym_karatsuba(w)
        elif mode == "asym45":
            ref_planes = _make_awe_asym_4x5(w, v)
        else:
            ref_planes = _make_awe_sym_karatsuba(w)
        base_ca = _build_awe_cover_fast(alpha, w, [pl["alpha"] for pl in base_planes], txa)
        base_cb = _build_awe_cover_fast(alpha, v, [pl["beta"] for pl in base_planes], txb)
        ref_ca = _build_awe_cover_fast(alpha, w, [pl["alpha"] for pl in ref_planes], txa)
        ref_cb = _build_awe_cover_fast(alpha, v, [pl["beta"] for pl in ref_planes], txb)

        base_plan = {"denom": 1, "w": w, "v": v, "planes": base_planes, "cover_a": base_ca, "cover_b": base_cb}
        ref_plan = {"denom": 1, "w": w, "v": v, "planes": ref_planes, "cover_a": ref_ca, "cover_b": ref_cb}
        base_cost = _awe_cost(base_planes, base_ca, base_cb)
        ref_cost = _awe_cost(ref_planes, ref_ca, ref_cb)
        assert ref_cost < base_cost

        base_sb = _render_awe_sbean("ML261", cid, "none", f"ml261_{c_idx}_base", base_plan)
        ref_sb = _render_awe_sbean("ML261", cid, "baseline", f"ml261_{c_idx}_ref", ref_plan)
        if c_idx == 1:
            bad_plan = json.loads(json.dumps(ref_plan))
            bad_plan["planes"][0]["lam"] += 1
            invalid_case1_sbean = _render_awe_sbean("ML261", cid, "baseline", "ml261_1_invalid", bad_plan)

        spec = {
            "alphabet": alpha,
            "limbs_p": p,
            "limbs_q": q,
            "target_x_a": txa,
            "target_x_b": txb,
            "max_denom": max_d,
            "max_rank": max_r,
        }
        cases_out.append({
            "case_id": cid,
            "difficulty": diff,
            "difficulty_tier": tier,
            "baseline_cost": base_cost,
            "reference_cost": ref_cost,
            "spec_data": spec,
            "shape": {"limbs_p": p, "limbs_q": q, "target_x_a": txa, "target_x_b": txb},
            "baseline_sbean": base_sb,
            "reference_sbean": ref_sb,
        })
    return {
        "race_id": "ML261",
        "title": "Multi-limb (4-5 limb) mixed FP4/INT8/INT16 adaptive weight codec with heavy-tailed outliers",
        "family_label": "Adaptive Weight Encoding",
        "checker_family": "AdaptiveWeightEncoding",
        "lean_module": "RaceToZero.Families.AdaptiveWeightEncoding",
        "lean_theorem": "RaceToZero.Families.AdaptiveWeightEncoding.checkAdaptiveWeightEncoding_sound",
        "alg_block": "adaptive_weight_enc",
        "alg_submode": "free_basis_cover",
        "work_unit": "Exact AWE GEMM-plane lexicographic score (r*1000 + acc_peak)",
        "contract_classification": "mathematical_subproblem",
        "executable_scope_note": "Exact 4x4, 4x5, and 5x5 multi-limb free-basis adaptive weight encoding over scaled FP4 E2M1 and gapped FP6 covering heavy-tailed symmetric/asymmetric outlier ranges up to [-175, 175].",
        "scope_disclaimer": "Exact integer rank-1 plane reconstruction, alphabet closure, and peak partial-product score only; excludes offline weight-packing runtime and GPU kernel scheduling.",
        "summary": "Discover low-rank, low-peak 4-limb and 5-limb FP4 E2M1 adaptive weight encodings covering heavy-tailed INT8/INT9 outlier dynamic ranges.",
        "source_benchmark": "Multi-Limb Heavy-Tailed Adaptive Weight Encoding (clean-room frontier extension)",
        "impact_area": "low_precision_pretraining_numerics",
        "domain_key": "adaptive_weight_enc",
        "cases": cases_out,
        "invalid_case1_sbean": invalid_case1_sbean,
    }


# ===========================================================================
# 3. ML262 — HybridRadixCacheEviction
# ===========================================================================

def _make_hybrid_radix_instance(
    num_nodes: int, num_steps: int, cap_hbm: int, cap_dram: int, seed: int
) -> dict[str, Any]:
    """Generate a deep multi-turn agentic prefix-tree + sliding-window + Mamba-state eviction trace."""
    rng = random.Random(seed)
    # Node 0 is empty root (size=0, load=0, requires=[]).
    # Build a branching tree with depth up to 5 + Mamba-state anchor nodes that require
    # both their ancestor chain and a recent sliding-window checkpoint.
    parents: list[int] = [-1] * num_nodes
    depth: list[int] = [0] * num_nodes
    node_size = [0] * num_nodes
    node_load = [0] * num_nodes
    requires: list[list[int]] = [[] for _ in range(num_nodes)]

    for u in range(1, num_nodes):
        if u <= 3:
            p = 0
        elif u <= 10:
            p = rng.randint(1, min(3, u - 1))
        else:
            # Prefer deeper multi-turn branches while keeping fanout rich
            lo_p = max(1, u - 10)
            p = rng.randint(lo_p, u - 1)
        parents[u] = p
        depth[u] = depth[p] + 1
        # Mix lightweight sliding-window blocks (size 2-3) and heavy Mamba-state checkpoints (size 4-5)
        is_mamba = (u % 4 == 0)
        node_size[u] = rng.randint(4, 5) if is_mamba else rng.randint(2, 3)
        node_load[u] = node_size[u] * (3 if is_mamba else 2) + rng.randint(1, 3)

    for u in range(1, num_nodes):
        # Restoring from node u requires u itself (for Mamba/sliding-window state) plus its immediate parent if depth >= 3
        req = [u]
        if depth[u] >= 3 and parents[u] > 0 and (u % 3 == 0):
            req.append(parents[u])
        requires[u] = sorted(set(req))

    # Build path from root for each node
    def _path(u: int) -> list[int]:
        out = []
        cur = u
        while cur > 0:
            out.append(cur)
            cur = parents[cur]
        out.reverse()
        return out

    # Multi-turn agentic request trace with recurring shared branches + hot leaves
    hot_leaves = [u for u in range(num_nodes // 2, num_nodes)]
    requests: list[dict[str, Any]] = []
    for t in range(num_steps):
        if t < len(hot_leaves) // 2:
            tgt = hot_leaves[(t * 3) % len(hot_leaves)]
        else:
            # Bursty revisits + cross-branch switches
            if rng.random() < 0.65:
                tgt = rng.choice(hot_leaves[: max(4, len(hot_leaves) // 2)])
            else:
                tgt = rng.choice(hot_leaves)
        p_nodes = _path(tgt)
        # Restore costs strictly decrease along the prefix path; root 0 = full recompute
        base_recomp = 35 * len(p_nodes) + rng.randint(10, 25)
        valid_restores: list[list[int]] = [[0, base_recomp]]
        for idx, anc in enumerate(p_nodes):
            rem = len(p_nodes) - (idx + 1)
            rc = rem * 28 + (0 if anc == tgt else rng.randint(4, 12))
            valid_restores.append([anc, rc])
        requests.append({
            "target": tgt,
            "valid_restores": valid_restores,
            "produced": p_nodes,
        })

    return {
        "num_nodes": num_nodes,
        "node_size": node_size,
        "node_load_cost": node_load,
        "requires": requires,
        "cap_hbm": cap_hbm,
        "cap_dram": cap_dram,
        "requests": requests,
        "max_cost": 100_000,
    }


def _sim_hybrid_cache_policy(spec: dict[str, Any], mode: str) -> tuple[list[dict[str, Any]], int]:
    """Simulate a valid HybridRadixCacheEviction policy.
    mode='baseline_hbm_lru': myopic HBM-only LRU (stores nothing useful in DRAM, evicts oldest).
    mode='ref_lookahead_tier': lookahead-scored HBM + DRAM two-tier retention and selective promotion.
    """
    node_size = spec["node_size"]
    node_load = spec["node_load_cost"]
    requires = spec["requires"]
    cap_hbm = spec["cap_hbm"]
    cap_dram = spec["cap_dram"]
    reqs = spec["requests"]

    hbm: list[int] = []
    dram: list[int] = []
    last_touch: dict[int, int] = {}
    steps: list[dict[str, Any]] = []
    total_cost = 0

    for t, req in enumerate(reqs):
        h_set = set(hbm)
        d_set = set(dram)
        vr_map = {int(u): int(c) for u, c in req["valid_restores"]}

        # Choose best restore option
        best_choice: tuple[int, int, list[int]] | None = None
        for u, rc in vr_map.items():
            reqs_u = requires[u]
            if any(v not in h_set and v not in d_set for v in reqs_u):
                continue
            prom = sorted(v for v in reqs_u if v not in h_set)
            if mode == "baseline_hbm_lru" and prom:
                # Baseline does not exploit DRAM promotion
                continue
            step_c = rc + sum(node_load[v] for v in prom)
            if best_choice is None or step_c < best_choice[0]:
                best_choice = (step_c, u, prom)
        assert best_choice is not None
        step_c, u_sel, prom_sel = best_choice
        total_cost += step_c

        avail = sorted(h_set | d_set | set(req["produced"]))
        for v in req["produced"]:
            last_touch[v] = t

        # Decide next_hbm and next_dram
        next_hbm: list[int] = []
        next_dram: list[int] = []
        used_h = 0
        used_d = 0
        if mode == "baseline_hbm_lru":
            # Keep most recently touched nodes in HBM, leave DRAM empty
            ranked = sorted(avail, key=lambda v: (-last_touch.get(v, -1), v))
            for v in ranked:
                if used_h + node_size[v] <= cap_hbm:
                    next_hbm.append(v)
                    used_h += node_size[v]
        else:
            # Lookahead score over next 6 steps (deliberately bounded window so full-trace optimal beats it!)
            horizon = min(len(reqs), t + 7)
            scores: dict[int, float] = {}
            for v in avail:
                val = 0.0
                for ft in range(t + 1, horizon):
                    f_req = reqs[ft]
                    for cand_u, cand_c in f_req["valid_restores"]:
                        if v in requires[cand_u]:
                            # Reward saving recompute proportional to inverse distance
                            root_c = f_req["valid_restores"][0][1]
                            saving = max(1, root_c - cand_c)
                            val += saving / ((ft - t) * max(1, len(requires[cand_u])))
                scores[v] = val / max(1, node_size[v])
            ranked = sorted([v for v in avail if scores[v] > 0.0], key=lambda v: (-scores[v], node_size[v], v))
            for v in ranked:
                sz = node_size[v]
                if used_h + sz <= cap_hbm:
                    next_hbm.append(v)
                    used_h += sz
                elif used_d + sz <= cap_dram:
                    next_dram.append(v)
                    used_d += sz

        steps.append({
            "restore": u_sel,
            "promote": prom_sel,
            "hbm": sorted(next_hbm),
            "dram": sorted(next_dram),
        })
        hbm = sorted(next_hbm)
        dram = sorted(next_dram)

    return steps, total_cost


def _render_hybrid_sbean(
    race: str, case_id: str, parent: str, mod_name: str, num_nodes: int, steps: list[dict[str, Any]]
) -> str:
    decl = s4.AlgHybridRadixCacheDecl(
        name="main",
        nodes=num_nodes,
        steps_count=len(steps),
        steps=tuple(
            s4.AlgHybridCacheStep(
                restore=int(st["restore"]),
                promote=tuple(int(x) for x in st["promote"]),
                hbm=tuple(int(x) for x in st["hbm"]),
                dram=tuple(int(x) for x in st["dram"]),
                line=1,
                col=1,
            )
            for st in steps
        ),
        line=1,
        col=1,
    )
    body = "\n".join(s4.format_stream4_decl(decl))
    return "\n".join(_hdr(race, case_id, parent)) + f"\nalg {mod_name} {{\n{body}\n}}\n"


def _build_ml262() -> dict[str, Any]:
    cases_out = []
    configs = [
        ("ML262-1", "ADVANCED", "Tier 4", 28, 28, 14, 24, 26201),
        ("ML262-2", "ADVANCED", "Tier 4", 34, 34, 16, 28, 26202),
        ("ML262-3", "EXPERT", "Tier 5", 40, 40, 18, 32, 26203),
    ]
    invalid_case1_sbean = ""
    for c_idx, (cid, diff, tier, n_nodes, n_steps, ch, cd, seed) in enumerate(configs, 1):
        spec = _make_hybrid_radix_instance(n_nodes, n_steps, ch, cd, seed)
        base_steps, base_cost = _sim_hybrid_cache_policy(spec, "baseline_hbm_lru")
        ref_steps, ref_cost = _sim_hybrid_cache_policy(spec, "ref_lookahead_tier")
        assert ref_cost < base_cost, f"{cid}: ref {ref_cost} >= base {base_cost}"
        spec["max_cost"] = base_cost + 100
        base_sb = _render_hybrid_sbean("ML262", cid, "none", f"ml262_{c_idx}_base", n_nodes, base_steps)
        ref_sb = _render_hybrid_sbean("ML262", cid, "baseline", f"ml262_{c_idx}_ref", n_nodes, ref_steps)
        if c_idx == 1:
            bad_steps = json.loads(json.dumps(ref_steps))
            # Violate HBM/DRAM disjointness or missing required node on step 0: restore from non-cached target node
            bad_steps[0]["restore"] = spec["requests"][0]["target"]
            invalid_case1_sbean = _render_hybrid_sbean("ML262", cid, "baseline", "ml262_1_invalid", n_nodes, bad_steps)
        cases_out.append({
            "case_id": cid,
            "difficulty": diff,
            "difficulty_tier": tier,
            "baseline_cost": base_cost,
            "reference_cost": ref_cost,
            "spec_data": spec,
            "shape": {"num_nodes": n_nodes, "num_steps": n_steps, "cap_hbm": ch, "cap_dram": cd},
            "baseline_sbean": base_sb,
            "reference_sbean": ref_sb,
        })
    return {
        "race_id": "ML262",
        "title": "Deep multi-turn agentic prefix-tree + sliding-window + Mamba-state hybrid KV cache eviction",
        "family_label": "Hybrid Serving & Prefix Caching",
        "checker_family": "HybridRadixCacheEviction",
        "lean_module": "RaceToZero.Families.HybridRadixCacheEviction",
        "lean_theorem": "RaceToZero.Families.HybridRadixCacheEviction.checkHybridRadixCache_sound",
        "alg_block": "hybrid_radix_cache",
        "alg_submode": "hbm_dram_hybrid",
        "work_unit": "Exact recompute + DRAM promotion cost",
        "contract_classification": "scheduling_abstraction",
        "executable_scope_note": "Exact two-tier HBM/DRAM prefix-tree + sliding-window + Mamba-state checkpoint eviction over 28/34/40 nodes and 28/34/40 agentic multi-turn requests.",
        "scope_disclaimer": "Exact discrete cache residency, dependency restoration, and recompute+promotion cost model; excludes asynchronous PCIe overlap and dynamic batch admission.",
        "summary": "Minimize total recompute and DRAM-to-HBM promotion cost across deep multi-turn agentic prefix-tree and hybrid Mamba-state KV cache eviction traces.",
        "source_benchmark": "Hybrid Attention+SSM Agentic Radix-KV Serving Traces (clean-room frontier extension)",
        "impact_area": "hybrid_serving_prefix_caching",
        "domain_key": "hybrid_radix_cache",
        "cases": cases_out,
        "invalid_case1_sbean": invalid_case1_sbean,
    }


# ===========================================================================
# 4. ML263 — AttnFLOPBinPack
# ===========================================================================

def _eval_binpack_cost(spec: dict[str, Any], bin_of: list[int], trunc: list[int]) -> int:
    N = spec["num_docs"]
    B = spec["num_bins"]
    C = spec["bin_cap"]
    lens = spec["doc_lens"]
    used = [0] * B
    qload = [0] * B
    for d in range(N):
        eff = lens[d] - trunc[d]
        b = bin_of[d]
        used[b] += eff
        qload[b] += eff * eff
    quad_sum = sum(qload[b] for b in range(B) if used[b] > 0)
    pad_sum = sum(C - used[b] for b in range(B) if used[b] > 0)
    active = sum(1 for b in range(B) if used[b] > 0)
    return (
        spec["alpha"] * quad_sum
        + spec["beta"] * pad_sum
        + spec["gamma"] * sum(trunc)
        + spec["bin_penalty"] * active
    )


def _solve_binpack_next_fit(spec: dict[str, Any]) -> tuple[list[int], list[int], int]:
    """Simple zero-truncation Next-Fit sequential baseline."""
    N = spec["num_docs"]
    C = spec["bin_cap"]
    mq = spec["max_bin_quad_load"]
    lens = spec["doc_lens"]
    trunc = [0] * N
    bin_of = [0] * N
    cur_bin = 0
    used = 0
    qload = 0
    for d in range(N):
        L = lens[d]
        if used > 0 and (used + L > C or (mq > 0 and qload + L * L > mq)):
            cur_bin += 1
            used = 0
            qload = 0
        bin_of[d] = cur_bin
        used += L
        qload += L * L
    return bin_of, trunc, _eval_binpack_cost(spec, bin_of, trunc)


def _solve_binpack_bfd_trunc(spec: dict[str, Any]) -> tuple[list[int], list[int], int]:
    """Best-Fit-Decreasing with greedy local quadratic-aware truncation (leaves global packing headroom)."""
    N = spec["num_docs"]
    B = spec["num_bins"]
    C = spec["bin_cap"]
    mq = spec["max_bin_quad_load"]
    lens = spec["doc_lens"]
    mtrunc = spec["max_trunc"]
    alpha = spec["alpha"]
    gamma = spec["gamma"]

    # Choose initial per-doc truncation where marginal quadratic saving > gamma
    trunc = [0] * N
    for d in range(N):
        L = lens[d]
        t_sel = 0
        for t in range(1, mtrunc[d] + 1):
            eff_prev = L - (t - 1)
            eff_new = L - t
            if alpha * (eff_prev * eff_prev - eff_new * eff_new) > gamma:
                t_sel = t
            else:
                break
        trunc[d] = t_sel

    order = sorted(range(N), key=lambda d: (-(lens[d] - trunc[d]), d))
    used = [0] * B
    qload = [0] * B
    bin_of = [0] * N
    num_open = 0

    for d in order:
        eff = lens[d] - trunc[d]
        best_b = -1
        best_rem = 10**9
        for b in range(num_open):
            if used[b] + eff <= C and (mq == 0 or qload[b] + eff * eff <= mq):
                rem = C - (used[b] + eff)
                if rem < best_rem:
                    best_rem = rem
                    best_b = b
        if best_b < 0:
            best_b = num_open
            num_open += 1
        bin_of[d] = best_b
        used[best_b] += eff
        qload[best_b] += eff * eff

    return bin_of, trunc, _eval_binpack_cost(spec, bin_of, trunc)


def _render_binpack_sbean(
    race: str, case_id: str, parent: str, mod_name: str, docs: int, bins: int, bin_of: list[int], trunc: list[int]
) -> str:
    decl = s4.AlgAttnFlopBinPackDecl(
        name="main",
        docs=docs,
        bins=bins,
        bin_of=tuple(bin_of),
        trunc=tuple(trunc),
        line=1,
        col=1,
    )
    body = "\n".join(s4.format_stream4_decl(decl))
    return "\n".join(_hdr(race, case_id, parent)) + f"\nalg {mod_name} {{\n{body}\n}}\n"


def _build_ml263() -> dict[str, Any]:
    cases_out = []
    configs = [
        ("ML263-1", "ADVANCED", "Tier 4", 40, 64, 2200, 1, 20, 28, 220, 26301),
        ("ML263-2", "ADVANCED", "Tier 4", 52, 72, 2700, 1, 22, 32, 260, 26302),
        ("ML263-3", "EXPERT", "Tier 5", 64, 80, 3300, 1, 24, 36, 300, 26303),
    ]
    invalid_case1_sbean = ""
    for c_idx, (cid, diff, tier, N, C, mq, alpha, beta, gamma, bpen, seed) in enumerate(configs, 1):
        rng = random.Random(seed)
        doc_lens: list[int] = []
        max_trunc: list[int] = []
        for i in range(N):
            # Heavy-tailed multimodal mix: ~25% long video/image, ~35% medium code, ~40% short text
            r = i % 10
            if r in (0, 1):
                L = rng.randint(int(C * 0.50), int(math.isqrt(mq)) - 2)
                mt = rng.randint(4, min(10, L // 4))
            elif r in (2, 3, 4, 5):
                L = rng.randint(int(C * 0.25), int(C * 0.45))
                mt = rng.randint(2, min(6, L // 4))
            else:
                L = rng.randint(6, int(C * 0.22))
                mt = rng.randint(1, min(3, L // 3))
            doc_lens.append(L)
            max_trunc.append(mt)
        pairs = list(zip(doc_lens, max_trunc))
        rng.shuffle(pairs)
        doc_lens = [p[0] for p in pairs]
        max_trunc = [p[1] for p in pairs]
        spec = {
            "num_docs": N,
            "num_bins": N,
            "bin_cap": C,
            "doc_lens": doc_lens,
            "max_trunc": max_trunc,
            "max_bin_quad_load": mq,
            "alpha": alpha,
            "beta": beta,
            "gamma": gamma,
            "bin_penalty": bpen,
            "max_cost": 1_000_000,
        }
        b_bo, b_tr, base_cost = _solve_binpack_next_fit(spec)
        r_bo, r_tr, ref_cost = _solve_binpack_bfd_trunc(spec)
        assert ref_cost < base_cost, f"{cid}: ref {ref_cost} >= base {base_cost}"
        spec["max_cost"] = base_cost + 500
        base_sb = _render_binpack_sbean("ML263", cid, "none", f"ml263_{c_idx}_base", N, N, b_bo, b_tr)
        ref_sb = _render_binpack_sbean("ML263", cid, "baseline", f"ml263_{c_idx}_ref", N, N, r_bo, r_tr)
        if c_idx == 1:
            bad_tr = list(r_tr)
            bad_tr[0] = max_trunc[0] + 1
            invalid_case1_sbean = _render_binpack_sbean("ML263", cid, "baseline", "ml263_1_invalid", N, N, r_bo, bad_tr)
        cases_out.append({
            "case_id": cid,
            "difficulty": diff,
            "difficulty_tier": tier,
            "baseline_cost": base_cost,
            "reference_cost": ref_cost,
            "spec_data": spec,
            "shape": {"num_docs": N, "bin_cap": C, "max_bin_quad_load": mq},
            "baseline_sbean": base_sb,
            "reference_sbean": ref_sb,
        })
    return {
        "race_id": "ML263",
        "title": "Heavy-tailed multimodal variable-length sequence FLOP bin-packing across microbatch slots",
        "family_label": "Pretraining Data Packing",
        "checker_family": "AttnFLOPBinPack",
        "lean_module": "RaceToZero.Families.AttnFLOPBinPack",
        "lean_theorem": "RaceToZero.Families.AttnFLOPBinPack.checkAttnFLOPBinPack_sound",
        "alg_block": "attn_flop_binpack",
        "alg_submode": "quad_trunc_pack",
        "work_unit": "Exact weighted quadratic attention FLOP + pad + trunc cost",
        "contract_classification": "mathematical_subproblem",
        "executable_scope_note": "Exact document-boundary-aware quadratic attention FLOP bin-packing with bounded truncation and per-bin quadratic load ceilings over 40/52/64 heavy-tailed multimodal sequences.",
        "scope_disclaimer": "Exact discrete quadratic attention FLOP, padding, truncation, and bin-count cost accounting only; excludes dataloader IO and cross-rank DP all-reduce skew.",
        "summary": "Jointly assign heavy-tailed multimodal sequences to microbatch bins and select bounded truncations to minimize exact quadratic attention FLOP, padding, and bin overhead.",
        "source_benchmark": "Multimodal Heavy-Tailed Sequence Packing with Quadratic FLOP Ceilings (clean-room frontier extension)",
        "impact_area": "pretraining_data_packing",
        "domain_key": "attn_flop_binpack",
        "cases": cases_out,
        "invalid_case1_sbean": invalid_case1_sbean,
    }


# ===========================================================================
# 5. ML264 — PrefixTreeBatchSchedule
# ===========================================================================

def _make_prefix_tree_instance(
    num_rollouts: int, num_prefixes: int, num_groups: int, max_bt: int, max_cm: int, seed: int
) -> dict[str, Any]:
    rng = random.Random(seed)
    # Uneven depth & branch sharing: prefix sizes 3..7, recompute cost 80..240
    p_size = [rng.randint(3, 6) for _ in range(num_prefixes)]
    p_recomp = [p_size[p] * rng.randint(24, 38) for p in range(num_prefixes)]

    # Assign each group a primary prefix (some groups mix 2 sibling prefixes to create genuine coupling!)
    group_prefixes: list[int] = [g % num_prefixes for g in range(num_groups)]
    rng.shuffle(group_prefixes)

    # Distribute rollouts across groups (every group gets at least 1 rollout, up to 3)
    group_members: list[list[int]] = [[g] for g in range(num_groups)]
    for r_id in range(num_groups, num_rollouts):
        # Prefer groups with < 3 members
        cands = [g for g in range(num_groups) if len(group_members[g]) < 3]
        g = rng.choice(cands)
        group_members[g].append(r_id)

    rollouts: list[dict[str, Any]] = [{} for _ in range(num_rollouts)]
    for g, members in enumerate(group_members):
        base_p = group_prefixes[g]
        alt_p = (base_p + 1) % num_prefixes
        # Keep group total tokens comfortably below max_bt (<= 48% of max_bt)
        per_cap = max(14, (max_bt // 2) // max(1, len(members)))
        for idx, r_id in enumerate(members):
            # 20% of multi-member groups share an adjacent sibling prefix -> creates cross-prefix cache tension!
            pid = alt_p if (idx == len(members) - 1 and len(members) >= 2 and g % 5 == 0) else base_p
            p_len = p_size[pid] * 2
            suf_len = rng.randint(4, max(5, min(14, per_cap - p_len)))
            tot_len = p_len + suf_len
            suf_cost = suf_len * suf_len + p_len * suf_len
            rollouts[r_id] = {
                "prefix_id": pid,
                "group_id": g,
                "total_len": tot_len,
                "suffix_len": suf_len,
                "suffix_cost": suf_cost,
            }

    return {
        "num_rollouts": num_rollouts,
        "num_prefixes": num_prefixes,
        "num_groups": num_groups,
        "max_batch_tokens": max_bt,
        "max_cache_mem": max_cm,
        "prefix_size": p_size,
        "prefix_recompute_cost": p_recomp,
        "rollouts": rollouts,
        "max_cost": 1_000_000,
    }


def _pack_prefix_batches(spec: dict[str, Any], cluster_by_prefix: bool) -> tuple[list[dict[str, Any]], int]:
    R = spec["num_rollouts"]
    G = spec["num_groups"]
    max_bt = spec["max_batch_tokens"]
    max_cm = spec["max_cache_mem"]
    p_size = spec["prefix_size"]
    p_recomp = spec["prefix_recompute_cost"]
    rollouts = spec["rollouts"]

    groups: list[list[int]] = [[] for _ in range(G)]
    for s in range(R):
        groups[rollouts[s]["group_id"]].append(s)

    g_order = list(range(G))
    if cluster_by_prefix:
        # Sort groups by primary prefix_id so shared-prefix groups land adjacent
        g_order.sort(key=lambda g: (rollouts[groups[g][0]]["prefix_id"], -sum(rollouts[s]["total_len"] for s in groups[g]), g))

    # Pack groups into micro-batches respecting max_batch_tokens and max_cache_mem
    raw_batches: list[list[int]] = []
    cur_r: list[int] = []
    cur_tok = 0
    cur_p: set[int] = set()

    for g in g_order:
        ms = groups[g]
        g_tok = sum(rollouts[s]["total_len"] for s in ms)
        g_p = {rollouts[s]["prefix_id"] for s in ms}
        new_p = cur_p | g_p
        if cur_r and (cur_tok + g_tok > max_bt or sum(p_size[p] for p in new_p) > max_cm):
            raw_batches.append(cur_r)
            cur_r = list(ms)
            cur_tok = g_tok
            cur_p = set(g_p)
        else:
            cur_r.extend(ms)
            cur_tok += g_tok
            cur_p = new_p
    if cur_r:
        raw_batches.append(cur_r)

    # Determine retain sets after each batch
    batches: list[dict[str, Any]] = []
    prev_cache: list[int] = []
    total_cost = 0
    for bi, rs in enumerate(raw_batches):
        needed: list[int] = []
        for s in rs:
            pid = rollouts[s]["prefix_id"]
            if pid not in needed:
                needed.append(pid)
        live = list(prev_cache)
        for p in needed:
            if p not in live:
                live.append(p)
        # If adding needed exceeds max_cm (shouldn't happen if prev_cache was sized properly)
        assert sum(p_size[p] for p in live) <= max_cm
        suf_c = sum(rollouts[s]["suffix_cost"] for s in rs)
        rec_c = sum(p_recomp[p] for p in needed if p not in prev_cache)
        total_cost += suf_c + rec_c

        retain: list[int] = []
        if cluster_by_prefix and bi + 1 < len(raw_batches):
            nxt_needed = {rollouts[s]["prefix_id"] for s in raw_batches[bi + 1]}
            nxt_mem = sum(p_size[p] for p in nxt_needed)
            # Retain prefixes in live that are needed by the next batch (and fit with next batch!)
            # Actually if p is ALREADY in nxt_needed, retaining p uses NO extra memory beyond nxt_mem!
            # Keep any p in live & nxt_needed first (zero extra mem in next batch), then high-value future prefixes if space permits
            rem_cap = max_cm - nxt_mem
            for p in sorted(live, key=lambda x: (-p_recomp[x], x)):
                if p in nxt_needed:
                    retain.append(p)
                elif p_size[p] <= rem_cap:
                    # Only retain if used in bi+2
                    if bi + 2 < len(raw_batches) and p in {rollouts[s]["prefix_id"] for s in raw_batches[bi + 2]}:
                        retain.append(p)
                        rem_cap -= p_size[p]
        batches.append({"rollouts": rs, "retain": sorted(set(retain))})
        prev_cache = sorted(set(retain))

    return batches, total_cost


def _render_prefix_sbean(
    race: str, case_id: str, parent: str, mod_name: str, R: int, P: int, batches: list[dict[str, Any]]
) -> str:
    decl = s4.AlgPrefixTreeBatchDecl(
        name="main",
        rollouts=R,
        prefixes=P,
        batches=tuple(
            s4.AlgPrefixBatchStep(
                rollouts=tuple(int(x) for x in b["rollouts"]),
                retain=tuple(int(x) for x in b["retain"]),
                line=1,
                col=1,
            )
            for b in batches
        ),
        line=1,
        col=1,
    )
    body = "\n".join(s4.format_stream4_decl(decl))
    return "\n".join(_hdr(race, case_id, parent)) + f"\nalg {mod_name} {{\n{body}\n}}\n"


def _build_ml264() -> dict[str, Any]:
    cases_out = []
    configs = [
        ("ML264-1", "ADVANCED", "Tier 4", 42, 12, 20, 84, 18, 26401),
        ("ML264-2", "ADVANCED", "Tier 4", 54, 15, 26, 96, 21, 26402),
        ("ML264-3", "EXPERT", "Tier 5", 68, 18, 32, 112, 24, 26403),
    ]
    invalid_case1_sbean = ""
    for c_idx, (cid, diff, tier, R, P, G, max_bt, max_cm, seed) in enumerate(configs, 1):
        spec = _make_prefix_tree_instance(R, P, G, max_bt, max_cm, seed)
        base_b, base_cost = _pack_prefix_batches(spec, cluster_by_prefix=False)
        ref_b, ref_cost = _pack_prefix_batches(spec, cluster_by_prefix=True)
        assert ref_cost < base_cost, f"{cid}: ref {ref_cost} >= base {base_cost}"
        spec["max_cost"] = base_cost + 500
        base_sb = _render_prefix_sbean("ML264", cid, "none", f"ml264_{c_idx}_base", R, P, base_b)
        ref_sb = _render_prefix_sbean("ML264", cid, "baseline", f"ml264_{c_idx}_ref", R, P, ref_b)
        if c_idx == 1:
            bad_b = json.loads(json.dumps(ref_b))
            # Drop the last rollout from the last batch -> partition check fails in Lean!
            if len(bad_b[-1]["rollouts"]) > 1:
                bad_b[-1]["rollouts"].pop()
            else:
                bad_b.pop()
            invalid_case1_sbean = _render_prefix_sbean("ML264", cid, "baseline", "ml264_1_invalid", R, P, bad_b)
        cases_out.append({
            "case_id": cid,
            "difficulty": diff,
            "difficulty_tier": tier,
            "baseline_cost": base_cost,
            "reference_cost": ref_cost,
            "spec_data": spec,
            "shape": {"num_rollouts": R, "num_prefixes": P, "num_groups": G, "max_batch_tokens": max_bt},
            "baseline_sbean": base_sb,
            "reference_sbean": ref_sb,
        })
    return {
        "race_id": "ML264",
        "title": "Deep branching agentic RLVR rollout tree batch scheduling with uneven depth and branch sharing",
        "family_label": "Post-Training & RLVR Scheduling",
        "checker_family": "PrefixTreeBatchSchedule",
        "lean_module": "RaceToZero.Families.PrefixTreeBatchSchedule",
        "lean_theorem": "RaceToZero.Families.PrefixTreeBatchSchedule.checkPrefixTreeBatch_sound",
        "alg_block": "prefix_tree_batch",
        "alg_submode": "rlvr_prefix_dbc",
        "work_unit": "Exact quadratic suffix-attention + prefix recompute cost",
        "contract_classification": "scheduling_abstraction",
        "executable_scope_note": "Exact atomic semantic-group micro-batch partitioning and dynamic prefix block caching over 42/54/68 agentic RLVR rollouts, 12/15/18 uneven-depth shared prefixes, and 20/26/32 groups.",
        "scope_disclaimer": "Exact discrete group-atomicity, token-budget, cache-memory, and prefix-recompute cost model; excludes asynchronous rollout generation latency and distributed KV transfer overlap.",
        "summary": "Order and batch agentic RLVR rollouts while preserving semantic group atomicity and dynamic prefix retention to minimize total suffix-attention and prefix-recompute cost.",
        "source_benchmark": "Deep Branching Agentic RLVR / GRPO Rollout Scheduling (clean-room frontier extension)",
        "impact_area": "post_training_rlvr_scheduling",
        "domain_key": "prefix_tree_batch",
        "cases": cases_out,
        "invalid_case1_sbean": invalid_case1_sbean,
    }


# ===========================================================================
# 6. ML265 — GraphElimination (Jacobian AD DAGs, strictly larger/distinct than ML111 v2)
# ===========================================================================

def _make_hybrid_ad_dag(stages: list[str], n_in: int, n_out: int, seed: int) -> dict[str, Any]:
    """Build a sparse dual-pathway Transformer+SSM+Gated-Skip AD Jacobian DAG (distinct from ML111 v2)."""
    rng = random.Random(seed)
    edges: dict[tuple[int, int], int] = {}

    def w() -> int:
        return rng.choice([-3, -2, -1, 1, 2, 3])

    def add_e(u: int, v: int) -> None:
        assert u < v
        if (u, v) not in edges:
            edges[(u, v)] = w()

    inputs = list(range(n_in))
    nxt = n_in
    inters: list[int] = []

    # Dual-pathway stem: 3 hub nodes (token stream, recurrent state stream, gate stream)
    s0, s1, s2 = nxt, nxt + 1, nxt + 2
    nxt += 3
    inters.extend([s0, s1, s2])
    for i in inputs:
        add_e(i, s0 if i < 2 else (s1 if i < 4 else s2))
    add_e(inputs[0], s1)
    add_e(inputs[-1], s0)
    stream = [s0, s1, s2]
    long_skip = s0

    for st in stages:
        if st == "ssm_gate":  # 5 intermediates: proj, scan_a, scan_b, gate, mix
            p, sa, sb, gt, mx = range(nxt, nxt + 5)
            nxt += 5
            inters.extend([p, sa, sb, gt, mx])
            add_e(stream[0], p)
            add_e(stream[1], sa)
            add_e(p, sa)
            add_e(p, sb)
            add_e(stream[2], gt)
            add_e(sa, sb)
            add_e(sb, mx)
            add_e(gt, mx)
            add_e(long_skip, mx)
            long_skip = mx
            stream = [mx, sb, gt]
        elif st == "gqa_res":  # 6 intermediates: ln, qv, kv, sc0, sc1, out
            ln, qv, kv, sc0, sc1, out = range(nxt, nxt + 6)
            nxt += 6
            inters.extend([ln, qv, kv, sc0, sc1, out])
            add_e(stream[0], ln)
            add_e(stream[2], ln)
            add_e(ln, qv)
            add_e(ln, kv)
            add_e(stream[1], kv)
            add_e(qv, sc0)
            add_e(kv, sc0)
            add_e(qv, sc1)
            add_e(kv, sc1)
            add_e(sc0, out)
            add_e(sc1, out)
            add_e(stream[0], out)
            stream = [out, kv, ln]
        elif st == "moe_ffn":  # 5 intermediates: router, ex0, ex1, ex2, merge
            rt, e0, e1, e2, mg = range(nxt, nxt + 5)
            nxt += 5
            inters.extend([rt, e0, e1, e2, mg])
            add_e(stream[0], rt)
            add_e(rt, e0)
            add_e(rt, e1)
            add_e(rt, e2)
            add_e(stream[1], e1)
            add_e(stream[2], e2)
            add_e(e0, mg)
            add_e(e1, mg)
            add_e(e2, mg)
            long_skip = mg
            stream = [mg, rt, e0]
        elif st == "rms_head":  # 3 intermediates: var, inv, y
            vr, iv, y = range(nxt, nxt + 3)
            nxt += 3
            inters.extend([vr, iv, y])
            add_e(stream[0], vr)
            add_e(stream[1], vr)
            add_e(vr, iv)
            add_e(iv, y)
            add_e(long_skip, y)
            stream = [y, iv, stream[2]]
        else:
            raise ValueError(st)

    outputs = list(range(nxt, nxt + n_out))
    nxt += n_out
    for idx, o in enumerate(outputs):
        add_e(stream[0], o)
        add_e(stream[1 + (idx % 2)], o)

    return {
        "mode": "jacobian",
        "num_nodes": nxt,
        "inputs": inputs,
        "outputs": outputs,
        "intermediates": inters,
        "edges": [[u, v, wt] for (u, v), wt in sorted(edges.items())],
    }


def _sim_jac_elim(edges: list[list[int]], order: list[int]) -> int:
    adj = [(int(e[0]), int(e[1]), int(e[2])) for e in edges]
    total = 0
    for v in order:
        in_e = [e for e in adj if e[1] == v]
        out_e = [e for e in adj if e[0] == v]
        base = [e for e in adj if e[0] != v and e[1] != v]
        total += len(in_e) * len(out_e)
        by_pair: dict[tuple[int, int], int] = {(e[0], e[1]): e[2] for e in base}
        for ei in in_e:
            for eo in out_e:
                k = (ei[0], eo[1])
                by_pair[k] = by_pair.get(k, 0) + ei[2] * eo[2]
        adj = [(u, t, w) for (u, t), w in by_pair.items()]
    return total


def _min_markowitz_order(edges: list[list[int]], inters: list[int]) -> list[int]:
    adj = {(int(e[0]), int(e[1])): int(e[2]) for e in edges}
    rem = list(inters)
    order: list[int] = []
    while rem:
        best_v = rem[0]
        best_m = 10**18
        for v in rem:
            ind = sum(1 for (u, t) in adj if t == v)
            outd = sum(1 for (u, t) in adj if u == v)
            m = ind * outd
            if m < best_m or (m == best_m and v < best_v):
                best_m = m
                best_v = v
        order.append(best_v)
        rem.remove(best_v)
        in_e = [(u, w) for (u, t), w in adj.items() if t == best_v]
        out_e = [(t, w) for (u, t), w in adj.items() if u == best_v]
        adj = {k: w for k, w in adj.items() if k[0] != best_v and k[1] != best_v}
        for u, w1 in in_e:
            for t, w2 in out_e:
                adj[(u, t)] = adj.get((u, t), 0) + w1 * w2
    return order


def _render_graph_elim_sbean(race: str, case_id: str, parent: str, mod_name: str, order: list[int]) -> str:
    lines = _hdr(race, case_id, parent)
    lines.append(f"alg {mod_name} {{")
    lines.append("  graph_elim main(mode: jacobian) {")
    lines.append(f"    order [{', '.join(str(v) for v in order)}];")
    lines.append("  }")
    lines.append("}")
    return "\n".join(lines) + "\n"


def _build_ml265() -> dict[str, Any]:
    cases_out = []
    configs = [
        # 3 + 5+6+5+5+6+5+3 = 38 intermediates -> 48 nodes
        ("ML265-1", "ADVANCED", "Tier 4", ["ssm_gate", "gqa_res", "moe_ffn", "ssm_gate", "gqa_res", "moe_ffn", "rms_head"], 5, 5, 26501),
        # 3 + 3*(5+6+5) + 3 = 54 intermediates -> 64 nodes
        ("ML265-2", "ADVANCED", "Tier 4", ["ssm_gate", "gqa_res", "moe_ffn", "ssm_gate", "gqa_res", "moe_ffn", "ssm_gate", "gqa_res", "moe_ffn", "rms_head"], 5, 5, 26502),
        # 3 + 4*(5+6+5) + 3 = 70 intermediates -> 80 nodes (strictly > ML111-v2-3's 64 intermediates / 72 nodes!)
        ("ML265-3", "EXPERT", "Tier 5", ["ssm_gate", "gqa_res", "moe_ffn", "ssm_gate", "gqa_res", "moe_ffn", "ssm_gate", "gqa_res", "moe_ffn", "ssm_gate", "gqa_res", "moe_ffn", "rms_head"], 5, 5, 26503),
    ]
    invalid_case1_sbean = ""
    for c_idx, (cid, diff, tier, stages, ni, no, seed) in enumerate(configs, 1):
        spec = _make_hybrid_ad_dag(stages, ni, no, seed)
        inters = spec["intermediates"]
        edges = spec["edges"]
        fwd_cost = _sim_jac_elim(edges, list(inters))
        rev_cost = _sim_jac_elim(edges, list(reversed(inters)))
        if fwd_cost <= rev_cost:
            base_order, base_cost = list(inters), fwd_cost
        else:
            base_order, base_cost = list(reversed(inters)), rev_cost
        ref_order = _min_markowitz_order(edges, inters)
        ref_cost = _sim_jac_elim(edges, ref_order)
        assert ref_cost < base_cost, f"{cid}: ref {ref_cost} >= base {base_cost}"

        base_sb = _render_graph_elim_sbean("ML265", cid, "none", f"ml265_{c_idx}_base", base_order)
        ref_sb = _render_graph_elim_sbean("ML265", cid, "baseline", f"ml265_{c_idx}_ref", ref_order)
        if c_idx == 1:
            # Distinct vertices of exact length len(inters), but replaces last intermediate with input 0 -> passes parser, rejected by Lean!
            bad_order = [0] + ref_order[:-1]
            invalid_case1_sbean = _render_graph_elim_sbean("ML265", cid, "baseline", "ml265_1_invalid", bad_order)
        cases_out.append({
            "case_id": cid,
            "difficulty": diff,
            "difficulty_tier": tier,
            "baseline_cost": base_cost,
            "reference_cost": ref_cost,
            "spec_data": spec,
            "shape": {"num_nodes": spec["num_nodes"], "num_intermediates": len(inters), "num_edges": len(edges)},
            "baseline_sbean": base_sb,
            "reference_sbean": ref_sb,
        })
    return {
        "race_id": "ML265",
        "title": "Large sparse reverse/mixed-mode AD Jacobian-accumulation vertex elimination DAGs (N=38, 54, 70)",
        "family_label": "Transformer Training & AD",
        "checker_family": "GraphElimination",
        "lean_module": "RaceToZero.Families.GraphElimination",
        "lean_theorem": "RaceToZero.Families.GraphElimination.checkJacobianElim_sound",
        "alg_block": "graph_elim",
        "alg_submode": "jacobian",
        "work_unit": "Structural Markowitz multiplications",
        "contract_classification": "complete_problem",
        "executable_scope_note": "Exact mixed-mode AD vertex-elimination Jacobian accumulation over large sparse dual-pathway Transformer+SSM+MoE DAGs with 38/54/70 intermediates (48/64/80 total nodes).",
        "scope_disclaimer": "Exact structural Markowitz multiplication count on weighted scalar computational DAGs; excludes tensor shape broadcasting, checkpointing memory, and kernel launch overhead.",
        "summary": "Find minimal-multiplication vertex elimination orderings for large sparse hybrid Transformer+SSM+MoE AD Jacobian DAGs beyond subset-DP scale.",
        "source_benchmark": "Large-Scale Hybrid SSM-Transformer AD Jacobian Accumulation (clean-room frontier extension)",
        "impact_area": "automatic_differentiation_jacobian",
        "domain_key": "graph_elim_jacobian",
        "cases": cases_out,
        "invalid_case1_sbean": invalid_case1_sbean,
    }


# ===========================================================================
# 7. ML266 — ExactLinearCode (High-rate GF(2) XOR circuits: 20->14, 24->16, 32->20)
# ===========================================================================

def _gen_frontier_gf2_matrix(kind: str, n_in: int, n_out: int, seed: int) -> list[int]:
    rng = random.Random(seed)
    rows: list[int] = []
    if kind == "rm_syndrome_20x14":
        # Structured Reed-Muller + quasi-cyclic parity checks over 20 inputs
        base_blocks = [
            0b10110110110110110110 & ((1 << n_in) - 1),
            0b11001100110011001100 & ((1 << n_in) - 1),
            0b11110000111100001111 & ((1 << n_in) - 1),
            0b10101100101011001010 & ((1 << n_in) - 1),
        ]
        for r_i in range(n_out):
            shift = (r_i * 3) % n_in
            b = base_blocks[r_i % len(base_blocks)]
            rot = ((b << shift) | (b >> (n_in - shift))) & ((1 << n_in) - 1)
            # Combine with sparse structured overlap
            extra = (1 << (r_i % n_in)) | (1 << ((r_i * 5 + 1) % n_in)) | (1 << ((r_i * 7 + 3) % n_in))
            mask = rot ^ extra
            if mask.bit_count() < 5:
                mask |= 0b11111
            while mask in rows:
                mask ^= 1 << rng.randrange(n_in)
            rows.append(mask)
    elif kind == "golay_bch_24x16":
        # Extended Golay / BCH-inspired high-rate cyclic syndrome rows over 24 inputs
        gen_poly = 0b101011100011  # weight 7 Golay generator polynomial
        for r_i in range(n_out):
            sh = (r_i * 2) % n_in
            mask = ((gen_poly << sh) | (gen_poly >> (n_in - sh))) & ((1 << n_in) - 1)
            # Add correlated Reed-Muller cross-parity mask
            if r_i % 2 == 1:
                sh2 = (r_i * 5 + 3) % n_in
                mask ^= ((gen_poly << sh2) | (gen_poly >> (n_in - sh2))) & ((1 << n_in) - 1)
            if mask.bit_count() < 6:
                mask |= 0b1010111
            while mask in rows:
                mask ^= 1 << rng.randrange(n_in)
            rows.append(mask)
    else:  # rm_dual_32x20
        # 32-bit Reed-Muller RM(2,5) + dual-parity activation-compression matrix (20 rows of 32 bits)
        # RM(1,5) basis rows (5 affine hyperplanes) + pairwise products (degree-2) + parity mixes
        basis5 = []
        for bit in range(5):
            m = 0
            for x in range(32):
                if (x >> bit) & 1:
                    m |= 1 << x
            basis5.append(m)
        # Degree-2 products & structured XOR combinations
        cands: list[int] = []
        for i in range(5):
            for j in range(i + 1, 5):
                cands.append((basis5[i] & basis5[j]) ^ basis5[(i + j) % 5])
        for i in range(5):
            cands.append(basis5[i] ^ (basis5[(i + 1) % 5] & basis5[(i + 2) % 5]))
        for i in range(5):
            sh = (i * 5 + 3) % 32
            b = cands[i]
            rot = ((b << sh) | (b >> (32 - sh))) & ((1 << 32) - 1)
            cands.append(rot ^ basis5[(i + 2) % 5])
        for m in cands:
            if m.bit_count() >= 6 and m not in rows:
                rows.append(m)
            if len(rows) == n_out:
                break
        while len(rows) < n_out:
            m = rng.randint(1, (1 << n_in) - 1)
            if m.bit_count() >= 6 and m not in rows:
                rows.append(m)
    return rows


def _naive_xor_circuit(n_in: int, target_masks: list[int]) -> tuple[list[tuple[int, int]], list[int]]:
    gates: list[tuple[int, int]] = []
    out_wires: list[int] = []
    for m in target_masks:
        bits = [i for i in range(n_in) if (m >> i) & 1]
        assert bits
        cur = bits[0]
        for b in bits[1:]:
            gates.append((cur, b))
            cur = n_in + len(gates) - 1
        out_wires.append(cur)
    return gates, out_wires


def _paar_xor_circuit(n_in: int, target_masks: list[int]) -> tuple[list[tuple[int, int]], list[int]]:
    """Paar greedy pairwise-CSE algorithm over GF(2) (classic suboptimal baseline for Boyar-Peralta/SAT headroom)."""
    cur_rows = list(target_masks)
    gates: list[tuple[int, int]] = []
    num_vars = n_in

    while True:
        pair_counts: dict[tuple[int, int], int] = {}
        for row in cur_rows:
            bits = [i for i in range(num_vars) if (row >> i) & 1]
            if len(bits) < 2:
                continue
            for idx_a in range(len(bits)):
                a = bits[idx_a]
                for idx_b in range(idx_a + 1, len(bits)):
                    b = bits[idx_b]
                    pair_counts[(a, b)] = pair_counts.get((a, b), 0) + 1
        if not pair_counts:
            break
        best_pair, best_cnt = max(pair_counts.items(), key=lambda kv: (kv[1], -kv[0][0], -kv[0][1]))
        if best_cnt < 2:
            break
        a, b = best_pair
        new_var = num_vars
        gates.append((a, b))
        num_vars += 1
        ab_mask = (1 << a) | (1 << b)
        for ri in range(len(cur_rows)):
            if (cur_rows[ri] & ab_mask) == ab_mask:
                cur_rows[ri] = (cur_rows[ri] ^ ab_mask) | (1 << new_var)

    out_wires: list[int] = []
    for row in cur_rows:
        bits = [i for i in range(num_vars) if (row >> i) & 1]
        assert bits
        cur = bits[0]
        for b in bits[1:]:
            gates.append((cur, b))
            cur = num_vars
            num_vars += 1
        out_wires.append(cur)
    return gates, out_wires


def _render_linear_code_sbean(
    race: str, case_id: str, parent: str, mod_name: str,
    n_in: int, n_out: int, gates: list[tuple[int, int]], out_wires: list[int]
) -> str:
    lines = _hdr(race, case_id, parent)
    lines.append(f"alg {mod_name} {{")
    lines.append(f"  linear_code main(inputs: {n_in}, outputs: {n_out}) {{")
    for a, b in gates:
        lines.append(f"    xor({a}, {b});")
    lines.append(f"    outputs [{', '.join(str(w) for w in out_wires)}];")
    lines.append("  }")
    lines.append("}")
    return "\n".join(lines) + "\n"


def _build_ml266() -> dict[str, Any]:
    cases_out = []
    configs = [
        ("ML266-1", "ADVANCED", "Tier 4", "rm_syndrome_20x14", 20, 14, 26601),
        ("ML266-2", "ADVANCED", "Tier 4", "golay_bch_24x16", 24, 16, 26602),
        ("ML266-3", "EXPERT", "Tier 5", "rm_dual_32x20", 32, 20, 26603),
    ]
    invalid_case1_sbean = ""
    for c_idx, (cid, diff, tier, kind, n_in, n_out, seed) in enumerate(configs, 1):
        target_masks = _gen_frontier_gf2_matrix(kind, n_in, n_out, seed)
        bg, bo = _naive_xor_circuit(n_in, target_masks)
        rg, ro = _paar_xor_circuit(n_in, target_masks)
        assert len(rg) < len(bg), f"{cid}: Paar {len(rg)} >= naive {len(bg)}"
        max_gates = len(bg) + 16
        spec = {
            "num_inputs": n_in,
            "num_outputs": n_out,
            "target_masks": target_masks,
            "max_gates": max_gates,
        }
        base_sb = _render_linear_code_sbean("ML266", cid, "none", f"ml266_{c_idx}_base", n_in, n_out, bg, bo)
        ref_sb = _render_linear_code_sbean("ML266", cid, "baseline", f"ml266_{c_idx}_ref", n_in, n_out, rg, ro)
        if c_idx == 1:
            bad_out = list(ro)
            bad_out[-1] = 0
            invalid_case1_sbean = _render_linear_code_sbean("ML266", cid, "baseline", "ml266_1_invalid", n_in, n_out, rg, bad_out)
        cases_out.append({
            "case_id": cid,
            "difficulty": diff,
            "difficulty_tier": tier,
            "baseline_cost": len(bg),
            "reference_cost": len(rg),
            "spec_data": spec,
            "shape": {"num_inputs": n_in, "num_outputs": n_out, "max_gates": max_gates},
            "baseline_sbean": base_sb,
            "reference_sbean": ref_sb,
        })
    return {
        "race_id": "ML266",
        "title": "High-rate structured Reed-Muller & syndrome-decoding GF(2) XOR circuits (14x20, 16x24, 20x32)",
        "family_label": "Algebraic & Coding Circuits",
        "checker_family": "ExactLinearCode",
        "lean_module": "RaceToZero.Families.ExactLinearCode",
        "lean_theorem": "RaceToZero.Families.ExactLinearCode.checkExactLinearCode_sound",
        "alg_block": "linear_code",
        "alg_submode": "gf2_xor",
        "work_unit": "Exact 2-input XOR gates over GF(2)",
        "contract_classification": "complete_problem",
        "executable_scope_note": "Exact straight-line 2-input XOR circuit synthesis over GF(2) for frontier high-rate Reed-Muller, Golay/BCH syndrome, and activation-compression matrices (14x20, 16x24, 20x32).",
        "scope_disclaimer": "Exact algebraic GF(2) 2-input XOR gate count only; excludes circuit depth, wire fanout, and ASIC/FPGA physical routing delay.",
        "summary": "Minimize exact 2-input GF(2) XOR gate count for high-rate Reed-Muller and syndrome-decoding linear circuits used in weight/activation compression.",
        "source_benchmark": "High-Rate Reed-Muller & Golay/BCH GF(2) Weight/Activation Compression Circuits (clean-room frontier extension)",
        "impact_area": "algebraic_coding_compression",
        "domain_key": "gf2_linear_synthesis",
        "cases": cases_out,
        "invalid_case1_sbean": invalid_case1_sbean,
    }


# ===========================================================================
# 8. ML267 — HierarchicalMerge (14, 18, 24 shards)
# ===========================================================================

def _left_deep_tree(n_shards: int, root_dev: int = 0) -> dict[str, Any]:
    """Depth-bounded naive two-chain tree rooted on device 0 (stays within sbean max_nesting_depth=16)."""
    def _chain(ids: list[int]) -> dict[str, Any]:
        cur: dict[str, Any] = {"kind": "leaf", "shard": ids[0]}
        for s in ids[1:]:
            cur = {"kind": "node", "dev": root_dev, "left": cur, "right": {"kind": "leaf", "shard": s}}
        return cur
    if n_shards <= 10:
        return _chain(list(range(n_shards)))
    mid = n_shards // 2
    return {
        "kind": "node",
        "dev": root_dev,
        "left": _chain(list(range(mid))),
        "right": _chain(list(range(mid, n_shards))),
    }


def _greedy_merge_tree(spec: dict[str, Any]) -> dict[str, Any]:
    shards = spec["shards"]
    pen = spec["penalty_matrix"]
    merge_base = int(spec["merge_base_cost"])
    rescale_u = int(spec["rescale_cost_per_unit"])
    w_fac = int(spec["weight_cost_factor"])

    # Greedy incremental heuristic (leaves global optimal tree + device placement headroom!)
    items: list[tuple[dict[str, Any], int, int, int]] = [
        ({"kind": "leaf", "shard": int(sh["shard_id"])}, int(sh["device_id"]), int(sh["weight"]), int(sh["max_logit"]))
        for sh in shards
    ]
    while len(items) > 1:
        best_score = 10**18
        best_choice = (0, 1, 0)
        for i in range(len(items)):
            _, di, wi, mi = items[i]
            for j in range(i + 1, len(items)):
                _, dj, wj, mj = items[j]
                for d in {di, dj}:
                    xl = 0 if di == d else pen[di][d] * wi
                    xr = 0 if dj == d else pen[dj][d] * wj
                    inc = xl + xr + merge_base + rescale_u * abs(mi - mj) + w_fac * (wi + wj)
                    score = inc * 10 + (wi + wj) * 2
                    if score < best_score:
                        best_score = score
                        best_choice = (i, j, d)
        i, j, d = best_choice
        ti, di, wi, mi = items[i]
        tj, dj, wj, mj = items[j]
        merged = ({"kind": "node", "dev": d, "left": ti, "right": tj}, d, wi + wj, max(mi, mj))
        items = [it for k, it in enumerate(items) if k != i and k != j] + [merged]
    return items[0][0]


def _render_merge_sbean(race: str, case_id: str, parent: str, mod_name: str, shards: int, base: int, tree: Mapping[str, Any]) -> str:
    lines = _hdr(race, case_id, parent)
    lines.append(f"alg {mod_name} {{")
    lines.append(f"  merge_tree main(shards: {shards}, base: {base}) {{")
    lines.append(f"    tree {nfa._format_merge_tree_expr(tree)};")
    lines.append("  }")
    lines.append("}")
    return "\n".join(lines) + "\n"


def _make_four_tier_penalty(num_devs: int) -> list[list[int]]:
    mat = [[0] * num_devs for _ in range(num_devs)]
    for i in range(num_devs):
        for j in range(num_devs):
            if i == j:
                continue
            if i // 2 == j // 2:
                mat[i][j] = 1
            elif i // 4 == j // 4:
                mat[i][j] = 3
            elif i // 8 == j // 8:
                mat[i][j] = 7
            else:
                mat[i][j] = 12
    return mat


def _build_ml267() -> dict[str, Any]:
    cases_out = []
    configs = [
        ("ML267-1", "ADVANCED", "Tier 4", 14, 3, 5, 2, 26701),
        ("ML267-2", "ADVANCED", "Tier 4", 18, 3, 6, 2, 26702),
        ("ML267-3", "EXPERT", "Tier 5", 24, 4, 7, 2, 26703),
    ]
    invalid_case1_sbean = ""
    for c_idx, (cid, diff, tier, n_sh, m_base, rescale_u, w_fac, seed) in enumerate(configs, 1):
        rng = random.Random(seed)
        pen = _make_four_tier_penalty(n_sh)
        shards = []
        for s in range(n_sh):
            # Non-uniform heavy attention-sink prefixes + sparse long-context tail shards + bimodal logits
            if s % 4 == 0:
                wt = rng.randint(16, 26)
                ml = rng.randint(7, 13)
            elif s % 4 == 1:
                wt = rng.randint(8, 14)
                ml = rng.randint(2, 7)
            else:
                wt = rng.randint(3, 8)
                ml = rng.randint(-3, 4)
            shards.append({
                "shard_id": s,
                "weight": wt,
                "device_id": s,
                "max_logit": ml,
                "scale_exp": 0,
                "l": rng.randint(2, 9),
                "o": rng.randint(-15, 25),
            })
        spec = {
            "num_shards": n_sh,
            "base": 2,
            "shards": shards,
            "penalty_matrix": pen,
            "merge_base_cost": m_base,
            "rescale_cost_per_unit": rescale_u,
            "weight_cost_factor": w_fac,
        }
        base_tree = _left_deep_tree(n_sh, root_dev=0)
        ref_tree = _greedy_merge_tree(spec)
        _, _, base_cost, _, _ = nfa._eval_merge_tree_py(spec, base_tree)
        _, _, ref_cost, _, _ = nfa._eval_merge_tree_py(spec, ref_tree)
        assert ref_cost < base_cost, f"{cid}: ref {ref_cost} >= base {base_cost}"
        base_sb = _render_merge_sbean("ML267", cid, "none", f"ml267_{c_idx}_base", n_sh, 2, base_tree)
        ref_sb = _render_merge_sbean("ML267", cid, "baseline", f"ml267_{c_idx}_ref", n_sh, 2, ref_tree)
        if c_idx == 1:
            # Duplicate shard 0 and omit shard 1 -> fails exact shard cover in Lean!
            bad_tree = json.loads(json.dumps(base_tree))
            # Replace deepest left leaf (shard 0) or shard 1 with shard 0
            def _replace_leaf(node: dict[str, Any], old_s: int, new_s: int) -> None:
                if node["kind"] == "leaf":
                    if node["shard"] == old_s:
                        node["shard"] = new_s
                else:
                    _replace_leaf(node["left"], old_s, new_s)
                    _replace_leaf(node["right"], old_s, new_s)
            _replace_leaf(bad_tree, 1, 0)
            invalid_case1_sbean = _render_merge_sbean("ML267", cid, "baseline", "ml267_1_invalid", n_sh, 2, bad_tree)
        cases_out.append({
            "case_id": cid,
            "difficulty": diff,
            "difficulty_tier": tier,
            "baseline_cost": base_cost,
            "reference_cost": ref_cost,
            "spec_data": spec,
            "shape": {"num_shards": n_sh, "num_devices": n_sh, "base": 2},
            "baseline_sbean": base_sb,
            "reference_sbean": ref_sb,
        })
    return {
        "race_id": "ML267",
        "title": "Deep non-uniform tree-structured online-softmax / FlashDecoding partial-LSE merge (14/18/24 shards)",
        "family_label": "Attention & Softmax Reduction",
        "checker_family": "HierarchicalMerge",
        "lean_module": "RaceToZero.Families.HierarchicalMerge",
        "lean_theorem": "RaceToZero.Families.HierarchicalMerge.checkHierarchicalMerge_sound",
        "alg_block": "merge_tree",
        "alg_submode": "dyadic_base2",
        "work_unit": "Exact transfer + logit-rescale + weighted-merge cost",
        "contract_classification": "mathematical_subproblem",
        "executable_scope_note": "Exact dyadic online-softmax (m,l,o) partial-LSE hierarchical merge trees over 14/18/24 non-uniform FlashDecoding KV shards across a 4-tier SM/NVLink/PCIe/RDMA fabric.",
        "scope_disclaimer": "Exact dyadic algebraic (m,l,o) online-softmax merge equivalence and discrete transfer+rescale+combine cost only; excludes FP16 exp rounding and GPU warp scheduling.",
        "summary": "Optimize deep non-uniform online-softmax merge tree topology and intermediate device placement across 14-24 heterogeneous FlashDecoding KV shards.",
        "source_benchmark": "Multi-Node FlashDecoding Deep Partial-LSE Merge Trees (clean-room frontier extension)",
        "impact_area": "long_context_attention_gqa_mla_kv",
        "domain_key": "attention_online_softmax",
        "cases": cases_out,
        "invalid_case1_sbean": invalid_case1_sbean,
    }


# ===========================================================================
# 9. ML268 — BitwiseCodec (bitpack, long-context KV exponent/mantissa + delta)
# ===========================================================================

def _bitpack_encode(vals: list[int], bit_width: int, word_bits: int, pad_words: int = 0) -> list[int]:
    per_word = word_bits // bit_width
    words: list[int] = []
    for i in range(0, len(vals), per_word):
        w = 0
        for j, v in enumerate(vals[i : i + per_word]):
            w |= (v & ((1 << bit_width) - 1)) << (j * bit_width)
        words.append(w)
    words.extend([0] * pad_words)
    return words


def _render_bitpack_sbean(
    race: str, case_id: str, parent: str, mod_name: str, L: int, bw: int, words: list[int]
) -> str:
    lines = _hdr(race, case_id, parent)
    lines.append(f"alg {mod_name} {{")
    lines.append(f"  codec main(mode: bitpack, length: {L}, bit_width: {bw}) {{")
    lines.append(f"    words [{', '.join(str(w) for w in words)}];")
    lines.append("  }")
    lines.append("}")
    return "\n".join(lines) + "\n"


def _build_ml268() -> dict[str, Any]:
    cases_out = []
    # Leave strict headroom in reference (pad_words > 0) so optimal tight packing beats reference too!
    configs = [
        ("ML268-1", "ADVANCED", "Tier 4", 72, 5, 64, 6, 3, 26801),
        ("ML268-2", "ADVANCED", "Tier 4", 84, 6, 64, 7, 3, 26802),
        ("ML268-3", "EXPERT", "Tier 5", 96, 7, 64, 9, 4, 26803),
    ]
    invalid_case1_sbean = ""
    for c_idx, (cid, diff, tier, L, bw, wb, base_pad, ref_pad, seed) in enumerate(configs, 1):
        rng = random.Random(seed)
        # Generate correlated KV exponent/mantissa + zigzag delta stream in [0, 2^bw - 1]
        vals: list[int] = []
        cur = rng.randrange(0, 1 << bw)
        for idx in range(L):
            if idx % 8 == 0:
                cur = rng.randrange(0, 1 << bw)
            else:
                step = rng.choice([-2, -1, 0, 0, 1, 2])
                cur = (cur + step) % (1 << bw)
            vals.append(cur)
        base_words = _bitpack_encode(vals, bw, wb, pad_words=base_pad)
        ref_words = _bitpack_encode(vals, bw, wb, pad_words=ref_pad)
        assert len(ref_words) < len(base_words)
        max_words = len(base_words) + 4
        spec = {
            "values": vals,
            "bit_width": bw,
            "word_bits": wb,
            "max_words": max_words,
        }
        base_sb = _render_bitpack_sbean("ML268", cid, "none", f"ml268_{c_idx}_base", L, bw, base_words)
        ref_sb = _render_bitpack_sbean("ML268", cid, "baseline", f"ml268_{c_idx}_ref", L, bw, ref_words)
        if c_idx == 1:
            bad_words = list(ref_words)
            bad_words[0] ^= 1
            invalid_case1_sbean = _render_bitpack_sbean("ML268", cid, "baseline", "ml268_1_invalid", L, bw, bad_words)
        cases_out.append({
            "case_id": cid,
            "difficulty": diff,
            "difficulty_tier": tier,
            "baseline_cost": len(base_words),
            "reference_cost": len(ref_words),
            "spec_data": spec,
            "shape": {"length": L, "bit_width": bw, "word_bits": wb},
            "baseline_sbean": base_sb,
            "reference_sbean": ref_sb,
        })
    return {
        "race_id": "ML268",
        "title": "Lossless exponent/mantissa & delta-encoded activation bit-packing codecs for long-context KV compression",
        "family_label": "Compression & Bitwise Codecs",
        "checker_family": "BitwiseCodec",
        "lean_module": "RaceToZero.Families.BitwiseCodec",
        "lean_theorem": "RaceToZero.Families.BitwiseCodec.checkBitPack_sound",
        "alg_block": "codec",
        "alg_submode": "bitpack",
        "work_unit": "Exact packed word transfers",
        "contract_classification": "complete_problem",
        "executable_scope_note": "Exact lossless 64-bit word bit-packing of long-context KV exponent/mantissa and zigzag-delta activation streams (72x5b, 84x6b, 96x7b into 64-bit words).",
        "scope_disclaimer": "Exact lossless discrete bit-unpacking round-trip and packed 64-bit word transfer count only; excludes SIMD/GPU warp unpack throughput.",
        "summary": "Minimize exact 64-bit packed word transfers for lossless long-context KV exponent/mantissa and delta-encoded activation streams.",
        "source_benchmark": "Long-Context KV Exponent/Mantissa & Delta Bit-Packing Codecs (clean-room frontier extension)",
        "impact_area": "long_context_attention_gqa_mla_kv",
        "domain_key": "bitwise_stream_codecs",
        "cases": cases_out,
        "invalid_case1_sbean": invalid_case1_sbean,
    }


# ===========================================================================
# 10. ML269 — PipelineMicrobatchSchedule (8x10, 8x12, 10x12 DualPipe/ZB-V)
# ===========================================================================

def _gpipe_wave_schedule(
    S: int, M: int, f_dur: list[int], b_dur: list[int], w_dur: list[int], mem_cap: list[int]
) -> tuple[list[tuple[int, int, str, int]], int]:
    wave_sz = max(1, min(mem_cap))
    starts: dict[tuple[int, int, str], int] = {}
    t_wave = 0
    for w_start in range(0, M, wave_sz):
        mbs = list(range(w_start, min(M, w_start + wave_sz)))
        stage_free = [t_wave] * S
        for m in mbs:
            for s in range(S):
                dep = t_wave if s == 0 else starts[(m, s - 1, "F")] + f_dur[s - 1]
                st = max(stage_free[s], dep)
                starts[(m, s, "F")] = st
                stage_free[s] = st + f_dur[s]
        b_start_global = max(stage_free)
        stage_free_b = [b_start_global] * S
        for m in mbs:
            for s in range(S - 1, -1, -1):
                dep_f = starts[(m, s, "F")] + f_dur[s]
                dep_b = dep_f if s == S - 1 else starts[(m, s + 1, "B")] + b_dur[s + 1]
                st_b = max(stage_free_b[s], dep_b)
                starts[(m, s, "B")] = st_b
                st_w = st_b + b_dur[s]
                starts[(m, s, "W")] = st_w
                stage_free_b[s] = st_w + w_dur[s]
        t_wave = max(stage_free_b)
    ops = []
    mk = 0
    for m in range(M):
        for s in range(S):
            for p, d in (("F", f_dur[s]), ("B", b_dur[s]), ("W", w_dur[s])):
                st = starts[(m, s, p)]
                ops.append((m, s, p, st))
                mk = max(mk, st + d)
    return ops, mk


def _zb_interleaved_schedule(
    S: int, M: int, f_dur: list[int], b_dur: list[int], w_dur: list[int], mem_cap: list[int]
) -> tuple[list[tuple[int, int, str, int]], int]:
    starts: dict[tuple[int, int, str], int] = {}
    ends: dict[tuple[int, int, str], int] = {}
    stage_busy_until = [0] * S
    next_f = [0] * S
    b_done: set[tuple[int, int]] = set()
    w_done: set[tuple[int, int]] = set()
    f_done: set[tuple[int, int]] = set()

    def _live_count_at(s: int, t: int) -> int:
        cnt = 0
        for m in range(next_f[s]):
            if starts[(m, s, "F")] <= t:
                w_end = ends.get((m, s, "W"))
                if w_end is None or t < w_end:
                    cnt += 1
        return cnt

    def _dur(s: int, p: str) -> int:
        return f_dur[s] if p == "F" else (b_dur[s] if p == "B" else w_dur[s])

    scheduled = 0
    total_ops = 3 * M * S
    t = 0
    while scheduled < total_ops:
        progressed = False
        for s in range(S):
            if stage_busy_until[s] > t:
                continue
            ready_b = [
                m for m in range(M)
                if (m, s) not in b_done
                and (m, s) in f_done and ends[(m, s, "F")] <= t
                and (s == S - 1 or ((m, s + 1) in b_done and ends[(m, s + 1, "B")] <= t))
            ]
            ready_w = [
                m for m in range(M)
                if (m, s) not in w_done
                and (m, s) in b_done and ends[(m, s, "B")] <= t
            ]
            can_f = False
            mf = next_f[s]
            if mf < M:
                dep_ok = (s == 0) or ((mf, s - 1) in f_done and ends[(mf, s - 1, "F")] <= t)
                mem_ok = _live_count_at(s, t) < mem_cap[s]
                if dep_ok and mem_ok:
                    can_f = True

            choice: tuple[int, str] | None = None
            if ready_b:
                choice = (ready_b[0], "B")
            elif ready_w and next_f[s] < M and _live_count_at(s, t) >= mem_cap[s]:
                choice = (ready_w[0], "W")
            elif can_f:
                choice = (mf, "F")
            elif ready_w:
                choice = (ready_w[0], "W")

            if choice is not None:
                m_sel, p_sel = choice
                d = _dur(s, p_sel)
                starts[(m_sel, s, p_sel)] = t
                ends[(m_sel, s, p_sel)] = t + d
                stage_busy_until[s] = t + d
                if p_sel == "F":
                    next_f[s] += 1
                    f_done.add((m_sel, s))
                elif p_sel == "B":
                    b_done.add((m_sel, s))
                else:
                    w_done.add((m_sel, s))
                scheduled += 1
                progressed = True
        if not progressed:
            future = [bt for bt in stage_busy_until if bt > t]
            assert future
            t = min(future)

    ops = []
    mk = 0
    for m in range(M):
        for s in range(S):
            for p in ("F", "B", "W"):
                ops.append((m, s, p, starts[(m, s, p)]))
                mk = max(mk, ends[(m, s, p)])
    return ops, mk


def _render_pipeline_sbean(
    race: str, case_id: str, parent: str, mod_name: str, S: int, M: int, ops: list[tuple[int, int, str, int]]
) -> str:
    lines = _hdr(race, case_id, parent)
    lines.append(f"alg {mod_name} {{")
    lines.append(f"  pipeline_schedule main(stages: {S}, microbatches: {M}) {{")
    for m, s, p, st in ops:
        lines.append(f"    op(m: {m}, s: {s}, p: {p}, start: {st});")
    lines.append("  }")
    lines.append("}")
    return "\n".join(lines) + "\n"


def _build_ml269() -> dict[str, Any]:
    cases_out = []
    configs = [
        (
            "ML269-1", "ADVANCED", "Tier 4", 8, 10,
            [4, 2, 3, 2, 3, 2, 3, 4],
            [5, 3, 4, 3, 4, 3, 4, 5],
            [2, 1, 2, 1, 2, 1, 2, 2],
            [6, 5, 5, 4, 4, 3, 3, 2],
        ),
        (
            "ML269-2", "ADVANCED", "Tier 4", 8, 12,
            [3, 2, 4, 2, 4, 2, 3, 4],
            [6, 4, 7, 4, 7, 4, 6, 6],
            [2, 2, 3, 2, 3, 2, 2, 3],
            [6, 6, 5, 5, 4, 4, 3, 2],
        ),
        (
            "ML269-3", "EXPERT", "Tier 5", 10, 12,
            [4, 2, 3, 2, 4, 2, 3, 2, 3, 4],
            [5, 3, 4, 3, 6, 3, 4, 3, 4, 5],
            [2, 1, 2, 1, 3, 1, 2, 1, 2, 2],
            [7, 7, 6, 6, 5, 5, 4, 4, 3, 2],
        ),
    ]
    invalid_case1_sbean = ""
    for c_idx, (cid, diff, tier, S, M, fd, bd, wd, mc) in enumerate(configs, 1):
        base_ops, base_mk = _gpipe_wave_schedule(S, M, fd, bd, wd, mc)
        ref_ops, ref_mk = _zb_interleaved_schedule(S, M, fd, bd, wd, mc)
        assert ref_mk < base_mk, f"{cid}: ref {ref_mk} >= base {base_mk}"
        spec = {
            "num_stages": S,
            "num_microbatches": M,
            "stage_forward_dur": fd,
            "stage_backward_dur": bd,
            "stage_weight_dur": wd,
            "stage_mem_cap": mc,
            "max_makespan": base_mk + 20,
        }
        base_sb = _render_pipeline_sbean("ML269", cid, "none", f"ml269_{c_idx}_base", S, M, base_ops)
        ref_sb = _render_pipeline_sbean("ML269", cid, "baseline", f"ml269_{c_idx}_ref", S, M, ref_ops)
        if c_idx == 1:
            # Violate forward precedence: set (m=0, s=1, p=F) start time to 0
            bad_ops = [(m, s, p, 0 if (m == 0 and s == 1 and p == "F") else st) for (m, s, p, st) in ref_ops]
            invalid_case1_sbean = _render_pipeline_sbean("ML269", cid, "baseline", "ml269_1_invalid", S, M, bad_ops)
        cases_out.append({
            "case_id": cid,
            "difficulty": diff,
            "difficulty_tier": tier,
            "baseline_cost": base_mk,
            "reference_cost": ref_mk,
            "spec_data": spec,
            "shape": {"num_stages": S, "num_microbatches": M},
            "baseline_sbean": base_sb,
            "reference_sbean": ref_sb,
        })
    return {
        "race_id": "ML269",
        "title": "Interleaved DualPipe / Zero-Bubble V-schedule with heterogeneous F/B/W stage latencies & tight memory caps",
        "family_label": "Distributed Pipeline Scheduling",
        "checker_family": "PipelineMicrobatchSchedule",
        "lean_module": "RaceToZero.Families.PipelineMicrobatchSchedule",
        "lean_theorem": "RaceToZero.Families.PipelineMicrobatchSchedule.checkPipelineSchedule_sound",
        "alg_block": "pipeline_schedule",
        "alg_submode": "fbw_memcap",
        "work_unit": "Exact pipeline makespan ticks",
        "contract_classification": "scheduling_abstraction",
        "executable_scope_note": "Exact 8-to-10-stage, 10-to-12-microbatch F/B/W pipeline scheduling with heterogeneous boundary/MoE latencies and tight tapered per-stage activation caps.",
        "scope_disclaimer": "Exact discrete non-overlapping stage execution, F->B->W precedence, and live activation cap checks; excludes inter-node P2P send/recv network jitter.",
        "summary": "Minimize exact pipeline makespan ticks across 8-10 heterogeneous F/B/W stages and 10-12 microbatches under tight tapered activation memory caps.",
        "source_benchmark": "Heterogeneous DualPipe / Zero-Bubble V-Schedule 3D-Parallel Traces (clean-room frontier extension)",
        "impact_area": "distributed_training_collectives",
        "domain_key": "pipeline_microbatch_schedule",
        "cases": cases_out,
        "invalid_case1_sbean": invalid_case1_sbean,
    }


# ===========================================================================
# 11. ML270 — MemorySchedule (Large-context GQA/MLA paged KV + activation checkpointing)
# ===========================================================================

def _build_gqa_mla_checkpoint_dag(num_layers: int) -> list[MemNodeSpec]:
    """Build a multi-layer GQA/MLA paged-KV + activation checkpoint diamond-radix DAG.
    Each layer creates:
      - 2 input KV page blocks + 1 input projection weight/query block (inputs)
      - compressed MLA latent c_kv (shared across 2 GQA head groups AND residual skip to next layer!)
      - 2 GQA head attention outputs (h0, h1) consuming c_kv + paged KV + previous checkpoint
      - fused layer residual checkpoint + paged KV writeback output (is_output=True on KV writeback & final layer)
    Yields 44, 54, 64 nodes for num_layers = 4, 5, 6!
    """
    nodes: list[MemNodeSpec] = []

    def add(deps: list[int], is_in: bool = False, is_out: bool = False) -> int:
        nid = len(nodes)
        nodes.append(MemNodeSpec(nid, tuple(deps), is_in, is_out))
        return nid

    # Global inputs: initial prompt hidden state + system MLA latent root + rotary table + sink KV
    x0 = add([], is_in=True)
    sys_kv = add([], is_in=True)
    rope = add([], is_in=True)
    sink_kv = add([], is_in=True)

    prev_res = x0
    prev_latent = sys_kv
    skip_anchor = sys_kv

    for layer in range(num_layers):
        # Per-layer inputs: paged KV chunk A, paged KV chunk B, layer weights
        kv_a = add([], is_in=True)
        kv_b = add([], is_in=True)
        w_lat = add([], is_in=True)

        # Compress MLA latent (reused by both GQA head groups and next layer!)
        lat = add([prev_res, w_lat, rope])
        # Up-project KV for group 0 & group 1
        k0 = add([lat, kv_a, prev_latent])
        k1 = add([lat, kv_b, skip_anchor])
        # Attention head groups
        h0 = add([k0, prev_res, sink_kv])
        h1 = add([k1, prev_res, k0])
        # Fused MLP + residual checkpoint
        mlp = add([h0, h1, lat])
        out_kv = add([mlp, lat], is_out=True)

        if layer % 2 == 0:
            skip_anchor = lat
        prev_res = mlp
        prev_latent = out_kv

    # Ensure total nodes: 4 + 10*num_layers -> 44, 54, 64!
    return nodes


def _schedule_ml270(
    nodes: list[MemNodeSpec], cap: int, lc: int, sc: int, rc: int, mode: str
) -> tuple[list[tuple[str, int]], int]:
    """mode='eager_spill': naive static-pin + eager-spill baseline (pins inputs 0,1,2 and spills eagerly).
       mode='belady_spill': dynamic Belady spill-only reference (does not exploit cheap rematerialization -> leaves huge headroom!)."""
    order = [n.id for n in nodes if not n.is_input]
    res: set[int] = set()
    in_slow: set[int] = {n.id for n in nodes if n.is_input}
    stored_out: set[int] = set()
    instrs: list[tuple[str, int]] = []

    def do(op: str, nid: int) -> None:
        instrs.append((op, nid))
        if op in ("load", "compute"):
            res.add(nid)
        elif op == "store":
            in_slow.add(nid)
            stored_out.add(nid)
        elif op == "evict":
            res.remove(nid)

    def next_use(nid: int, cur_pos: int) -> int:
        for p in range(cur_pos, len(order)):
            if nid in nodes[order[p]].deps:
                return p
        return 10**9

    def ensure(prot: set[int], cur_pos: int) -> None:
        while len(res) + 1 > cap:
            cands = [i for i in res if i not in prot]
            assert cands, f"ML270 deadlock at cap={cap}"
            if mode == "eager_spill":
                # Poor FIFO-like eviction: evict lowest id not protected, always storing if needed later
                vic = min(cands, key=lambda i: (1 if i in (0, 1, 2) else 0, i))
            else:
                vic = max(cands, key=lambda i: (next_use(i, cur_pos), 1 if i in in_slow else 0))
            nu = next_use(vic, cur_pos)
            if nu < 10**9 and vic not in in_slow:
                do("store", vic)
            do("evict", vic)

    def mat(nid: int, prot: set[int], cur_pos: int) -> None:
        if nid in res:
            return
        if nid in in_slow:
            ensure(prot, cur_pos)
            do("load", nid)
            return
        sp = set(prot)
        for d in nodes[nid].deps:
            mat(d, sp, cur_pos)
            sp.add(d)
        ensure(sp, cur_pos)
        do("compute", nid)

    for pos, nid in enumerate(order):
        prot: set[int] = set()
        for d in nodes[nid].deps:
            mat(d, prot, pos)
            prot.add(d)
        ensure(prot, pos)
        do("compute", nid)
        if nodes[nid].is_output and nid not in stored_out:
            do("store", nid)
        if mode == "eager_spill":
            # Also eagerly store every non-output intermediate before evicting later
            if not nodes[nid].is_output and next_use(nid, pos + 1) < 10**9 and nid not in in_slow:
                do("store", nid)
        for i in list(res):
            if next_use(i, pos + 1) == 10**9:
                do("evict", i)

    mcase = MemoryScheduleCase("ML270", "pilot", len(nodes), cap, True, 512, lc, sc, rc, tuple(nodes))
    ok, cost, err, _ = simulate_mem_schedule(mcase, instrs)
    assert ok and cost is not None, f"ML270 {mode} failed: {err}"
    return instrs, cost


def _render_memsched_sbean(
    race: str, case_id: str, parent: str, cap: int, allow_recompute: bool, instrs: list[tuple[str, int]]
) -> str:
    lines = _hdr(race, case_id, parent)
    lines.append("alg main {")
    ar = "true" if allow_recompute else "false"
    lines.append(f"  memsched main(capacity: {cap}, allow_recompute: {ar}) {{")
    for op, nid in instrs:
        lines.append(f"    {op}({nid});")
    lines.append("  }")
    lines.append("}")
    return "\n".join(lines) + "\n"


def _build_ml270() -> dict[str, Any]:
    cases_out = []
    configs = [
        ("ML270-1", "ADVANCED", "Tier 4", 4, 6, 6, 5, 3),  # 44 nodes, cap 6
        ("ML270-2", "ADVANCED", "Tier 4", 5, 6, 7, 5, 3),  # 54 nodes, cap 6
        ("ML270-3", "EXPERT", "Tier 5", 6, 7, 7, 6, 3),    # 64 nodes, cap 7
    ]
    invalid_case1_sbean = ""
    for c_idx, (cid, diff, tier, n_layers, cap, lc, sc, rc) in enumerate(configs, 1):
        nodes = _build_gqa_mla_checkpoint_dag(n_layers)
        b_instrs, b_cost = _schedule_ml270(nodes, cap, lc, sc, rc, "eager_spill")
        r_instrs, r_cost = _schedule_ml270(nodes, cap, lc, sc, rc, "belady_spill")
        assert r_cost < b_cost, f"{cid}: ref {r_cost} >= base {b_cost}"
        lb = sum(1 for n in nodes if n.is_input) * lc + sum(1 for n in nodes if n.is_output) * sc
        assert r_cost > lb, f"{cid}: ref {r_cost} <= trivial floor {lb}"
        max_instrs = min(512, max(len(b_instrs), len(r_instrs)) + 64)
        spec = {
            "num_nodes": len(nodes),
            "capacity": cap,
            "allow_recompute": True,
            "max_instrs": max_instrs,
            "load_cost": lc,
            "store_cost": sc,
            "recompute_cost": rc,
            "nodes": [
                {"id": n.id, "deps": list(n.deps), "is_input": n.is_input, "is_output": n.is_output}
                for n in nodes
            ],
        }
        base_sb = _render_memsched_sbean("ML270", cid, "none", cap, True, b_instrs)
        ref_sb = _render_memsched_sbean("ML270", cid, "baseline", cap, True, r_instrs)
        if c_idx == 1:
            bad_instrs = list(r_instrs)
            for idx in range(len(bad_instrs) - 1, -1, -1):
                if bad_instrs[idx][0] == "store":
                    bad_instrs.pop(idx)
                    break
            invalid_case1_sbean = _render_memsched_sbean("ML270", cid, "baseline", cap, True, bad_instrs)
        cases_out.append({
            "case_id": cid,
            "difficulty": diff,
            "difficulty_tier": tier,
            "baseline_cost": b_cost,
            "reference_cost": r_cost,
            "spec_data": spec,
            "shape": {"num_nodes": len(nodes), "capacity": cap, "num_layers": n_layers},
            "baseline_sbean": base_sb,
            "reference_sbean": ref_sb,
        })
    return {
        "race_id": "ML270",
        "title": "Large-context GQA/MLA paged KV + activation checkpoint memory schedule (44/54/64 nodes)",
        "family_label": "KV-Cache & Prefix Serving",
        "checker_family": "MemorySchedule",
        "lean_module": "RaceToZero.Families.MemorySchedule",
        "lean_theorem": "RaceToZero.Families.MemorySchedule.checkMemSchedule_sound",
        "alg_block": "memsched",
        "alg_submode": "default",
        "work_unit": "Fast-memory transfer and recomputation cost",
        "contract_classification": "scheduling_abstraction",
        "executable_scope_note": "Exact SRAM/HBM pebbling and selective rematerialization over 4/5/6-layer GQA/MLA paged-KV and residual activation-checkpoint DAGs (44/54/64 nodes, capacity 6/6/7).",
        "scope_disclaimer": "Exact discrete fast-memory residency, capacity, transfer, and recomputation cost model; excludes warp-level coalescing and asynchronous TMA double-buffering.",
        "summary": "Minimize fast-memory transfer and rematerialization cost across large-context multi-layer GQA/MLA paged KV and activation checkpoint DAGs.",
        "source_benchmark": "Long-Context GQA/MLA Paged-KV & Activation Checkpointing DAGs (clean-room frontier extension)",
        "impact_area": "long_context_attention_gqa_mla_kv",
        "domain_key": "memsched_gqa_mla",
        "cases": cases_out,
        "invalid_case1_sbean": invalid_case1_sbean,
    }


# ===========================================================================
# 12. ML271 — ExactLowPrecArith (High-fanin multi-limb FP4 E2M1 bilinear arithmetic)
# ===========================================================================

def _decompose_balanced_k(x: int, radices: tuple[int, ...], digits: tuple[int, ...]) -> tuple[int, ...]:
    k = len(radices)
    if k == 3:
        r0, r1, r2 = radices
        for d2 in digits:
            rem2 = x - r2 * d2
            for d1 in digits:
                rem1 = rem2 - r1 * d1
                if rem1 % r0 == 0 and (rem1 // r0) in digits:
                    return (rem1 // r0, d1, d2)
    elif k == 4:
        r0, r1, r2, r3 = radices
        for d3 in digits:
            rem3 = x - r3 * d3
            for d2 in digits:
                rem2 = rem3 - r2 * d2
                for d1 in digits:
                    rem1 = rem2 - r1 * d1
                    if rem1 % r0 == 0 and (rem1 // r0) in digits:
                        return (rem1 // r0, d1, d2, d3)
    raise ValueError(f"Cannot decompose {x} with radices={radices}, digits={digits}")


def _min_signed_acc_bits(
    dom_a: tuple[int, int],
    dom_b: tuple[int, int],
    enc_a: dict[int, tuple[int, ...]],
    enc_b: dict[int, tuple[int, ...]],
    scales: list[int],
) -> int:
    lo_val = 0
    hi_val = 0
    for a in range(dom_a[0], dom_a[1] + 1):
        sa = enc_a[a]
        for b in range(dom_b[0], dom_b[1] + 1):
            sb = enc_b[b]
            acc = 0
            for sc, va, vb in zip(scales, sa, sb):
                acc += sc * va * vb
                if acc < lo_val:
                    lo_val = acc
                if acc > hi_val:
                    hi_val = acc
    bits = 2
    while not (-(1 << (bits - 1)) <= lo_val and hi_val <= (1 << (bits - 1)) - 1):
        bits += 1
    return bits


def _build_lowprec_frontier_case(
    race_id: str,
    case_id: str,
    diff: str,
    tier: str,
    dom_a: tuple[int, int],
    dom_b: tuple[int, int],
    rad_a: tuple[int, ...],
    rad_b: tuple[int, ...],
    digits: tuple[int, ...],
) -> tuple[dict[str, Any], str]:
    ka, kb = len(rad_a), len(rad_b)
    da = {a: _decompose_balanced_k(a, rad_a, digits) for a in range(dom_a[0], dom_a[1] + 1)}
    db = {b: _decompose_balanced_k(b, rad_b, digits) for b in range(dom_b[0], dom_b[1] + 1)}

    # Baseline: ka * kb outer product
    base_scales = [rad_a[i] * rad_b[j] for i in range(ka) for j in range(kb)]
    base_ea = {a: tuple(2 * tup[i] for i in range(ka) for _ in range(kb)) for a, tup in da.items()}
    base_eb = {b: tuple(2 * tup[j] for _ in range(ka) for j in range(kb)) for b, tup in db.items()}

    # Reference: Karatsuba (3x3 -> 6, 4x3 -> 9, 4x4 -> 10)
    ref_ea: dict[int, tuple[int, ...]] = {}
    ref_eb: dict[int, tuple[int, ...]] = {}
    if ka == 3 and kb == 3:
        assert rad_a == rad_b and rad_a[0] == 1
        r1, r2 = rad_a[1], rad_a[2]
        ref_scales = [
            1 - r1 - r2,
            r1 * r1 - r1 - r1 * r2,
            r2 * r2 - r2 - r1 * r2,
            r1,
            r2,
            r1 * r2,
        ]
        for a, (u0, u1, u2) in da.items():
            ref_ea[a] = (2 * u0, 2 * u1, 2 * u2, 2 * (u0 + u1), 2 * (u0 + u2), 2 * (u1 + u2))
        for b, (v0, v1, v2) in db.items():
            ref_eb[b] = (2 * v0, 2 * v1, 2 * v2, 2 * (v0 + v1), 2 * (v0 + v2), 2 * (v1 + v2))
    elif ka == 4 and kb == 3:
        assert rad_a[:3] == rad_b and rad_a[0] == 1
        r1, r2, r3 = rad_a[1], rad_a[2], rad_a[3]
        ref_scales = [
            1 - r1 - r2,
            r1 * r1 - r1 - r1 * r2,
            r2 * r2 - r2 - r1 * r2,
            r1,
            r2,
            r1 * r2,
            r3,
            r3 * r1,
            r3 * r2,
        ]
        for a, (u0, u1, u2, u3) in da.items():
            ref_ea[a] = (2 * u0, 2 * u1, 2 * u2, 2 * (u0 + u1), 2 * (u0 + u2), 2 * (u1 + u2), 2 * u3, 2 * u3, 2 * u3)
        for b, (v0, v1, v2) in db.items():
            ref_eb[b] = (2 * v0, 2 * v1, 2 * v2, 2 * (v0 + v1), 2 * (v0 + v2), 2 * (v1 + v2), 2 * v0, 2 * v1, 2 * v2)
    elif ka == 4 and kb == 4:
        assert rad_a == rad_b and rad_a[0] == 1
        r0, r1, r2, r3 = rad_a
        # 4x4 pairwise symmetric Karatsuba: 4 diag + 6 pairs = 10 products (vs 16 outer)
        pairs = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
        diag_sub = [0, 0, 0, 0]
        pair_scales = []
        for i, j in pairs:
            c_ij = rad_a[i] * rad_a[j]
            diag_sub[i] += c_ij
            diag_sub[j] += c_ij
            pair_scales.append(c_ij)
        ref_scales = [rad_a[i] * rad_a[i] - diag_sub[i] for i in range(4)] + pair_scales
        for a, u in da.items():
            ref_ea[a] = tuple([2 * u[i] for i in range(4)] + [2 * (u[i] + u[j]) for i, j in pairs])
        for b, v in db.items():
            ref_eb[b] = tuple([2 * v[i] for i in range(4)] + [2 * (v[i] + v[j]) for i, j in pairs])
    else:
        raise ValueError(f"Unsupported dims {ka}x{kb}")

    base_bits = _min_signed_acc_bits(dom_a, dom_b, base_ea, base_eb, base_scales)
    ref_bits = _min_signed_acc_bits(dom_a, dom_b, ref_ea, ref_eb, ref_scales)
    max_acc_bits = max(base_bits, ref_bits) + 2

    def _render(parent: str, mod_name: str, scales: list[int], ea: dict[int, tuple[int, ...]], eb: dict[int, tuple[int, ...]], acc_bits: int) -> str:
        lines = _hdr(race_id, case_id, parent)
        lines.append(f"alg {mod_name} {{")
        lines.append(f"  exact_lowprec main(format: fp4_e2m1_scaled2, recon_den: 4, acc_bits: {acc_bits}) {{")
        lines.append(f"    dom_a [{dom_a[0]}, {dom_a[1]}];")
        lines.append(f"    dom_b [{dom_b[0]}, {dom_b[1]}];")
        lines.append(f"    products {len(scales)};")
        lines.append(f"    scales [{', '.join(str(x) for x in scales)}];")
        lines.append("    enc_a {")
        for k in range(dom_a[0], dom_a[1] + 1):
            lines.append(f"      {k}: [{', '.join(str(x) for x in ea[k])}];")
        lines.append("    };")
        lines.append("    enc_b {")
        for k in range(dom_b[0], dom_b[1] + 1):
            lines.append(f"      {k}: [{', '.join(str(x) for x in eb[k])}];")
        lines.append("    };")
        lines.append("  }")
        lines.append("}")
        return "\n".join(lines) + "\n"

    base_sb = _render("none", f"{case_id.lower().replace('-', '_')}_base", base_scales, base_ea, base_eb, base_bits)
    ref_sb = _render("baseline", f"{case_id.lower().replace('-', '_')}_ref", ref_scales, ref_ea, ref_eb, ref_bits)
    bad_scales = list(ref_scales)
    bad_scales[0] += 1
    bad_sb = _render("baseline", f"{case_id.lower().replace('-', '_')}_invalid", bad_scales, ref_ea, ref_eb, ref_bits)

    case_dict = {
        "case_id": case_id,
        "difficulty": diff,
        "difficulty_tier": tier,
        "baseline_cost": len(base_scales),
        "reference_cost": len(ref_scales),
        "spec_data": {
            "dom_a": [dom_a[0], dom_a[1]],
            "dom_b": [dom_b[0], dom_b[1]],
            "recon_den": 4,
            "max_acc_bits": max_acc_bits,
            "format": "FP4_E2M1_scaled2",
        },
        "shape": {
            "dom_a_size": dom_a[1] - dom_a[0] + 1,
            "dom_b_size": dom_b[1] - dom_b[0] + 1,
            "max_acc_bits": max_acc_bits,
        },
        "baseline_sbean": base_sb,
        "reference_sbean": ref_sb,
    }
    return case_dict, bad_sb


def _build_ml271() -> dict[str, Any]:
    # Carefully sized high-fanin multi-limb cases (strictly larger than ML133-ML137, distinct from G4-01, fast Lean replay!)
    c1, bad1 = _build_lowprec_frontier_case(
        "ML271", "ML271-1", "ADVANCED", "Tier 4",
        (-20, 19), (-16, 15), (1, 4, 16), (1, 4, 16), (-2, -1, 0, 1, 2),
    )  # 40x32 = 1280 pairs, 9 -> 6
    c2, _ = _build_lowprec_frontier_case(
        "ML271", "ML271-2", "ADVANCED", "Tier 4",
        (-32, 31), (-12, 11), (1, 3, 9, 27), (1, 3, 9), (-1, 0, 1),
    )  # 64x24 = 1536 pairs, 12 -> 9
    c3, _ = _build_lowprec_frontier_case(
        "ML271", "ML271-3", "EXPERT", "Tier 5",
        (-24, 23), (-24, 23), (1, 3, 9, 27), (1, 3, 9, 27), (-1, 0, 1),
    )  # 48x48 = 2304 pairs, 16 -> 10
    return {
        "race_id": "ML271",
        "title": "High-fanin exact MXFP4/FP8/BF16 multi-limb bilinear dot-product & compensated summation arithmetic",
        "family_label": "Quantization & Low-Precision Arithmetic",
        "checker_family": "ExactLowPrecArith",
        "lean_module": "RaceToZero.Families.ExactLowPrecArith",
        "lean_theorem": "RaceToZero.Families.ExactLowPrecArith.checkExactLowPrec_sound",
        "alg_block": "exact_lowprec",
        "alg_submode": "fp4_e2m1_scaled2",
        "work_unit": "Exact FP4 E2M1 scalar products per integer multiplication",
        "contract_classification": "complete_problem",
        "executable_scope_note": "Exhaustive exact integer bilinear multiplication via FP4 E2M1 slices over high-fanin multi-limb signed domains ([-20,19]x[-16,15], [-32,31]x[-12,11], [-24,23]x[-24,23]) with bounded two's-complement accumulators.",
        "scope_disclaimer": "Exact integer Cartesian-product reconstruction and signed partial-accumulator bit-width bounds over FP4 E2M1 slices; excludes hardware FP4 tensor-core warp scheduling.",
        "summary": "Discover minimal-product exact FP4 E2M1 bilinear arithmetic networks over wide multi-limb signed domains with strict two's-complement accumulator bounds.",
        "source_benchmark": "High-Fanin Exact MXFP4/FP8 Multi-Limb Bilinear Arithmetic Networks (clean-room frontier extension)",
        "impact_area": "quantised_mixed_precision",
        "domain_key": "exact_lowprec_arith",
        "cases": [c1, c2, c3],
        "invalid_case1_sbean": bad1,
    }


# ===========================================================================
# Assembly, Deduplication, Package Export & Live Lean 4.14.0 Verification
# ===========================================================================

def _build_open_race_entry(race: dict[str, Any], cases_doc: dict[str, Any]) -> dict[str, Any]:
    rid = race["race_id"]
    base_total = sum(int(c["baseline_cost"]) for c in race["cases"])
    ref_total = sum(int(c["reference_cost"]) for c in race["cases"])
    case_ids = [c["case_id"] for c in race["cases"]]
    gen_digest = _sha256_json(cases_doc)
    return {
        "race_id": rid,
        "slug": f"{rid.lower()}-v1",
        "version": "v1",
        "spec_version": 1,
        "title": race["title"],
        "source": "ml_frontier",
        "domain": "ml",
        "family": race["family_label"],
        "package_path": f"challenges/{rid}/v1",
        "activation_status": "open",
        "lifecycle_state": "open",
        "production_clearance": "cleared_clean_room_apache2",
        "licence": "Apache-2.0",
        "requires_backward": False,
        "timing_only": False,
        "accepted_kinds": ["alg"],
        "direction": "minimize",
        "checker_family": race["checker_family"],
        "lean_module": race["lean_module"],
        "lean_theorem": race["lean_theorem"],
        "alg_block": race["alg_block"],
        "alg_submode": race["alg_submode"],
        "work_unit": race["work_unit"],
        "summary": race["summary"],
        "scope_disclaimer": race["scope_disclaimer"],
        "contract_classification": race["contract_classification"],
        "executable_scope_note": race["executable_scope_note"],
        "workload_provenance": cases_doc["workload_provenance"],
        "ml_frontier": {
            "ml_id": rid,
            "generation": "antisat_stream_d",
            "priority": "P0",
            "wave": "ANTISAT-D",
            "domain_key": race["domain_key"],
            "impact_area": race["impact_area"],
            "source_benchmark": race["source_benchmark"],
            "generator_digest": gen_digest,
        },
        "baseline_total_cost": base_total,
        "reference_total_cost": ref_total,
        "cases": cases_doc["cases"],
        "headroom_status": "HEADROOM_DEMONSTRATED",
        "headroom_note": "Open Tier 4-5 frontier race; Lean 4.14.0 verified reference strictly improves baseline while leaving algorithmic discovery headroom.",
        "bot_eligible": True,
        "assignable_case_ids": case_ids,
        "lower_bound": None,
        "lower_bound_status": "unknown",
        "optimality_gap_pct": None,
        "lower_bound_axioms": [],
        "lower_bound_replay_command": None,
    }


def _replay_one_worker(args: tuple[str, str, str, bytes, str]) -> dict[str, Any]:
    rid, cid, kind, raw_bytes, tmp_open_str = args
    t0 = time.monotonic()
    rec = rtz_replay.verify_sbean_bytes(
        raw_bytes,
        timeout_seconds=120,
        require_hard_isolation=False,
        require_cgroup_limits=False,
        open_races_path=Path(tmp_open_str),
    )
    elapsed = round(time.monotonic() - t0, 3)
    return {
        "race_id": rid,
        "case_id": cid,
        "kind": kind,
        "elapsed_s": elapsed,
        "accepted": bool(rec.get("accepted")),
        "cost": rec.get("cost"),
        "theorem": rec.get("theorem"),
        "axioms": list(rec.get("axioms") or []),
        "error": rec.get("error"),
        "rejection_category": rec.get("rejection_category"),
        "sha256": _sha256_bytes(raw_bytes),
    }


def build_all_races() -> list[dict[str, Any]]:
    return [
        _build_ml260(),
        _build_ml261(),
        _build_ml262(),
        _build_ml263(),
        _build_ml264(),
        _build_ml265(),
        _build_ml266(),
        _build_ml267(),
        _build_ml268(),
        _build_ml269(),
        _build_ml270(),
        _build_ml271(),
    ]


def verify_deduplication(existing_races: list[dict[str, Any]], new_entries: list[dict[str, Any]]) -> None:
    seen_raw: dict[str, str] = {}
    seen_perm: dict[str, str] = {}
    seen_full: dict[str, str] = {}

    for r in existing_races:
        cf = str(r.get("checker_family") or "")
        for c in r.get("cases") or []:
            cid = str(c.get("case_id") or "")
            raw_fp = _sha256_json({"family": cf, "spec": c.get("spec_data")})
            seen_raw[raw_fp] = cid
            fp = fingerprint_case(r, c)
            seen_perm[fp["perm_core_sha256"]] = cid
            seen_full[fp["full_sha256"]] = cid

    for r in new_entries:
        cf = str(r["checker_family"])
        for c in r["cases"]:
            cid = c["case_id"]
            raw_fp = _sha256_json({"family": cf, "spec": c["spec_data"]})
            if raw_fp in seen_raw:
                raise RuntimeError(f"Duplicate raw spec fingerprint: {cid} collides with {seen_raw[raw_fp]}")
            fp = fingerprint_case(r, c)
            if fp["perm_core_sha256"] in seen_perm:
                raise RuntimeError(f"Duplicate perm_core fingerprint: {cid} collides with {seen_perm[fp['perm_core_sha256']]}")
            if fp["full_sha256"] in seen_full:
                raise RuntimeError(f"Duplicate full fingerprint: {cid} collides with {seen_full[fp['full_sha256']]}")
            seen_raw[raw_fp] = cid
            seen_perm[fp["perm_core_sha256"]] = cid
            seen_full[fp["full_sha256"]] = cid


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Build and live Lean 4.14.0 verify Anti-Saturation Stream D (ML260-ML271).")
    parser.add_argument("--workers", type=int, default=min(8, max(1, os.cpu_count() or 4)))
    parser.add_argument("--skip-lean", action="store_true", help="Skip live Lean replay (dev only).")
    args = parser.parse_args(argv)

    races = build_all_races()
    assert len(races) == 12

    existing_doc = json.loads(OPEN_RACES_PATH.read_text(encoding="utf-8"))
    existing_races = list(existing_doc["races"])

    staged_entries: list[dict[str, Any]] = []
    race_by_id: dict[str, dict[str, Any]] = {}

    for race in races:
        rid = race["race_id"]
        race_by_id[rid] = race
        pkg_dir = CHALLENGES_DIR / rid / "v1"
        (pkg_dir / "baselines").mkdir(parents=True, exist_ok=True)
        (pkg_dir / "examples").mkdir(parents=True, exist_ok=True)
        (pkg_dir / "tests").mkdir(parents=True, exist_ok=True)

        cases_json_list: list[dict[str, Any]] = []
        baseline_files: list[str] = []
        reference_files: list[str] = []

        for c_idx, c in enumerate(race["cases"], 1):
            cid = c["case_id"]
            assert int(c["reference_cost"]) < int(c["baseline_cost"]), f"{cid}: ref >= base"

            # Canonicalize & idempotency check via sbean
            for lbl, raw_sb in (("base", c["baseline_sbean"]), ("ref", c["reference_sbean"])):
                fmt1, sha1 = sbean.canonicalize_sbean(raw_sb)
                fmt2, sha2 = sbean.canonicalize_sbean(fmt1)
                assert fmt1 == fmt2 and sha1 == sha2, f"{cid} {lbl} sbean not canonical-idempotent"

            b_rel = f"baselines/baseline_{cid}.sbean"
            r_rel = f"examples/reference_{cid}.sbean"
            (pkg_dir / b_rel).write_text(c["baseline_sbean"], encoding="utf-8")
            (pkg_dir / r_rel).write_text(c["reference_sbean"], encoding="utf-8")
            baseline_files.append(b_rel)
            reference_files.append(r_rel)
            if c_idx == 1:
                (pkg_dir / "baseline.sbean").write_text(c["baseline_sbean"], encoding="utf-8")
                (pkg_dir / "reference.sbean").write_text(c["reference_sbean"], encoding="utf-8")

            cases_json_list.append({
                "case_id": cid,
                "baseline_cost": int(c["baseline_cost"]),
                "reference_cost": int(c["reference_cost"]),
                "search_space_status": "open",
                "spec_data": c["spec_data"],
                "difficulty": c["difficulty"],
                "difficulty_tier": c["difficulty_tier"],
                "shape": c["shape"],
                "lifecycle_state": "open",
                "headroom_status": "HEADROOM_DEMONSTRATED",
                "headroom_note": (
                    f"Lean 4.14.0 verified reference ({c['baseline_cost']} -> {c['reference_cost']}); "
                    "Tier 4-5 frontier case open for strict algorithmic discovery."
                ),
                "bot_eligible": True,
                "lower_bound": None,
                "lower_bound_status": "unknown",
                "lower_bound_theorem": None,
            })

        # Write negative fixture & tests/manifest.json
        (pkg_dir / "tests" / "invalid_case1.sbean").write_text(race["invalid_case1_sbean"], encoding="utf-8")
        tests_manifest = {
            "schema_version": "rtz-challenge-tests-v1",
            "race_id": rid,
            "version": "v1",
            "baselines": baseline_files,
            "references": reference_files,
            "negative_fixtures": ["tests/invalid_case1.sbean"],
        }
        (pkg_dir / "tests" / "manifest.json").write_text(json.dumps(tests_manifest, indent=2) + "\n", encoding="utf-8")

        provenance = {
            "source_benchmark": race["source_benchmark"],
            "ml_frontier_area": race["impact_area"],
            "derivation": "clean_room_mathematical_specification",
            "licence": "Apache-2.0",
            "proprietary_code_copied": False,
            "notes": f"Clean-room Tier 4-5 anti-saturation Stream D specification for {rid} ({race['checker_family']}).",
        }
        case_ids = [c["case_id"] for c in cases_json_list]
        cases_doc = {
            "schema_version": "rtz-challenge-cases-v1",
            "race_id": rid,
            "version": "v1",
            "spec_version": 1,
            "activation_status": "open",
            "lifecycle_state": "open",
            "checker_family": race["checker_family"],
            "lean_module": race["lean_module"],
            "lean_theorem": race["lean_theorem"],
            "alg_block": race["alg_block"],
            "alg_submode": race["alg_submode"],
            "contract_classification": race["contract_classification"],
            "executable_scope_note": race["executable_scope_note"],
            "scope_disclaimer": race["scope_disclaimer"],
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
            "checker_family": race["checker_family"],
            "lean_module": race["lean_module"],
            "lean_theorem": race["lean_theorem"],
            "alg_block": race["alg_block"],
            "contract_classification": race["contract_classification"],
            "executable_scope_note": race["executable_scope_note"],
            "baseline": "baseline.sbean",
            "reference": "reference.sbean",
            "baselines": baseline_files,
            "references": reference_files,
            "cases_file": "cases.json",
            "licence": "Apache-2.0",
        }
        (pkg_dir / "manifest.json").write_text(json.dumps(manifest_doc, indent=2) + "\n", encoding="utf-8")
        (pkg_dir / "challenge.toml").write_text(_render_challenge_toml(race), encoding="utf-8")
        (pkg_dir / "agent.txt").write_text(_render_agent_txt(race), encoding="utf-8")
        (pkg_dir / "README.md").write_text(_render_readme(race), encoding="utf-8")

        staged_entries.append(_build_open_race_entry(race, cases_doc))

    # Strict deduplication check against ENTIRE open_races.json + internal ML260-ML271
    verify_deduplication(existing_races, staged_entries)
    print(f"[DEDUP OK] Verified 0 collisions across {len(existing_races)} existing races + 12 new races (36 cases).")

    # Write staged_antisat_stream_d.json
    STAGED_OUT_PATH.write_text(json.dumps(staged_entries, indent=2) + "\n", encoding="utf-8")
    print(f"[STAGED OK] Wrote {STAGED_OUT_PATH}")

    if args.skip_lean:
        return 0

    # LIVE Lean 4.14.0 verification using temporary combined open_races.json (never modifies repo open_races.json!)
    with tempfile.TemporaryDirectory(prefix="rtz_antisat_d_") as td:
        tmp_open = Path(td) / "open_races.json"
        combined = json.loads(json.dumps(existing_doc))
        new_ids = {e["race_id"] for e in staged_entries}
        combined["races"] = [r for r in combined["races"] if r.get("race_id") not in new_ids] + staged_entries
        tmp_open.write_text(json.dumps(combined), encoding="utf-8")

        jobs: list[tuple[str, str, str, bytes, str]] = []
        for race in races:
            rid = race["race_id"]
            pkg_dir = CHALLENGES_DIR / rid / "v1"
            for c in race["cases"]:
                cid = c["case_id"]
                jobs.append((rid, cid, "baseline", (pkg_dir / "baselines" / f"baseline_{cid}.sbean").read_bytes(), str(tmp_open)))
                jobs.append((rid, cid, "reference", (pkg_dir / "examples" / f"reference_{cid}.sbean").read_bytes(), str(tmp_open)))
            jobs.append((rid, race["cases"][0]["case_id"], "invalid", (pkg_dir / "tests" / "invalid_case1.sbean").read_bytes(), str(tmp_open)))

        print(f"[LEAN] Running LIVE Lean 4.14.0 replay for {len(jobs)} artifacts ({args.workers} workers)...")
        t_all = time.monotonic()
        results: dict[tuple[str, str, str], dict[str, Any]] = {}
        with ProcessPoolExecutor(max_workers=args.workers) as pool:
            futs = [pool.submit(_replay_one_worker, j) for j in jobs]
            for fut in as_completed(futs):
                res = fut.result()
                key = (res["race_id"], res["case_id"], res["kind"])
                results[key] = res
                status = "OK" if (res["accepted"] if res["kind"] != "invalid" else not res["accepted"]) else "FAIL"
                print(
                    f"  [{status}] {res['race_id']} {res['case_id']} {res['kind']:9s} "
                    f"accepted={res['accepted']} cost={res['cost']} t={res['elapsed_s']:.2f}s "
                    f"axioms={res['axioms']}" + (f" err={res['error']}" if res["error"] else "")
                )

        print(f"[LEAN] Finished all {len(jobs)} replays in {time.monotonic() - t_all:.2f}s.")

        # Validate every single result and emit evidence_record.json for all 12 races
        now_utc = datetime.now(timezone.utc).replace(microsecond=0).isoformat().replace("+00:00", "Z")
        for race in races:
            rid = race["race_id"]
            pkg_dir = CHALLENGES_DIR / rid / "v1"
            verified_cases: list[dict[str, Any]] = []
            all_axioms: set[str] = set()

            for c in race["cases"]:
                cid = c["case_id"]
                rb = results[(rid, cid, "baseline")]
                rr = results[(rid, cid, "reference")]
                if not rb["accepted"]:
                    raise RuntimeError(f"LIVE Lean REJECTED baseline {cid}: {rb['error']}")
                if not rr["accepted"]:
                    raise RuntimeError(f"LIVE Lean REJECTED reference {cid}: {rr['error']}")
                if int(rb["cost"]) != int(c["baseline_cost"]):
                    raise RuntimeError(f"Baseline cost mismatch on {cid}: Lean={rb['cost']} vs spec={c['baseline_cost']}")
                if int(rr["cost"]) != int(c["reference_cost"]):
                    raise RuntimeError(f"Reference cost mismatch on {cid}: Lean={rr['cost']} vs spec={c['reference_cost']}")
                if not (int(rr["cost"]) < int(rb["cost"])):
                    raise RuntimeError(f"No strict improvement on {cid}: ref={rr['cost']} >= base={rb['cost']}")
                for lbl, res in (("baseline", rb), ("reference", rr)):
                    extra = set(res["axioms"]) - ALLOWED_AXIOMS
                    if extra:
                        raise RuntimeError(f"Forbidden axioms on {cid} {lbl}: {sorted(extra)}")
                    all_axioms.update(res["axioms"])

                verified_cases.append({
                    "case_id": cid,
                    "baseline_cost": int(rb["cost"]),
                    "baseline_replay_s": rb["elapsed_s"],
                    "baseline_theorem": rb["theorem"],
                    "baseline_axioms": sorted(rb["axioms"]),
                    "baseline_sbean_sha256": rb["sha256"],
                    "reference_cost": int(rr["cost"]),
                    "reference_replay_s": rr["elapsed_s"],
                    "reference_theorem": rr["theorem"],
                    "reference_axioms": sorted(rr["axioms"]),
                    "reference_sbean_sha256": rr["sha256"],
                })

            rinv = results[(rid, race["cases"][0]["case_id"], "invalid")]
            if rinv["accepted"]:
                raise RuntimeError(f"Negative fixture {rid}/tests/invalid_case1.sbean was ACCEPTED by Lean!")
            if rinv["axioms"]:
                extra = set(rinv["axioms"]) - ALLOWED_AXIOMS
                if extra:
                    raise RuntimeError(f"Forbidden axioms on {rid} negative fixture: {sorted(extra)}")

            evidence = {
                "schema_version": "rtz-challenge-evidence-v1",
                "race_id": rid,
                "version": "v1",
                "activation_status": "open",
                "recorded_checks": {
                    "reference_executed_ok": True,
                    "baseline_executed_ok": True,
                    "proof_replayed_ok": True,
                    "axioms_clean": True,
                    "independent_readiness_reviewed": False,
                    "reproduction_receipts_verified": False,
                },
                "lean_verification": {
                    "lean_version": "4.14.0",
                    "module": race["lean_module"],
                    "theorem": race["lean_theorem"],
                    "axioms": sorted(all_axioms),
                    "negative_fixture_rejected": True,
                    "negative_fixture_replay_s": rinv["elapsed_s"],
                    "negative_fixture_reason": str(rinv["error"] or rinv["rejection_category"] or "Rejected by Lean 4.14.0"),
                    "negative_sbean_sha256": rinv["sha256"],
                    "verified_cases": verified_cases,
                },
                "generated_utc": now_utc,
            }
            (pkg_dir / "evidence_record.json").write_text(json.dumps(evidence, indent=2) + "\n", encoding="utf-8")

    print("[SUCCESS] All 12 races (36 cases + 12 negative fixtures) passed LIVE Lean 4.14.0 replay!")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
