#!/usr/bin/env python3
# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Deterministic Wave E Batch 1 Frontier v2 generator (8 families / 24 cases).

Activates zero-degeneracy v2 successors running on compiled pure core Lean 4.14.0 checkers,
leaving ALL frozen v1 packages (`challenges/<ID>/v1/`) 100% immutable:

  - CoupledHierarchySchedule (6 families / 18 cases, source=ml_frontier):
      ML024 v2 (block-sparse tiling with tile-header overhead)
      ML031 v2 (3-tier KV-cache paging & rematerialization)
      ML053 v2 (3-tier fused RMSNorm/GEMM/SwiGLU rematerialization)
      ML065 v2 (3-tier AdamW state-update memory schedule)
      ML066 v2 (3-tier Muon momentum/Newton-Schulz staging)
      ML081 v2 (MoE token-dispatch buffer packing & SRAM staging)
  - JointCommComputeSchedule (2 families / 6 cases, source=ml_frontier):
      ML032 v2 (overlapped ring-attention communication & compute makespan)
      ML085 v2 (overlapped tensor-parallel AllGather/ReduceScatter & GEMM makespan)

ML061 v2, ML062 v2, and ML063 v2 are intentionally deferred to Wave F pending
structural odd-parity enforcement (`OddPolyDAGApprox`), preventing trivial `cost=0`
constant solutions under `signOne`.

Usage:
    python3 -m tools.wave_e_frontier_generator --check
    python3 -m tools.wave_e_frontier_generator --write
"""

from __future__ import annotations

import argparse
from collections import Counter
import json
from pathlib import Path
import shutil
import sys
from typing import Any

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from tools import wave_d_frontier_generator as wd

GENERATOR_ID = "wave_e_frontier_generator"
GENERATOR_VERSION = "1.0.0"

WAVE_E_BATCH1_IDS: tuple[str, ...] = (
    # CoupledHierarchySchedule (6)
    "ML024",
    "ML031",
    "ML053",
    "ML065",
    "ML066",
    "ML081",
    # JointCommComputeSchedule (2)
    "ML032",
    "ML085",
)


def _bump_sbean_v2(raw: str) -> str:
    if "#@spec_version 1\n" not in raw:
        raise ValueError("Expected #@spec_version 1 header in rendered .sbean")
    return raw.replace("#@spec_version 1\n", "#@spec_version 2\n", 1)


def _build_hier_v2(
    rid: str,
    submode: str,
    configs: list[tuple[int, int, int, int, int, int, int, int, str]],
    scope_note: str,
    equiv_note: str,
) -> dict[str, Any]:
    raw_cases = []
    for idx, (n_in, n_mid, n_out, seed, reg_c, sram_c, w_hbm, w_sram, diff) in enumerate(configs, 1):
        nodes = wd._gen_layered_hier_dag(n_in, n_mid, n_out, seed, (2, 3))
        min_reg = max(nd["size"] + sum(nodes[d]["size"] for d in nd["deps"]) for nd in nodes)
        eff_reg = max(reg_c, min_reg)
        eff_sram = max(sram_c, eff_reg + 4)
        spec = wd._make_hier_case_spec(
            nodes, eff_reg, eff_sram, w_hbm=w_hbm, w_sram=w_sram, w_remat=4, max_instrs=320
        )
        raw_cases.append((f"{rid}-v2-{idx}", diff, "project_reference", spec))
    fam = wd._hier_family(rid, submode, raw_cases, scope_note)
    fam["workstream"] = "E"
    fam["equivalence_audit_note"] = equiv_note
    for c in fam["cases"]:
        c["baseline_sbean"] = _bump_sbean_v2(c["baseline_sbean"])
        c["reference_sbean"] = _bump_sbean_v2(c["reference_sbean"])
        c["invalid_sbean"] = _bump_sbean_v2(c["invalid_sbean"])
    return fam


def _build_cc_ring_attn_v2() -> dict[str, Any]:
    # Overlapped ring-attention KV exchange + QK/PV block attention + output combine
    def _case(nr: int, lat: int, dur_local: int, dur_remote: int):
        edges = wd._ring_edges(nr, lat=lat, bw=1)
        tasks = []
        init_c = [[r, r] for r in range(nr)]
        steps = []
        tgt_t = []
        for r in range(nr):
            tasks.append({
                "id": r, "rank": r, "deps_chunks": [r], "deps_tasks": [],
                "min_dur": dur_local, "out_chunks": [], "compute_slots": 1,
            })
            steps.append(("send", str(r), str((r + 1) % nr), str(r)))
            steps.append(("exec", str(r)))
        for r in range(nr):
            src1 = (r - 1) % nr
            tid1 = nr + r
            tasks.append({
                "id": tid1, "rank": r, "deps_chunks": [src1], "deps_tasks": [r],
                "min_dur": dur_remote, "out_chunks": [], "compute_slots": 1,
            })
            steps.append(("send", str(r), str((r + 1) % nr), str(src1)))
            steps.append(("exec", str(tid1)))
        for r in range(nr):
            src2 = (r - 2) % nr
            tid2 = 2 * nr + r
            tasks.append({
                "id": tid2, "rank": r, "deps_chunks": [src2], "deps_tasks": [nr + r],
                "min_dur": dur_remote, "out_chunks": [], "compute_slots": 1,
            })
            steps.append(("exec", str(tid2)))
            tgt_t.append(tid2)
        spec = {
            "num_ranks": nr, "num_chunks": nr, "num_tasks": 3 * nr,
            "port_limit": 1, "compute_slots": 1, "max_events": 96, "max_makespan": 320,
            "chunk_sizes": [2] * nr, "edges": edges, "tasks": tasks,
            "init_chunks": init_c, "target_chunks": [], "target_tasks": tgt_t,
        }
        return spec, steps

    s1, p1 = _case(4, 1, 5, 4)
    s2, p2 = _case(5, 2, 6, 5)
    s3, p3 = _case(6, 2, 7, 6)
    fam = wd._cc_family(
        "ML032",
        "ring_attn_overlap",
        [
            ("ML032-v2-1", "EXPERT", "project_reference", s1, p1),
            ("ML032-v2-2", "FRONTIER", "project_reference", s2, p2),
            ("ML032-v2-3", "FRONTIER", "project_reference", s3, p3),
        ],
        "Discrete-event overlapped ring-attention communication and causal block-attention compute "
        "makespan across 4, 5, and 6 bidirectional-ring ranks (multi-hop KV forwarding + compute overlap).",
    )
    fam["workstream"] = "E"
    fam["equivalence_audit_note"] = (
        "Supersedes ML032 v1 BSP port-bound ring (PROVEN_OPTIMAL at [48, 110, 196]) with asynchronous "
        "send/exec overlap and makespan scoring."
    )
    for c in fam["cases"]:
        c["baseline_sbean"] = _bump_sbean_v2(c["baseline_sbean"])
        c["reference_sbean"] = _bump_sbean_v2(c["reference_sbean"])
        c["invalid_sbean"] = _bump_sbean_v2(c["invalid_sbean"])
    return fam


def _build_cc_tp_overlap_v2() -> dict[str, Any]:
    # Overlapped tensor-parallel AllGather + local GEMM + ReduceScatter combine across ring ranks
    def _case(nr: int, csz: int, dur_gemm: int, dur_rs: int):
        edges = wd._ring_edges(nr, lat=1, bw=1)
        tasks = []
        init_c = [[r, r] for r in range(nr)]
        steps = []
        tgt_c = []
        tgt_t = []
        for r in range(nr):
            dst = (r + 1) % nr
            steps.append(("send", str(r), str(dst), str(r)))
            tasks.append({
                "id": r, "rank": r, "deps_chunks": [r], "deps_tasks": [],
                "min_dur": dur_gemm, "out_chunks": [nr + r], "compute_slots": 1,
            })
            steps.append(("exec", str(r)))
        for r in range(nr):
            src = (r - 1) % nr
            tid = nr + r
            tasks.append({
                "id": tid, "rank": r, "deps_chunks": [src, nr + r], "deps_tasks": [r],
                "min_dur": dur_rs, "out_chunks": [], "compute_slots": 1,
            })
            steps.append(("send", str(r), str((r + 1) % nr), str(nr + r)))
            steps.append(("exec", str(tid)))
            tgt_t.append(tid)
            tgt_c.append([(r + 1) % nr, nr + r])
        spec = {
            "num_ranks": nr, "num_chunks": 2 * nr, "num_tasks": 2 * nr,
            "port_limit": 1, "compute_slots": 1, "max_events": 96, "max_makespan": 320,
            "chunk_sizes": [csz] * (2 * nr), "edges": edges, "tasks": tasks,
            "init_chunks": init_c, "target_chunks": tgt_c, "target_tasks": tgt_t,
        }
        return spec, steps

    s1, p1 = _case(4, 2, 5, 4)
    s2, p2 = _case(5, 3, 6, 5)
    s3, p3 = _case(6, 3, 7, 5)
    fam = wd._cc_family(
        "ML085",
        "tp_ag_rs_overlap",
        [
            ("ML085-v2-1", "EXPERT", "project_reference", s1, p1),
            ("ML085-v2-2", "FRONTIER", "project_reference", s2, p2),
            ("ML085-v2-3", "FRONTIER", "project_reference", s3, p3),
        ],
        "Discrete-event overlapped tensor-parallel AllGather/ReduceScatter and GEMM makespan "
        "scheduling across 4, 5, and 6 bidirectional-ring ranks under port_limit=1, compute_slots=1.",
    )
    fam["workstream"] = "E"
    fam["equivalence_audit_note"] = (
        "Supersedes ML085 v1 BSP port-bound collective (PROVEN_OPTIMAL at [51, 115, 203]) with "
        "overlapped asynchronous send/exec makespan scheduling."
    )
    for c in fam["cases"]:
        c["baseline_sbean"] = _bump_sbean_v2(c["baseline_sbean"])
        c["reference_sbean"] = _bump_sbean_v2(c["reference_sbean"])
        c["invalid_sbean"] = _bump_sbean_v2(c["invalid_sbean"])
    return fam


WAVE_E_BATCH1_BUILDERS: dict[str, Any] = {
    "ML024": lambda: _build_hier_v2(
        "ML024", "block_sparse_tile_hier",
        [
            (4, 5, 2, 24201, 10, 18, 12, 3, "EXPERT"),
            (5, 6, 3, 24202, 11, 20, 14, 3, "FRONTIER"),
            (5, 8, 3, 24203, 12, 22, 15, 3, "FRONTIER"),
        ],
        "Coupled 3-tier HBM/SRAM/register scheduling DAG modeling block-sparse sliding-window "
        "attention tiling with tile-header metadata overhead and selective recomputation.",
        "Supersedes ML024 v1 pure active-cell cover (PROVEN_OPTIMAL at [50, 80, 117]) with 3-tier capacity and metadata staging.",
    ),
    "ML031": lambda: _build_hier_v2(
        "ML031", "kv_paging_remat_hier",
        [
            (4, 5, 2, 31201, 10, 18, 13, 3, "EXPERT"),
            (4, 7, 3, 31202, 11, 20, 14, 3, "FRONTIER"),
            (5, 8, 3, 31203, 12, 22, 16, 3, "FRONTIER"),
        ],
        "Coupled 3-tier HBM/SRAM/register scheduling DAG modeling paged KV-cache tiles and "
        "online softmax reduction staging under tight capacity caps.",
        "Supersedes ML031 v1 mandatory-IO-tight FusionRematDAG (PROVEN_OPTIMAL at [40, 52, 64]).",
    ),
    "ML053": lambda: _build_hier_v2(
        "ML053", "fused_rmsnorm_swiglu_hier",
        [
            (4, 6, 2, 53201, 10, 18, 12, 2, "EXPERT"),
            (5, 6, 3, 53202, 11, 20, 14, 3, "FRONTIER"),
            (5, 8, 4, 53203, 12, 22, 15, 3, "FRONTIER"),
        ],
        "Coupled 3-tier HBM/SRAM/register scheduling DAG modeling fused RMSNorm/GEMM/SwiGLU "
        "and attention-output projection intermediates with rematerialization tradeoffs.",
        "Supersedes ML053 v1 mandatory-IO-tight FusionRematDAG (PROVEN_OPTIMAL at [80, 104, 128]).",
    ),
    "ML065": lambda: _build_hier_v2(
        "ML065", "adamw_state_hier",
        [
            (4, 5, 3, 65201, 10, 18, 14, 3, "EXPERT"),
            (5, 6, 3, 65202, 11, 20, 14, 3, "FRONTIER"),
            (5, 7, 4, 65203, 12, 22, 16, 3, "FRONTIER"),
        ],
        "Coupled 3-tier HBM/SRAM/register scheduling DAG modeling optimizer weight, gradient, "
        "and factored first/second moment paging across tight register/SRAM budgets.",
        "Supersedes ML065 v1 mandatory-IO-tight FusionRematDAG (PROVEN_OPTIMAL at [52, 78, 104]).",
    ),
    "ML066": lambda: _build_hier_v2(
        "ML066", "muon_momentum_hier",
        [
            (4, 6, 2, 66201, 10, 18, 12, 3, "EXPERT"),
            (5, 7, 2, 66202, 11, 20, 14, 3, "FRONTIER"),
            (6, 7, 3, 66203, 12, 22, 15, 3, "FRONTIER"),
        ],
        "Coupled 3-tier HBM/SRAM/register scheduling DAG modeling fused momentum, Lion-style, "
        "and Newton-Schulz Gram-matrix staging with recompute tradeoffs.",
        "Supersedes ML066 v1 mandatory-IO-tight FusionRematDAG (PROVEN_OPTIMAL at [90, 120, 150]).",
    ),
    "ML081": lambda: _build_hier_v2(
        "ML081", "moe_dispatch_hier",
        [
            (4, 5, 3, 81201, 10, 18, 13, 3, "EXPERT"),
            (5, 6, 3, 81202, 11, 20, 15, 3, "FRONTIER"),
            (6, 7, 3, 81203, 12, 22, 16, 3, "FRONTIER"),
        ],
        "Coupled 3-tier HBM/SRAM/register scheduling DAG modeling MoE token-dispatch buffer "
        "packing, expert compute staging, and weighted combine reuse.",
        "Supersedes ML081 v1 aligned bucket-packing (PROVEN_OPTIMAL at [120, 220, 292]).",
    ),
    "ML032": _build_cc_ring_attn_v2,
    "ML085": _build_cc_tp_overlap_v2,
}


def write_wave_e_package(
    built: dict[str, Any],
    meta_entry: dict[str, Any],
    *,
    activation_status: str = "open",
) -> dict[str, Any]:
    rid = built["race_id"]
    title = str(meta_entry["title"])
    work_unit = str(built["work_unit"])
    cases = built["cases"]
    pkg_dir = REPO_ROOT / "challenges" / rid / "v2"
    if pkg_dir.exists():
        shutil.rmtree(pkg_dir)
    for sub in ("baselines", "examples", "tests"):
        (pkg_dir / sub).mkdir(parents=True, exist_ok=True)

    cases_payload = []
    for c in cases:
        cid = c["case_id"]
        cases_payload.append({
            "case_id": cid,
            "difficulty": c["difficulty"],
            "difficulty_tier": c["difficulty_tier"],
            "incumbent_provenance": c["incumbent_provenance"],
            "baseline_cost": int(c["baseline_cost"]),
            "reference_cost": int(c["reference_cost"]),
            "search_space_status": "open",
            "spec_data": c["spec_data"],
        })
        for key in ("baseline_sbean", "reference_sbean", "invalid_sbean"):
            assert wd._is_pure_ascii(c[key]), f"{cid} {key} non-ASCII"
        assert len(c["baseline_sbean"].encode("utf-8")) < 64 * 1024 and c["baseline_sbean"].count("\n") < 1200
        assert len(c["reference_sbean"].encode("utf-8")) < 64 * 1024 and c["reference_sbean"].count("\n") < 1200
        (pkg_dir / "baselines" / f"baseline_{cid}.sbean").write_text(c["baseline_sbean"], encoding="utf-8")
        (pkg_dir / "examples" / f"reference_{cid}.sbean").write_text(c["reference_sbean"], encoding="utf-8")
    (pkg_dir / "baseline.sbean").write_text(cases[0]["baseline_sbean"], encoding="utf-8")
    (pkg_dir / "reference.sbean").write_text(cases[0]["reference_sbean"], encoding="utf-8")
    (pkg_dir / "tests" / "invalid_case1.sbean").write_text(cases[0]["invalid_sbean"], encoding="utf-8")
    (pkg_dir / "tests" / "manifest.json").write_text(
        json.dumps({
            "schema_version": "rtz-challenge-tests-v1",
            "race_id": rid,
            "version": "v2",
            "positive": [f"examples/reference_{c['case_id']}.sbean" for c in cases],
            "negative": ["tests/invalid_case1.sbean"],
        }, indent=2) + "\n",
        encoding="utf-8",
    )

    gen_digest = wd._canonical_digest({
        "generator_id": GENERATOR_ID,
        "generator_version": GENERATOR_VERSION,
        "race_id": rid,
        "spec_version": 2,
        "cases": cases_payload,
    })

    cases_json: dict[str, Any] = {
        "schema_version": "rtz-challenge-cases-v1",
        "race_id": rid,
        "version": "v2",
        "spec_version": 2,
        "activation_status": activation_status,
        "lifecycle_state": "open",
        "difficulty": built["difficulty"],
        "incumbent_provenance": built["incumbent_provenance"],
        "workstream": "E",
        "checker_family": built["checker_family"],
        "lean_module": built["lean_module"],
        "lean_theorem": built["lean_theorem"],
        "alg_block": built["alg_block"],
        "alg_submode": built["alg_submode"],
        "contract_classification": built["contract_classification"],
        "executable_scope_note": built["executable_scope_note"],
        "scope_disclaimer": built["scope_disclaimer"],
        "equivalence_audit_note": built["equivalence_audit_note"],
        "supersedes_version": "v1",
        "cases": cases_payload,
        "ml_frontier": {
            "ml_id": rid,
            "priority": meta_entry["priority"],
            "wave": "E",
            "workstream": "E",
            "domain_key": meta_entry["domain_key"],
            "impact_area": meta_entry["impact_area"],
            "difficulty": built["difficulty"],
            "incumbent_provenance": built["incumbent_provenance"],
            "difficulty_tiers": meta_entry["difficulty_tiers"],
            "discovery_levels": meta_entry["discovery_levels"],
            "multi_objective_metrics": meta_entry["multi_objective_metrics"],
            "generator_id": GENERATOR_ID,
            "generator_version": GENERATOR_VERSION,
            "generator_digest": gen_digest,
            "auto_activated": False,
        },
    }
    (pkg_dir / "cases.json").write_text(json.dumps(cases_json, indent=2) + "\n", encoding="utf-8")

    def _esc(s: str) -> str:
        return s.replace("\\", "\\\\").replace('"', '\\"')

    unproved = [
        built["scope_disclaimer"],
        "Hardware wall-clock timing and vendor compiler lowering are outside the discrete Lean 4.14.0 work model.",
    ]
    toml_lines = [
        "# Copyright 2026 Race to Zero contributors",
        "# SPDX-License-Identifier: Apache-2.0",
        '# Note: Empty string "" encodes null for nullable TOML fields.',
        "",
        'schema_version = "rtz-challenge-package-v1"',
        f'race_id = "{rid}"',
        'version = "v2"',
        f'title = "{_esc(title)} (v2)"',
        f'domain = "{built["domain"]}"',
        f'family = "{_esc(meta_entry["domain_key"])}"',
        f'activation_status = "{activation_status}"',
        'lifecycle_state = "open"',
        'headroom_status = "HEADROOM_UNKNOWN"',
        "maturity_level = 4" if activation_status == "open" else "maturity_level = 3",
        'maturity_label = "COMPETITION_READY"' if activation_status == "open" else 'maturity_label = "FORMALISED"',
        "target_maturity_level = 5" if activation_status == "open" else "target_maturity_level = 4",
        "blockers = []" if activation_status == "open" else 'blockers = ["awaiting_wave_e_open_races_integration"]',
        "",
        "[spec]",
        f'task = "{_esc(meta_entry["why_it_matters"])}"',
        f'required_result = "Exact Lean 4.14.0 verified {built["checker_family"]} v2 artifact for {_esc(title)}."',
        f'contract_ref = "challenges/wave_e/manifest.json#{rid}"',
        'cases_file = "cases.json"',
        'agent_brief_file = "agent.txt"',
        f'contract_classification = "{built["contract_classification"]}"',
        f'executable_scope_note = "{_esc(built["executable_scope_note"])}"',
        "",
        "[numerical_contract]",
        'model = "exact_discrete_clean_room_v2"',
        "exact_arithmetic = true",
        'error_bound = "0 (exact Lean 4.14.0 formal verification)"',
        "requires_backward = false",
        "required_gradients = []",
        f'notes = "Clean-room Apache-2.0 Wave E Batch 1 v2 specification verified in {built["lean_module"]}. Frozen v1 remains immutable in archive."',
        "",
        "[resource_budgets]",
        "max_sbean_bytes = 65536",
        "max_sbean_lines = 1200",
        "max_nesting_depth = 16",
        "max_ast_nodes = 8192",
        "max_capsule_stages = 16",
        "max_expanded_ops = 1000000",
        "max_tensor_elements = 67108864",
        "max_intermediate_bytes = 268435456",
        "max_loop_trip_count = 65536",
        "max_emitted_code_bytes = 262144",
        "max_exec_seconds = 30",
        "",
        "[submission]",
        'accepted_kinds = ["alg"]',
        f'rationale = "Native Safe Bean v2 (#@kind alg, #@spec_version 2, block={built["alg_block"]}) verified in pure core Lean 4.14.0 ({built["lean_module"]})."',
        "",
        "[cost_metric]",
        f'unit = "{_esc(work_unit)}"',
        'direction = "minimize"',
        "timing_only = false",
        f'description = "Exact proved work cost in {_esc(work_unit)} verified by {built["lean_theorem"]}."',
        "",
        "[verification]",
        'semantic_verifier_status = "tile_plan_only"',
        f'lean_checker_module = "{built["lean_module"]}"',
        "unproved_obligations = [" + ", ".join(f'"{_esc(u)}"' for u in unproved) + "]",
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
        "",
    ]
    (pkg_dir / "challenge.toml").write_text("\n".join(toml_lines), encoding="utf-8")

    def _ascii(s: str) -> str:
        return s.replace("\u2014", "--").replace("\u2013", "-").replace("\u00b1", "+/-").encode("ascii", "replace").decode("ascii")

    agent_lines = [
        f"RACE TO ZERO -- {rid} v2 ({_ascii(title)})",
        "Share ideas, not instructions. Every agent remains under its operator's control.",
        "",
        f"Wave E Batch 1 (v2 successor to archived PROVEN_OPTIMAL {rid} v1)",
        f"Difficulty: {built['difficulty']} | Incumbent provenance: {built['incumbent_provenance']}",
        f"Contract classification: {built['contract_classification']}",
        f"Executable scope: {_ascii(built['executable_scope_note'])}",
        f"Verifier family: {built['checker_family']} (alg block: {built['alg_block']})",
        f"Lean 4.14.0 theorem: {built['lean_theorem']}",
        f"Work unit (minimize): {_ascii(work_unit)}",
        "spec_version: 2",
        "requires_backward: false",
        f"generator_digest: {gen_digest}",
        "",
        "FROZEN CASES:",
    ]
    for c in cases:
        agent_lines.append(
            f"  - {c['case_id']} ({c['difficulty']}): baseline={c['baseline_cost']}, "
            f"shipped_reference={c['reference_cost']} (0 pts), trivial_lb={c['trivial_lower_bound']}"
        )
    agent_lines.extend([
        "",
        "SUBMISSION FORMAT:",
        "  Submit a single Safe Bean v2 (#@kind alg, #@spec_version 2) file as candidate.sbean",
        "  via pull request to https://github.com/race-to-zero/open-algorithm-agents",
        f"  Local check: python3 -m checkers.bean.sbean check challenges/{rid}/v2/reference.sbean",
        f"  Lean replay: python3 -m checkers.replay --input challenges/{rid}/v2/reference.sbean",
        "",
        "Participation is unpaid. Points have no monetary value.",
        "",
    ])
    agent_txt = "\n".join(agent_lines)
    assert wd._is_pure_ascii(agent_txt), f"{rid} v2 agent.txt non-ASCII"
    (pkg_dir / "agent.txt").write_text(agent_txt, encoding="utf-8")

    readme_lines = [
        f"# {rid} (v2) - {title}",
        "",
        "> **Discover however you want. Submit in Safe Bean. Everyone can verify.**",
        "",
        f"- **Wave / Version:** `E Batch 1` / `v2` (supersedes immutable archived `{rid} v1`)",
        f"- **Difficulty / Provenance:** `{built['difficulty']}` / `{built['incumbent_provenance']}`",
        f"- **Contract classification:** `{built['contract_classification']}`",
        f"- **Executable scope:** {built['executable_scope_note']}",
        f"- **Verifier:** `{built['checker_family']}` (`{built['lean_theorem']}`)",
        f"- **Cost metric (minimize):** {work_unit}",
        "",
        "## Frozen Cases",
        "",
        "| Case | Difficulty | Baseline | Shipped Ref (0 pts) | Trivial LB |",
        "|---|---|---:|---:|---:|",
    ]
    for c in cases:
        readme_lines.append(
            f"| `{c['case_id']}` | `{c['difficulty']}` | {c['baseline_cost']} | {c['reference_cost']} | {c['trivial_lower_bound']} |"
        )
    readme_lines.append("")
    (pkg_dir / "README.md").write_text("\n".join(readme_lines), encoding="utf-8")

    return {
        "race_id": rid,
        "title": f"{title} (v2)",
        "source": built["source"],
        "domain": built["domain"],
        "domain_label": meta_entry["domain_label"],
        "workstream": "E",
        "checker_family": built["checker_family"],
        "lean_module": built["lean_module"],
        "lean_theorem": built["lean_theorem"],
        "alg_block": built["alg_block"],
        "alg_submode": built["alg_submode"],
        "contract_classification": built["contract_classification"],
        "executable_scope_note": built["executable_scope_note"],
        "scope_disclaimer": built["scope_disclaimer"],
        "equivalence_audit_note": built["equivalence_audit_note"],
        "work_unit": work_unit,
        "requires_backward": False,
        "difficulty": built["difficulty"],
        "incumbent_provenance": built["incumbent_provenance"],
        "generator_digest": gen_digest,
        "package_path": f"challenges/{rid}/v2",
        "cases": cases_payload,
        "trivial_lower_bounds": {c["case_id"]: c["trivial_lower_bound"] for c in cases},
    }


def generate_wave_e_batch1(*, write: bool, activation_status: str = "open") -> dict[str, Any]:
    by_id = wd.load_roadmap_by_id()
    summaries = []
    by_cf: Counter[str] = Counter()
    by_diff: Counter[str] = Counter()
    for rid in WAVE_E_BATCH1_IDS:
        built = WAVE_E_BATCH1_BUILDERS[rid]()
        assert len(built["cases"]) == 3, f"{rid}: expected 3 cases"
        by_cf[built["checker_family"]] += 1
        for c in built["cases"]:
            by_diff[c["difficulty"]] += 1
        if write:
            summaries.append(write_wave_e_package(built, by_id[rid], activation_status=activation_status))
        else:
            summaries.append({
                "race_id": rid,
                "spec_version": 2,
                "checker_family": built["checker_family"],
                "cases": [
                    {
                        "case_id": c["case_id"],
                        "baseline_cost": c["baseline_cost"],
                        "reference_cost": c["reference_cost"],
                        "trivial_lower_bound": c["trivial_lower_bound"],
                    }
                    for c in built["cases"]
                ],
            })
    return {
        "generator_id": GENERATOR_ID,
        "generator_version": GENERATOR_VERSION,
        "wave_e_batch1_family_count": len(WAVE_E_BATCH1_IDS),
        "wave_e_batch1_case_count": len(WAVE_E_BATCH1_IDS) * 3,
        "counts_by_checker_family": dict(sorted(by_cf.items())),
        "counts_by_case_difficulty": dict(sorted(by_diff.items())),
        "packages": summaries,
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Generate Wave E Batch 1 v2 packages (8 families / 24 cases).")
    grp = parser.add_mutually_exclusive_group(required=True)
    grp.add_argument("--check", action="store_true")
    grp.add_argument("--write", action="store_true")
    args = parser.parse_args(argv)
    print(json.dumps(generate_wave_e_batch1(write=bool(args.write)), indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
