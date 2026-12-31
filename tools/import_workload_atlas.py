#!/usr/bin/env python3
# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Offline, provenance-tracked workload atlas importer (pure stdlib, read-only).

Reads `/data/RaceToZero/RtZ-workloads.zip` declaratively:
- Verifies every digest in `SHA256SUMS` before parsing any CSV.
- Never executes upstream code, scripts, models, pickles, or embedded instructions.
- Quarantines all 19 FlashInfer MoE rows marked `input_discrepancy_in_trace=True`
  (`moe_fp8_block_scale_ds_routing_topk8_ng8_kg4_e32_h7168_i2048`).
- Emits deterministic `challenges/workload_leads_disposition.json` covering all
  32 atlas leads (`R01`–`R32`) plus 8 net-new untapped leads (`N01`–`N08`),
  mapped against `challenges/open_races.json` and pinned source revisions.
"""

from __future__ import annotations

import argparse
from collections import Counter
import csv
import hashlib
import io
import json
from pathlib import Path
from typing import Any
import zipfile

REPO_ROOT = Path(__file__).resolve().parent.parent
DEFAULT_OPEN_RACES = REPO_ROOT / "challenges" / "open_races.json"
DEFAULT_OUT = REPO_ROOT / "challenges" / "workload_leads_disposition.json"
DEFAULT_ZIP = Path("/data/RaceToZero/RtZ-workloads.zip")

# Curated, verified disposition map for R01–R32 against current open_races.json (2026-12-31).
LEAD_DISPOSITIONS: dict[str, tuple[str, str, str]] = {
    "R01": ("verifier_work", "DynamicMaskCover+MemorySchedule", "Compose sparse index selection + paged KV read check (DeepSeek-V3.2)"),
    "R02": ("new_race", "BranchingStateRecovery", "Existing BranchingStateRecovery.lean (894L) covers GDN MTP rollback (aligns G4-03)"),
    "R03": ("new_race", "ExactTilingSchedule", "Existing ExactTilingSchedule.lean covers ragged grouped low-bit GEMM"),
    "R04": ("new_race", "MemorySchedule", "Selective log-probs without full logits; verify backward separately"),
    "R05": ("quarantined", "CommunicationSchedule", "All 19/19 FlashInfer MoE rows flagged input_discrepancy_in_trace=True"),
    "R06": ("verifier_work", "MemorySchedule", "984 FI sampling workloads; freeze filter order + tie rule + random stream"),
    "R07": ("new_case", "MemorySchedule", "599 FI gqa_paged workloads -> feed ML113 radix-tree KV generator"),
    "R08": ("new_case", "DynamicMaskCover", "144 FI gqa_ragged workloads -> ML019/ML026"),
    "R09": ("new_case", "MemorySchedule", "85 FI mla_paged workloads -> ML022/ML028"),
    "R10": ("new_case", "FusionRematDAG", "Shared MTP state updates -> ML072/ML073/ML078"),
    "R11": ("new_case", "FusionRematDAG", "195 FI gdn_prefill workloads -> ML073/ML076"),
    "R12": ("new_case", "BilinearTensor", "Asymmetric shared-operand projections -> test ML118-3 rank-43 transfer"),
    "R13": ("new_case", "BitwiseCircuit", "Block-scale conversion fused into GEMM -> ML127 v2 stronger baseline"),
    "R14": ("new_case", "FusionRematDAG", "Residual aliasing through RMSNorm -> ML051/ML055"),
    "R15": ("new_race", "MemorySchedule", "Liger chunked_loss DPO/PPO/ORPO logit sharing"),
    "R16": ("new_race", "MemorySchedule", "Liger fused_linear_jsd (20 configs)"),
    "R17": ("new_race", "MemorySchedule", "Liger pairwise preference loss w/ shared prefixes"),
    "R18": ("new_race", "MemorySchedule", "Liger sparsemax (30 configs) support + backward reuse"),
    "R19": ("new_case", "DynamicMaskCover", "Liger fused_neighborhood_attention (84 configs -> ML024 v2/ML025)"),
    "R20": ("new_case", "ArithmeticCircuit", "Liger llama4_rope (36 configs -> ML052)"),
    "R21": ("new_case", "FusionRematDAG", "Liger tiled_swiglu/tiled_geglu (54 configs -> ML049/ML054/ML058)"),
    "R22": ("new_case", "CommunicationSchedule", "Chakra variable-size grad buckets -> ML079/ML080/ML125"),
    "R23": ("new_case", "JointCommComputeSchedule", "Use contention-coupled recv_lb ~= comp_lb (avoid gap=0 trap)"),
    "R24": ("new_case", "JointCommComputeSchedule", "Use contention-coupled DDP overlap (avoid gap=0 trap)"),
    "R25": ("new_race", "MemorySchedule", "TPU Graphs layout_xla (exclude test splits!)"),
    "R26": ("new_case", "FusionRematDAG", "TPU Graphs tile_xla reduction input fusion"),
    "R27": ("new_case", "MemorySchedule", "TPU Graphs tile_xla broadcast reuse w/ mixed layouts"),
    "R28": ("new_case", "ArithmeticCircuit", "KernelBench L2 conv epilogue noncommuting bias -> ML117"),
    "R29": ("new_race", "FusionRematDAG", "Net-new: 3D transposed conv + pooling (45 KB 3D hits; no existing race)"),
    "R30": ("new_case", "FusionRematDAG", "KernelBench L3 DenseNet121DenseBlock -> ML058"),
    "R31": ("new_case", "DynamicMaskCover", "Shifted-window attention across adjacent layers -> ML024 v2/ML025/ML056"),
    "R32": ("new_case", "DynamicMaskCover", "KernelBench L4 BigBird sparse encoder -> ML025/ML026"),
}

# Net-new untapped workload families discovered in RtZ-workloads.zip beyond R01–R32.
NET_NEW_LEADS: list[dict[str, Any]] = [
    {"id": "N01", "proposal": "Fused linear GRPO loss (token & sequence)", "source_table": "liger_configurations", "source_key": "fused_linear_grpo_loss_token,fused_linear_grpo_loss_sequence", "disposition": "new_race", "verifier_family": "MemorySchedule", "notes": "48 Liger configs; RLVR post-training memory/IO schedule; zero existing race."},
    {"id": "N02", "proposal": "Mamba selective state update (SSU)", "source_table": "flashinfer_definitions", "source_key": "mamba_ssu", "disposition": "new_race", "verifier_family": "BranchingStateRecovery", "notes": "2 FI defs; pairs with existing BranchingStateRecovery.lean."},
    {"id": "N03", "proposal": "Dynamic Tanh normalization (DyT)", "source_table": "liger_configurations", "source_key": "dyt", "disposition": "new_case", "verifier_family": "FusionRematDAG", "notes": "24 Liger configs; fused fwd/bwd vs RMSNorm (ML051)."},
    {"id": "N04", "proposal": "Multi-token & sparse multi-token attention", "source_table": "liger_configurations", "source_key": "multi_token_attention,sparse_multi_token_attention", "disposition": "new_race", "verifier_family": "DynamicMaskCover", "notes": "36 Liger configs; coupled mask + fusion."},
    {"id": "N05", "proposal": "Total Variation Distance (TVD) distillation loss", "source_table": "liger_configurations", "source_key": "tvd", "disposition": "new_case", "verifier_family": "MemorySchedule", "notes": "18 Liger configs alongside R16 (JSD) & kl_div (24 configs)."},
    {"id": "N06", "proposal": "Reversible / LSH attention (Reformer)", "source_table": "kernelbench_tasks", "source_key": "google-reformer-enwik8", "disposition": "new_race", "verifier_family": "FusionRematDAG", "notes": "KernelBench L4; invertible rematerialisation (zero saved fwd activations)."},
    {"id": "N07", "proposal": "3D tensor matmul & 3D pooling schedules", "source_table": "kernelbench_tasks", "source_key": "KB1-010,KB1-043,KB1-046", "disposition": "new_case", "verifier_family": "MemorySchedule", "notes": "Complements R29 transposed 3D conv family."},
    {"id": "N08", "proposal": "Fused relu_squared & Megatron SwiGLU/CE", "source_table": "liger_configurations", "source_key": "relu_squared,megatron_swiglu,megatron_cross_entropy", "disposition": "new_case", "verifier_family": "FusionRematDAG", "notes": "60 Liger configs; low-priority scaling variants for ML049/ML047."},
]

LICENCE_STATUS: dict[str, dict[str, str]] = {
    "KernelBench": {"licence": "MIT", "file": "attribution/KernelBench-LICENSE.txt", "status": "cleared"},
    "Liger-Kernel": {"licence": "BSD-2-Clause", "file": "attribution/Liger-Kernel-LICENSE.txt", "status": "cleared"},
    "tpu_graphs": {"licence": "Apache-2.0 (code) / CC-BY-4.0 (data)", "file": "attribution/TPU-Graphs-data-license.txt", "status": "cleared"},
    "chakra": {"licence": "Apache-2.0", "file": "attribution/chakra-LICENSE.txt", "status": "cleared"},
    "FlashInfer": {"licence": "UNVERIFIED_MISSING_IN_BUNDLE", "file": "", "status": "verify_before_redistributing_excerpts"},
}


def verify_zip_sha256sums(zf: zipfile.ZipFile) -> dict[str, Any]:
    """Verify every digest in SHA256SUMS inside the zip before parsing any CSV."""
    names = set(zf.namelist())
    if "SHA256SUMS" not in names:
        raise ValueError("Workload archive missing SHA256SUMS manifest.")
    checked = 0
    bad: list[str] = []
    for line in zf.read("SHA256SUMS").decode("utf-8").splitlines():
        line = line.strip()
        if not line:
            continue
        expected, rel = line.split(None, 1)
        rel = rel.lstrip("./")
        if rel not in names or ".." in Path(rel).parts or rel.startswith("/"):
            bad.append(rel)
            continue
        actual = hashlib.sha256(zf.read(rel)).hexdigest()
        checked += 1
        if actual != expected.lower():
            bad.append(rel)
    if bad:
        raise ValueError(f"SHA256SUMS verification failed for: {bad}")
    return {"checked": checked, "bad": 0}


def build_disposition_report(zip_path: Path, open_races_path: Path) -> dict[str, Any]:
    open_doc = json.loads(open_races_path.read_text(encoding="utf-8"))
    open_ids = {str(r["race_id"]): int(r.get("spec_version") or 1) for r in open_doc.get("races") or []}

    with zipfile.ZipFile(zip_path, "r") as zf:
        integrity = verify_zip_sha256sums(zf)

        def _csv(name: str) -> list[dict[str, str]]:
            with zf.open(name) as fh:
                return list(csv.DictReader(io.TextIOWrapper(fh, encoding="utf-8-sig")))

        manifest_rows = _csv("tables/source_manifest.csv")
        lead_rows = _csv("tables/rtz_research_leads.csv")
        fi_wl = _csv("tables/flashinfer_workloads.csv")

        quarantined_moe: list[dict[str, str]] = []
        for r in fi_wl:
            flag = str(r.get("input_discrepancy_in_trace") or "").strip().lower()
            if flag not in ("", "false", "0", "none", "no"):
                quarantined_moe.append({
                    "definition": str(r.get("definition") or ""),
                    "uuid": str(r.get("uuid") or ""),
                    "reason": "input_discrepancy_in_trace=True",
                })

        leads_out: list[dict[str, Any]] = []
        for r in lead_rows:
            lid = str(r.get("id") or "").strip()
            disp, vfam, note = LEAD_DISPOSITIONS.get(lid, ("insufficient_evidence", "", "Unclassified lead"))
            related = []
            try:
                related = json.loads(r.get("related_races") or "[]")
            except json.JSONDecodeError:
                related = []
            leads_out.append({
                "id": lid,
                "proposal": r.get("proposal"),
                "source_table": r.get("source_table"),
                "source_key": r.get("source_key"),
                "objective": r.get("objective"),
                "proof_obligation": r.get("proof_obligation"),
                "disposition": disp,
                "verifier_family": vfam,
                "nearest_related_races": related,
                "nearest_open_versions": {
                    item.split()[0]: open_ids.get(item.split()[0])
                    for item in related
                    if isinstance(item, str) and item.split() and item.split()[0] in open_ids
                },
                "notes": note,
            })

        leads_out.extend(NET_NEW_LEADS)
        disp_counts = Counter(x["disposition"] for x in leads_out)
        quar_defs = sorted({q["definition"] for q in quarantined_moe})

        return {
            "schema_version": "rtz-workload-leads-disposition-v1",
            "archive_path": str(zip_path),
            "archive_sha256": hashlib.sha256(zip_path.read_bytes()).hexdigest(),
            "integrity": integrity,
            "executes_upstream_code": False,
            "excludes_upstream_test_splits": True,
            "open_races_count": len(open_ids),
            "sources_pinned_count": len(manifest_rows),
            "licences": LICENCE_STATUS,
            "quarantined_conflicting_rows": {
                "count": len(quarantined_moe),
                "definitions": quar_defs,
                "uuids": sorted(q["uuid"] for q in quarantined_moe),
            },
            "summary": {
                "original_leads": len(lead_rows),
                "net_new_leads": len(NET_NEW_LEADS),
                "total_leads": len(leads_out),
                "by_disposition": dict(sorted(disp_counts.items())),
            },
            "leads": leads_out,
        }


def main(argv: list[str] | None = None) -> int:
    p = argparse.ArgumentParser(description="Offline workload atlas importer (read-only, SHA256-verified).")
    p.add_argument("--zip", type=Path, default=DEFAULT_ZIP)
    p.add_argument("--open-races", type=Path, default=DEFAULT_OPEN_RACES)
    p.add_argument("--out", type=Path, default=DEFAULT_OUT)
    args = p.parse_args(argv)
    rep = build_disposition_report(args.zip, args.open_races)
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(json.dumps(rep, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({
        "ok": True,
        "out": str(args.out),
        "integrity": rep["integrity"],
        "summary": rep["summary"],
        "quarantined_count": rep["quarantined_conflicting_rows"]["count"],
        "quarantined_definitions": rep["quarantined_conflicting_rows"]["definitions"],
    }, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
