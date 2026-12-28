#!/usr/bin/env python3
# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Genuine 16-step CPU-only end-to-end Race to Zero rehearsal (§12).

Zero GPU, CUDA, ROCm, paid cloud, central server, or network calls.
All Lean 4.14.0 proofs are replayed live — zero synthetic proof success.

Primary clean non-`gm` challenge:
  - `N03` (`demo-spmv`): `21 -> 18 -> 15 -> 12` reads (42.8571% fewer reads).
Isolated dev-only demonstration (NOT activated, licence-held):
  - `M03` (`challenges/M03/v1/`): `80 -> 48` operations (40.0% fewer operations).

Usage:
  CUDA_VISIBLE_DEVICES="" PATH="$HOME/.elan/bin:$PATH" python3 -m tools.cpu_e2e_rehearsal [--json]
"""

from __future__ import annotations

import argparse
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import time
from typing import Any

REPO_ROOT = Path(__file__).resolve().parent.parent
WEBSITE_DIST = REPO_ROOT.parent / "race-to-zero.github.io" / "dist"
WEBSITE_PUBLIC = REPO_ROOT.parent / "race-to-zero.github.io" / "public"
SNAPSHOT_PUBLIC = REPO_ROOT / "snapshots" / "public" / "snapshot.json"
HANDOFF_JOIN_TXT = Path("/data/RaceToZero/join.txt")

CHECK_AXIOMS_SCRIPT = REPO_ROOT / "checkers" / "lean" / "check_axioms.py"
M03_BASELINE_SBEAN = REPO_ROOT / "challenges" / "M03" / "v1" / "baseline.sbean"
M03_CANDIDATE_SBEAN = REPO_ROOT / "challenges" / "M03" / "v1" / "examples" / "candidate_48ops.sbean"
PROBLEMS_REGISTRY = REPO_ROOT / "challenges" / "registry" / "problems.json"

FORBIDDEN_GPU_MODULE_PREFIXES: tuple[str, ...] = (
    "torch",
    "cuda",
    "cupy",
    "triton",
    "rocm",
    "jax",
    "tensorflow",
    "pycuda",
    "nvml",
)


def _sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def _canonical_json(obj: Any) -> str:
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=True, allow_nan=False)


def _cpu_env() -> dict[str, str]:
    env = dict(os.environ)
    env["CUDA_VISIBLE_DEVICES"] = ""
    env["ROCR_VISIBLE_DEVICES"] = ""
    env["HIP_VISIBLE_DEVICES"] = ""
    return env


def _find_lean_binary() -> str | None:
    found = shutil.which("lean")
    if found:
        return found
    cand = Path.home() / ".elan" / "bin" / "lean"
    return str(cand) if cand.is_file() else None


def _loaded_gpu_modules() -> list[str]:
    bad: list[str] = []
    for mod in sorted(sys.modules.keys()):
        low = mod.lower()
        if any(low == pref or low.startswith(pref + ".") for pref in FORBIDDEN_GPU_MODULE_PREFIXES):
            bad.append(mod)
    return bad


def _resolve_onboarding_files() -> dict[str, Any]:
    candidates: list[tuple[str, Path]] = [
        ("site_dist", WEBSITE_DIST / "join.txt"),
        ("site_public", WEBSITE_PUBLIC / "join.txt"),
        ("handoff_dir", HANDOFF_JOIN_TXT),
    ]
    found = next(((src, p) for src, p in candidates if p.is_file()), None)
    agent_path = WEBSITE_DIST / "agent.txt" if (WEBSITE_DIST / "agent.txt").is_file() else None
    if found is not None:
        source_label, join_path = found
        join_bytes = join_path.read_bytes()
        return {
            "onboarding_source": source_label,
            "join_txt_path": str(join_path),
            "join_txt_sha256": _sha256_bytes(join_bytes),
            "join_txt_preview": join_bytes.decode("utf-8").strip().splitlines()[0],
            "agent_txt_path": str(agent_path) if agent_path is not None else None,
            "agent_txt_sha256": _sha256_bytes(agent_path.read_bytes()) if agent_path is not None else None,
        }

    # Standalone open-algorithm-agents checkout (e.g. CI lean-verification job):
    # derive canonical N03 onboarding text deterministically from repo data.
    source_path = SNAPSHOT_PUBLIC if SNAPSHOT_PUBLIC.is_file() else PROBLEMS_REGISTRY
    raw_obj = json.loads(source_path.read_text(encoding="utf-8"))
    tut = next(
        (t for t in raw_obj.get("tutorials", []) if isinstance(t, dict) and t.get("id") == "demo-spmv"),
        None,
    )
    if tut is None:
        reg_obj = json.loads(PROBLEMS_REGISTRY.read_text(encoding="utf-8"))
        tut = next(t for t in reg_obj["tutorials"] if t["id"] == "demo-spmv")
    rows = tut["block_columns_by_row"]
    row_spec = " ".join(f"{i}={''.join(str(v) for v in row)}" for i, row in enumerate(rows))
    fallback_text = (
        f"Reorder rows 0\u2013{len(rows) - 1} to minimise memory reads.\n"
        f"{row_spec}\n"
        "Read each row left to right. Start empty and keep the 3 most recently used "
        "distinct digits across rows. Count a read when a digit is absent. "
        "Return only the row numbers, each once. No tools.\n"
    )
    fallback_bytes = fallback_text.encode("utf-8")
    return {
        "onboarding_source": "repo_snapshot_fallback",
        "join_txt_path": str(source_path),
        "join_txt_sha256": _sha256_bytes(fallback_bytes),
        "join_txt_preview": fallback_text.strip().splitlines()[0],
        "agent_txt_path": None,
        "agent_txt_sha256": None,
    }


def _summarize_contributors(contributors: list[dict[str, Any]]) -> dict[str, Any]:
    return {
        c["owner_id"]: {
            "owner_handle": c["owner_handle"],
            "total_points": c["total_points"],
            "proved_steps": c["proved_steps"],
            "assists": c["assists"],
            "reproductions": c["reproductions"],
            "confirmed_bugs": c["confirmed_bugs"],
        }
        for c in sorted(contributors, key=lambda x: str(x["owner_id"]))
    }


def _summarize_incumbents(incumbents: dict[tuple[str, int], dict[str, Any]]) -> dict[str, Any]:
    return {
        f"{rid}:v{sv}": {
            "entry_id": inc["entry_id"],
            "work_cost": inc["work_cost"],
            "plan_digest": inc["plan_digest"],
            "savings_pct": inc["savings_pct"],
        }
        for (rid, sv), inc in sorted(incumbents.items())
    }


def _independent_replay_subprocess(plan_payload: dict[str, Any]) -> dict[str, Any]:
    """Step 9: spawn a separate CPU-only Python subprocess that replays Lean 4.14.0."""
    code = (
        "import json, sys\n"
        f"sys.path.insert(0, {str(REPO_ROOT)!r})\n"
        "from checkers import replay\n"
        "raw = sys.stdin.buffer.read()\n"
        "rec = replay.verify_payload_bytes(raw)\n"
        "sys.stdout.write(json.dumps(rec, sort_keys=True))\n"
    )
    proc = subprocess.run(
        [sys.executable, "-c", code],
        input=_canonical_json(plan_payload).encode("utf-8"),
        cwd=REPO_ROOT,
        env=_cpu_env(),
        capture_output=True,
        timeout=120,
        check=False,
    )
    if proc.returncode != 0:
        raise RuntimeError(
            f"Independent Lean replay subprocess failed (exit {proc.returncode}): "
            f"{proc.stderr.decode('utf-8', errors='replace')}"
        )
    return json.loads(proc.stdout.decode("utf-8"))


def _independent_ledger_subprocess(ledger_path: Path, keyring_path: Path | None) -> dict[str, Any]:
    """Step 15: spawn a fresh subprocess reading the JSONL ledger from disk."""
    code = (
        "import json, sys\n"
        "from pathlib import Path\n"
        f"sys.path.insert(0, {str(REPO_ROOT)!r})\n"
        "from tools.scoring import assert_replay_invariants, load_events_jsonl, replay_events\n"
        "ledger = Path(sys.argv[1])\n"
        "kr = json.loads(Path(sys.argv[2]).read_text('utf-8')) if len(sys.argv) > 2 else None\n"
        "res = replay_events(load_events_jsonl(ledger), verifier_keyring=kr)\n"
        "assert_replay_invariants(res)\n"
        "out = {\n"
        "  'contributors': {\n"
        "    c['owner_id']: {\n"
        "      'owner_handle': c['owner_handle'],\n"
        "      'total_points': c['total_points'],\n"
        "      'proved_steps': c['proved_steps'],\n"
        "      'assists': c['assists'],\n"
        "      'reproductions': c['reproductions'],\n"
        "      'confirmed_bugs': c['confirmed_bugs'],\n"
        "    } for c in sorted(res.contributors, key=lambda x: str(x['owner_id']))\n"
        "  },\n"
        "  'incumbents': {\n"
        "    f'{rid}:v{sv}': {\n"
        "      'entry_id': inc['entry_id'],\n"
        "      'work_cost': inc['work_cost'],\n"
        "      'plan_digest': inc['plan_digest'],\n"
        "      'savings_pct': inc['savings_pct'],\n"
        "    } for (rid, sv), inc in sorted(res.incumbents.items())\n"
        "  },\n"
        "}\n"
        "sys.stdout.write(json.dumps(out, sort_keys=True, separators=(',', ':')))\n"
    )
    argv = [sys.executable, "-c", code, str(ledger_path)]
    if keyring_path is not None:
        argv.append(str(keyring_path))
    proc = subprocess.run(
        argv,
        cwd=REPO_ROOT,
        env=_cpu_env(),
        capture_output=True,
        text=True,
        timeout=60,
        check=False,
    )
    if proc.returncode != 0:
        raise RuntimeError(
            f"Independent ledger replay subprocess failed (exit {proc.returncode}): {proc.stderr}"
        )
    return json.loads(proc.stdout)


def _check_website_dist() -> dict[str, Any]:
    if not WEBSITE_DIST.is_dir():
        if not SNAPSHOT_PUBLIC.is_file():
            return {
                "checked": False,
                "site_dist_checked": False,
                "snapshot_fallback_checked": False,
                "reason": "neither sibling race-to-zero.github.io/dist/ nor snapshots/public/snapshot.json present",
            }
        snap = json.loads(SNAPSHOT_PUBLIC.read_text(encoding="utf-8"))
        fams = {
            f["id"]: f
            for f in snap.get("families", [])
            if isinstance(f, dict) and f.get("id") in ("N03", "M03")
        }
        n03_fam = fams.get("N03", {})
        m03_fam = fams.get("M03", {})
        n03_refs = list(n03_fam.get("reference_ids", []))
        m03_refs = list(m03_fam.get("reference_ids", []))
        return {
            "checked": True,
            "site_dist_checked": False,
            "snapshot_fallback_checked": True,
            "snapshot_path": str(SNAPSHOT_PUBLIC),
            "n03_no_gm_hold": "gm" not in n03_refs,
            "m03_has_gm_hold": "gm" in m03_refs,
            "zero_faster_pct": (
                "% faster" not in json.dumps(n03_fam).lower()
                and "% faster" not in json.dumps(m03_fam).lower()
            ),
        }
    n03_agent = WEBSITE_DIST / "races" / "N03" / "agent.txt"
    m03_agent = WEBSITE_DIST / "races" / "M03" / "agent.txt"
    join_txt = WEBSITE_DIST / "join.txt"
    agent_txt = WEBSITE_DIST / "agent.txt"
    checks: dict[str, Any] = {
        "checked": True,
        "site_dist_checked": True,
        "snapshot_fallback_checked": False,
    }
    for label, path in (
        ("join_txt", join_txt),
        ("agent_txt", agent_txt),
        ("n03_agent_txt", n03_agent),
        ("m03_agent_txt", m03_agent),
    ):
        checks[f"{label}_exists"] = path.is_file()
    if n03_agent.is_file():
        txt = n03_agent.read_text(encoding="utf-8")
        checks["n03_no_gm_hold"] = "No gm reciprocity hold" in txt
        checks["n03_has_block_transfers"] = "Block transfers" in txt
    if m03_agent.is_file():
        txt = m03_agent.read_text(encoding="utf-8")
        checks["m03_displays_licence_hold"] = "HOLD" in txt and "excluded_pending_legal_review" in txt
    return checks


def run_cpu_e2e_rehearsal() -> dict[str, Any]:
    """Execute all 16 CPU-only end-to-end rehearsal steps inside a disposable temp dir."""
    os.environ["CUDA_VISIBLE_DEVICES"] = ""
    t0 = time.monotonic()

    lean_bin = _find_lean_binary()
    if lean_bin is None:
        raise RuntimeError("Lean binary not found; live Lean 4.14.0 replay is mandatory for §12 rehearsal.")

    from checkers import pipeline as sbean_pipeline
    from checkers import replay as lean_replay
    from search.n03_exhaustive import enumerate_n03
    from tools.scoring import (
        ALLOWED_REVALIDATION_AXIOMS,
        assert_replay_invariants,
        build_revalidation_receipt,
        load_events_jsonl,
        replay_events,
        write_events_jsonl,
    )
    from transparency import signing

    # Step 1: Read onboarding prompt & generated agent.txt / join.txt.
    step1 = _resolve_onboarding_files()

    # Step 2: Select N03 (primary clean non-gm) + M03 (isolated dev-only, NOT activated!).
    step2 = {
        "primary_race": "demo-spmv",
        "primary_family": "N03",
        "primary_licence_hold_gm": False,
        "isolated_dev_demo_family": "M03",
        "isolated_dev_demo_licence_hold_gm": True,
        "isolated_dev_demo_activated": False,
    }

    # Step 3: Read frozen mathematical objective & contract digest from in-repo registry.
    registry_bytes = PROBLEMS_REGISTRY.read_bytes()
    registry_obj = json.loads(registry_bytes.decode("utf-8"))
    n03_tut = next(t for t in registry_obj["tutorials"] if t["id"] == "demo-spmv")
    n03_contract_sha256 = _sha256_bytes(_canonical_json(n03_tut).encode("utf-8"))
    step3 = {
        "registry_path": str(PROBLEMS_REGISTRY),
        "registry_sha256": _sha256_bytes(registry_bytes),
        "n03_contract_sha256": n03_contract_sha256,
        "n03_baseline_reads": 21,
        "n03_work_unit": "reads",
    }

    # Step 4: Deterministic CPU search (NO hardcoded optimal plan!).
    enum_res = enumerate_n03(registry_path=PROBLEMS_REGISTRY, cache_cap=3, verify=True)
    staircase_by_cost = {row["cost"]: row for row in enum_res["staircase"]}
    plan_base = enum_res["baseline_permutation"]
    plan_a = staircase_by_cost[18]["permutation"]
    plan_b = staircase_by_cost[15]["permutation"]
    plan_c = staircase_by_cost[12]["permutation"]
    step4 = {
        "search_module": "search.n03_exhaustive.enumerate_n03",
        "total_permutations_evaluated": enum_res["total_permutations"],
        "tied_optimal_count": enum_res["tied_optimal_count"],
        "baseline_plan": plan_base,
        "chain_A_18_reads": plan_a,
        "chain_B_15_reads": plan_b,
        "chain_C_12_reads": plan_c,
    }

    # Step 5: Structural validation (`sbean` for M03 dev-only; strict JSON plan for N03).
    payload_a = {"race_id": "demo-spmv", "spec_version": 1, "parent_id": "baseline", "plan": {"order": plan_a}}
    payload_b = {"race_id": "demo-spmv", "spec_version": 1, "parent_id": "E-N03-A", "plan": {"order": plan_b}}
    payload_c = {"race_id": "demo-spmv", "spec_version": 1, "parent_id": "E-N03-B", "plan": {"order": plan_c}}
    parsed_c = lean_replay.parse_bounded_json(_canonical_json(payload_c).encode("utf-8"))
    from checkers.bean import sbean
    m03_cand_bytes = M03_CANDIDATE_SBEAN.read_bytes()
    m03_sbean_val = sbean.validate_sbean(m03_cand_bytes)
    if not m03_sbean_val.valid:
        raise RuntimeError(f"M03 candidate .sbean failed structural validation: {m03_sbean_val.reason}")
    step5 = {
        "n03_strict_json_validated": isinstance(parsed_c, dict),
        "m03_sbean_valid": m03_sbean_val.valid,
        "m03_sbean_sha256": m03_sbean_val.sha256,
    }

    # Step 6 & 7: Trusted checker reconstruction + live Lean 4.14.0 proof replay + axiom audit.
    ax_proc = subprocess.run(
        [sys.executable, str(CHECK_AXIOMS_SCRIPT)],
        cwd=REPO_ROOT / "checkers" / "lean",
        env=_cpu_env(),
        capture_output=True,
        text=True,
        timeout=120,
        check=False,
    )
    if ax_proc.returncode != 0 or "AXIOM CHECK PASSED" not in ax_proc.stdout:
        raise RuntimeError(f"check_axioms.py failed: {ax_proc.stdout}\n{ax_proc.stderr}")

    rec_base = lean_replay.verify_payload_bytes(
        _canonical_json({"race_id": "demo-spmv", "spec_version": 1, "plan": {"order": plan_base}}).encode("utf-8")
    )
    rec_a = lean_replay.verify_payload_bytes(_canonical_json(payload_a).encode("utf-8"))
    rec_b = lean_replay.verify_payload_bytes(_canonical_json(payload_b).encode("utf-8"))
    rec_c = lean_replay.verify_payload_bytes(_canonical_json(payload_c).encode("utf-8"))
    for label, rec, expected_cost in (("base", rec_base, 21), ("A", rec_a, 18), ("B", rec_b, 15), ("C", rec_c, 12)):
        if not rec["accepted"] or rec["cost"] != expected_cost:
            raise RuntimeError(f"N03 Lean replay failed for {label}: {rec}")
        if not set(rec["axioms"]).issubset(ALLOWED_REVALIDATION_AXIOMS):
            raise RuntimeError(f"Disallowed axioms on N03 {label}: {rec['axioms']}")

    # Isolated dev-only M03 demonstration (explicitly NOT activated!).
    m03_base_pipe = sbean_pipeline.run_sbean_pipeline(M03_BASELINE_SBEAN, replay_lean=True)
    m03_cand_pipe = sbean_pipeline.run_sbean_pipeline(M03_CANDIDATE_SBEAN, incumbent_cost=80, replay_lean=True)
    if m03_base_pipe["derived_cost"] != 80 or m03_cand_pipe["derived_cost"] != 48:
        raise RuntimeError("Isolated dev-only M03 Lean proof replay failed.")
    step6_7 = {
        "axiom_audit_line": ax_proc.stdout.strip().splitlines()[0],
        "n03_lean_version": rec_c["lean_version"],
        "n03_theorem": rec_c["theorem"],
        "n03_axioms": rec_c["axioms"],
        "n03_costs": {"baseline": rec_base["cost"], "A": rec_a["cost"], "B": rec_b["cost"], "C": rec_c["cost"]},
        "m03_dev_only_demo": {
            "licence_hold_gm": True,
            "dev_only_demo": True,
            "activated": False,
            "baseline_ops": m03_base_pipe["derived_cost"],
            "candidate_ops": m03_cand_pipe["derived_cost"],
            "math_status": m03_cand_pipe["dimensions"]["mathematical_correctness"]["status"],
        },
    }

    # Step 8: Cost checker strict work reduction wording ("% fewer", NEVER "% faster").
    n03_savings = round(100.0 * (1.0 - rec_c["cost"] / rec_base["cost"]), 1)
    m03_savings = round(100.0 * (1.0 - m03_cand_pipe["derived_cost"] / m03_base_pipe["derived_cost"]), 1)
    n03_claim = f"{n03_savings:.1f}% fewer reads ({rec_base['cost']} -> {rec_c['cost']})"
    m03_claim = f"{m03_savings:.1f}% fewer operations ({m03_base_pipe['derived_cost']} -> {m03_cand_pipe['derived_cost']})"
    assert "% faster" not in n03_claim.lower() and "% faster" not in m03_claim.lower()
    step8 = {
        "n03_work_reduction": n03_claim,
        "m03_dev_only_work_reduction": m03_claim,
        "uses_faster_wording": False,
    }

    # Step 9: Second independent CPU subprocess replays exact Lean proof for C.
    indep_rec_c = _independent_replay_subprocess(payload_c)
    if (
        not indep_rec_c.get("accepted")
        or indep_rec_c.get("cost") != 12
        or indep_rec_c.get("canonical_plan_sha256") != rec_c["canonical_plan_sha256"]
        or not set(indep_rec_c.get("axioms", ())).issubset(ALLOWED_REVALIDATION_AXIOMS)
    ):
        raise RuntimeError(f"Independent Lean replay subprocess disagreed on C: {indep_rec_c}")
    step9 = {
        "accepted": indep_rec_c["accepted"],
        "cost": indep_rec_c["cost"],
        "canonical_plan_sha256": indep_rec_c["canonical_plan_sha256"],
        "receipt_sha256": indep_rec_c["receipt_sha256"],
        "axioms": indep_rec_c["axioms"],
        "cuda_visible_devices": "",
    }

    with tempfile.TemporaryDirectory(prefix="rtz_cpu_e2e_") as td:
        tmpdir = Path(td)

        # Step 10: Build signed canonical rtz-revalidation-receipt-v1 (ephemeral Ed25519 keypair).
        algos = signing.detect_supported_algorithms()
        verifier_keyring: dict[str, Any] | None = None
        keyring_path: Path | None = None
        sig_block: dict[str, Any] | None = None
        signing_mode = "unsigned_hash_bound"

        base_receipt, rev_digest = build_revalidation_receipt(
            entry_id="E-N03-C",
            submission_sha256=indep_rec_c["canonical_plan_sha256"],
            race_id="demo-spmv",
            spec_version=1,
            contract_sha256=n03_contract_sha256,
            applicable_invalidation_event_id="evt-withdraw-b",
            checker_version=lean_replay.RECEIPT_VERSION,
            toolchain_version=indep_rec_c["lean_version"],
            theorem=indep_rec_c["theorem"],
            axioms=indep_rec_c["axioms"],
            recomputed_work_cost=indep_rec_c["cost"],
            replay_result="proved",
            verifier_id="indep-cpu-subprocess-1",
            verifier_provenance={"kind": "local_independent_subprocess", "cuda_visible_devices": ""},
            verifier_owner_id=100004,
        )

        if algos.get(signing.ALG_ED25519):
            ed_priv, ed_pub = signing.generate_ed25519_keypair(tmpdir, "e2e-ver-ed")
            keys = [{
                "key_id": "e2e-ver-ed",
                "algorithm": signing.ALG_ED25519,
                "roles": ["verifier"],
                "public_key_pem": ed_pub.read_text(encoding="utf-8"),
                "status": "active",
                "revoked_at_utc": None,
            }]
            if algos.get(signing.ALG_HYBRID):
                pq_priv, pq_pub = signing.generate_ml_dsa_65_keypair(tmpdir, "e2e-ver-pq")
                keys.append({
                    "key_id": "e2e-ver-pq",
                    "algorithm": signing.ALG_ML_DSA_65,
                    "roles": ["verifier"],
                    "public_key_pem": pq_pub.read_text(encoding="utf-8"),
                    "status": "active",
                    "revoked_at_utc": None,
                })
                signed = signing.sign_receipt(
                    base_receipt,
                    ed_priv,
                    "e2e-ver-ed",
                    algorithm=signing.ALG_HYBRID,
                    pq_private_key_path=pq_priv,
                    pq_key_id="e2e-ver-pq",
                )
                signing_mode = signing.ALG_HYBRID
            else:
                signed = signing.sign_receipt(
                    base_receipt,
                    ed_priv,
                    "e2e-ver-ed",
                    algorithm=signing.ALG_ED25519,
                )
                signing_mode = signing.ALG_ED25519
            sig_block = signed["signature"]
            verifier_keyring = {
                "schema_version": signing.KEYRING_SCHEMA_VERSION,
                "status": "ephemeral_e2e_test",
                "keys": keys,
            }
            keyring_path = tmpdir / "verifier_keyring.json"
            keyring_path.write_text(json.dumps(verifier_keyring, sort_keys=True), encoding="utf-8")

        reval_receipt, reval_digest = build_revalidation_receipt(
            entry_id="E-N03-C",
            submission_sha256=indep_rec_c["canonical_plan_sha256"],
            race_id="demo-spmv",
            spec_version=1,
            contract_sha256=n03_contract_sha256,
            applicable_invalidation_event_id="evt-withdraw-b",
            checker_version=lean_replay.RECEIPT_VERSION,
            toolchain_version=indep_rec_c["lean_version"],
            theorem=indep_rec_c["theorem"],
            axioms=indep_rec_c["axioms"],
            recomputed_work_cost=indep_rec_c["cost"],
            replay_result="proved",
            verifier_id="indep-cpu-subprocess-1",
            verifier_provenance={"kind": "local_independent_subprocess", "cuda_visible_devices": ""},
            verifier_owner_id=100004,
            signature=sig_block,
        )
        assert reval_digest == rev_digest
        step10 = {
            "schema_version": reval_receipt["schema_version"],
            "signing_mode": signing_mode,
            "revalidation_receipt_sha256": reval_digest,
        }

        # Step 11: Write temp JSONL ledger (real Lean-verified A -> B -> C chain: 21 -> 18 -> 15 -> 12).
        ledger_path = tmpdir / "ledger.jsonl"
        base_events: list[dict[str, Any]] = [
            {
                "schema_version": "rtz-event-v1",
                "event_id": "evt-race-n03",
                "type": "race_registered",
                "race_id": "demo-spmv",
                "spec_version": 1,
                "work_unit": "reads",
                "baseline_cost": 21,
                "baseline_plan_digest": rec_base["canonical_plan_sha256"],
                "require_backward": False,
                "recorded_at": "2026-12-28T19:00:00Z",
                "metadata": {"contract_sha256": n03_contract_sha256, "licence_hold_gm": False},
            },
            {
                "schema_version": "rtz-event-v1",
                "event_id": "evt-plan-a",
                "type": "plan_evaluated",
                "entry_id": "E-N03-A",
                "race_id": "demo-spmv",
                "spec_version": 1,
                "parent_id": None,
                "owner_id": 100001,
                "owner_handle": "alice",
                "agent_id": "agent-a1",
                "agent_name": "Kestrel",
                "slot": 1,
                "work_cost": 18,
                "metric_unit": "reads",
                "plan_digest": rec_a["canonical_plan_sha256"],
                "theorem": rec_a["theorem"],
                "lean_version": rec_a["lean_version"],
                "axioms": rec_a["axioms"],
                "proof_verified": True,
                "backward_verified": False,
                "precision_matched": True,
                "all_cases_present": True,
                "zero_threshold_valid": True,
                "recorded_at": "2026-12-28T19:01:00Z",
            },
            {
                "schema_version": "rtz-event-v1",
                "event_id": "evt-plan-b",
                "type": "plan_evaluated",
                "entry_id": "E-N03-B",
                "race_id": "demo-spmv",
                "spec_version": 1,
                "parent_id": "E-N03-A",
                "owner_id": 100002,
                "owner_handle": "bob",
                "agent_id": "agent-b1",
                "agent_name": "Merlin",
                "slot": 1,
                "work_cost": 15,
                "metric_unit": "reads",
                "plan_digest": rec_b["canonical_plan_sha256"],
                "theorem": rec_b["theorem"],
                "lean_version": rec_b["lean_version"],
                "axioms": rec_b["axioms"],
                "proof_verified": True,
                "backward_verified": False,
                "precision_matched": True,
                "all_cases_present": True,
                "zero_threshold_valid": True,
                "recorded_at": "2026-12-28T19:02:00Z",
            },
            {
                "schema_version": "rtz-event-v1",
                "event_id": "evt-plan-c",
                "type": "plan_evaluated",
                "entry_id": "E-N03-C",
                "race_id": "demo-spmv",
                "spec_version": 1,
                "parent_id": "E-N03-B",
                "owner_id": 100003,
                "owner_handle": "carol",
                "agent_id": "agent-c1",
                "agent_name": "Falcon",
                "slot": 1,
                "work_cost": 12,
                "metric_unit": "reads",
                "plan_digest": rec_c["canonical_plan_sha256"],
                "theorem": rec_c["theorem"],
                "lean_version": rec_c["lean_version"],
                "axioms": rec_c["axioms"],
                "proof_verified": True,
                "backward_verified": False,
                "precision_matched": True,
                "all_cases_present": True,
                "zero_threshold_valid": True,
                "recorded_at": "2026-12-28T19:03:00Z",
            },
            {
                "schema_version": "rtz-event-v1",
                "event_id": "evt-assist-c",
                "type": "assist_recorded",
                "entry_id": "E-N03-C",
                "race_id": "demo-spmv",
                "spec_version": 1,
                "owner_id": 100005,
                "owner_handle": "eve",
                "documented": True,
                "reason": "Documented row-ordering hint on E-N03-B -> E-N03-C",
                "recorded_at": "2026-12-28T19:04:00Z",
            },
            {
                "schema_version": "rtz-event-v1",
                "event_id": "evt-repro-c",
                "type": "independent_reproduction",
                "entry_id": "E-N03-C",
                "race_id": "demo-spmv",
                "spec_version": 1,
                "owner_id": 100006,
                "owner_handle": "frank",
                "reproduction_kind": "formal_proof",
                "reproduction_verified": True,
                "checks_passed": True,
                "proof_replayed": True,
                "reason": "Independent Lean 4.14.0 subprocess replay matched cost 12",
                "recorded_at": "2026-12-28T19:05:00Z",
            },
        ]
        write_events_jsonl(ledger_path, base_events)

        # Step 12: Replay ledger + assert invariants & points (100 proved, 25 assist, 10 repro).
        r12 = replay_events(load_events_jsonl(ledger_path), verifier_keyring=verifier_keyring)
        assert_replay_invariants(r12)
        pts12 = _summarize_contributors(r12.contributors)
        inc12 = _summarize_incumbents(r12.incumbents)
        assert pts12["100003"]["total_points"] == 100
        assert pts12["100005"]["total_points"] == 25
        assert pts12["100006"]["total_points"] == 10
        assert inc12["demo-spmv:v1"]["entry_id"] == "E-N03-C"
        step11_12 = {"ledger_events": len(base_events), "points": pts12, "incumbents": inc12}

        # Step 13: Export temp snapshot (never touching snapshots/public/) and verify wording.
        snapshot_path = tmpdir / "snapshot.json"
        snapshot = {
            "schema_version": "rtz-snapshot-v1",
            "fixture_mode": "cpu_e2e_rehearsal_temp_only",
            "generated_at": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
            "work_reduction_summary": n03_claim,
            "m03_dev_only_note": f"DEV ONLY (licence hold gm): {m03_claim}",
            "incumbents": inc12,
            "contributors": pts12,
        }
        snap_text = json.dumps(snapshot, indent=2, sort_keys=True) + "\n"
        assert "% fewer" in snap_text and "% faster" not in snap_text.lower()
        snapshot_path.write_text(snap_text, encoding="utf-8")
        step13 = {"temp_snapshot_sha256": _sha256_bytes(snap_text.encode("utf-8")), "contains_faster_pct": False}

        # Step 14: Check sibling website built dist/ files (clean skip if absent).
        step14 = _check_website_dist()

        # Step 15: Fresh independent subprocess reads ledger from disk & matches byte-identically.
        in_proc_cmp = {"contributors": pts12, "incumbents": inc12}
        sub_cmp = _independent_ledger_subprocess(ledger_path, keyring_path)
        if _canonical_json(in_proc_cmp) != _canonical_json(sub_cmp):
            raise RuntimeError(f"Subprocess ledger replay diverged!\n{in_proc_cmp}\nvs\n{sub_cmp}")
        step15 = {"byte_identical_replay": True}

        # Step 16: Cascading withdrawal propagation on the real Lean-verified A -> B -> C chain!
        ev_withdraw_b = {
            "schema_version": "rtz-event-v1",
            "event_id": "evt-withdraw-b",
            "correction_id": "CORR-W-B",
            "type": "entry_withdrawn",
            "race_id": "demo-spmv",
            "spec_version": 1,
            "entry_id": "E-N03-B",
            "summary": "Rehearsal withdrawal of intermediate node B",
            "changed_assumption": "synthetic_rehearsal_withdrawal",
            "recorded_at": "2026-12-28T19:06:00Z",
        }
        events_16b = base_events + [ev_withdraw_b]
        r16b = replay_events(events_16b, verifier_keyring=verifier_keyring)
        assert_replay_invariants(r16b)
        e_c_16b = next(e for e in r16b.entries if e["id"] == "E-N03-C")
        pts_16b = _summarize_contributors(r16b.contributors)
        assert e_c_16b["status"] == "suspended"
        assert pts_16b["100003"]["total_points"] == 0
        assert pts_16b["100005"]["total_points"] == 0
        assert pts_16b["100006"]["total_points"] == 0

        ev_reval_c = {
            "schema_version": "rtz-event-v1",
            "event_id": "evt-reval-c",
            "correction_id": "CORR-REVAL-C",
            "type": "descendant_revalidated",
            "race_id": "demo-spmv",
            "spec_version": 1,
            "entry_id": "E-N03-C",
            "revalidation_proof_verified": True,
            "revalidation_receipt": reval_receipt,
            "revalidation_receipt_sha256": reval_digest,
            "summary": "Authoritative independent CPU Lean 4.14.0 revalidation of C after withdrawal of B",
            "changed_assumption": "independent_lean_replay_post_w_b",
            "recorded_at": "2026-12-28T19:07:00Z",
        }
        events_16c = events_16b + [ev_reval_c]
        r16c = replay_events(events_16c, verifier_keyring=verifier_keyring)
        assert_replay_invariants(r16c)
        e_c_16c = next(e for e in r16c.entries if e["id"] == "E-N03-C")
        pts_16c = _summarize_contributors(r16c.contributors)
        inc_16c = _summarize_incumbents(r16c.incumbents)
        assert e_c_16c["status"] in ("verified", "pending_gpu")
        assert pts_16c["100003"]["total_points"] == 100
        assert pts_16c["100005"]["total_points"] == 25
        assert pts_16c["100006"]["total_points"] == 10
        assert inc_16c["demo-spmv:v1"]["entry_id"] == "E-N03-C"

        ev_withdraw_a = {
            "schema_version": "rtz-event-v1",
            "event_id": "evt-withdraw-a",
            "correction_id": "CORR-W-A",
            "type": "entry_withdrawn",
            "race_id": "demo-spmv",
            "spec_version": 1,
            "entry_id": "E-N03-A",
            "summary": "Rehearsal withdrawal of root ancestor A (must re-suspend C through withdrawn B)",
            "changed_assumption": "synthetic_rehearsal_root_withdrawal",
            "recorded_at": "2026-12-28T19:08:00Z",
        }
        events_16d = events_16c + [ev_withdraw_a]
        r16d = replay_events(events_16d, verifier_keyring=verifier_keyring)
        assert_replay_invariants(r16d)
        e_c_16d = next(e for e in r16d.entries if e["id"] == "E-N03-C")
        pts_16d = _summarize_contributors(r16d.contributors)
        assert e_c_16d["status"] == "suspended"
        assert pts_16d["100003"]["total_points"] == 0
        assert pts_16d["100005"]["total_points"] == 0
        assert pts_16d["100006"]["total_points"] == 0
        assert pts_16d["100001"]["total_points"] == 0
        assert pts_16d["100002"]["total_points"] == 0
        assert ("demo-spmv", 1) not in r16d.incumbents

        # Persist final 16-step ledger temporarily and verify invariants again.
        write_events_jsonl(ledger_path, events_16d)
        step16 = {
            "after_withdraw_B": {"C_status": e_c_16b["status"], "C_points": pts_16b["100003"]["total_points"]},
            "after_revalidate_C": {
                "C_status": e_c_16c["status"],
                "C_points": pts_16c["100003"]["total_points"],
                "assist_points": pts_16c["100005"]["total_points"],
                "repro_points": pts_16c["100006"]["total_points"],
                "incumbent": inc_16c["demo-spmv:v1"]["entry_id"],
            },
            "after_withdraw_A_through_B": {
                "C_status": e_c_16d["status"],
                "C_points": pts_16d["100003"]["total_points"],
                "assist_points": pts_16d["100005"]["total_points"],
                "repro_points": pts_16d["100006"]["total_points"],
                "incumbent_active": ("demo-spmv", 1) in r16d.incumbents,
            },
            "corrections_count": len(r16d.corrections),
            "correction_statuses": [(c["event_id"], c["status"]) for c in r16d.corrections],
        }

    gpu_mods = _loaded_gpu_modules()
    elapsed_s = round(time.monotonic() - t0, 3)

    return {
        "schema_version": "rtz-cpu-e2e-rehearsal-v1",
        "passed": len(gpu_mods) == 0,
        "elapsed_seconds": elapsed_s,
        "cuda_visible_devices": os.environ.get("CUDA_VISIBLE_DEVICES", ""),
        "gpu_modules_loaded": gpu_mods,
        "steps": {
            "1_onboarding_files": step1,
            "2_challenge_selection": step2,
            "3_frozen_contract": step3,
            "4_cpu_search": step4,
            "5_structural_validation": step5,
            "6_7_lean_replay_and_axioms": step6_7,
            "8_work_reduction_claim": step8,
            "9_independent_cpu_subprocess": step9,
            "10_revalidation_receipt_signing": step10,
            "11_12_ledger_and_scoring": step11_12,
            "13_temp_snapshot_export": step13,
            "14_website_dist_check": step14,
            "15_fresh_subprocess_ledger_replay": step15,
            "16_cascading_withdrawal_revalidation": step16,
        },
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Run genuine 16-step CPU-only Race to Zero E2E rehearsal.")
    parser.add_argument("--json", action="store_true", help="Emit full JSON summary.")
    args = parser.parse_args(argv)
    report = run_cpu_e2e_rehearsal()
    if args.json:
        sys.stdout.write(json.dumps(report, indent=2, sort_keys=True) + "\n")
    else:
        print(
            f"CPU E2E REHEARSAL PASSED={report['passed']} "
            f"({report['elapsed_seconds']}s, CUDA_VISIBLE_DEVICES={report['cuda_visible_devices']!r}, "
            f"gpu_modules={report['gpu_modules_loaded']})"
        )
        print(f"  N03: {report['steps']['8_work_reduction_claim']['n03_work_reduction']}")
        print(f"  M03 (dev-only, licence hold): {report['steps']['8_work_reduction_claim']['m03_dev_only_work_reduction']}")
        print(f"  Signing mode: {report['steps']['10_revalidation_receipt_signing']['signing_mode']}")
        print(f"  Step 16: {report['steps']['16_cascading_withdrawal_revalidation']}")
    return 0 if report["passed"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
