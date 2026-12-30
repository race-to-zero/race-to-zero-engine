# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Validator and summary CLI for orthogonal scientific provenance classifications.

Validates ``challenges/provenance/discovery_classifications.json`` (schema
``rtz-discovery-provenance-v1``) and enforces strict separation among the eight
orthogonal scientific provenance tags so that beating a shipped reference,
reproducing a known theorem, finding an instance record, generalizing a
construction, proving a lower bound, establishing optimality, flagging novelty
for review, and completing independent research review are never conflated.

CLI:
    python3 tools/discovery_provenance.py --check
    python3 tools/discovery_provenance.py --summary
    python3 tools/discovery_provenance.py --check --summary --path <file>
"""

from __future__ import annotations

import argparse
from collections import Counter
import json
from pathlib import Path
import re
import sys
from typing import Any, Mapping

REPO_ROOT = Path(__file__).resolve().parent.parent
DEFAULT_CLASSIFICATIONS_PATH = (
    REPO_ROOT / "challenges" / "provenance" / "discovery_classifications.json"
)
SCHEMA_VERSION = "rtz-discovery-provenance-v1"

ALLOWED_CLASSIFICATIONS: tuple[str, ...] = (
    "VERIFIED_IMPROVEMENT",
    "KNOWN_RESULT_REPRODUCED",
    "NEW_INSTANCE_RECORD",
    "GENERALISED_CONSTRUCTION",
    "CERTIFIED_LOWER_BOUND",
    "PROVEN_OPTIMAL",
    "NOVELTY_UNDER_REVIEW",
    "INDEPENDENTLY_REVIEWED_RESEARCH_ADVANCE",
)
ALLOWED_CLASSIFICATIONS_SET = frozenset(ALLOWED_CLASSIFICATIONS)

ALLOWED_CONTRACT_CLASSIFICATIONS = frozenset(
    {
        "complete_problem",
        "mathematical_subproblem",
        "scheduling_abstraction",
        "microbenchmark",
        "tutorial",
    }
)

ALLOWED_REPLICATION_STATUSES = frozenset(
    {
        "not_yet_replicated",
        "single_operator_lean_replayed",
        "independently_replicated",
    }
)

ALLOWED_LEAN_AXIOMS = frozenset({"propext", "Quot.sound", "Classical.choice"})

ALLOWED_COMPARISON_STATUSES = frozenset(
    {
        "strictly_better_verified",
        "strictly_better_unverified_citation",
        "matches_known_result",
        "worse_than_known_result",
        "unestablished",
    }
)

ALLOWED_GENERALIZATION_STATUSES = frozenset(
    {
        "instance_specific",
        "untested",
        "partial_heuristics",
        "verified_family_construction",
    }
)

_HEX64_RE = re.compile(r"^[0-9a-f]{64}$")
_HEX40_RE = re.compile(r"^[0-9a-f]{40}$")

REQUIRED_RECORD_FIELDS: tuple[str, ...] = (
    "case_id",
    "race_id",
    "spec_version",
    "investigation_group",
    "classifications",
    "cost_model",
    "naive_baseline",
    "shipped_reference",
    "previous_incumbent",
    "current_incumbent",
    "best_comparable_published_result",
    "formal_lower_bound",
    "remaining_gap",
    "primary_literature_references",
    "generalization_evidence",
    "independent_replication_status",
    "independent_review_signoff",
    "falsification_signoff",
    "hardware_evidence",
    "contributor_and_lineage",
    "novelty_verdict_note",
)


class ProvenanceValidationError(ValueError):
    """Raised when a discovery provenance document violates schema or invariants."""


def _is_int(value: Any) -> bool:
    return isinstance(value, int) and not isinstance(value, bool)


def _is_nonempty_str(value: Any) -> bool:
    return isinstance(value, str) and len(value.strip()) > 0


def _reject_duplicate_keys(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    obj: dict[str, Any] = {}
    for key, val in pairs:
        if key in obj:
            raise ProvenanceValidationError(f"Duplicate JSON key: {key!r}")
        obj[key] = val
    return obj


def load_classifications_strict(path: Path | str = DEFAULT_CLASSIFICATIONS_PATH) -> dict[str, Any]:
    p = Path(path)
    raw = p.read_text(encoding="utf-8")
    try:
        data = json.loads(raw, object_pairs_hook=_reject_duplicate_keys)
    except json.JSONDecodeError as exc:
        raise ProvenanceValidationError(f"Invalid JSON in {p}: {exc}") from exc
    if not isinstance(data, dict):
        raise ProvenanceValidationError("Root document must be a JSON object")
    return data


def _validate_record(rec: Any, idx: int, seen_cases: set[str]) -> list[str]:
    if not isinstance(rec, Mapping):
        raise ProvenanceValidationError(f"records[{idx}] must be an object")

    missing = [f for f in REQUIRED_RECORD_FIELDS if f not in rec]
    if missing:
        cid = rec.get("case_id", f"index:{idx}")
        raise ProvenanceValidationError(f"{cid}: missing required fields: {missing}")

    cid = rec["case_id"]
    if not _is_nonempty_str(cid):
        raise ProvenanceValidationError(f"records[{idx}]: case_id must be a non-empty string")
    if cid in seen_cases:
        raise ProvenanceValidationError(f"Duplicate case_id: {cid!r}")
    seen_cases.add(cid)

    if not _is_nonempty_str(rec["race_id"]) or not cid.startswith(f"{rec['race_id']}-"):
        raise ProvenanceValidationError(
            f"{cid}: race_id {rec['race_id']!r} does not match case_id prefix"
        )
    if not _is_int(rec["spec_version"]) or rec["spec_version"] < 1:
        raise ProvenanceValidationError(f"{cid}: spec_version must be an integer >= 1")

    # Classifications enum checks
    tags = rec["classifications"]
    if not isinstance(tags, list) or not tags:
        raise ProvenanceValidationError(f"{cid}: classifications must be a non-empty list")
    if len(set(tags)) != len(tags):
        raise ProvenanceValidationError(f"{cid}: duplicate tags in classifications: {tags}")
    unknown_tags = [t for t in tags if not isinstance(t, str) or t not in ALLOWED_CLASSIFICATIONS_SET]
    if unknown_tags:
        raise ProvenanceValidationError(f"{cid}: unknown classification tags: {unknown_tags}")
    tag_set = set(tags)

    # Cost model & contract scope
    cm = rec["cost_model"]
    if not isinstance(cm, Mapping):
        raise ProvenanceValidationError(f"{cid}: cost_model must be an object")
    cc = cm.get("contract_classification")
    if cc not in ALLOWED_CONTRACT_CLASSIFICATIONS:
        raise ProvenanceValidationError(f"{cid}: invalid contract_classification {cc!r}")
    for key in ("metric_unit", "executable_scope_note", "semantic_verifier_status"):
        if not _is_nonempty_str(cm.get(key)):
            raise ProvenanceValidationError(f"{cid}: cost_model.{key} must be a non-empty string")
    if not isinstance(cm.get("require_backward"), bool):
        raise ProvenanceValidationError(f"{cid}: cost_model.require_backward must be boolean")

    # Non-causal guard (e.g., ML014 simultaneous fwd+bwd bilinear tensors)
    causal = cm.get("causal_executability")
    if causal == "NON_CAUSAL_SIMULTANEOUS" and cm.get("claims_causal_training_speedup") is True:
        raise ProvenanceValidationError(
            f"{cid}: non-causal simultaneous tensor cannot claim causal training speedup"
        )

    # Cost baselines & incumbents
    naive = rec["naive_baseline"]
    ref = rec["shipped_reference"]
    prev = rec["previous_incumbent"]
    curr = rec["current_incumbent"]
    for label, obj in (("naive_baseline", naive), ("shipped_reference", ref), ("current_incumbent", curr)):
        if not isinstance(obj, Mapping) or not _is_int(obj.get("cost")) or obj["cost"] < 0:
            raise ProvenanceValidationError(f"{cid}: {label}.cost must be a non-negative integer")
    if prev is not None:
        if not isinstance(prev, Mapping) or not _is_int(prev.get("cost")) or prev["cost"] < 0:
            raise ProvenanceValidationError(f"{cid}: previous_incumbent.cost must be a non-negative integer")
        if not _is_int(prev.get("pr_number")) or prev["pr_number"] < 1:
            raise ProvenanceValidationError(f"{cid}: previous_incumbent.pr_number must be an integer >= 1")
        if prev["cost"] <= curr["cost"]:
            raise ProvenanceValidationError(
                f"{cid}: previous_incumbent.cost ({prev['cost']}) must exceed current_incumbent.cost ({curr['cost']})"
            )

    # Contributor and lineage checks
    lin = rec["contributor_and_lineage"]
    if not isinstance(lin, Mapping):
        raise ProvenanceValidationError(f"{cid}: contributor_and_lineage must be an object")
    if not _is_nonempty_str(lin.get("owner_handle")):
        raise ProvenanceValidationError(f"{cid}: contributor_and_lineage.owner_handle required")
    if not _is_int(lin.get("owner_id")) or lin["owner_id"] < 1:
        raise ProvenanceValidationError(f"{cid}: contributor_and_lineage.owner_id must be int >= 1")
    if not _is_int(lin.get("current_pr_number")) or lin["current_pr_number"] < 1:
        raise ProvenanceValidationError(f"{cid}: contributor_and_lineage.current_pr_number must be int >= 1")
    for k in ("discovery_id", "entry_id", "submission_path", "recorded_at", "theorem"):
        if not _is_nonempty_str(lin.get(k)):
            raise ProvenanceValidationError(f"{cid}: contributor_and_lineage.{k} required")
    sha = lin.get("canonical_sbean_sha256")
    if not isinstance(sha, str) or not _HEX64_RE.match(sha):
        raise ProvenanceValidationError(
            f"{cid}: contributor_and_lineage.canonical_sbean_sha256 must be 64 lowercase hex chars"
        )
    if not isinstance(lin.get("lineage_chain"), list) or not lin["lineage_chain"]:
        raise ProvenanceValidationError(f"{cid}: contributor_and_lineage.lineage_chain must be non-empty")

    # Primary literature refs
    refs = rec["primary_literature_references"]
    if not isinstance(refs, list):
        raise ProvenanceValidationError(f"{cid}: primary_literature_references must be a list")
    for r_idx, lit in enumerate(refs):
        if not isinstance(lit, Mapping):
            raise ProvenanceValidationError(f"{cid}: primary_literature_references[{r_idx}] must be an object")
        for key in ("citation", "date", "verification_status"):
            if not _is_nonempty_str(lit.get(key)):
                raise ProvenanceValidationError(
                    f"{cid}: primary_literature_references[{r_idx}].{key} required"
                )

    # Published result comparison
    pub = rec["best_comparable_published_result"]
    if pub is not None:
        if not isinstance(pub, Mapping):
            raise ProvenanceValidationError(f"{cid}: best_comparable_published_result must be object or null")
        c_status = pub.get("comparison_status")
        if c_status not in ALLOWED_COMPARISON_STATUSES:
            raise ProvenanceValidationError(
                f"{cid}: invalid best_comparable_published_result.comparison_status {c_status!r}"
            )
        if pub.get("value") is not None and (not _is_int(pub["value"]) or pub["value"] < 0):
            raise ProvenanceValidationError(
                f"{cid}: best_comparable_published_result.value must be non-negative int or null"
            )

    # Formal lower bound & remaining gap
    lb = rec["formal_lower_bound"]
    gap = rec["remaining_gap"]
    if lb is None:
        if gap is not None:
            raise ProvenanceValidationError(
                f"{cid}: remaining_gap must be null when formal_lower_bound is null"
            )
    else:
        if not isinstance(lb, Mapping):
            raise ProvenanceValidationError(f"{cid}: formal_lower_bound must be object or null")
        if not _is_int(lb.get("value")) or lb["value"] < 0:
            raise ProvenanceValidationError(f"{cid}: formal_lower_bound.value must be non-negative int")
        if not _is_nonempty_str(lb.get("proof_ref")):
            raise ProvenanceValidationError(f"{cid}: formal_lower_bound.proof_ref required")
        if not _is_nonempty_str(lb.get("theorem")):
            raise ProvenanceValidationError(f"{cid}: formal_lower_bound.theorem required")
        axioms = lb.get("axioms")
        if not isinstance(axioms, list) or not all(isinstance(a, str) for a in axioms):
            raise ProvenanceValidationError(f"{cid}: formal_lower_bound.axioms must be a list of strings")
        bad_axioms = set(axioms) - ALLOWED_LEAN_AXIOMS
        if bad_axioms:
            raise ProvenanceValidationError(
                f"{cid}: non-standard axioms in formal_lower_bound: {sorted(bad_axioms)}"
            )
        if lb["value"] > curr["cost"]:
            raise ProvenanceValidationError(
                f"{cid}: formal_lower_bound.value ({lb['value']}) exceeds current_incumbent.cost ({curr['cost']})"
            )
        expected_gap = curr["cost"] - lb["value"]
        if not _is_int(gap) or gap != expected_gap:
            raise ProvenanceValidationError(
                f"{cid}: remaining_gap ({gap}) != current_incumbent.cost - formal_lower_bound.value ({expected_gap})"
            )

    # Generalization evidence
    gen = rec["generalization_evidence"]
    if not isinstance(gen, Mapping):
        raise ProvenanceValidationError(f"{cid}: generalization_evidence must be an object")
    if gen.get("status") not in ALLOWED_GENERALIZATION_STATUSES:
        raise ProvenanceValidationError(
            f"{cid}: invalid generalization_evidence.status {gen.get('status')!r}"
        )
    if not isinstance(gen.get("larger_scale_tested"), bool):
        raise ProvenanceValidationError(
            f"{cid}: generalization_evidence.larger_scale_tested must be boolean"
        )
    if not _is_nonempty_str(gen.get("notes")):
        raise ProvenanceValidationError(f"{cid}: generalization_evidence.notes required")

    # Replication & review sign-offs
    rep = rec["independent_replication_status"]
    if rep not in ALLOWED_REPLICATION_STATUSES:
        raise ProvenanceValidationError(f"{cid}: invalid independent_replication_status {rep!r}")
    if not isinstance(rec["independent_review_signoff"], bool):
        raise ProvenanceValidationError(f"{cid}: independent_review_signoff must be boolean")
    if not isinstance(rec["falsification_signoff"], bool):
        raise ProvenanceValidationError(f"{cid}: falsification_signoff must be boolean")

    # Hardware evidence guards
    hw = rec["hardware_evidence"]
    if not isinstance(hw, Mapping):
        raise ProvenanceValidationError(f"{cid}: hardware_evidence must be an object")
    for key in ("measured_gpu_speedup", "hardware_speedup_claimed"):
        if not isinstance(hw.get(key), bool):
            raise ProvenanceValidationError(f"{cid}: hardware_evidence.{key} must be boolean")
    if not _is_nonempty_str(hw.get("status")) or not _is_nonempty_str(hw.get("notes")):
        raise ProvenanceValidationError(f"{cid}: hardware_evidence.status and notes required")

    if hw["hardware_speedup_claimed"]:
        if not hw["measured_gpu_speedup"]:
            raise ProvenanceValidationError(
                f"{cid}: hardware_speedup_claimed=true requires measured_gpu_speedup=true (proxy metrics never establish GPU speedups)"
            )
        if not _is_nonempty_str(hw.get("paired_protocol_ref")):
            raise ProvenanceValidationError(
                f"{cid}: hardware_speedup_claimed=true requires paired_protocol_ref"
            )
        if rep != "independently_replicated":
            raise ProvenanceValidationError(
                f"{cid}: hardware_speedup_claimed=true requires independent_replication_status='independently_replicated'"
            )
    if hw["measured_gpu_speedup"] and cc == "scheduling_abstraction":
        if not _is_nonempty_str(hw.get("paired_protocol_ref")):
            raise ProvenanceValidationError(
                f"{cid}: scheduling_abstraction cannot mark measured_gpu_speedup=true without a paired kernel benchmark receipt"
            )

    if not _is_nonempty_str(rec["novelty_verdict_note"]):
        raise ProvenanceValidationError(f"{cid}: novelty_verdict_note required")

    # === Orthogonal classification invariants ===
    if "VERIFIED_IMPROVEMENT" in tag_set:
        if curr["cost"] >= ref["cost"] or curr["cost"] >= naive["cost"]:
            raise ProvenanceValidationError(
                f"{cid}: VERIFIED_IMPROVEMENT requires current_incumbent.cost ({curr['cost']}) < shipped_reference ({ref['cost']}) and naive_baseline ({naive['cost']})"
            )

    if "KNOWN_RESULT_REPRODUCED" in tag_set:
        if pub is None or pub.get("value") is None:
            raise ProvenanceValidationError(
                f"{cid}: KNOWN_RESULT_REPRODUCED requires best_comparable_published_result with non-null value"
            )
        if pub.get("comparison_status") != "matches_known_result":
            raise ProvenanceValidationError(
                f"{cid}: KNOWN_RESULT_REPRODUCED requires comparison_status='matches_known_result'"
            )
        if curr["cost"] != pub["value"]:
            raise ProvenanceValidationError(
                f"{cid}: KNOWN_RESULT_REPRODUCED requires current_incumbent.cost ({curr['cost']}) == published value ({pub['value']})"
            )
        if not any(lit["verification_status"] == "verified_primary" for lit in refs):
            raise ProvenanceValidationError(
                f"{cid}: KNOWN_RESULT_REPRODUCED requires at least one verified_primary literature reference"
            )

    if "NEW_INSTANCE_RECORD" in tag_set:
        if pub is None or pub.get("value") is None:
            raise ProvenanceValidationError(
                f"{cid}: NEW_INSTANCE_RECORD forbidden without comparable published result (never infer novelty from beating a shipped reference)"
            )
        if pub.get("comparison_status") != "strictly_better_verified":
            raise ProvenanceValidationError(
                f"{cid}: NEW_INSTANCE_RECORD requires comparison_status='strictly_better_verified'"
            )
        if curr["cost"] >= pub["value"]:
            raise ProvenanceValidationError(
                f"{cid}: NEW_INSTANCE_RECORD requires current_incumbent.cost ({curr['cost']}) < published value ({pub['value']})"
            )
        if not any(lit["verification_status"] == "verified_primary" for lit in refs):
            raise ProvenanceValidationError(
                f"{cid}: NEW_INSTANCE_RECORD requires at least one verified_primary literature reference"
            )

    if "KNOWN_RESULT_REPRODUCED" in tag_set and "NEW_INSTANCE_RECORD" in tag_set:
        raise ProvenanceValidationError(
            f"{cid}: cannot simultaneously claim KNOWN_RESULT_REPRODUCED and NEW_INSTANCE_RECORD on the same cost model"
        )

    if "GENERALISED_CONSTRUCTION" in tag_set:
        if gen["status"] != "verified_family_construction" or not gen["larger_scale_tested"]:
            raise ProvenanceValidationError(
                f"{cid}: GENERALISED_CONSTRUCTION requires status='verified_family_construction' and larger_scale_tested=true"
            )
        if not _is_nonempty_str(gen.get("proof_or_verification_ref")):
            raise ProvenanceValidationError(
                f"{cid}: GENERALISED_CONSTRUCTION requires proof_or_verification_ref"
            )

    if "CERTIFIED_LOWER_BOUND" in tag_set:
        if lb is None:
            raise ProvenanceValidationError(
                f"{cid}: CERTIFIED_LOWER_BOUND requires non-null formal_lower_bound with proof_ref"
            )

    if "PROVEN_OPTIMAL" in tag_set:
        if "CERTIFIED_LOWER_BOUND" not in tag_set or lb is None:
            raise ProvenanceValidationError(
                f"{cid}: PROVEN_OPTIMAL requires CERTIFIED_LOWER_BOUND and non-null formal_lower_bound"
            )
        if lb["value"] != curr["cost"] or gap != 0:
            raise ProvenanceValidationError(
                f"{cid}: PROVEN_OPTIMAL requires formal_lower_bound.value ({lb['value']}) == current_incumbent.cost ({curr['cost']}) and remaining_gap == 0"
            )
        if rec["falsification_signoff"] is not True:
            raise ProvenanceValidationError(
                f"{cid}: PROVEN_OPTIMAL requires falsification_signoff=true"
            )

    if "INDEPENDENTLY_REVIEWED_RESEARCH_ADVANCE" in tag_set:
        if rep != "independently_replicated":
            raise ProvenanceValidationError(
                f"{cid}: INDEPENDENTLY_REVIEWED_RESEARCH_ADVANCE requires independent_replication_status='independently_replicated'"
            )
        if rec["independent_review_signoff"] is not True:
            raise ProvenanceValidationError(
                f"{cid}: INDEPENDENTLY_REVIEWED_RESEARCH_ADVANCE requires independent_review_signoff=true"
            )
        if not (tag_set & {"NEW_INSTANCE_RECORD", "GENERALISED_CONSTRUCTION", "CERTIFIED_LOWER_BOUND"}):
            raise ProvenanceValidationError(
                f"{cid}: INDEPENDENTLY_REVIEWED_RESEARCH_ADVANCE requires at least one of NEW_INSTANCE_RECORD, GENERALISED_CONSTRUCTION, or CERTIFIED_LOWER_BOUND"
            )

    return tags


def validate_document(doc: Mapping[str, Any]) -> dict[str, Any]:
    if not isinstance(doc, Mapping):
        raise ProvenanceValidationError("Document must be a JSON object")
    if doc.get("schema_version") != SCHEMA_VERSION:
        raise ProvenanceValidationError(
            f"schema_version must be {SCHEMA_VERSION!r}, got {doc.get('schema_version')!r}"
        )
    taxonomy = doc.get("classification_taxonomy")
    if not isinstance(taxonomy, list) or tuple(taxonomy) != ALLOWED_CLASSIFICATIONS:
        raise ProvenanceValidationError(
            f"classification_taxonomy must exactly match {list(ALLOWED_CLASSIFICATIONS)}"
        )

    commits = doc.get("source_commits")
    if not isinstance(commits, Mapping):
        raise ProvenanceValidationError("source_commits must be an object")
    for k in ("open_algorithm_agents_origin_main", "race_to_zero_engine_head", "competition_data_ref"):
        val = commits.get(k)
        if not isinstance(val, str) or not _HEX40_RE.match(val):
            raise ProvenanceValidationError(f"source_commits.{k} must be a 40-char lowercase hex SHA")

    records = doc.get("records")
    if not isinstance(records, list) or not records:
        raise ProvenanceValidationError("records must be a non-empty list")

    seen_cases: set[str] = set()
    counts: Counter[str] = Counter()
    group_counts: Counter[str] = Counter()
    for idx, rec in enumerate(records):
        tags = _validate_record(rec, idx, seen_cases)
        for t in tags:
            counts[t] += 1
        group_counts[rec["investigation_group"]] += 1

    expected_counts = {tag: counts.get(tag, 0) for tag in ALLOWED_CLASSIFICATIONS}
    if "summary_counts" in doc:
        sc = doc["summary_counts"]
        if not isinstance(sc, Mapping):
            raise ProvenanceValidationError("summary_counts must be an object")
        if sc.get("total_records") != len(records):
            raise ProvenanceValidationError(
                f"summary_counts.total_records ({sc.get('total_records')}) != {len(records)}"
            )
        if sc.get("by_classification") != expected_counts:
            raise ProvenanceValidationError(
                f"summary_counts.by_classification mismatch: {sc.get('by_classification')} != {expected_counts}"
            )

    return {
        "schema_version": SCHEMA_VERSION,
        "total_records": len(records),
        "by_classification": expected_counts,
        "by_investigation_group": dict(sorted(group_counts.items())),
    }


def format_summary(summary: Mapping[str, Any]) -> str:
    lines = [
        f"Schema: {summary['schema_version']}",
        f"Total audited discovery records: {summary['total_records']}",
        "",
        "Counts by orthogonal classification:",
    ]
    for tag in ALLOWED_CLASSIFICATIONS:
        lines.append(f"  {tag:<40s} {summary['by_classification'][tag]}")
    lines.append("")
    lines.append("Counts by investigation group:")
    for grp, cnt in summary["by_investigation_group"].items():
        lines.append(f"  {grp:<40s} {cnt}")
    return "\n".join(lines)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Validate and summarize Race to Zero discovery provenance classifications."
    )
    parser.add_argument("--path", type=Path, default=DEFAULT_CLASSIFICATIONS_PATH)
    parser.add_argument("--check", action="store_true", help="Validate schema and invariants.")
    parser.add_argument("--summary", action="store_true", help="Print classification summary counts.")
    args = parser.parse_args(argv)

    if not args.check and not args.summary:
        args.check = True
        args.summary = True

    try:
        doc = load_classifications_strict(args.path)
        summary = validate_document(doc)
    except ProvenanceValidationError as exc:
        print(f"DISCOVERY PROVENANCE VALIDATION: FAIL: {exc}", file=sys.stderr)
        return 1

    if args.check:
        print(
            f"DISCOVERY PROVENANCE VALIDATION: PASS (records={summary['total_records']}, "
            f"proven_optimal={summary['by_classification']['PROVEN_OPTIMAL']}, "
            f"known_reproduced={summary['by_classification']['KNOWN_RESULT_REPRODUCED']}, "
            f"novelty_under_review={summary['by_classification']['NOVELTY_UNDER_REVIEW']})"
        )
    if args.summary:
        print(format_summary(summary))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
