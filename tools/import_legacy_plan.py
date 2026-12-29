#!/usr/bin/env python3
# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Deterministic, offline, one-way converter from legacy N03 v2 / O02 v1 plan.json to native .sbean v2 (#@kind alg).

Never wraps JSON inside `.sbean`: emits genuine typed declarative `#@kind alg`
programs (`perm`/`schedule` for N03 v2; `network`/`cert` for O02 v1), validates
and canonicalizes through `checkers.bean.sbean`, asserts exact lowered race-IR
equality, and optionally runs authoritative Lean 4.14.0 kernel replay.

Usage:
    python3 -m tools.import_legacy_plan --input plan.json --output candidate.sbean
    python3 -m tools.import_legacy_plan --input baseline.json --case O02-1 --output baseline_O02-1.sbean --verify-lean
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass
import json
from pathlib import Path
import re
import sys
from typing import Any, Mapping, Sequence

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from challenges.registry.validator import ValidationError, load_json_strict
from checkers.bean.sbean import (
    SBeanError,
    canonicalize_sbean,
    lower_sbean_to_race_ir,
    validate_sbean,
)

_N03_V2_CASE_ROWS: dict[str, int] = {"N03-1": 16, "N03-2": 32, "N03-3": 64}
_O02_V1_CASE_SPECS: dict[str, tuple[int, int]] = {
    "O02-1": (16, 3),
    "O02-2": (32, 5),
    "O02-3": (64, 8),
}
_IDENT_RE = re.compile(r"^[A-Za-z_][A-Za-z0-9_]*$")
_PARENT_RE = re.compile(r"^[A-Za-z0-9][A-Za-z0-9._-]{0,63}$")


class LegacyImportError(ValueError):
    """Raised fail-closed when a legacy plan.json cannot be converted soundly."""


@dataclass(frozen=True)
class ImportResult:
    race_id: str
    header_race: str
    spec_version: int
    case_id: str
    parent_id: str
    sbean_text: str
    canonical_sbean_sha256: str
    lowered_ir_sha256: str
    lowered_ir: dict[str, Any]
    lean_verified: bool | None = None
    lean_cost: int | None = None
    lean_theorem: str | None = None
    lean_axioms: tuple[str, ...] | None = None

    def to_dict(self) -> dict[str, Any]:
        return {
            "race_id": self.race_id,
            "header_race": self.header_race,
            "spec_version": self.spec_version,
            "case_id": self.case_id,
            "parent_id": self.parent_id,
            "canonical_sbean_sha256": self.canonical_sbean_sha256,
            "lowered_ir_sha256": self.lowered_ir_sha256,
            "lean_verified": self.lean_verified,
            "lean_cost": self.lean_cost,
            "lean_theorem": self.lean_theorem,
            "lean_axioms": list(self.lean_axioms) if self.lean_axioms is not None else None,
        }


def _require_strict_int(val: Any, label: str) -> int:
    if isinstance(val, bool) or not isinstance(val, int):
        raise LegacyImportError(f"{label} must be an integer, got {type(val).__name__}")
    return val


def _require_int_list(val: Any, label: str) -> list[int]:
    if not isinstance(val, list):
        raise LegacyImportError(f"{label} must be a list of integers")
    return [_require_strict_int(item, f"{label}[{idx}]") for idx, item in enumerate(val)]


def _require_wire_list(val: Any, label: str) -> list[list[int]]:
    if not isinstance(val, list):
        raise LegacyImportError(f"{label} must be a list of [i, j] wire pairs")
    wires: list[list[int]] = []
    for idx, pair in enumerate(val):
        if not isinstance(pair, (list, tuple)) or len(pair) != 2:
            raise LegacyImportError(f"{label}[{idx}] must be a 2-element [i, j] pair")
        a = _require_strict_int(pair[0], f"{label}[{idx}][0]")
        b = _require_strict_int(pair[1], f"{label}[{idx}][1]")
        wires.append([a, b])
    return wires


def _normalize_parent(parent: Any) -> str:
    if parent is None:
        return "none"
    if not isinstance(parent, str) or not parent.strip():
        raise LegacyImportError(f"Invalid parent_id: {parent!r}")
    p = parent.strip()
    if p in ("none", "baseline"):
        return p
    if ".." in p or not _PARENT_RE.match(p):
        raise LegacyImportError(f"Invalid parent_id token: {p!r}")
    return p


def _default_alg_name(header_race: str, case_id: str) -> str:
    slug = re.sub(r"[^A-Za-z0-9_]", "_", case_id).lower()
    if not slug or not slug[0].isalpha():
        slug = f"alg_{slug}"
    return f"{header_race.lower()}_{slug}"


def _format_cmp_lines(wires: Sequence[Sequence[int]], indent: str, per_line: int = 8) -> list[str]:
    lines: list[str] = []
    for start in range(0, len(wires), per_line):
        chunk = " ".join(f"cmp({w[0]}, {w[1]});" for w in wires[start : start + per_line])
        lines.append(f"{indent}{chunk}")
    return lines


def _flatten_nested_certificate(tree: Mapping[str, Any]) -> list[dict[str, Any]]:
    """Deterministically convert a nested O02 certificate tree dict to topological cert_nodes."""
    nodes: list[dict[str, Any]] = []
    memo: dict[str, int] = {}

    def visit(nd: Mapping[str, Any]) -> int:
        if not isinstance(nd, Mapping):
            raise LegacyImportError("Certificate node must be a mapping")
        kind = nd.get("kind")
        if kind == "leaf":
            entry = {
                "kind": "leaf",
                "width": _require_strict_int(nd.get("width"), "leaf.width"),
                "k": _require_strict_int(nd.get("k"), "leaf.k"),
                "wires": _require_wire_list(nd.get("wires"), "leaf.wires"),
            }
        elif kind == "extract_max":
            entry = {
                "kind": "extract_max",
                "width": _require_strict_int(nd.get("width"), "extract_max.width"),
                "k": _require_strict_int(nd.get("k"), "extract_max.k"),
            }
        elif kind == "split_merge":
            l_idx = visit(nd.get("left"))  # type: ignore[arg-type]
            r_idx = visit(nd.get("right"))  # type: ignore[arg-type]
            entry = {
                "kind": "split_merge",
                "left": l_idx,
                "right": r_idx,
                "k": _require_strict_int(nd.get("k"), "split_merge.k"),
                "merge_wires": _require_wire_list(nd.get("merge_wires"), "split_merge.merge_wires"),
            }
        elif kind == "partition_merge":
            l_idx = visit(nd.get("left"))  # type: ignore[arg-type]
            r_idx = visit(nd.get("right"))  # type: ignore[arg-type]
            entry = {
                "kind": "partition_merge",
                "left": l_idx,
                "right": r_idx,
                "left_wires": _require_int_list(nd.get("left_wires"), "partition_merge.left_wires"),
                "right_wires": _require_int_list(nd.get("right_wires"), "partition_merge.right_wires"),
                "k": _require_strict_int(nd.get("k"), "partition_merge.k"),
                "merge_wires": _require_wire_list(nd.get("merge_wires"), "partition_merge.merge_wires"),
            }
        else:
            raise LegacyImportError(f"Unsupported certificate node kind: {kind!r}")
        key = json.dumps(entry, sort_keys=True, separators=(",", ":"))
        if key in memo:
            return memo[key]
        idx = len(nodes)
        nodes.append(entry)
        memo[key] = idx
        return idx

    visit(tree)
    return nodes


def _normalize_cert_nodes(plan: Mapping[str, Any]) -> list[dict[str, Any]]:
    raw_nodes = plan.get("cert_nodes")
    if raw_nodes is None and isinstance(plan.get("certificate"), Mapping):
        raw_nodes = _flatten_nested_certificate(plan["certificate"])
    if not isinstance(raw_nodes, list) or not raw_nodes:
        raise LegacyImportError("O02 v1 legacy plan requires non-empty 'cert_nodes' (or 'certificate')")

    normalized: list[dict[str, Any]] = []
    for idx, nd in enumerate(raw_nodes):
        if not isinstance(nd, Mapping):
            raise LegacyImportError(f"cert_nodes[{idx}] must be an object")
        kind = nd.get("kind")
        if kind == "leaf":
            normalized.append(
                {
                    "kind": "leaf",
                    "width": _require_strict_int(nd.get("width"), f"cert_nodes[{idx}].width"),
                    "k": _require_strict_int(nd.get("k"), f"cert_nodes[{idx}].k"),
                    "wires": _require_wire_list(nd.get("wires"), f"cert_nodes[{idx}].wires"),
                }
            )
        elif kind == "extract_max":
            normalized.append(
                {
                    "kind": "extract_max",
                    "width": _require_strict_int(nd.get("width"), f"cert_nodes[{idx}].width"),
                    "k": _require_strict_int(nd.get("k"), f"cert_nodes[{idx}].k"),
                }
            )
        elif kind == "split_merge":
            l_idx = _require_strict_int(nd.get("left"), f"cert_nodes[{idx}].left")
            r_idx = _require_strict_int(nd.get("right"), f"cert_nodes[{idx}].right")
            if not (0 <= l_idx < idx) or not (0 <= r_idx < idx):
                raise LegacyImportError(
                    f"cert_nodes[{idx}] split_merge references must be strictly earlier (0..{idx - 1}), "
                    f"got left={l_idx}, right={r_idx}"
                )
            normalized.append(
                {
                    "kind": "split_merge",
                    "left": l_idx,
                    "right": r_idx,
                    "k": _require_strict_int(nd.get("k"), f"cert_nodes[{idx}].k"),
                    "merge_wires": _require_wire_list(
                        nd.get("merge_wires"), f"cert_nodes[{idx}].merge_wires"
                    ),
                }
            )
        elif kind == "partition_merge":
            l_idx = _require_strict_int(nd.get("left"), f"cert_nodes[{idx}].left")
            r_idx = _require_strict_int(nd.get("right"), f"cert_nodes[{idx}].right")
            if not (0 <= l_idx < idx) or not (0 <= r_idx < idx):
                raise LegacyImportError(
                    f"cert_nodes[{idx}] partition_merge references must be strictly earlier (0..{idx - 1}), "
                    f"got left={l_idx}, right={r_idx}"
                )
            normalized.append(
                {
                    "kind": "partition_merge",
                    "left": l_idx,
                    "right": r_idx,
                    "left_wires": _require_int_list(
                        nd.get("left_wires"), f"cert_nodes[{idx}].left_wires"
                    ),
                    "right_wires": _require_int_list(
                        nd.get("right_wires"), f"cert_nodes[{idx}].right_wires"
                    ),
                    "k": _require_strict_int(nd.get("k"), f"cert_nodes[{idx}].k"),
                    "merge_wires": _require_wire_list(
                        nd.get("merge_wires"), f"cert_nodes[{idx}].merge_wires"
                    ),
                }
            )
        else:
            raise LegacyImportError(f"cert_nodes[{idx}] has unsupported kind {kind!r}")
    return normalized


def _render_n03_v2_sbean(
    *,
    case_id: str,
    order: Sequence[int],
    parent_id: str,
    alg_name: str,
) -> str:
    n = len(order)
    vals = ", ".join(str(v) for v in order)
    lines = [
        "#@sbean version=2",
        "#@kind alg",
        "#@race N03",
        "#@spec_version 2",
        f"#@case {case_id}",
        f"#@parent {parent_id}",
        f"alg {alg_name} {{",
        f"  perm row_order[{n}] = [{vals}];",
        f"  schedule spmv_sched(rows: {n}) {{",
        "    visit row_order;",
        "    restore identity;",
        "  }",
        "}",
        "",
    ]
    return "\n".join(lines)


def _render_o02_v1_sbean(
    *,
    case_id: str,
    width: int,
    top_k: int,
    wires: Sequence[Sequence[int]],
    cert_nodes: Sequence[Mapping[str, Any]],
    parent_id: str,
    alg_name: str,
) -> str:
    lines = [
        "#@sbean version=2",
        "#@kind alg",
        "#@race O02",
        "#@spec_version 1",
        f"#@case {case_id}",
        f"#@parent {parent_id}",
        f"alg {alg_name} {{",
        f"  network topk_net(width: {width}, top_k: {top_k}) {{",
    ]
    lines.extend(_format_cmp_lines(wires, indent="    "))
    lines.append("  }")
    lines.append("  cert topk_cert {")
    for idx, nd in enumerate(cert_nodes):
        nid = f"n{idx}"
        kind = nd["kind"]
        if kind == "leaf":
            lines.append(f"    leaf {nid}(width: {nd['width']}, top_k: {nd['k']}) {{")
            lines.extend(_format_cmp_lines(nd["wires"], indent="      "))
            lines.append("    };")
        elif kind == "extract_max":
            lines.append(f"    extract_max {nid}(width: {nd['width']}, top_k: {nd['k']});")
        elif kind == "split_merge":
            lines.append(
                f"    merge {nid}(left: n{nd['left']}, right: n{nd['right']}, top_k: {nd['k']}) {{"
            )
            lines.extend(_format_cmp_lines(nd["merge_wires"], indent="      "))
            lines.append("    };")
        elif kind == "partition_merge":
            lw = ", ".join(str(x) for x in nd["left_wires"])
            rw = ", ".join(str(x) for x in nd["right_wires"])
            lines.append(
                f"    partition_merge {nid}(left: n{nd['left']}, right: n{nd['right']}, "
                f"left_wires: [{lw}], right_wires: [{rw}], top_k: {nd['k']}) {{"
            )
            lines.extend(_format_cmp_lines(nd["merge_wires"], indent="      "))
            lines.append("    };")
        else:
            raise LegacyImportError(f"Unsupported cert node kind: {kind!r}")
    lines.append(f"    root n{len(cert_nodes) - 1};")
    lines.append("  }")
    lines.append("}")
    lines.append("")
    return "\n".join(lines)


def _run_lean_replay(race_id: str, sbean_text: str) -> tuple[bool, int | None, str | None, tuple[str, ...]]:
    from checkers import semantic

    res = semantic.verify_race_semantics(race_id, sbean_text, replay_lean=True)
    if res.status != "proved" or not res.math_ok:
        raise LegacyImportError(
            f"Lean 4.14.0 replay failed for converted .sbean ({race_id}): "
            f"status={res.status} detail={res.detail}"
        )
    return True, res.derived_cost, res.theorem, tuple(res.axioms)


def import_legacy_plan_dict(
    payload: Mapping[str, Any],
    *,
    race_id: str | None = None,
    spec_version: int | None = None,
    parent_id: str | None = None,
    case_id: str | None = None,
    alg_name: str | None = None,
    verify_lean: bool = False,
) -> ImportResult:
    """Convert a legacy N03 v2 or O02 v1 plan.json mapping into canonical native .sbean v2."""
    if not isinstance(payload, Mapping):
        raise LegacyImportError("Legacy plan payload must be a JSON object")

    eff_race = race_id or payload.get("race_id")
    eff_parent = parent_id if parent_id is not None else payload.get("parent_id", "baseline")
    eff_spec = spec_version if spec_version is not None else payload.get("spec_version")

    # Unwrap either envelope {"plan": {...}}, multi-case {"cases": {case_id: {...}}}, or bare plan dict.
    if isinstance(payload.get("plan"), Mapping):
        plan: Mapping[str, Any] = payload["plan"]
    elif isinstance(payload.get("cases"), Mapping):
        if case_id is None:
            raise LegacyImportError(
                f"Multi-case legacy file requires --case (available: {sorted(payload['cases'].keys())})"
            )
        if case_id not in payload["cases"]:
            raise LegacyImportError(
                f"Case {case_id!r} not found in legacy file (available: {sorted(payload['cases'].keys())})"
            )
        case_entry = payload["cases"][case_id]
        if not isinstance(case_entry, Mapping):
            raise LegacyImportError(f"Case entry {case_id!r} must be an object")
        plan = dict(case_entry)
        plan.setdefault("case_id", case_id)
    else:
        plan = payload

    eff_case = case_id or plan.get("case_id")
    if not isinstance(eff_case, str) or not eff_case:
        raise LegacyImportError("Legacy plan must specify a non-empty string 'case_id'")

    if eff_race is None:
        if eff_case in _N03_V2_CASE_ROWS:
            eff_race = "n03-competitive-v2"
        elif eff_case in _O02_V1_CASE_SPECS:
            eff_race = "o02-topk-v1"
        else:
            raise LegacyImportError(f"Cannot infer race_id from case_id={eff_case!r}")

    if eff_race in ("n03-competitive-v2", "N03"):
        canon_race = "n03-competitive-v2"
        header_race = "N03"
        expected_spec = 2
    elif eff_race in ("o02-topk-v1", "O02"):
        canon_race = "o02-topk-v1"
        header_race = "O02"
        expected_spec = 1
    else:
        raise LegacyImportError(
            f"Unsupported legacy race_id={eff_race!r}; only 'n03-competitive-v2' and 'o02-topk-v1' are supported"
        )

    if eff_spec is not None:
        spec_int = _require_strict_int(eff_spec, "spec_version")
        if spec_int != expected_spec:
            raise LegacyImportError(
                f"{canon_race} requires spec_version={expected_spec}, got {spec_int}"
            )
    norm_parent = _normalize_parent(eff_parent)
    eff_alg_name = alg_name or _default_alg_name(header_race, eff_case)
    if not _IDENT_RE.match(eff_alg_name):
        raise LegacyImportError(f"Invalid alg identifier: {eff_alg_name!r}")

    if canon_race == "n03-competitive-v2":
        if eff_case not in _N03_V2_CASE_ROWS:
            raise LegacyImportError(
                f"Unknown N03 v2 case_id={eff_case!r}; expected one of {sorted(_N03_V2_CASE_ROWS)}"
            )
        expected_rows = _N03_V2_CASE_ROWS[eff_case]
        order = _require_int_list(plan.get("order"), "plan.order")
        if len(order) != expected_rows:
            raise LegacyImportError(
                f"N03 v2 case {eff_case} requires {expected_rows} rows, got {len(order)}"
            )
        raw_sbean = _render_n03_v2_sbean(
            case_id=eff_case,
            order=order,
            parent_id=norm_parent,
            alg_name=eff_alg_name,
        )
        expected_plan: dict[str, Any] = {"case_id": eff_case, "order": order}
    else:
        if eff_case not in _O02_V1_CASE_SPECS:
            raise LegacyImportError(
                f"Unknown O02 v1 case_id={eff_case!r}; expected one of {sorted(_O02_V1_CASE_SPECS)}"
            )
        width, top_k = _O02_V1_CASE_SPECS[eff_case]
        wires = _require_wire_list(plan.get("wires"), "plan.wires")
        cert_nodes = _normalize_cert_nodes(plan)
        raw_sbean = _render_o02_v1_sbean(
            case_id=eff_case,
            width=width,
            top_k=top_k,
            wires=wires,
            cert_nodes=cert_nodes,
            parent_id=norm_parent,
            alg_name=eff_alg_name,
        )
        expected_plan = {"case_id": eff_case, "wires": wires, "cert_nodes": cert_nodes}

    try:
        validate_sbean(raw_sbean)
        canon_text, canon_sha = canonicalize_sbean(raw_sbean)
        lowered = lower_sbean_to_race_ir(canon_text, require_cert_for_o02=True)
    except SBeanError as exc:
        raise LegacyImportError(f"Generated .sbean v2 failed Safe Bean validation/lowering: {exc}") from exc

    # Verify exact lowered IR equality against the legacy plan.
    if lowered.race_id != canon_race or lowered.spec_version != expected_spec:
        raise LegacyImportError(
            f"Lowered IR metadata mismatch: got ({lowered.race_id}, v{lowered.spec_version})"
        )
    if lowered.ir_dict.get("plan") != expected_plan:
        raise LegacyImportError(
            "Lowered .sbean v2 IR plan does not match legacy plan.json verbatim "
            "(fail-closed on any unreachable cert nodes or structural discrepancy)"
        )

    # Verify canonicalization idempotency.
    canon_text_2, canon_sha_2 = canonicalize_sbean(canon_text)
    if canon_text_2 != canon_text or canon_sha_2 != canon_sha:
        raise LegacyImportError("Canonicalization is not idempotent")

    lean_ok: bool | None = None
    lean_cost: int | None = None
    lean_thm: str | None = None
    lean_axioms: tuple[str, ...] | None = None
    if verify_lean:
        lean_ok, lean_cost, lean_thm, lean_axioms = _run_lean_replay(
            canon_race, canon_text
        )

    return ImportResult(
        race_id=canon_race,
        header_race=header_race,
        spec_version=expected_spec,
        case_id=eff_case,
        parent_id=norm_parent,
        sbean_text=canon_text,
        canonical_sbean_sha256=canon_sha,
        lowered_ir_sha256=lowered.lowered_ir_sha256,
        lowered_ir=lowered.ir_dict,
        lean_verified=lean_ok,
        lean_cost=lean_cost,
        lean_theorem=lean_thm,
        lean_axioms=lean_axioms,
    )


def import_legacy_plan_file(
    input_path: Path | str,
    *,
    output_path: Path | str | None = None,
    race_id: str | None = None,
    spec_version: int | None = None,
    parent_id: str | None = None,
    case_id: str | None = None,
    alg_name: str | None = None,
    verify_lean: bool = False,
) -> ImportResult:
    """Load a legacy JSON file strictly and convert it into a canonical native .sbean v2 file."""
    src = Path(input_path)
    if not src.is_file():
        raise LegacyImportError(f"Input file not found: {src}")
    try:
        payload = load_json_strict(src, max_bytes=262_144, max_depth=16)
    except ValidationError as exc:
        raise LegacyImportError(f"Invalid legacy JSON in {src}: {exc}") from exc

    res = import_legacy_plan_dict(
        payload,
        race_id=race_id,
        spec_version=spec_version,
        parent_id=parent_id,
        case_id=case_id,
        alg_name=alg_name,
        verify_lean=verify_lean,
    )
    if output_path is not None:
        out = Path(output_path)
        out.parent.mkdir(parents=True, exist_ok=True)
        out.write_text(res.sbean_text, encoding="utf-8")
    return res


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Convert legacy N03 v2 / O02 v1 plan.json into canonical native .sbean v2 (#@kind alg)."
    )
    parser.add_argument("--input", required=True, type=Path, help="Path to legacy plan.json")
    parser.add_argument("--output", type=Path, default=None, help="Optional output path for .sbean v2")
    parser.add_argument("--race", default=None, help="Optional race override (n03-competitive-v2 | o02-topk-v1)")
    parser.add_argument("--case", default=None, help="Case ID (required for multi-case baseline/example tables)")
    parser.add_argument("--parent", default=None, help="Optional #@parent override (e.g. baseline, none, entry ID)")
    parser.add_argument("--alg-name", default=None, help="Optional alg identifier inside .sbean v2")
    parser.add_argument(
        "--verify-lean",
        action="store_true",
        help="Replay lowered IR through pinned Lean 4.14.0 kernel and require status='proved'",
    )
    parser.add_argument("--json", action="store_true", help="Emit JSON summary to stdout")
    args = parser.parse_args(argv)

    try:
        res = import_legacy_plan_file(
            args.input,
            output_path=args.output,
            race_id=args.race,
            parent_id=args.parent,
            case_id=args.case,
            alg_name=args.alg_name,
            verify_lean=args.verify_lean,
        )
    except LegacyImportError as exc:
        print(f"IMPORT FAILED: {exc}", file=sys.stderr)
        return 1

    if args.json:
        print(json.dumps(res.to_dict(), indent=2))
    elif args.output is None:
        sys.stdout.write(res.sbean_text)
    else:
        print(
            f"WROTE {args.output} ({res.header_race} v{res.spec_version} {res.case_id}, "
            f"sbean_sha256={res.canonical_sbean_sha256[:12]}..., "
            f"ir_sha256={res.lowered_ir_sha256[:12]}...)"
        )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
