# SPDX-License-Identifier: Apache-2.0
"""Lossless & honest-lossy interoperability converters for Safe Bean (.sbean v1).

Supports:
- `.sbean` <-> `.bean` (preserving `#@` lineage/race metadata via reversible comment header)
- `.sbean` <-> `.gbean` v2 (via `bean-lang` when installed; honest `status="unavailable"`
  when `bean-lang` is absent so pure-stdlib CI passes cleanly)
- `.sbean` <-> validated `.cbean 1` capsules (preserving forward and backward stages)
- `extract_gbean_stages()` and `reconstruct_cbean_from_stages()` for embedded `gbean_v2` leaves

Security & scientific contract:
- Untrusted `.sbean` inputs are validated through `checkers.bean.sbean.validate_sbean`.
- Never silently discards unsupported constructs, metadata, or lossy dtype conversions.
- Explicitly flags the upstream `bean-lang==0.5.3` `.gbean` v2 `i32 -> f32` cast bug
  (`dtype_preserved=False`, `status="lossy"`, concrete `lossy_reasons`).
- `semantic_equivalent` is ALWAYS `None` unless `reverify=True` actually executes the
  semantic verifier, and `requires_reverification` is ALWAYS `True`.
"""

from __future__ import annotations

import copy
from dataclasses import dataclass, field
import json
from pathlib import Path
import re
from typing import Any, Mapping

from .adapter import sha256_hex
from .sbean import (
    MAX_SBEAN_BYTES,
    SBeanError,
    _extract_cbean_json_block,
    _reject_dup_keys,
    _reject_non_finite,
    _scan_forbidden_text,
    parse_sbean,
    validate_sbean,
)

ALLOWED_FORMATS: frozenset[str] = frozenset({"sbean", "bean", "gbean", "cbean"})
MAX_CONVERT_BYTES = 65_536
_META_COMMENT_PREFIX = "// rtz_sbean_meta: "
_META_COMMENT_RE = re.compile(r"^//\s*rtz_sbean_meta:\s*(\{.*\})\s*$", re.MULTILINE)
_NON_FLOAT_SIG_RE = re.compile(r":\s*(?:i32|u32|i8|u8|i64|u64)\s*\[")
_FLOAT_CAST_RE = re.compile(r"\bf32\s*\(")
_FLOAT_IDX_RE = re.compile(r"\[\s*[A-Za-z_][A-Za-z0-9_]*\s*,\s*[0-9]+\.0\s*\]")
_GBEAN_LOSSY_OPS: frozenset[str] = frozenset({"cast_f32", "add_f", "sub_f", "mul_f", "cast_i32"})


@dataclass(frozen=True)
class ConversionReport:
    """Structured, JSON-serializable interoperability conversion report."""

    status: str  # "ok" | "lossy" | "unsupported" | "rejected" | "unavailable"
    source_format: str
    target_format: str
    source_sha256: str
    output_sha256: str | None
    representation_equal: bool
    semantic_equivalent: bool | None
    dtype_preserved: bool
    shape_preserved: bool
    metadata_preserved: bool
    lossy_reasons: tuple[str, ...] = ()
    unsupported_constructs: tuple[str, ...] = ()
    requires_reverification: bool = True
    reverification_result: dict[str, Any] | None = None
    metadata: dict[str, Any] = field(default_factory=dict)
    output_text: str | None = None

    def to_dict(self, *, include_output: bool = True) -> dict[str, Any]:
        out: dict[str, Any] = {
            "status": self.status,
            "source_format": self.source_format,
            "target_format": self.target_format,
            "source_sha256": self.source_sha256,
            "output_sha256": self.output_sha256,
            "representation_equal": self.representation_equal,
            "semantic_equivalent": self.semantic_equivalent,
            "dtype_preserved": self.dtype_preserved,
            "shape_preserved": self.shape_preserved,
            "metadata_preserved": self.metadata_preserved,
            "lossy_reasons": list(self.lossy_reasons),
            "unsupported_constructs": list(self.unsupported_constructs),
            "requires_reverification": True,
            "reverification_result": self.reverification_result,
            "metadata": self.metadata,
        }
        if include_output:
            out["output_text"] = self.output_text
        return out


def _clean_text(raw: str | bytes, *, max_bytes: int = MAX_CONVERT_BYTES) -> str:
    if isinstance(raw, (bytes, bytearray)):
        rb = bytes(raw)
        if rb.startswith(b"\xef\xbb\xbf"):
            raise SBeanError("UTF-8 BOM is forbidden")
        if b"\x00" in rb:
            raise SBeanError("NUL byte is forbidden")
        if len(rb) > max_bytes:
            raise SBeanError(f"Input size {len(rb)} bytes exceeds limit {max_bytes}")
        return rb.decode("utf-8").replace("\r\n", "\n").replace("\r", "\n")
    if isinstance(raw, str):
        if raw.startswith("\ufeff") or "\x00" in raw:
            raise SBeanError("BOM/NUL byte is forbidden")
        if len(raw.encode("utf-8")) > max_bytes:
            raise SBeanError(f"Input size exceeds limit {max_bytes}")
        return raw.replace("\r\n", "\n").replace("\r", "\n")
    raise SBeanError(f"Expected str or bytes, got {type(raw).__name__}")


def _hash_text(text: str) -> str:
    return sha256_hex(text.encode("utf-8"))


def _rejected(
    source_format: str,
    target_format: str,
    source_sha: str,
    reason: str,
    *,
    status: str = "rejected",
    unsupported: tuple[str, ...] = (),
) -> ConversionReport:
    return ConversionReport(
        status=status,
        source_format=source_format,
        target_format=target_format,
        source_sha256=source_sha,
        output_sha256=None,
        representation_equal=False,
        semantic_equivalent=None,
        dtype_preserved=False,
        shape_preserved=False,
        metadata_preserved=False,
        lossy_reasons=(reason,) if status == "rejected" else (),
        unsupported_constructs=unsupported if unsupported else ((reason,) if status in ("unsupported", "unavailable") else ()),
        requires_reverification=True,
        reverification_result=None,
        metadata={"error": reason},
        output_text=None,
    )


def _format_header(kind: str, race: str, spec_version: int, parent: str | None) -> str:
    return (
        "#@sbean version=1\n"
        f"#@kind {kind}\n"
        f"#@race {race}\n"
        f"#@spec_version {int(spec_version)}\n"
        f"#@parent {parent if parent else 'none'}\n"
    )


def _embed_meta_comment(body: str, header_dict: Mapping[str, Any], *, is_cbean: bool) -> str:
    meta_line = _META_COMMENT_PREFIX + json.dumps(
        dict(header_dict), sort_keys=True, separators=(",", ":"), ensure_ascii=True
    )
    if is_cbean:
        lines = body.splitlines()
        if lines and lines[0].strip() == "cbean 1":
            return "\n".join([lines[0], meta_line, *lines[1:]]) + "\n"
    return meta_line + "\n" + body


def _extract_meta_comment(body: str) -> tuple[dict[str, Any] | None, str]:
    found: dict[str, Any] | None = None
    kept: list[str] = []
    for ln in body.splitlines():
        m = _META_COMMENT_RE.match(ln)
        if m and found is None:
            parsed = json.loads(
                m.group(1),
                object_pairs_hook=_reject_dup_keys,
                parse_constant=_reject_non_finite,
            )
            if not isinstance(parsed, dict):
                raise SBeanError("rtz_sbean_meta comment must be a JSON object")
            found = parsed
            continue
        kept.append(ln)
    return found, ("\n".join(kept) + "\n") if kept else ""


def _run_reverification(race: str, sbean_text: str) -> tuple[bool | None, dict[str, Any]]:
    try:
        from checkers.semantic import verify_race_semantics
    except ImportError as exc:
        return None, {"status": "unavailable", "detail": f"checkers.semantic unavailable: {exc}"}
    res = verify_race_semantics(race, sbean_text, replay_lean=False)
    detail = {
        "race_id": res.race_id,
        "status": res.status,
        "math_ok": bool(res.math_ok),
        "derived_cost": res.derived_cost,
        "cost_metric": res.cost_metric,
        "parser_mode": res.parser_mode,
        "detail": res.detail,
    }
    return bool(res.math_ok), detail


def _import_bean_gbean() -> tuple[Any, Any, Any] | None:
    try:
        import bean_ast  # type: ignore[import-not-found]
        import bean_gbean  # type: ignore[import-not-found]
        import bean_gbean_v2  # type: ignore[import-not-found]
    except ImportError:
        return None
    return bean_ast, bean_gbean, bean_gbean_v2


def _import_bean_cbean() -> Any | None:
    try:
        import bean_cbean  # type: ignore[import-not-found]
    except ImportError:
        return None
    return bean_cbean


def _sbean_to_bean(raw: str | bytes, *, reverify: bool) -> ConversionReport:
    src_text = _clean_text(raw, max_bytes=MAX_SBEAN_BYTES)
    src_sha = _hash_text(src_text)
    try:
        doc = parse_sbean(src_text)
        validate_sbean(src_text)
    except SBeanError as exc:
        return _rejected("sbean", "bean", src_sha, str(exc))
    if doc.header.kind != "bean":
        return _rejected(
            "sbean",
            "bean",
            src_sha,
            f"Cannot convert .sbean kind={doc.header.kind!r} directly to .bean (use --to cbean or --extract-stages)",
            status="unsupported",
        )
    out_text = _embed_meta_comment(doc.body, doc.header.to_dict(), is_cbean=False)
    re_eq = None
    re_res = None
    if reverify:
        re_eq, re_res = _run_reverification(doc.header.race, src_text)
    return ConversionReport(
        status="ok",
        source_format="sbean",
        target_format="bean",
        source_sha256=src_sha,
        output_sha256=_hash_text(out_text),
        representation_equal=True,
        semantic_equivalent=re_eq,
        dtype_preserved=True,
        shape_preserved=True,
        metadata_preserved=True,
        lossy_reasons=(),
        unsupported_constructs=(),
        requires_reverification=True,
        reverification_result=re_res,
        metadata={"rtz_header": doc.header.to_dict()},
        output_text=out_text,
    )


def _bean_to_sbean(
    raw: str | bytes,
    *,
    race: str | None,
    spec_version: int,
    parent: str | None,
    metadata: Mapping[str, Any] | None,
    reverify: bool,
) -> ConversionReport:
    src_text = _clean_text(raw, max_bytes=MAX_SBEAN_BYTES)
    src_sha = _hash_text(src_text)
    try:
        embedded_meta, stripped = _extract_meta_comment(src_text)
        _scan_forbidden_text(stripped, allow_range_dotdot=True, allow_extern_word=False)
    except (SBeanError, json.JSONDecodeError) as exc:
        return _rejected("bean", "sbean", src_sha, str(exc))

    hdr_meta = embedded_meta or (dict(metadata) if metadata else {})
    eff_race = race or hdr_meta.get("race")
    eff_spec = int(hdr_meta.get("spec_version", spec_version)) if race is None else int(spec_version)
    eff_parent = parent if parent is not None else hdr_meta.get("parent")
    if not eff_race:
        return _rejected("bean", "sbean", src_sha, "Missing required race ID (--race or rtz_sbean_meta comment)")

    out_text = _format_header("bean", str(eff_race), eff_spec, eff_parent) + stripped
    try:
        validate_sbean(out_text)
    except SBeanError as exc:
        return _rejected("bean", "sbean", src_sha, str(exc))

    re_eq = None
    re_res = None
    if reverify:
        re_eq, re_res = _run_reverification(str(eff_race), out_text)
    return ConversionReport(
        status="ok",
        source_format="bean",
        target_format="sbean",
        source_sha256=src_sha,
        output_sha256=_hash_text(out_text),
        representation_equal=(embedded_meta is not None or bool(metadata)),
        semantic_equivalent=re_eq,
        dtype_preserved=True,
        shape_preserved=True,
        metadata_preserved=(embedded_meta is not None or bool(metadata)),
        lossy_reasons=(),
        unsupported_constructs=(),
        requires_reverification=True,
        reverification_result=re_res,
        metadata={"rtz_header": {"version": 1, "kind": "bean", "race": str(eff_race), "spec_version": eff_spec, "parent": eff_parent}},
        output_text=out_text,
    )


def _sbean_to_cbean(raw: str | bytes, *, reverify: bool) -> ConversionReport:
    src_text = _clean_text(raw, max_bytes=MAX_SBEAN_BYTES)
    src_sha = _hash_text(src_text)
    try:
        doc = parse_sbean(src_text)
        validate_sbean(src_text)
    except SBeanError as exc:
        return _rejected("sbean", "cbean", src_sha, str(exc))
    if doc.header.kind != "cbean":
        return _rejected(
            "sbean",
            "cbean",
            src_sha,
            f"Cannot convert .sbean kind={doc.header.kind!r} directly to .cbean",
            status="unsupported",
        )
    out_text = _embed_meta_comment(doc.body, doc.header.to_dict(), is_cbean=True)
    re_eq = None
    re_res = None
    if reverify:
        re_eq, re_res = _run_reverification(doc.header.race, src_text)
    return ConversionReport(
        status="ok",
        source_format="sbean",
        target_format="cbean",
        source_sha256=src_sha,
        output_sha256=_hash_text(out_text),
        representation_equal=True,
        semantic_equivalent=re_eq,
        dtype_preserved=True,
        shape_preserved=True,
        metadata_preserved=True,
        requires_reverification=True,
        reverification_result=re_res,
        metadata={"rtz_header": doc.header.to_dict()},
        output_text=out_text,
    )


def _cbean_to_sbean(
    raw: str | bytes,
    *,
    race: str | None,
    spec_version: int,
    parent: str | None,
    metadata: Mapping[str, Any] | None,
    reverify: bool,
) -> ConversionReport:
    src_text = _clean_text(raw, max_bytes=MAX_CONVERT_BYTES)
    src_sha = _hash_text(src_text)
    try:
        embedded_meta, stripped = _extract_meta_comment(src_text)
    except (SBeanError, json.JSONDecodeError) as exc:
        return _rejected("cbean", "sbean", src_sha, str(exc))

    hdr_meta = embedded_meta or (dict(metadata) if metadata else {})
    eff_race = race or hdr_meta.get("race")
    eff_spec = int(hdr_meta.get("spec_version", spec_version)) if race is None else int(spec_version)
    eff_parent = parent if parent is not None else hdr_meta.get("parent")
    if not eff_race:
        return _rejected("cbean", "sbean", src_sha, "Missing required race ID (--race or rtz_sbean_meta comment)")

    out_text = _format_header("cbean", str(eff_race), eff_spec, eff_parent) + stripped
    try:
        validate_sbean(out_text)
    except SBeanError as exc:
        return _rejected("cbean", "sbean", src_sha, str(exc))

    re_eq = None
    re_res = None
    if reverify:
        re_eq, re_res = _run_reverification(str(eff_race), out_text)
    return ConversionReport(
        status="ok",
        source_format="cbean",
        target_format="sbean",
        source_sha256=src_sha,
        output_sha256=_hash_text(out_text),
        representation_equal=(embedded_meta is not None or bool(metadata)),
        semantic_equivalent=re_eq,
        dtype_preserved=True,
        shape_preserved=True,
        metadata_preserved=(embedded_meta is not None or bool(metadata)),
        requires_reverification=True,
        reverification_result=re_res,
        metadata={"rtz_header": {"version": 1, "kind": "cbean", "race": str(eff_race), "spec_version": eff_spec, "parent": eff_parent}},
        output_text=out_text,
    )


def _sbean_to_gbean(raw: str | bytes, *, stage: str | None) -> ConversionReport:
    src_text = _clean_text(raw, max_bytes=MAX_SBEAN_BYTES)
    src_sha = _hash_text(src_text)
    mods = _import_bean_gbean()
    if mods is None:
        return _rejected(
            "sbean",
            "gbean",
            src_sha,
            "bean-lang is not installed on this host; .gbean v2 conversion unavailable",
            status="unavailable",
        )
    bean_ast, bean_gbean, bean_gbean_v2 = mods
    try:
        doc = parse_sbean(src_text)
        validate_sbean(src_text)
    except SBeanError as exc:
        return _rejected("sbean", "gbean", src_sha, str(exc))

    if doc.header.kind == "cbean":
        stages = extract_gbean_stages(src_text)
        if not stages:
            return _rejected("sbean", "gbean", src_sha, "No embedded gbean_v2 stages found", status="unsupported")
        if stage is None:
            return _rejected(
                "sbean",
                "gbean",
                src_sha,
                f"cbean contains multiple stages {sorted(stages)}; specify --stage",
                status="unsupported",
            )
        if stage not in stages:
            return _rejected("sbean", "gbean", src_sha, f"Unknown stage {stage!r}; available={sorted(stages)}")
        out_text = str(stages[stage]["gbean_v2_text"])
        return ConversionReport(
            status="lossy",
            source_format="sbean",
            target_format="gbean",
            source_sha256=src_sha,
            output_sha256=_hash_text(out_text),
            representation_equal=False,
            semantic_equivalent=None,
            dtype_preserved=True,
            shape_preserved=True,
            metadata_preserved=False,
            lossy_reasons=(
                f"Extracted single stage {stage!r} from multi-stage capsule; sibling stages and #@ header stored only in sidecar metadata.",
            ),
            requires_reverification=True,
            metadata={"rtz_header": doc.header.to_dict(), "extracted_stage": stage, "all_stages": sorted(stages)},
            output_text=out_text,
        )

    prog = bean_ast.parse_bean_source(doc.body)
    enc = bean_gbean_v2.encode_bean_to_gbean_v2(prog)
    gf = bean_gbean.GBeanFile(
        version=2,
        name=prog.name,
        inputs=prog.inputs,
        outputs=prog.outputs,
        genes=enc["genes"],
        schedules=enc["schedules"],
        isa_dict=enc["isa_dict"],
        const_pool=enc["const_pool"],
        int_const_pool=enc["int_const_pool"],
        reg_banks=enc["reg_banks"],
        assumptions=enc["assumptions"],
    )
    out_text = bean_gbean.format_gbean_file(gf)

    # Detect upstream bean-lang==0.5.3 integer -> f32 lossy lowering bug!
    has_non_float = any(p.dtype in ("i32", "u32", "i8", "u8", "i64", "u64") for p in (*prog.inputs, *prog.outputs))
    isa_ops = {entry.op_name for entry in gf.isa_dict.entries.values()} if hasattr(gf.isa_dict, "entries") else set()
    if not isa_ops:
        for ln in out_text.splitlines():
            if ln.startswith("isa_dict "):
                isa_ops = {tok.split(":")[1] for tok in ln.split()[1:] if ":" in tok}
    lossy_ops_found = sorted(isa_ops & _GBEAN_LOSSY_OPS)
    dtype_preserved = True
    lossy_reasons: list[str] = [
        ".gbean v2 does not embed RtZ #@ header metadata; preserved in ConversionReport.metadata sidecar."
    ]
    if has_non_float and lossy_ops_found:
        dtype_preserved = False
        lossy_reasons.append(
            f"Upstream bean_gbean_v2 lowered exact integer arithmetic to float ops {lossy_ops_found} "
            "(lossy 24-bit significand f32 round-trip for |x| > 2^24; see docs/UPSTREAM_CONTRIBUTIONS.md)."
        )

    return ConversionReport(
        status="lossy",
        source_format="sbean",
        target_format="gbean",
        source_sha256=src_sha,
        output_sha256=_hash_text(out_text),
        representation_equal=False,
        semantic_equivalent=None,
        dtype_preserved=dtype_preserved,
        shape_preserved=True,
        metadata_preserved=False,
        lossy_reasons=tuple(lossy_reasons),
        requires_reverification=True,
        metadata={"rtz_header": doc.header.to_dict(), "isa_ops": sorted(isa_ops)},
        output_text=out_text,
    )


def _gbean_to_sbean(
    raw: str | bytes,
    *,
    race: str | None,
    spec_version: int,
    parent: str | None,
    metadata: Mapping[str, Any] | None,
    reverify: bool,
) -> ConversionReport:
    src_text = _clean_text(raw, max_bytes=MAX_CONVERT_BYTES)
    src_sha = _hash_text(src_text)
    mods = _import_bean_gbean()
    if mods is None:
        return _rejected(
            "gbean",
            "sbean",
            src_sha,
            "bean-lang is not installed on this host; .gbean v2 decoding unavailable",
            status="unavailable",
        )
    _, bean_gbean, bean_gbean_v2 = mods
    hdr_meta = dict(metadata) if metadata else {}
    eff_race = race or hdr_meta.get("race")
    eff_spec = int(hdr_meta.get("spec_version", spec_version)) if race is None else int(spec_version)
    eff_parent = parent if parent is not None else hdr_meta.get("parent")
    if not eff_race:
        return _rejected("gbean", "sbean", src_sha, "Missing required race ID (--race)")

    try:
        gf = bean_gbean.parse_gbean_source(src_text)
        dec_prog = bean_gbean_v2.decode_gbean_v2(
            gf.name,
            gf.inputs,
            gf.outputs,
            gf.genes,
            isa_dict=gf.isa_dict,
            const_pool=gf.const_pool,
            int_const_pool=gf.int_const_pool,
            reg_banks=gf.reg_banks,
            assumptions=gf.assumptions,
        )
        bean_text = bean_gbean.format_bean(dec_prog)
    except Exception as exc:
        return _rejected("gbean", "sbean", src_sha, f"Failed to decode .gbean v2: {type(exc).__name__}: {exc}")

    if not bean_text.endswith("\n"):
        bean_text += "\n"
    out_text = _format_header("bean", str(eff_race), eff_spec, eff_parent) + bean_text

    try:
        validate_sbean(out_text)
    except SBeanError as exc:
        return _rejected("gbean", "sbean", src_sha, f"Decoded .sbean failed safety validation: {exc}")

    lossy_reasons: list[str] = []
    dtype_preserved = True
    has_non_float = bool(_NON_FLOAT_SIG_RE.search(bean_text))
    if has_non_float and _FLOAT_CAST_RE.search(bean_text):
        dtype_preserved = False
        lossy_reasons.append(
            "Decoded .gbean v2 contains f32(...) casts inside non-float integer computation (lossy precision round-trip)."
        )
    if _FLOAT_IDX_RE.search(bean_text):
        lossy_reasons.append(
            "bean_gbean.format_bean emitted float literal tensor indices (e.g. x[p0, 0.0])."
        )
    if not metadata:
        lossy_reasons.append(
            "Original RtZ #@ metadata was not embedded in .gbean v2; reconstructed from CLI flags."
        )

    re_eq = None
    re_res = None
    if reverify:
        re_eq, re_res = _run_reverification(str(eff_race), out_text)

    status = "lossy" if (not dtype_preserved or lossy_reasons) else "ok"
    return ConversionReport(
        status=status,
        source_format="gbean",
        target_format="sbean",
        source_sha256=src_sha,
        output_sha256=_hash_text(out_text),
        representation_equal=(status == "ok"),
        semantic_equivalent=re_eq,
        dtype_preserved=dtype_preserved,
        shape_preserved=True,
        metadata_preserved=bool(metadata),
        lossy_reasons=tuple(lossy_reasons),
        requires_reverification=True,
        reverification_result=re_res,
        metadata={"rtz_header": {"version": 1, "kind": "bean", "race": str(eff_race), "spec_version": eff_spec, "parent": eff_parent}},
        output_text=out_text,
    )


def extract_gbean_stages(raw: str | bytes) -> dict[str, dict[str, Any]]:
    """Safely extract embedded `gbean_v2_text` stages from a validated `.sbean` kind=cbean or `.cbean`."""
    text = _clean_text(raw, max_bytes=MAX_CONVERT_BYTES)
    if text.lstrip().startswith("#@"):
        doc = parse_sbean(text)
        validate_sbean(text)
        if doc.header.kind != "cbean":
            raise SBeanError("extract_gbean_stages requires kind=cbean")
        body = doc.body
    else:
        _, body = _extract_meta_comment(text)
        _scan_forbidden_text(body.split("capsule_json <<EOF", 1)[0], allow_range_dotdot=False, allow_extern_word=False)

    _, json_text = _extract_cbean_json_block(body)
    data = json.loads(
        json_text,
        object_pairs_hook=_reject_dup_keys,
        parse_constant=_reject_non_finite,
    )
    out: dict[str, dict[str, Any]] = {}
    for dag_key in ("fwd_dag", "bwd_dag"):
        dag = data.get(dag_key)
        if not isinstance(dag, Mapping):
            continue
        for st in dag.get("stages", ()):
            sid = str(st["stage_id"])
            if st.get("kind") != "gbean_v2":
                raise SBeanError(f"Refusing to extract non-gbean_v2 stage {sid!r}")
            gb_text = str(st["gbean_v2_text"])
            out[sid] = {
                "dag": dag_key,
                "gbean_v2_text": gb_text,
                "inputs": dict(st.get("inputs", {})),
                "outputs": dict(st.get("outputs", {})),
                "sha256": _hash_text(gb_text),
            }
    return out


def reconstruct_cbean_from_stages(
    base_sbean_or_cbean: str | bytes,
    stage_updates: Mapping[str, str],
    *,
    race: str | None = None,
    spec_version: int = 1,
    parent: str | None = None,
    reverify: bool = False,
) -> ConversionReport:
    """Reconstruct a validated `.sbean` kind=cbean capsule replacing embedded `gbean_v2_text` stages."""
    src_text = _clean_text(base_sbean_or_cbean, max_bytes=MAX_CONVERT_BYTES)
    src_sha = _hash_text(src_text)
    try:
        if src_text.lstrip().startswith("#@"):
            doc = parse_sbean(src_text)
            validate_sbean(src_text)
            if doc.header.kind != "cbean":
                raise SBeanError("Base document must be kind=cbean")
            eff_race = race or doc.header.race
            eff_spec = spec_version if race is not None else doc.header.spec_version
            eff_parent = parent if parent is not None else doc.header.parent
            body = doc.body
        else:
            embedded, body = _extract_meta_comment(src_text)
            eff_race = race or (embedded or {}).get("race")
            eff_spec = int((embedded or {}).get("spec_version", spec_version)) if race is None else int(spec_version)
            eff_parent = parent if parent is not None else (embedded or {}).get("parent")
            if not eff_race:
                raise SBeanError("Missing required race ID")

        preamble, json_text = _extract_cbean_json_block(body)
        data = json.loads(
            json_text,
            object_pairs_hook=_reject_dup_keys,
            parse_constant=_reject_non_finite,
        )
        updated_data = copy.deepcopy(data)
        known_stages: dict[str, dict[str, Any]] = {}
        for dag_key in ("fwd_dag", "bwd_dag"):
            dag = updated_data.get(dag_key)
            if isinstance(dag, Mapping):
                for st in dag.get("stages", ()):
                    known_stages[str(st["stage_id"])] = st

        for sid, new_gb in stage_updates.items():
            if sid not in known_stages:
                raise SBeanError(f"Unknown stage_id {sid!r}; known={sorted(known_stages)}")
            cleaned_gb = _clean_text(new_gb, max_bytes=MAX_SBEAN_BYTES)
            _scan_forbidden_text(cleaned_gb, allow_range_dotdot=True, allow_extern_word=False)
            known_stages[sid]["gbean_v2_text"] = cleaned_gb

        rebuilt_body = (
            preamble
            + "\ncapsule_json <<EOF\n"
            + json.dumps(updated_data, indent=2, sort_keys=True, ensure_ascii=True, allow_nan=False)
            + "\nEOF\n"
        )
        out_text = _format_header("cbean", str(eff_race), eff_spec, eff_parent) + rebuilt_body
        validate_sbean(out_text)
    except (SBeanError, json.JSONDecodeError) as exc:
        return _rejected("gbean", "cbean", src_sha, str(exc))

    re_eq = None
    re_res = None
    if reverify:
        re_eq, re_res = _run_reverification(str(eff_race), out_text)
    return ConversionReport(
        status="ok",
        source_format="cbean",
        target_format="sbean",
        source_sha256=src_sha,
        output_sha256=_hash_text(out_text),
        representation_equal=(not stage_updates),
        semantic_equivalent=re_eq,
        dtype_preserved=True,
        shape_preserved=True,
        metadata_preserved=True,
        requires_reverification=True,
        reverification_result=re_res,
        metadata={"updated_stages": sorted(stage_updates.keys()), "all_stages": sorted(known_stages.keys())},
        output_text=out_text,
    )


def convert_format(
    raw: str | bytes,
    source_format: str,
    target_format: str,
    *,
    race: str | None = None,
    spec_version: int = 1,
    parent: str | None = None,
    stage: str | None = None,
    metadata: Mapping[str, Any] | None = None,
    reverify: bool = False,
) -> ConversionReport:
    """Convert between `sbean`, `bean`, `gbean`, and `cbean` with explicit loss/safety reporting."""
    src_fmt = source_format.lower()
    dst_fmt = target_format.lower()
    raw_bytes = raw if isinstance(raw, bytes) else raw.encode("utf-8", errors="replace")
    src_sha = sha256_hex(raw_bytes)
    if src_fmt not in ALLOWED_FORMATS or dst_fmt not in ALLOWED_FORMATS:
        return _rejected(
            src_fmt,
            dst_fmt,
            src_sha,
            f"Unsupported format pair {src_fmt!r} -> {dst_fmt!r}",
            status="unsupported",
        )
    if src_fmt == dst_fmt:
        if src_fmt == "sbean":
            try:
                text = _clean_text(raw, max_bytes=MAX_SBEAN_BYTES)
                doc = parse_sbean(text)
                validate_sbean(text)
            except SBeanError as exc:
                return _rejected(src_fmt, dst_fmt, src_sha, str(exc))
            re_eq, re_res = _run_reverification(doc.header.race, text) if reverify else (None, None)
            return ConversionReport(
                status="ok",
                source_format=src_fmt,
                target_format=dst_fmt,
                source_sha256=_hash_text(text),
                output_sha256=doc.sha256,
                representation_equal=True,
                semantic_equivalent=re_eq,
                dtype_preserved=True,
                shape_preserved=True,
                metadata_preserved=True,
                requires_reverification=True,
                reverification_result=re_res,
                metadata={"rtz_header": doc.header.to_dict()},
                output_text=text,
            )
        return _rejected(src_fmt, dst_fmt, src_sha, f"Identity conversion not supported for {src_fmt!r}", status="unsupported")

    pair = (src_fmt, dst_fmt)
    if pair == ("sbean", "bean"):
        return _sbean_to_bean(raw, reverify=reverify)
    if pair == ("bean", "sbean"):
        return _bean_to_sbean(raw, race=race, spec_version=spec_version, parent=parent, metadata=metadata, reverify=reverify)
    if pair == ("sbean", "cbean"):
        return _sbean_to_cbean(raw, reverify=reverify)
    if pair == ("cbean", "sbean"):
        return _cbean_to_sbean(raw, race=race, spec_version=spec_version, parent=parent, metadata=metadata, reverify=reverify)
    if pair == ("sbean", "gbean"):
        return _sbean_to_gbean(raw, stage=stage)
    if pair == ("gbean", "sbean"):
        return _gbean_to_sbean(raw, race=race, spec_version=spec_version, parent=parent, metadata=metadata, reverify=reverify)

    # Multi-hop via sbean (e.g. bean <-> gbean, cbean <-> gbean).
    mid = convert_format(raw, src_fmt, "sbean", race=race, spec_version=spec_version, parent=parent, stage=stage, metadata=metadata, reverify=False)
    if mid.status in ("rejected", "unsupported", "unavailable") or mid.output_text is None:
        return ConversionReport(
            status=mid.status,
            source_format=src_fmt,
            target_format=dst_fmt,
            source_sha256=src_sha,
            output_sha256=None,
            representation_equal=False,
            semantic_equivalent=None,
            dtype_preserved=mid.dtype_preserved,
            shape_preserved=mid.shape_preserved,
            metadata_preserved=mid.metadata_preserved,
            lossy_reasons=mid.lossy_reasons,
            unsupported_constructs=mid.unsupported_constructs,
            requires_reverification=True,
            metadata=mid.metadata,
            output_text=None,
        )
    fin = convert_format(mid.output_text, "sbean", dst_fmt, race=race, spec_version=spec_version, parent=parent, stage=stage, metadata=metadata, reverify=reverify)
    merged_reasons = tuple(dict.fromkeys((*mid.lossy_reasons, *fin.lossy_reasons)))
    return ConversionReport(
        status="lossy" if (mid.status == "lossy" or fin.status == "lossy" or merged_reasons) and fin.status == "ok" else fin.status,
        source_format=src_fmt,
        target_format=dst_fmt,
        source_sha256=src_sha,
        output_sha256=fin.output_sha256,
        representation_equal=(mid.representation_equal and fin.representation_equal),
        semantic_equivalent=fin.semantic_equivalent,
        dtype_preserved=(mid.dtype_preserved and fin.dtype_preserved),
        shape_preserved=(mid.shape_preserved and fin.shape_preserved),
        metadata_preserved=(mid.metadata_preserved and fin.metadata_preserved),
        lossy_reasons=merged_reasons,
        unsupported_constructs=tuple(dict.fromkeys((*mid.unsupported_constructs, *fin.unsupported_constructs))),
        requires_reverification=True,
        reverification_result=fin.reverification_result,
        metadata={**mid.metadata, **fin.metadata},
        output_text=fin.output_text,
    )
