# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Safe Bean v2 (#@kind alg) parsing, formatting, IR lowering, and Lean 4.14.0 replay
adapters for the 6 newly wired mathematical families + 3 GraphDP primal witness kinds:

  1. ExactLowPrecArith         (`exact_lowprec`)
  2. UnbiasedEstimator         (`unbiased_estimator`)
  3. HierarchicalMerge         (`merge_tree`)
  4. BranchingStateRecovery    (`branch_recovery`)
  5. ExactLinearCode           (`linear_code`)
  6. PipelineMicrobatchSchedule (`pipeline_schedule`)
  7. GraphDP primal witnesses  (`edit_script`, `route_plan`, `multi_path`)

Kept in a dedicated module so diffs to `checkers/bean/sbean.py` and
`checkers/replay.py` remain minimal and merge-clean.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
import re
from typing import Any, Mapping, Sequence

from checkers import v2_stream1_kernels as _v2s1
from checkers import v2_stream2_distributed as _v2s2
from checkers import v2_stream3_numerics as _v2s3
from checkers import v2_stream4_data_serving as _v2s4

_V2_STREAMS = (
    (
        _v2s1.STREAM1_ALG_BLOCKS,
        _v2s1.parse_stream1_decl,
        _v2s1.format_stream1_decl,
        _v2s1.lower_stream1_decl_to_ir,
        _v2s1.lower_open_race_stream1,
        _v2s1.build_stream1_lean_snippet,
    ),
    (
        _v2s2.STREAM2_ALG_BLOCKS,
        _v2s2.parse_stream2_decl,
        _v2s2.format_stream2_decl,
        _v2s2.lower_stream2_decl_to_ir,
        _v2s2.lower_open_race_stream2,
        _v2s2.build_stream2_lean_snippet,
    ),
    (
        _v2s3.STREAM3_ALG_BLOCKS,
        _v2s3.parse_stream3_decl,
        _v2s3.format_stream3_decl,
        _v2s3.lower_stream3_decl_to_ir,
        _v2s3.lower_open_race_stream3,
        _v2s3.build_stream3_lean_snippet,
    ),
    (
        _v2s4.STREAM4_ALG_BLOCKS,
        _v2s4.parse_stream4_decl,
        _v2s4.format_stream4_decl,
        _v2s4.lower_stream4_decl_to_ir,
        _v2s4.lower_open_race_stream4,
        _v2s4.build_stream4_lean_snippet,
    ),
)

# ---------------------------------------------------------------------------
# Constants & safety ceilings
# ---------------------------------------------------------------------------

NEW_FAMILY_ALG_BLOCKS: frozenset[str] = frozenset({
    "exact_lowprec",
    "unbiased_estimator",
    "merge_tree",
    "branch_recovery",
    "linear_code",
    "pipeline_schedule",
}) | _v2s1.STREAM1_ALG_BLOCKS | _v2s2.STREAM2_ALG_BLOCKS | _v2s3.STREAM3_ALG_BLOCKS | _v2s4.STREAM4_ALG_BLOCKS

FP4_E2M1_SCALED2: frozenset[int] = frozenset(
    {0, 1, -1, 2, -2, 3, -3, 4, -4, 6, -6, 8, -8, 12, -12}
)

MAX_LOWPREC_PRODUCTS = 16
MAX_LOWPREC_DOM_LEN = 256
MAX_LOWPREC_SCALE_ABS = 1_000_000
MAX_ESTIMATOR_OUTCOMES = 64
MAX_ESTIMATOR_COORDS = 64
MAX_MERGE_SHARDS = 64
MAX_MERGE_DEPTH = 32
MAX_BRANCH_NODES = 128
MAX_BRANCH_TRACE = 512
MAX_LINEAR_INPUTS = 64
MAX_LINEAR_OUTPUTS = 64
MAX_LINEAR_GATES = 512
MAX_PIPELINE_STAGES = 16
MAX_PIPELINE_MICROBATCHES = 32
MAX_PIPELINE_START = 100_000

_RATIONAL_STR_RE = re.compile(r"^-?[0-9]+(?:/[1-9][0-9]*)?$")


# ---------------------------------------------------------------------------
# AST Dataclasses for the 6 new alg blocks
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class AlgExactLowPrecDecl:
    name: str
    fmt: str
    recon_den: int
    acc_bits: int
    dom_a: tuple[int, int]
    dom_b: tuple[int, int]
    products: int
    scales: tuple[int, ...]
    enc_a: tuple[tuple[int, tuple[int, ...]], ...] | None
    enc_b: tuple[tuple[int, tuple[int, ...]], ...] | None
    scheme: str | None
    line: int
    col: int


@dataclass(frozen=True)
class AlgEstimatorOutcome:
    prob: str
    mask: tuple[bool, ...]
    weights: tuple[str, ...]
    sel_cost: str | None
    read_cost: str | None
    line: int
    col: int


@dataclass(frozen=True)
class AlgUnbiasedEstimatorDecl:
    name: str
    mode: str
    strategy: str | None
    strata: tuple[tuple[int, ...], ...] | None
    per_stratum_k: tuple[int, ...] | None
    control: tuple[str, ...] | None
    prob_overhead: str
    default_sel_cost: str | None
    default_read_cost: str | None
    outcomes: tuple[AlgEstimatorOutcome, ...]
    line: int
    col: int


@dataclass(frozen=True)
class AlgMergeTreeDecl:
    name: str
    shards: int
    base: int
    tree: dict[str, Any]
    line: int
    col: int


@dataclass(frozen=True)
class AlgBranchRecoveryDecl:
    name: str
    nodes: int
    max_slots: int
    trace: tuple[tuple[str, int], ...]
    claimed_states: tuple[tuple[int, int], ...]
    final_state: int
    line: int
    col: int


@dataclass(frozen=True)
class AlgLinearCodeDecl:
    name: str
    inputs: int
    outputs: int
    gates: tuple[tuple[int, int], ...]
    output_wires: tuple[int, ...]
    line: int
    col: int


@dataclass(frozen=True)
class AlgPipelineScheduleDecl:
    name: str
    stages: int
    microbatches: int
    ops: tuple[tuple[int, int, str, int], ...]  # (m, s, phase in {"F","B","W"}, start)
    line: int
    col: int


NewFamilyAlgDecl = (
    AlgExactLowPrecDecl
    | AlgUnbiasedEstimatorDecl
    | AlgMergeTreeDecl
    | AlgBranchRecoveryDecl
    | AlgLinearCodeDecl
    | AlgPipelineScheduleDecl
    | _v2s1.Stream1AlgDecl
    | _v2s2.Stream2AlgDecl
    | _v2s3.Stream3AlgDecl
    | _v2s4.Stream4AlgDecl
)


# ---------------------------------------------------------------------------
# Helpers for parsing/formatting
# ---------------------------------------------------------------------------

def _parse_rat_token(cur: Any, label: str, err_cls: type[Exception]) -> str:
    tok = cur.peek()
    if tok.kind == "STRING":
        cur.advance()
        txt = tok.text.strip()
        if not _RATIONAL_STR_RE.match(txt):
            raise err_cls(
                f"Invalid exact rational literal {txt!r} for {label}",
                line=tok.line,
                col=tok.col,
            )
        return txt
    if tok.kind in ("INT", "SINT"):
        cur.advance()
        return tok.text
    raise err_cls(
        f"Expected rational string or integer for {label}, got {tok.text or tok.kind!r}",
        line=tok.line,
        col=tok.col,
    )


def _parse_sint_list(cur: Any, label: str, err_cls: type[Exception], *, max_len: int, max_abs: int) -> tuple[int, ...]:
    cur.expect_punct("[")
    out: list[int] = []
    if cur.peek().text != "]":
        while True:
            val, vtok = cur.expect_sint(label, max_abs=max_abs)
            if len(out) >= max_len:
                raise err_cls(f"{label} exceeds limit {max_len}", line=vtok.line, col=vtok.col)
            out.append(val)
            if cur.peek().text == ",":
                cur.advance()
                continue
            break
    cur.expect_punct("]")
    return tuple(out)


def _parse_bool_list_local(cur: Any, label: str, err_cls: type[Exception], *, max_len: int) -> tuple[bool, ...]:
    cur.expect_punct("[")
    out: list[bool] = []
    if cur.peek().text != "]":
        while True:
            bt = cur.expect_ident(label)
            if bt.text == "true":
                out.append(True)
            elif bt.text == "false":
                out.append(False)
            else:
                raise err_cls(f"Expected boolean in {label}, got {bt.text!r}", line=bt.line, col=bt.col)
            if len(out) > max_len:
                raise err_cls(f"{label} exceeds limit {max_len}", line=bt.line, col=bt.col)
            if cur.peek().text == ",":
                cur.advance()
                continue
            break
    cur.expect_punct("]")
    return tuple(out)


def _parse_rat_list(cur: Any, label: str, err_cls: type[Exception], *, max_len: int) -> tuple[str, ...]:
    cur.expect_punct("[")
    out: list[str] = []
    if cur.peek().text != "]":
        while True:
            if len(out) >= max_len:
                t = cur.peek()
                raise err_cls(f"{label} exceeds limit {max_len}", line=t.line, col=t.col)
            out.append(_parse_rat_token(cur, label, err_cls))
            if cur.peek().text == ",":
                cur.advance()
                continue
            break
    cur.expect_punct("]")
    return tuple(out)


def _parse_enc_table_block(
    cur: Any, label: str, products: int, err_cls: type[Exception]
) -> tuple[tuple[int, tuple[int, ...]], ...]:
    cur.expect_punct("{")
    entries: list[tuple[int, tuple[int, ...]]] = []
    seen_keys: set[int] = set()
    while cur.peek().text != "}":
        key, ktok = cur.expect_sint(f"{label} key", max_abs=1024)
        if key in seen_keys:
            raise err_cls(f"Duplicate key {key} in {label}", line=ktok.line, col=ktok.col)
        if len(entries) >= MAX_LOWPREC_DOM_LEN:
            raise err_cls(f"{label} exceeds domain limit {MAX_LOWPREC_DOM_LEN}", line=ktok.line, col=ktok.col)
        seen_keys.add(key)
        cur.expect_punct(":")
        vals = _parse_sint_list(cur, f"{label}[{key}]", err_cls, max_len=MAX_LOWPREC_PRODUCTS, max_abs=128)
        if len(vals) != products:
            raise err_cls(
                f"{label}[{key}] has {len(vals)} slices, expected {products}",
                line=ktok.line,
                col=ktok.col,
            )
        cur.expect_punct(";")
        entries.append((key, vals))
    cur.expect_punct("}")
    entries.sort(key=lambda kv: kv[0])
    return tuple(entries)


def _parse_merge_tree_expr(
    cur: Any, max_shards: int, depth: int, err_cls: type[Exception]
) -> tuple[dict[str, Any], int]:
    tok = cur.expect_ident("merge tree node")
    if depth > MAX_MERGE_DEPTH:
        raise err_cls(f"merge_tree depth exceeds limit {MAX_MERGE_DEPTH}", line=tok.line, col=tok.col)
    if tok.text == "leaf":
        cur.expect_punct("(")
        idx, _ = cur.expect_nat("merge_tree leaf shard", max_val=max_shards - 1)
        cur.expect_punct(")")
        return {"kind": "leaf", "shard": idx}, 1
    if tok.text == "node":
        cur.expect_punct("(")
        cur.expect_kw("dev")
        cur.expect_punct(":")
        dev, _ = cur.expect_nat("merge_tree node dev", max_val=255)
        cur.expect_punct(",")
        left, ln = _parse_merge_tree_expr(cur, max_shards, depth + 1, err_cls)
        cur.expect_punct(",")
        right, rn = _parse_merge_tree_expr(cur, max_shards, depth + 1, err_cls)
        cur.expect_punct(")")
        return {"kind": "node", "dev": dev, "left": left, "right": right}, 1 + ln + rn
    raise err_cls(
        f"Expected 'leaf' or 'node' in merge_tree, got {tok.text!r}",
        line=tok.line,
        col=tok.col,
    )


def _format_merge_tree_expr(tree: Mapping[str, Any]) -> str:
    if tree["kind"] == "leaf":
        return f"leaf({int(tree['shard'])})"
    return (
        f"node(dev: {int(tree['dev'])}, "
        f"{_format_merge_tree_expr(tree['left'])}, "
        f"{_format_merge_tree_expr(tree['right'])})"
    )


# ---------------------------------------------------------------------------
# Parser hook for checkers/bean/sbean.py
# ---------------------------------------------------------------------------

def parse_new_family_decl(
    kw: str,
    cur: Any,
    tok: Any,
    seen_decl_names: set[str],
    err_cls: type[Exception],
) -> tuple[NewFamilyAlgDecl, int] | None:
    for _blocks, _parse_fn, _, _, _, _ in _V2_STREAMS:
        if kw in _blocks:
            return _parse_fn(kw, cur, tok, seen_decl_names, err_cls)
    if kw not in NEW_FAMILY_ALG_BLOCKS:
        return None

    if kw == "exact_lowprec":
        cur.advance()
        ntok = cur.expect_ident("exact_lowprec name")
        if ntok.text in seen_decl_names:
            raise err_cls(f"Duplicate declaration name {ntok.text!r}", line=ntok.line, col=ntok.col)
        cur.expect_punct("(")
        cur.expect_kw("format")
        cur.expect_punct(":")
        fmt_tok = cur.expect_ident("exact_lowprec format")
        if fmt_tok.text != "fp4_e2m1_scaled2":
            raise err_cls(f"Unsupported exact_lowprec format {fmt_tok.text!r}", line=fmt_tok.line, col=fmt_tok.col)
        cur.expect_punct(",")
        cur.expect_kw("recon_den")
        cur.expect_punct(":")
        recon_den, rdt = cur.expect_nat("exact_lowprec recon_den", max_val=1024)
        if recon_den < 1:
            raise err_cls("exact_lowprec recon_den must be >= 1", line=rdt.line, col=rdt.col)
        cur.expect_punct(",")
        cur.expect_kw("acc_bits")
        cur.expect_punct(":")
        acc_bits, abt = cur.expect_nat("exact_lowprec acc_bits", max_val=64)
        if acc_bits < 1:
            raise err_cls("exact_lowprec acc_bits must be >= 1", line=abt.line, col=abt.col)
        cur.expect_punct(")")
        cur.expect_punct("{")

        dom_a: tuple[int, int] | None = None
        dom_b: tuple[int, int] | None = None
        products: int | None = None
        scales: tuple[int, ...] | None = None
        enc_a: tuple[tuple[int, tuple[int, ...]], ...] | None = None
        enc_b: tuple[tuple[int, tuple[int, ...]], ...] | None = None
        scheme: str | None = None
        while cur.peek().text != "}":
            st = cur.expect_ident("exact_lowprec statement")
            if st.text == "dom_a":
                vals = _parse_sint_list(cur, "dom_a", err_cls, max_len=2, max_abs=1024)
                if len(vals) != 2 or vals[0] > vals[1]:
                    raise err_cls("dom_a must be [lo, hi] with lo <= hi", line=st.line, col=st.col)
                dom_a = (vals[0], vals[1])
                cur.expect_punct(";")
            elif st.text == "dom_b":
                vals = _parse_sint_list(cur, "dom_b", err_cls, max_len=2, max_abs=1024)
                if len(vals) != 2 or vals[0] > vals[1]:
                    raise err_cls("dom_b must be [lo, hi] with lo <= hi", line=st.line, col=st.col)
                dom_b = (vals[0], vals[1])
                cur.expect_punct(";")
            elif st.text == "products":
                p_val, pt = cur.expect_nat("products", max_val=MAX_LOWPREC_PRODUCTS)
                if p_val < 1:
                    raise err_cls("products must be >= 1", line=pt.line, col=pt.col)
                products = p_val
                cur.expect_punct(";")
            elif st.text == "scales":
                scales = _parse_sint_list(
                    cur, "scales", err_cls, max_len=MAX_LOWPREC_PRODUCTS, max_abs=MAX_LOWPREC_SCALE_ABS
                )
                cur.expect_punct(";")
            elif st.text == "enc_a":
                if products is None:
                    raise err_cls("products must appear before enc_a", line=st.line, col=st.col)
                enc_a = _parse_enc_table_block(cur, "enc_a", products, err_cls)
                cur.expect_punct(";")
            elif st.text == "enc_b":
                if products is None:
                    raise err_cls("products must appear before enc_b", line=st.line, col=st.col)
                enc_b = _parse_enc_table_block(cur, "enc_b", products, err_cls)
                cur.expect_punct(";")
            elif st.text == "scheme":
                sc_tok = cur.peek()
                if sc_tok.kind != "STRING":
                    raise err_cls("Expected string literal for scheme", line=sc_tok.line, col=sc_tok.col)
                cur.advance()
                scheme = sc_tok.text
                cur.expect_punct(";")
            else:
                raise err_cls(f"Unsupported statement {st.text!r} in exact_lowprec", line=st.line, col=st.col)
        cur.expect_punct("}")
        if dom_a is None or dom_b is None or products is None or scales is None:
            raise err_cls("exact_lowprec requires dom_a, dom_b, products, and scales", line=tok.line, col=tok.col)
        if len(scales) != products:
            raise err_cls(f"scales length {len(scales)} != products {products}", line=tok.line, col=tok.col)
        if scheme is None and (enc_a is None or enc_b is None):
            raise err_cls("exact_lowprec requires either explicit enc_a/enc_b tables or scheme", line=tok.line, col=tok.col)
        decl = AlgExactLowPrecDecl(
            ntok.text, fmt_tok.text, recon_den, acc_bits, dom_a, dom_b,
            products, scales, enc_a, enc_b, scheme, tok.line, tok.col,
        )
        nodes = 1 + len(scales) + (len(enc_a) if enc_a else 0) + (len(enc_b) if enc_b else 0)
        return decl, nodes

    if kw == "unbiased_estimator":
        cur.advance()
        ntok = cur.expect_ident("unbiased_estimator name")
        if ntok.text in seen_decl_names:
            raise err_cls(f"Duplicate declaration name {ntok.text!r}", line=ntok.line, col=ntok.col)
        cur.expect_punct("(")
        cur.expect_kw("mode")
        cur.expect_punct(":")
        mode_tok = cur.expect_ident("unbiased_estimator mode")
        if mode_tok.text not in ("exact_rational", "horvitz_thompson"):
            raise err_cls(f"Unsupported unbiased_estimator mode {mode_tok.text!r}", line=mode_tok.line, col=mode_tok.col)
        cur.expect_punct(")")
        cur.expect_punct("{")

        strategy: str | None = None
        strata: tuple[tuple[int, ...], ...] | None = None
        per_stratum_k: tuple[int, ...] | None = None
        control: tuple[str, ...] | None = None
        prob_overhead: str | None = None
        default_sel: str | None = None
        default_read: str | None = None
        outcomes: list[AlgEstimatorOutcome] = []

        while cur.peek().text != "}":
            st = cur.expect_ident("unbiased_estimator statement")
            if st.text == "strategy":
                strategy = cur.expect_ident("strategy").text
                cur.expect_punct(";")
            elif st.text == "strata":
                cur.expect_punct("[")
                s_rows: list[tuple[int, ...]] = []
                if cur.peek().text != "]":
                    while True:
                        row = _parse_sint_list(cur, "strata row", err_cls, max_len=MAX_ESTIMATOR_COORDS, max_abs=1024)
                        s_rows.append(row)
                        if cur.peek().text == ",":
                            cur.advance()
                            continue
                        break
                cur.expect_punct("]")
                strata = tuple(s_rows)
                cur.expect_punct(";")
            elif st.text == "per_stratum_k":
                per_stratum_k = _parse_sint_list(cur, "per_stratum_k", err_cls, max_len=MAX_ESTIMATOR_COORDS, max_abs=1024)
                cur.expect_punct(";")
            elif st.text == "control":
                control = _parse_rat_list(cur, "control", err_cls, max_len=MAX_ESTIMATOR_COORDS)
                cur.expect_punct(";")
            elif st.text == "prob_overhead":
                prob_overhead = _parse_rat_token(cur, "prob_overhead", err_cls)
                cur.expect_punct(";")
            elif st.text == "sel_cost":
                default_sel = _parse_rat_token(cur, "sel_cost", err_cls)
                cur.expect_punct(";")
            elif st.text == "read_cost":
                default_read = _parse_rat_token(cur, "read_cost", err_cls)
                cur.expect_punct(";")
            elif st.text == "outcome":
                if len(outcomes) >= MAX_ESTIMATOR_OUTCOMES:
                    raise err_cls(f"unbiased_estimator exceeds {MAX_ESTIMATOR_OUTCOMES} outcomes", line=st.line, col=st.col)
                p_val: str | None = None
                m_val: tuple[bool, ...] | None = None
                w_val: tuple[str, ...] | None = None
                sc_val: str | None = None
                rc_val: str | None = None
                while cur.peek().text != ";":
                    fk = cur.expect_ident("outcome field")
                    cur.expect_punct("=")
                    if fk.text == "p":
                        p_val = _parse_rat_token(cur, "outcome.p", err_cls)
                    elif fk.text == "mask":
                        m_val = _parse_bool_list_local(cur, "outcome.mask", err_cls, max_len=MAX_ESTIMATOR_COORDS)
                    elif fk.text == "weights":
                        w_val = _parse_rat_list(cur, "outcome.weights", err_cls, max_len=MAX_ESTIMATOR_COORDS)
                    elif fk.text in ("sel", "sel_cost"):
                        sc_val = _parse_rat_token(cur, "outcome.sel", err_cls)
                    elif fk.text in ("read", "read_cost"):
                        rc_val = _parse_rat_token(cur, "outcome.read", err_cls)
                    else:
                        raise err_cls(f"Unsupported outcome field {fk.text!r}", line=fk.line, col=fk.col)
                cur.expect_punct(";")
                if p_val is None or m_val is None or w_val is None:
                    raise err_cls("outcome requires p, mask, and weights", line=st.line, col=st.col)
                outcomes.append(AlgEstimatorOutcome(p_val, m_val, w_val, sc_val, rc_val, st.line, st.col))
            else:
                raise err_cls(f"Unsupported statement {st.text!r} in unbiased_estimator", line=st.line, col=st.col)
        cur.expect_punct("}")
        if not outcomes:
            raise err_cls("unbiased_estimator requires at least one outcome", line=tok.line, col=tok.col)
        if prob_overhead is None:
            prob_overhead = "0"
        decl_u = AlgUnbiasedEstimatorDecl(
            ntok.text, mode_tok.text, strategy, strata, per_stratum_k, control,
            prob_overhead, default_sel, default_read, tuple(outcomes), tok.line, tok.col,
        )
        return decl_u, 1 + len(outcomes)

    if kw == "merge_tree":
        cur.advance()
        ntok = cur.expect_ident("merge_tree name")
        if ntok.text in seen_decl_names:
            raise err_cls(f"Duplicate declaration name {ntok.text!r}", line=ntok.line, col=ntok.col)
        cur.expect_punct("(")
        cur.expect_kw("shards")
        cur.expect_punct(":")
        n_sh, sht = cur.expect_nat("merge_tree shards", max_val=MAX_MERGE_SHARDS)
        if n_sh < 1:
            raise err_cls("merge_tree shards must be >= 1", line=sht.line, col=sht.col)
        cur.expect_punct(",")
        cur.expect_kw("base")
        cur.expect_punct(":")
        base_v, bt = cur.expect_nat("merge_tree base", max_val=16)
        if base_v < 2:
            raise err_cls("merge_tree base must be >= 2", line=bt.line, col=bt.col)
        cur.expect_punct(")")
        cur.expect_punct("{")
        cur.expect_kw("tree")
        tree_obj, tnodes = _parse_merge_tree_expr(cur, n_sh, 0, err_cls)
        cur.expect_punct(";")
        cur.expect_punct("}")
        return AlgMergeTreeDecl(ntok.text, n_sh, base_v, tree_obj, tok.line, tok.col), 1 + tnodes

    if kw == "branch_recovery":
        cur.advance()
        ntok = cur.expect_ident("branch_recovery name")
        if ntok.text in seen_decl_names:
            raise err_cls(f"Duplicate declaration name {ntok.text!r}", line=ntok.line, col=ntok.col)
        cur.expect_punct("(")
        cur.expect_kw("nodes")
        cur.expect_punct(":")
        n_nodes, nt = cur.expect_nat("branch_recovery nodes", max_val=MAX_BRANCH_NODES)
        if n_nodes < 1:
            raise err_cls("branch_recovery nodes must be >= 1", line=nt.line, col=nt.col)
        cur.expect_punct(",")
        cur.expect_kw("max_slots")
        cur.expect_punct(":")
        max_slots, mst = cur.expect_nat("branch_recovery max_slots", max_val=MAX_BRANCH_NODES)
        if max_slots < 1:
            raise err_cls("branch_recovery max_slots must be >= 1", line=mst.line, col=mst.col)
        cur.expect_punct(")")
        cur.expect_punct("{")

        trace: list[tuple[str, int]] = []
        claimed: list[tuple[int, int]] = []
        final_state: int | None = None
        while cur.peek().text != "}":
            st = cur.expect_ident("branch_recovery statement")
            if st.text == "trace":
                cur.expect_punct("[")
                if cur.peek().text != "]":
                    while True:
                        act_tok = cur.expect_ident("recovery action")
                        if act_tok.text not in ("apply", "rollback", "checkpoint", "evict", "restore"):
                            raise err_cls(
                                f"Unsupported branch_recovery action {act_tok.text!r}",
                                line=act_tok.line,
                                col=act_tok.col,
                            )
                        cur.expect_punct("(")
                        nid, _ = cur.expect_nat("action node_id", max_val=n_nodes - 1)
                        cur.expect_punct(")")
                        if len(trace) >= MAX_BRANCH_TRACE:
                            raise err_cls(f"branch_recovery trace exceeds {MAX_BRANCH_TRACE}", line=act_tok.line, col=act_tok.col)
                        trace.append((act_tok.text, nid))
                        if cur.peek().text == ",":
                            cur.advance()
                            continue
                        break
                cur.expect_punct("]")
                cur.expect_punct(";")
            elif st.text == "claimed_states":
                cur.expect_punct("[")
                if cur.peek().text != "]":
                    while True:
                        nid, _ = cur.expect_nat("claimed node_id", max_val=n_nodes - 1)
                        cur.expect_punct(":")
                        sval, _ = cur.expect_nat("claimed state", max_val=10**9)
                        claimed.append((nid, sval))
                        if cur.peek().text == ",":
                            cur.advance()
                            continue
                        break
                cur.expect_punct("]")
                cur.expect_punct(";")
            elif st.text == "final_state":
                final_state, _ = cur.expect_nat("final_state", max_val=10**9)
                cur.expect_punct(";")
            else:
                raise err_cls(f"Unsupported statement {st.text!r} in branch_recovery", line=st.line, col=st.col)
        cur.expect_punct("}")
        if final_state is None or not claimed:
            raise err_cls("branch_recovery requires trace, claimed_states, and final_state", line=tok.line, col=tok.col)
        return (
            AlgBranchRecoveryDecl(
                ntok.text, n_nodes, max_slots, tuple(trace), tuple(claimed), final_state, tok.line, tok.col
            ),
            1 + len(trace) + len(claimed),
        )

    if kw == "linear_code":
        cur.advance()
        ntok = cur.expect_ident("linear_code name")
        if ntok.text in seen_decl_names:
            raise err_cls(f"Duplicate declaration name {ntok.text!r}", line=ntok.line, col=ntok.col)
        cur.expect_punct("(")
        cur.expect_kw("inputs")
        cur.expect_punct(":")
        n_in, it = cur.expect_nat("linear_code inputs", max_val=MAX_LINEAR_INPUTS)
        if n_in < 1:
            raise err_cls("linear_code inputs must be >= 1", line=it.line, col=it.col)
        cur.expect_punct(",")
        cur.expect_kw("outputs")
        cur.expect_punct(":")
        n_out, ot = cur.expect_nat("linear_code outputs", max_val=MAX_LINEAR_OUTPUTS)
        if n_out < 1:
            raise err_cls("linear_code outputs must be >= 1", line=ot.line, col=ot.col)
        cur.expect_punct(")")
        cur.expect_punct("{")

        gates: list[tuple[int, int]] = []
        output_wires: tuple[int, ...] | None = None
        while cur.peek().text != "}":
            st = cur.expect_ident("linear_code statement")
            if st.text == "xor":
                cur.expect_punct("(")
                max_w = n_in + len(gates) - 1
                a, _ = cur.expect_nat("xor left wire", max_val=MAX_LINEAR_INPUTS + MAX_LINEAR_GATES)
                cur.expect_punct(",")
                b, _ = cur.expect_nat("xor right wire", max_val=MAX_LINEAR_INPUTS + MAX_LINEAR_GATES)
                cur.expect_punct(")")
                cur.expect_punct(";")
                if len(gates) >= MAX_LINEAR_GATES:
                    raise err_cls(f"linear_code exceeds {MAX_LINEAR_GATES} gates", line=st.line, col=st.col)
                gates.append((a, b))
            elif st.text == "outputs":
                vals = _parse_sint_list(
                    cur, "outputs", err_cls, max_len=MAX_LINEAR_OUTPUTS, max_abs=MAX_LINEAR_INPUTS + MAX_LINEAR_GATES
                )
                if any(v < 0 for v in vals):
                    raise err_cls("output wire indices must be non-negative", line=st.line, col=st.col)
                output_wires = vals
                cur.expect_punct(";")
            else:
                raise err_cls(f"Unsupported statement {st.text!r} in linear_code", line=st.line, col=st.col)
        cur.expect_punct("}")
        if output_wires is None or len(output_wires) != n_out:
            raise err_cls(
                f"linear_code outputs length must equal {n_out}",
                line=tok.line,
                col=tok.col,
            )
        return (
            AlgLinearCodeDecl(ntok.text, n_in, n_out, tuple(gates), output_wires, tok.line, tok.col),
            1 + len(gates) + len(output_wires),
        )

    if kw == "pipeline_schedule":
        cur.advance()
        ntok = cur.expect_ident("pipeline_schedule name")
        if ntok.text in seen_decl_names:
            raise err_cls(f"Duplicate declaration name {ntok.text!r}", line=ntok.line, col=ntok.col)
        cur.expect_punct("(")
        cur.expect_kw("stages")
        cur.expect_punct(":")
        n_st, stt = cur.expect_nat("pipeline_schedule stages", max_val=MAX_PIPELINE_STAGES)
        if n_st < 1:
            raise err_cls("pipeline_schedule stages must be >= 1", line=stt.line, col=stt.col)
        cur.expect_punct(",")
        cur.expect_kw("microbatches")
        cur.expect_punct(":")
        n_mb, mbt = cur.expect_nat("pipeline_schedule microbatches", max_val=MAX_PIPELINE_MICROBATCHES)
        if n_mb < 1:
            raise err_cls("pipeline_schedule microbatches must be >= 1", line=mbt.line, col=mbt.col)
        cur.expect_punct(")")
        cur.expect_punct("{")

        ops: list[tuple[int, int, str, int]] = []
        seen_keys: set[tuple[int, int, str]] = set()
        while cur.peek().text != "}":
            cur.expect_kw("op")
            cur.expect_punct("(")
            cur.expect_kw("m")
            cur.expect_punct(":")
            mv, _ = cur.expect_nat("op.m", max_val=n_mb - 1)
            cur.expect_punct(",")
            cur.expect_kw("s")
            cur.expect_punct(":")
            sv, _ = cur.expect_nat("op.s", max_val=n_st - 1)
            cur.expect_punct(",")
            cur.expect_kw("p")
            cur.expect_punct(":")
            ptok = cur.expect_ident("op.p")
            if ptok.text not in ("F", "B", "W"):
                raise err_cls(f"pipeline_schedule phase must be F, B, or W, got {ptok.text!r}", line=ptok.line, col=ptok.col)
            cur.expect_punct(",")
            cur.expect_kw("start")
            cur.expect_punct(":")
            st_v, _ = cur.expect_nat("op.start", max_val=MAX_PIPELINE_START)
            cur.expect_punct(")")
            cur.expect_punct(";")
            key = (mv, sv, ptok.text)
            if key in seen_keys:
                raise err_cls(f"Duplicate pipeline op {key}", line=ptok.line, col=ptok.col)
            seen_keys.add(key)
            ops.append((mv, sv, ptok.text, st_v))
        cur.expect_punct("}")
        expected_n = 3 * n_mb * n_st
        if len(ops) != expected_n:
            raise err_cls(
                f"pipeline_schedule requires exactly {expected_n} ops (got {len(ops)})",
                line=tok.line,
                col=tok.col,
            )
        phase_ord = {"F": 0, "B": 1, "W": 2}
        ops.sort(key=lambda o: (o[0], o[1], phase_ord[o[2]]))
        return (
            AlgPipelineScheduleDecl(ntok.text, n_st, n_mb, tuple(ops), tok.line, tok.col),
            1 + len(ops),
        )

    return None


# ---------------------------------------------------------------------------
# Formatter hook for checkers/bean/sbean.py
# ---------------------------------------------------------------------------

def format_new_family_decl(d: Any) -> list[str] | None:
    s2_lines = _s2.format_stream2_decl(d)
    if s2_lines is not None:
        return s2_lines
    if isinstance(d, AlgExactLowPrecDecl):
        lines = [
            f"  exact_lowprec {d.name}(format: {d.fmt}, recon_den: {d.recon_den}, acc_bits: {d.acc_bits}) {{",
            f"    dom_a [{d.dom_a[0]}, {d.dom_a[1]}];",
            f"    dom_b [{d.dom_b[0]}, {d.dom_b[1]}];",
            f"    products {d.products};",
            f"    scales [{', '.join(str(x) for x in d.scales)}];",
        ]
        if d.enc_a is not None:
            lines.append("    enc_a {")
            for k, vals in d.enc_a:
                lines.append(f"      {k}: [{', '.join(str(x) for x in vals)}];")
            lines.append("    };")
        if d.enc_b is not None:
            lines.append("    enc_b {")
            for k, vals in d.enc_b:
                lines.append(f"      {k}: [{', '.join(str(x) for x in vals)}];")
            lines.append("    };")
        if d.scheme is not None:
            lines.append(f'    scheme "{d.scheme}";')
        lines.append("  }")
        return lines

    if isinstance(d, AlgUnbiasedEstimatorDecl):
        lines = [f"  unbiased_estimator {d.name}(mode: {d.mode}) {{"]
        if d.strategy is not None:
            lines.append(f"    strategy {d.strategy};")
        if d.strata is not None:
            st_s = ", ".join("[" + ", ".join(str(x) for x in row) + "]" for row in d.strata)
            lines.append(f"    strata [{st_s}];")
        if d.per_stratum_k is not None:
            lines.append(f"    per_stratum_k [{', '.join(str(x) for x in d.per_stratum_k)}];")
        if d.control is not None:
            lines.append(f"    control [{', '.join(f'\"{x}\"' for x in d.control)}];")
        lines.append(f'    prob_overhead "{d.prob_overhead}";')
        if d.default_sel_cost is not None:
            lines.append(f'    sel_cost "{d.default_sel_cost}";')
        if d.default_read_cost is not None:
            lines.append(f'    read_cost "{d.default_read_cost}";')
        for o in d.outcomes:
            ms = ", ".join("true" if b else "false" for b in o.mask)
            ws = ", ".join(f'"{w}"' for w in o.weights)
            extra = ""
            if o.sel_cost is not None:
                extra += f' sel="{o.sel_cost}"'
            if o.read_cost is not None:
                extra += f' read="{o.read_cost}"'
            lines.append(f'    outcome p="{o.prob}" mask=[{ms}] weights=[{ws}]{extra};')
        lines.append("  }")
        return lines

    if isinstance(d, AlgMergeTreeDecl):
        return [
            f"  merge_tree {d.name}(shards: {d.shards}, base: {d.base}) {{",
            f"    tree {_format_merge_tree_expr(d.tree)};",
            "  }",
        ]

    if isinstance(d, AlgBranchRecoveryDecl):
        tr_s = ", ".join(f"{act}({nid})" for act, nid in d.trace)
        cs_s = ", ".join(f"{nid}: {sv}" for nid, sv in d.claimed_states)
        return [
            f"  branch_recovery {d.name}(nodes: {d.nodes}, max_slots: {d.max_slots}) {{",
            f"    trace [{tr_s}];",
            f"    claimed_states [{cs_s}];",
            f"    final_state {d.final_state};",
            "  }",
        ]

    if isinstance(d, AlgLinearCodeDecl):
        lines = [f"  linear_code {d.name}(inputs: {d.inputs}, outputs: {d.outputs}) {{"]
        for a, b in d.gates:
            lines.append(f"    xor({a}, {b});")
        lines.append(f"    outputs [{', '.join(str(w) for w in d.output_wires)}];")
        lines.append("  }")
        return lines

    if isinstance(d, AlgPipelineScheduleDecl):
        lines = [f"  pipeline_schedule {d.name}(stages: {d.stages}, microbatches: {d.microbatches}) {{"]
        for mv, sv, pv, st_v in d.ops:
            lines.append(f"    op(m: {mv}, s: {sv}, p: {pv}, start: {st_v});")
        lines.append("  }")
        return lines

    for _, _, _fmt_fn, _, _, _ in _V2_STREAMS:
        _res = _fmt_fn(d)
        if _res is not None:
            return _res
    return None


# ---------------------------------------------------------------------------
# IR lowering hooks for checkers/bean/sbean.py
# ---------------------------------------------------------------------------

def lower_new_family_decl_to_ir(decl: Any) -> dict[str, Any] | None:
    s2_ir = _s2.lower_stream2_decl_to_ir(decl)
    if s2_ir is not None:
        return s2_ir
    if isinstance(decl, AlgExactLowPrecDecl):
        return {
            "decl": "exact_lowprec",
            "name": decl.name,
            "format": decl.fmt,
            "recon_den": decl.recon_den,
            "acc_bits": decl.acc_bits,
            "dom_a": [decl.dom_a[0], decl.dom_a[1]],
            "dom_b": [decl.dom_b[0], decl.dom_b[1]],
            "products": decl.products,
            "scales": list(decl.scales),
            "enc_a": [[k, list(vs)] for k, vs in decl.enc_a] if decl.enc_a is not None else None,
            "enc_b": [[k, list(vs)] for k, vs in decl.enc_b] if decl.enc_b is not None else None,
            "scheme": decl.scheme,
        }

    if isinstance(decl, AlgUnbiasedEstimatorDecl):
        return {
            "decl": "unbiased_estimator",
            "name": decl.name,
            "mode": decl.mode,
            "strategy": decl.strategy,
            "strata": [list(r) for r in decl.strata] if decl.strata is not None else None,
            "per_stratum_k": list(decl.per_stratum_k) if decl.per_stratum_k is not None else None,
            "control": list(decl.control) if decl.control is not None else None,
            "prob_overhead": decl.prob_overhead,
            "default_sel_cost": decl.default_sel_cost,
            "default_read_cost": decl.default_read_cost,
            "outcomes": [
                {
                    "prob": o.prob,
                    "mask": list(o.mask),
                    "weights": list(o.weights),
                    "sel_cost": o.sel_cost,
                    "read_cost": o.read_cost,
                }
                for o in decl.outcomes
            ],
        }

    if isinstance(decl, AlgMergeTreeDecl):
        return {
            "decl": "merge_tree",
            "name": decl.name,
            "shards": decl.shards,
            "base": decl.base,
            "tree": decl.tree,
        }

    if isinstance(decl, AlgBranchRecoveryDecl):
        return {
            "decl": "branch_recovery",
            "name": decl.name,
            "nodes": decl.nodes,
            "max_slots": decl.max_slots,
            "trace": [[act, nid] for act, nid in decl.trace],
            "claimed_states": [[nid, sv] for nid, sv in decl.claimed_states],
            "final_state": decl.final_state,
        }

    if isinstance(decl, AlgLinearCodeDecl):
        return {
            "decl": "linear_code",
            "name": decl.name,
            "inputs": decl.inputs,
            "outputs": decl.outputs,
            "gates": [[a, b] for a, b in decl.gates],
            "output_wires": list(decl.output_wires),
        }

    if isinstance(decl, AlgPipelineScheduleDecl):
        return {
            "decl": "pipeline_schedule",
            "name": decl.name,
            "stages": decl.stages,
            "microbatches": decl.microbatches,
            "ops": [{"m": mv, "s": sv, "p": pv, "start": st_v} for mv, sv, pv, st_v in decl.ops],
        }

    for _, _, _, _lower_ir_fn, _, _ in _V2_STREAMS:
        _res = _lower_ir_fn(decl)
        if _res is not None:
            return _res
    return None


_BLOCK_TO_DECL_CLS: dict[str, type[Any]] = {
    "exact_lowprec": AlgExactLowPrecDecl,
    "unbiased_estimator": AlgUnbiasedEstimatorDecl,
    "merge_tree": AlgMergeTreeDecl,
    "branch_recovery": AlgBranchRecoveryDecl,
    "linear_code": AlgLinearCodeDecl,
    "pipeline_schedule": AlgPipelineScheduleDecl,
}


def lower_open_race_new_family(
    alg_block: str,
    mod: Any,
    case_id: str,
    race: str,
    err_cls: type[Exception],
) -> dict[str, Any] | None:
    for _blocks, _, _, _, _lower_or_fn, _ in _V2_STREAMS:
        if alg_block in _blocks:
            return _lower_or_fn(alg_block, mod, case_id, race, err_cls)
    cls = _BLOCK_TO_DECL_CLS.get(alg_block)
    if cls is None:
        return None
    blocks = [d for d in mod.decls if isinstance(d, cls)]
    if len(blocks) != 1 or len(mod.decls) != 1:
        raise err_cls(
            f"{race} requires exactly 1 {alg_block} declaration",
            line=mod.line,
            col=mod.col,
        )
    ir = lower_new_family_decl_to_ir(blocks[0])
    assert ir is not None
    ir.pop("decl", None)
    ir.pop("name", None)
    return {"case_id": case_id, **ir}


# ---------------------------------------------------------------------------
# Lean formatting helpers
# ---------------------------------------------------------------------------

def _lean_int(v: int) -> str:
    return f"({v})" if v < 0 else str(v)


def _lean_nat_list(xs: Sequence[int]) -> str:
    return "[" + ", ".join(str(int(v)) for v in xs) + "]"


def _lean_int_array(xs: Sequence[int]) -> str:
    return "#[" + ", ".join(_lean_int(int(v)) for v in xs) + "]"


def _lean_bool_list(xs: Sequence[bool]) -> str:
    return "[" + ", ".join("true" if b else "false" for b in xs) + "]"


def _lean_q(q: Fraction) -> str:
    return f"{{ num := {_lean_int(q.numerator)}, den := {q.denominator}, den_pos := by decide }}"


def _parse_frac(val: Any, label: str, err_cls: type[Exception]) -> Fraction:
    if isinstance(val, bool):
        raise err_cls(f"{label} must not be boolean.")
    if isinstance(val, int):
        return Fraction(val, 1)
    if isinstance(val, str):
        s = val.strip()
        if not _RATIONAL_STR_RE.match(s):
            raise err_cls(f"Invalid exact rational {val!r} for {label}.")
        return Fraction(s)
    raise err_cls(f"Unsupported rational type {type(val).__name__} for {label}.")


# ---------------------------------------------------------------------------
# Python reference semantics + Lean 4.14.0 replay snippet builder
# ---------------------------------------------------------------------------

def _resolve_lowprec_scheme(scheme: str) -> tuple[dict[int, tuple[int, ...]], dict[int, tuple[int, ...]]] | None:
    from checkers import exact_lowprec as elp

    if scheme == "int4_outer_2x2_hi_lo":
        d = elp.build_int4_x_int4_baseline()
        return dict(d.enc_a), dict(d.enc_b)
    if scheme == "int4_karatsuba_3prod_hi_lo_sum":
        d = elp.build_int4_x_int4_reference()
        return dict(d.enc_a), dict(d.enc_b)
    if scheme in ("int4_x_int8_baseline", "int4_int8_baseline_6prod"):
        d = elp.build_int4_x_int8_baseline()
        return dict(d.enc_a), dict(d.enc_b)
    if scheme in ("int4_x_int8_reference", "int4_int8_hybrid_karatsuba_5prod"):
        d = elp.build_int4_x_int8_reference()
        return dict(d.enc_a), dict(d.enc_b)
    if scheme in ("int8_x_int8_baseline", "int8_baseline_9prod"):
        d = elp.build_int8_x_int8_baseline()
        return dict(d.enc_a), dict(d.enc_b)
    if scheme in ("int8_x_int8_reference", "int8_karatsuba_6prod"):
        d = elp.build_int8_x_int8_reference()
        return dict(d.enc_a), dict(d.enc_b)
    if scheme in ("ternary_x_int8_reference", "ternary_int8_3prod"):
        d = elp.build_ternary_x_int8_reference()
        return dict(d.enc_a), dict(d.enc_b)
    return None


def _eval_merge_tree_py(
    spec: Mapping[str, Any], tree: Mapping[str, Any]
) -> tuple[int, int, int, dict[str, Any], list[int]]:
    shards = spec["shards"]
    pen = spec["penalty_matrix"]
    base = int(spec["base"])
    merge_base = int(spec["merge_base_cost"])
    rescale_unit = int(spec["rescale_cost_per_unit"])
    weight_factor = int(spec["weight_cost_factor"])

    def _merge_state(a: dict[str, Any], b: dict[str, Any]) -> dict[str, Any]:
        if a["is_empty"]:
            return b
        if b["is_empty"]:
            return a
        m = max(a["max_logit"], b["max_logit"])
        da = m - a["max_logit"]
        db = m - b["max_logit"]
        ea = a["scale_exp"] + da
        eb = b["scale_exp"] + db
        e = max(ea, eb)
        wa = base ** (e - ea)
        wb = base ** (e - eb)
        return {
            "is_empty": False,
            "max_logit": m,
            "scale_exp": e,
            "l": a["l"] * wa + b["l"] * wb,
            "o": a["o"] * wa + b["o"] * wb,
        }

    def _rec(node: Mapping[str, Any]) -> tuple[int, int, int, dict[str, Any], list[int]]:
        if node["kind"] == "leaf":
            idx = int(node["shard"])
            if 0 <= idx < len(shards):
                sh = shards[idx]
                st = {
                    "is_empty": False,
                    "max_logit": int(sh["max_logit"]),
                    "scale_exp": int(sh["scale_exp"]),
                    "l": int(sh["l"]),
                    "o": int(sh["o"]),
                }
                return int(sh["device_id"]), int(sh["weight"]), 0, st, [idx]
            st = {"is_empty": True, "max_logit": 0, "scale_exp": 0, "l": 0, "o": 0}
            return 0, 0, 0, st, [idx]
        dev = int(node["dev"])
        dl, wl, cl, sl, ll = _rec(node["left"])
        dr, wr, cr, sr, lr = _rec(node["right"])
        xl = 0 if dl == dev else int(pen[dl][dev]) * wl
        xr = 0 if dr == dev else int(pen[dr][dev]) * wr
        shift = 0 if (sl["is_empty"] or sr["is_empty"]) else abs(sl["max_logit"] - sr["max_logit"])
        mcost = merge_base + rescale_unit * shift + weight_factor * (wl + wr)
        return dev, wl + wr, cl + cr + xl + xr + mcost, _merge_state(sl, sr), ll + lr

    return _rec(tree)


def _lean_merge_tree(node: Mapping[str, Any]) -> str:
    if node["kind"] == "leaf":
        return f"MergeTree.leaf {int(node['shard'])}"
    return (
        f"MergeTree.node {int(node['dev'])} "
        f"({_lean_merge_tree(node['left'])}) "
        f"({_lean_merge_tree(node['right'])})"
    )


def _check_branch_recovery_py(spec: Mapping[str, Any], plan: Mapping[str, Any]) -> tuple[bool, int, str | None]:
    M = int(spec["modulus"])
    init_state = int(spec["init_state"])
    max_slots = int(spec["max_state_slots"])
    max_trace = int(spec["max_trace_len"])
    ops = spec["ops"]
    nodes = spec["nodes"]
    accepted_path = [int(x) for x in spec["accepted_path"]]
    commit_node = int(spec["commit_node"])

    if M <= 1 or max_slots < 1 or not nodes:
        return False, 0, "Invalid branching tree spec."
    for idx, nd in enumerate(nodes):
        if int(nd["node_id"]) != idx:
            return False, 0, f"Malformed node_id at index {idx}."
        if idx == 0:
            if nd["parent_id"] is not None:
                return False, 0, "Root node must have parent_id = null."
        else:
            p = nd["parent_id"]
            if p is None or not (0 <= int(p) < idx) or not (0 <= int(nd["op_token"]) < len(ops)):
                return False, 0, f"Malformed parent or op_token at node {idx}."

    # Reference states along unique root-to-node path
    ref_states: list[int] = [init_state % M]
    for idx in range(1, len(nodes)):
        p = int(nodes[idx]["parent_id"])
        op = ops[int(nodes[idx]["op_token"])]
        ref_states.append((int(op["a"]) * ref_states[p] + int(op["b"])) % M)

    # Validate accepted_path
    if not accepted_path or accepted_path[0] != 0 or accepted_path[-1] != commit_node or commit_node >= len(nodes):
        return False, 0, "Invalid accepted_path in spec."
    for p, c in zip(accepted_path, accepted_path[1:]):
        if c >= len(nodes) or nodes[c]["parent_id"] != p:
            return False, 0, "Invalid edge in accepted_path."

    trace = plan["trace"]
    claimed = plan["claimed_states"]
    final_state = int(plan["final_state"])
    if len(trace) > max_trace:
        return False, len(trace), f"Trace length {len(trace)} exceeds max_trace_len {max_trace}."
    if len(claimed) != len(nodes):
        return False, len(trace), "claimed_states length mismatch."
    cmap: dict[int, int] = {}
    for nid, sv in claimed:
        cmap[int(nid)] = int(sv)
    for nid in range(len(nodes)):
        if cmap.get(nid) != ref_states[nid]:
            return False, len(trace), f"claimed_states mismatch at node {nid}."

    cur_node = 0
    cur_state = init_state % M
    checkpoints: list[tuple[int, int]] = []
    visited: set[int] = {0}
    peak_slots = 1

    for step_idx, (act, nid_raw) in enumerate(trace):
        nid = int(nid_raw)
        if act == "apply":
            if not (0 <= nid < len(nodes)):
                return False, len(trace), f"Step {step_idx}: OOB apply({nid})."
            nd = nodes[nid]
            if nd["parent_id"] != cur_node or not (cur_node < nid):
                return False, len(trace), f"Step {step_idx}: invalid apply({nid}) from {cur_node}."
            op = ops[int(nd["op_token"])]
            cur_node = nid
            cur_state = (int(op["a"]) * cur_state + int(op["b"])) % M
            visited.add(nid)
        elif act == "rollback":
            if cur_node != nid or not (0 <= nid < len(nodes)):
                return False, len(trace), f"Step {step_idx}: invalid rollback({nid}) from {cur_node}."
            nd = nodes[nid]
            p = nd["parent_id"]
            if p is None or not (int(p) < nid):
                return False, len(trace), f"Step {step_idx}: cannot rollback root."
            op = ops[int(nd["op_token"])]
            a, b, a_inv = int(op["a"]), int(op["b"]), int(op["a_inv"])
            if not (a < M and a_inv < M and (a * a_inv) % M == 1):
                return False, len(trace), f"Step {step_idx}: non-invertible rollback({nid})."
            cur_node = int(p)
            cur_state = (a_inv * ((cur_state + M - (b % M)) % M)) % M
            visited.add(cur_node)
        elif act == "checkpoint":
            if cur_node != nid or any(k == nid for k, _ in checkpoints):
                return False, len(trace), f"Step {step_idx}: invalid checkpoint({nid})."
            checkpoints.insert(0, (nid, cur_state))
            live = 1 + len(checkpoints)
            if live > max_slots:
                return False, len(trace), f"Step {step_idx}: live slots {live} > max_slots {max_slots}."
            peak_slots = max(peak_slots, live)
        elif act == "evict":
            if not any(k == nid for k, _ in checkpoints):
                return False, len(trace), f"Step {step_idx}: evict({nid}) missing checkpoint."
            checkpoints = [(k, v) for k, v in checkpoints if k != nid]
        elif act == "restore":
            hit = next((v for k, v in checkpoints if k == nid), None)
            if hit is None:
                return False, len(trace), f"Step {step_idx}: restore({nid}) missing checkpoint."
            cur_node = nid
            cur_state = hit
            visited.add(nid)
        else:
            return False, len(trace), f"Step {step_idx}: unknown action {act!r}."

    if len(visited) != len(nodes):
        return False, len(trace), "Not all tree nodes visited."
    if cur_node != commit_node or cur_state != final_state or final_state != ref_states[commit_node]:
        return False, len(trace), "Final committed node/state mismatch."
    if peak_slots > max_slots:
        return False, len(trace), "Peak slots exceeded."
    return True, len(trace), None


def build_new_family_lean_snippet(
    family: str,
    alg_block: str,
    submode: str | None,
    rid: str,
    case_id: str,
    spec: Mapping[str, Any],
    plan: Mapping[str, Any],
    err_cls: type[Exception],
) -> tuple[bool, int, str | None, str, list[str], str] | None:
    """Verify a plan in Python and build a self-contained Lean 4.14.0 replay snippet."""
    s2_res = _s2.build_stream2_lean_snippet(
        family, alg_block, submode, rid, case_id, spec, plan, err_cls
    )
    if s2_res is not None:
        return s2_res

    # 1. ExactLowPrecArith
    if family == "ExactLowPrecArith" and alg_block == "exact_lowprec":
        dom_a = (int(spec["dom_a"][0]), int(spec["dom_a"][1]))
        dom_b = (int(spec["dom_b"][0]), int(spec["dom_b"][1]))
        recon_den = int(spec["recon_den"])
        max_acc_bits = int(spec.get("max_acc_bits", 64))

        plan_dom_a = (int(plan["dom_a"][0]), int(plan["dom_a"][1]))
        plan_dom_b = (int(plan["dom_b"][0]), int(plan["dom_b"][1]))
        products = int(plan["products"])
        scales = [int(s) for s in plan["scales"]]
        acc_bits = int(plan["acc_bits"])
        plan_recon_den = int(plan["recon_den"])

        enc_a_map: dict[int, tuple[int, ...]]
        enc_b_map: dict[int, tuple[int, ...]]
        if plan.get("enc_a") is not None and plan.get("enc_b") is not None:
            enc_a_map = {int(k): tuple(int(x) for x in vs) for k, vs in plan["enc_a"]}
            enc_b_map = {int(k): tuple(int(x) for x in vs) for k, vs in plan["enc_b"]}
        elif plan.get("scheme"):
            resolved = _resolve_lowprec_scheme(str(plan["scheme"]))
            if resolved is None:
                raise err_cls(f"Unknown exact_lowprec scheme {plan['scheme']!r}.")
            enc_a_map, enc_b_map = resolved
        else:
            raise err_cls("exact_lowprec plan missing enc_a/enc_b tables and scheme.")

        s_min = -(1 << (acc_bits - 1))
        s_max = (1 << (acc_bits - 1)) - 1
        ok = (
            plan_dom_a == dom_a
            and plan_dom_b == dom_b
            and plan_recon_den == recon_den
            and 1 <= acc_bits <= max_acc_bits
            and recon_den > 0
            and products >= 1
            and len(scales) == products
        )
        err_msg: str | None = None if ok else "exact_lowprec header/spec mismatch."
        if ok:
            for a in range(dom_a[0], dom_a[1] + 1):
                sl = enc_a_map.get(a)
                if sl is None or len(sl) != products or any(v not in FP4_E2M1_SCALED2 for v in sl):
                    ok, err_msg = False, f"Invalid enc_a slice for a={a}."
                    break
        if ok:
            for b in range(dom_b[0], dom_b[1] + 1):
                sl = enc_b_map.get(b)
                if sl is None or len(sl) != products or any(v not in FP4_E2M1_SCALED2 for v in sl):
                    ok, err_msg = False, f"Invalid enc_b slice for b={b}."
                    break
        if ok:
            for a in range(dom_a[0], dom_a[1] + 1):
                sa = enc_a_map[a]
                for b in range(dom_b[0], dom_b[1] + 1):
                    sb = enc_b_map[b]
                    acc = 0
                    if not (s_min <= 0 <= s_max):
                        ok, err_msg = False, "Initial acc=0 out of bounds."
                        break
                    for i in range(products):
                        acc += scales[i] * sa[i] * sb[i]
                        if not (s_min <= acc <= s_max):
                            ok, err_msg = False, f"Partial accumulator overflow at ({a},{b}), step {i}: {acc}."
                            break
                    if not ok:
                        break
                    if acc != recon_den * a * b:
                        ok, err_msg = False, f"Reconstruction mismatch at ({a},{b}): got {acc}, expected {recon_den * a * b}."
                        break
                if not ok:
                    break

        def _mk_enc_fn(fn_name: str, dom: tuple[int, int], tbl: Mapping[int, tuple[int, ...]]) -> list[str]:
            lo, hi = dom
            rows_lit = ", ".join(_lean_int_array(tbl.get(v, ())) for v in range(lo, hi + 1))
            tbl_name = f"{fn_name}Tbl"
            return [
                f"private def {tbl_name} : Array (Array Int) := #[{rows_lit}]",
                f"private def {fn_name} (x : Int) : Array Int :=",
                f"  if {_lean_int(lo)} ≤ x ∧ x ≤ {_lean_int(hi)} then {tbl_name}.getD (x - {_lean_int(lo)}).toNat #[] else #[]",
            ]

        cost = products
        thm = "RaceToZero.Families.ExactLowPrecArith.checkExactLowPrec_sound"
        exp_b = "true" if ok else "false"
        snippet_lines = [
            "import RaceToZero.Families.ExactLowPrecArith",
            "open RaceToZero.Families.ExactLowPrecArith",
            "set_option maxHeartbeats 32000000",
            "set_option maxRecDepth 16384",
            *_mk_enc_fn("replayEncA", dom_a, enc_a_map),
            *_mk_enc_fn("replayEncB", dom_b, enc_b_map),
            "private def replayDecomp : LowPrecDecomp :=",
            f"  {{ domA := ({_lean_int(dom_a[0])}, {_lean_int(dom_a[1])}), "
            f"domB := ({_lean_int(dom_b[0])}, {_lean_int(dom_b[1])}), "
            f"numProducts := {products}, encA := replayEncA, encB := replayEncB, "
            f"scales := {_lean_int_array(scales)}, reconDen := {recon_den}, accBits := {acc_bits} }}",
            f"theorem replay_check : checkExactLowPrec replayDecomp = {exp_b} := by decide",
            "#print axioms replay_check",
            f"#print axioms {thm}",
            "",
        ]
        return ok, cost, err_msg, "\n".join(snippet_lines), ["replay_check", thm], thm

    # 2. UnbiasedEstimator
    if family == "UnbiasedEstimator" and alg_block == "unbiased_estimator":
        target_grad = [_parse_frac(x, f"spec.target_grad[{i}]", err_cls) for i, x in enumerate(spec["target_grad"])]
        num_coords = len(target_grad)
        eps_sq = _parse_frac(spec["eps_sq"], "spec.eps_sq", err_cls)
        min_sel = _parse_frac(spec.get("min_sel_cost", "0"), "spec.min_sel_cost", err_cls)
        min_read = _parse_frac(spec.get("min_read_per_active", "0"), "spec.min_read_per_active", err_cls)
        min_ctrl = _parse_frac(spec.get("min_control_per_coord", "0"), "spec.min_control_per_coord", err_cls)
        spec_max_work = _parse_frac(spec.get("max_expected_work", "1000000"), "spec.max_expected_work", err_cls)
        spec_prob_oh = _parse_frac(spec.get("prob_overhead", "0"), "spec.prob_overhead", err_cls)

        plan_prob_oh = _parse_frac(plan.get("prob_overhead", "0"), "plan.prob_overhead", err_cls)
        default_sel = _parse_frac(plan["default_sel_cost"], "plan.sel_cost", err_cls) if plan.get("default_sel_cost") is not None else min_sel
        default_read = _parse_frac(plan["default_read_cost"], "plan.read_cost", err_cls) if plan.get("default_read_cost") is not None else None

        if plan.get("control") is not None:
            control = [_parse_frac(x, f"plan.control[{i}]", err_cls) for i, x in enumerate(plan["control"])]
        elif "control_anchor" in spec:
            control = [_parse_frac(x, f"spec.control_anchor[{i}]", err_cls) for i, x in enumerate(spec["control_anchor"])]
        else:
            control = [Fraction(0)] * num_coords

        parsed_outcomes: list[dict[str, Any]] = []
        for idx, ro in enumerate(plan["outcomes"]):
            p = _parse_frac(ro["prob"], f"outcomes[{idx}].prob", err_cls)
            mask = [bool(b) for b in ro["mask"]]
            wts = [_parse_frac(w, f"outcomes[{idx}].weights[{j}]", err_cls) for j, w in enumerate(ro["weights"])]
            sc = _parse_frac(ro["sel_cost"], f"outcomes[{idx}].sel", err_cls) if ro.get("sel_cost") is not None else default_sel
            if ro.get("read_cost") is not None:
                rc = _parse_frac(ro["read_cost"], f"outcomes[{idx}].read", err_cls)
            elif default_read is not None:
                rc = default_read
            else:
                rc = min_read * sum(1 for b in mask if b)
            parsed_outcomes.append({"prob": p, "mask": mask, "weights": wts, "sel": sc, "read": rc})

        # Handle G4-02 full_deterministic baseline compatibility cleanly
        is_full_det = (
            plan.get("strategy") == "full_deterministic"
            and len(parsed_outcomes) == 1
            and parsed_outcomes[0]["prob"] == Fraction(1)
            and all(parsed_outcomes[0]["mask"])
        )
        eff_min_sel = Fraction(0) if is_full_det else min_sel
        eff_prob_oh = plan_prob_oh if is_full_det else max(plan_prob_oh, spec_prob_oh)
        if not is_full_det and plan_prob_oh < spec_prob_oh:
            # Let checker reject if under-reported prob_overhead
            eff_prob_oh = plan_prob_oh

        # Mirror checkUnbiasedEstimator exactly
        ok = (
            bool(parsed_outcomes)
            and len(control) == num_coords
            and eff_prob_oh >= 0
            and eps_sq >= 0
            and spec_max_work >= 0
            and min_read >= 0
            and eff_min_sel >= 0
            and min_ctrl >= 0
            and (is_full_det or plan_prob_oh >= spec_prob_oh)
            and eff_prob_oh >= min_ctrl * sum(1 for c in control if c != 0)
        )
        err_msg = None if ok else "Estimator overhead/metadata check failed."
        if ok:
            for idx, o in enumerate(parsed_outcomes):
                if len(o["mask"]) != num_coords or len(o["weights"]) != num_coords:
                    ok, err_msg = False, f"Outcome {idx} length mismatch."
                    break
                if o["prob"] <= 0 or o["sel"] < eff_min_sel or o["read"] < min_read * sum(1 for b in o["mask"] if b):
                    ok, err_msg = False, f"Outcome {idx} prob/sel/read bound violated."
                    break
                for i in range(num_coords):
                    if not o["mask"][i] and o["weights"][i] != control[i]:
                        ok, err_msg = False, f"Outcome {idx} inactive coord {i} differs from control."
                        break
                if not ok:
                    break
        if ok:
            psum = sum((o["prob"] for o in parsed_outcomes), Fraction(0))
            if psum != 1:
                ok, err_msg = False, f"Probabilities sum to {psum} != 1."
        if ok:
            for i in range(num_coords):
                eg = sum((o["prob"] * o["weights"][i] for o in parsed_outcomes), Fraction(0))
                if eg != target_grad[i]:
                    ok, err_msg = False, f"Biased on coord {i}: E[W]={eg} != {target_grad[i]}."
                    break
        var_val = sum(
            (
                o["prob"] * sum(((o["weights"][i] - target_grad[i]) ** 2 for i in range(num_coords)), Fraction(0))
                for o in parsed_outcomes
            ),
            Fraction(0),
        )
        exp_work = sum((o["prob"] * (o["sel"] + eff_prob_oh + o["read"]) for o in parsed_outcomes), Fraction(0))
        if ok and var_val > eps_sq:
            ok, err_msg = False, f"Total variance {var_val} exceeds eps_sq {eps_sq}."
        if ok and exp_work > spec_max_work:
            ok, err_msg = False, f"Expected work {exp_work} exceeds max_expected_work {spec_max_work}."
        if ok and plan.get("mode") == "horvitz_thompson":
            if any(c != 0 for c in control):
                ok, err_msg = False, "Horvitz-Thompson mode requires zero control."
            else:
                for i in range(num_coords):
                    pi = sum((o["prob"] for o in parsed_outcomes if o["mask"][i]), Fraction(0))
                    if target_grad[i] != 0 and pi <= 0:
                        ok, err_msg = False, f"HT inclusion prob 0 on nonzero coord {i}."
                        break
                    for o in parsed_outcomes:
                        if o["mask"][i] and pi * o["weights"][i] != target_grad[i]:
                            ok, err_msg = False, f"HT weight mismatch on coord {i}."
                            break
                        if not o["mask"][i] and o["weights"][i] != 0:
                            ok, err_msg = False, f"HT inactive weight nonzero on coord {i}."
                            break
                    if not ok:
                        break

        # Cost is integer expected work (or ceiling if fractional)
        cost = int(exp_work.numerator // exp_work.denominator) if exp_work.denominator == 1 else int((exp_work.numerator + exp_work.denominator - 1) // exp_work.denominator)
        use_ht = plan.get("mode") == "horvitz_thompson"
        thm = (
            "RaceToZero.Families.UnbiasedEstimator.checkHorvitzThompson_sound"
            if use_ht
            else "RaceToZero.Families.UnbiasedEstimator.checkUnbiasedEstimator_sound"
        )
        exp_b = "true" if ok else "false"
        # Use effective maxExpectedWork = max(spec_max_work, exp_work) only? No: use exact spec_max_work!
        lean_spec_oh = eff_prob_oh if (is_full_det or plan_prob_oh >= spec_prob_oh) else spec_prob_oh
        outs_lit: list[str] = []
        for o in parsed_outcomes:
            wl = ", ".join(_lean_q(w) for w in o["weights"])
            outs_lit.append(
                f"  {{ prob := {_lean_q(o['prob'])}, activeMask := {_lean_bool_list(o['mask'])}, "
                f"weights := [{wl}], selCost := {_lean_q(o['sel'])}, readCost := {_lean_q(o['read'])} }}"
            )
        tg_lit = ", ".join(_lean_q(g) for g in target_grad)
        ct_lit = ", ".join(_lean_q(c) for c in control)
        # Note: if plan under-reported prob_overhead below spec_prob_oh, also verify Q.le spec_prob_oh plan_prob_oh in Lean!
        check_expr = (
            f"checkHorvitzThompson replaySpec replayOutcomes"
            if use_ht
            else f"checkUnbiasedEstimator replaySpec replayControl replayOutcomes"
        )
        if not is_full_det:
            check_expr = f"({check_expr} && Q.le {_lean_q(spec_prob_oh)} {_lean_q(plan_prob_oh)})"
        snippet_lines = [
            "import RaceToZero.Families.UnbiasedEstimator",
            "open RaceToZero.Families.UnbiasedEstimator",
            "set_option maxHeartbeats 32000000",
            "set_option maxRecDepth 16384",
            "private def replaySpec : EstimatorSpec :=",
            f"  {{ numCoords := {num_coords}, targetGrad := [{tg_lit}], "
            f"probOverhead := {_lean_q(lean_spec_oh)}, epsSq := {_lean_q(eps_sq)}, "
            f"maxExpectedWork := {_lean_q(spec_max_work)}, "
            f"minReadPerActive := {_lean_q(min_read)}, minSelCost := {_lean_q(eff_min_sel)}, "
            f"minControlPerCoord := {_lean_q(min_ctrl)} }}",
            f"private def replayControl : List Q := [{ct_lit}]",
            "private def replayOutcomes : List SampleOutcome := [",
            ",\n".join(outs_lit),
            "]",
            f"theorem replay_check : {check_expr} = {exp_b} := by decide",
            "#print axioms replay_check",
            f"#print axioms {thm}",
            "",
        ]
        return ok, cost, err_msg, "\n".join(snippet_lines), ["replay_check", thm], thm

    # 3. HierarchicalMerge
    if family == "HierarchicalMerge" and alg_block == "merge_tree":
        num_shards = int(spec["num_shards"])
        base = int(spec["base"])
        shards = spec["shards"]
        pen = spec["penalty_matrix"]
        merge_base = int(spec["merge_base_cost"])
        rescale_unit = int(spec["rescale_cost_per_unit"])
        weight_factor = int(spec["weight_cost_factor"])

        if int(plan["shards"]) != num_shards or int(plan["base"]) != base:
            raise err_cls("merge_tree shards/base mismatch with spec.")
        _, _, cost, final_st, leaves = _eval_merge_tree_py(spec, plan["tree"])
        ok = (
            num_shards > 0
            and len(shards) == num_shards
            and base >= 2
            and len(leaves) == num_shards
            and sorted(leaves) == list(range(num_shards))
        )
        err_msg = None if ok else "merge_tree failed exact shard cover."

        shards_lit = ", ".join(
            f"{{ shardId := {int(sh['shard_id'])}, weight := {int(sh['weight'])}, "
            f"deviceId := {int(sh['device_id'])}, "
            f"state := OnlineState.singleton {_lean_int(int(sh['max_logit']))} {int(sh['scale_exp'])} {int(sh['l'])} {_lean_int(int(sh['o']))} }}"
            for sh in shards
        )
        pen_rows = ", ".join(_lean_nat_list(row) for row in pen)
        st_lit = (
            "OnlineState.empty"
            if final_st["is_empty"]
            else f"OnlineState.singleton {_lean_int(final_st['max_logit'])} {final_st['scale_exp']} {final_st['l']} {_lean_int(final_st['o'])}"
        )
        thm = "RaceToZero.Families.HierarchicalMerge.checkHierarchicalMerge_sound"
        exp_b = "true" if ok else "false"
        snippet_lines = [
            "import RaceToZero.Families.HierarchicalMerge",
            "open RaceToZero.Families.HierarchicalMerge",
            "set_option maxHeartbeats 32000000",
            "set_option maxRecDepth 16384",
            f"private def replayPenMat : List (List Nat) := [{pen_rows}]",
            "private def replayPen (src dst : Nat) : Nat := (replayPenMat.getD src []).getD dst 0",
            "private def replaySpec : MergeTreeSpec :=",
            f"  {{ numShards := {num_shards}, base := {base}, shards := [{shards_lit}], "
            f"crossShardPenalty := replayPen, mergeBaseCost := {merge_base}, "
            f"rescaleCostPerUnit := {rescale_unit}, weightCostFactor := {weight_factor} }}",
            f"private def replayTree : MergeTree := {_lean_merge_tree(plan['tree'])}",
            f"private def replayState : OnlineState := {st_lit}",
            f"theorem replay_check : checkHierarchicalMerge replaySpec replayTree {cost} replayState = {exp_b} := by decide",
            "#print axioms replay_check",
            f"#print axioms {thm}",
            "",
        ]
        return ok, cost, err_msg, "\n".join(snippet_lines), ["replay_check", thm], thm

    # 4. BranchingStateRecovery
    if family == "BranchingStateRecovery" and alg_block == "branch_recovery":
        if int(plan["nodes"]) != len(spec["nodes"]) or int(plan["max_slots"]) != int(spec["max_state_slots"]):
            raise err_cls("branch_recovery nodes/max_slots mismatch with spec.")
        ok, cost, err_msg = _check_branch_recovery_py(spec, plan)
        ops_lit = ", ".join(
            f"{{ a := {int(op['a'])}, b := {int(op['b'])}, aInv := {int(op['a_inv'])} }}"
            for op in spec["ops"]
        )
        def _fmt_node(nd: Mapping[str, Any]) -> str:
            pid = nd["parent_id"]
            p_str = "none" if pid is None else f"some {int(pid)}"
            return f"{{ nodeId := {int(nd['node_id'])}, parentId := {p_str}, opToken := {int(nd['op_token'])} }}"

        nodes_lit = ", ".join(_fmt_node(nd) for nd in spec["nodes"])
        trace_lit = ", ".join(f".{act} {int(nid)}" for act, nid in plan["trace"])
        claimed_lit = ", ".join(f"({int(nid)}, {int(sv)})" for nid, sv in plan["claimed_states"])
        thm = "RaceToZero.Families.BranchingStateRecovery.checkBranchingState_sound"
        exp_b = "true" if ok else "false"
        snippet_lines = [
            "import RaceToZero.Families.BranchingStateRecovery",
            "open RaceToZero.Families.BranchingStateRecovery",
            "set_option maxHeartbeats 32000000",
            "set_option maxRecDepth 16384",
            "private def replaySpec : BranchTreeSpec :=",
            f"  {{ modulus := {int(spec['modulus'])}, initState := {int(spec['init_state'])}, "
            f"maxStateSlots := {int(spec['max_state_slots'])}, maxTraceLen := {int(spec['max_trace_len'])}, "
            f"ops := [{ops_lit}], nodes := [{nodes_lit}], "
            f"acceptedPath := {_lean_nat_list(spec['accepted_path'])}, commitNode := {int(spec['commit_node'])} }}",
            "private def replayPlan : BranchPlan :=",
            f"  {{ trace := [{trace_lit}], claimedStates := [{claimed_lit}], claimedFinalState := {int(plan['final_state'])} }}",
            f"theorem replay_check : (checkBranchingState replaySpec replayPlan && (replayPlan.trace.length == {cost})) = {exp_b} := by decide",
            "#print axioms replay_check",
            f"#print axioms {thm}",
            "",
        ]
        return ok, cost, err_msg, "\n".join(snippet_lines), ["replay_check", thm], thm

    # 5. ExactLinearCode
    if family == "ExactLinearCode" and alg_block == "linear_code":
        n_in = int(spec["num_inputs"])
        n_out = int(spec["num_outputs"])
        target_masks = [int(m) for m in spec["target_masks"]]
        max_gates = int(spec["max_gates"])
        if int(plan["inputs"]) != n_in or int(plan["outputs"]) != n_out:
            raise err_cls("linear_code inputs/outputs mismatch with spec.")
        gates = [(int(a), int(b)) for a, b in plan["gates"]]
        out_wires = [int(w) for w in plan["output_wires"]]
        masks = [1 << i for i in range(n_in)]
        ok = (
            n_in > 0
            and n_out > 0
            and len(target_masks) == n_out
            and all(0 <= m < (1 << n_in) for m in target_masks)
            and len(gates) <= max_gates
            and len(out_wires) == n_out
        )
        err_msg = None if ok else "linear_code spec/size check failed."
        if ok:
            for gi, (a, b) in enumerate(gates):
                if not (0 <= a < len(masks) and 0 <= b < len(masks)):
                    ok, err_msg = False, f"Gate {gi} references out-of-range wire ({a}, {b})."
                    break
                masks.append(masks[a] ^ masks[b])
        if ok:
            for oi, (w, tm) in enumerate(zip(out_wires, target_masks)):
                if not (0 <= w < len(masks)) or masks[w] != tm:
                    ok, err_msg = False, f"Output {oi} mask mismatch."
                    break
        cost = len(gates)
        gates_lit = "[" + ", ".join(f"({a}, {b})" for a, b in gates) + "]"
        thm = "RaceToZero.Families.ExactLinearCode.checkExactLinearCode_sound"
        exp_b = "true" if ok else "false"
        snippet_lines = [
            "import RaceToZero.Families.ExactLinearCode",
            "open RaceToZero.Families.ExactLinearCode",
            "set_option maxHeartbeats 32000000",
            "set_option maxRecDepth 16384",
            "private def replaySpec : LinearCodeSpec :=",
            f"  {{ numInputs := {n_in}, numOutputs := {n_out}, "
            f"targetMasks := {_lean_nat_list(target_masks)}, maxGates := {max_gates} }}",
            "private def replayCirc : XorCircuit :=",
            f"  {{ gates := {gates_lit}, outputWires := {_lean_nat_list(out_wires)} }}",
            f"theorem replay_check : checkExactLinearCode replaySpec replayCirc {cost} = {exp_b} := by decide",
            "#print axioms replay_check",
            f"#print axioms {thm}",
            "",
        ]
        return ok, cost, err_msg, "\n".join(snippet_lines), ["replay_check", thm], thm

    # 6. PipelineMicrobatchSchedule
    if family == "PipelineMicrobatchSchedule" and alg_block == "pipeline_schedule":
        S = int(spec["num_stages"])
        M = int(spec["num_microbatches"])
        f_dur = [int(x) for x in spec["stage_forward_dur"]]
        b_dur = [int(x) for x in spec["stage_backward_dur"]]
        w_dur = [int(x) for x in spec["stage_weight_dur"]]
        m_cap = [int(x) for x in spec["stage_mem_cap"]]
        max_mk = int(spec["max_makespan"])
        if int(plan["stages"]) != S or int(plan["microbatches"]) != M:
            raise err_cls("pipeline_schedule stages/microbatches mismatch with spec.")
        p_idx = {"F": 0, "B": 1, "W": 2}
        starts = [0] * (3 * M * S)
        seen: set[tuple[int, int, int]] = set()
        for o in plan["ops"]:
            mv, sv, pv, st_v = int(o["m"]), int(o["s"]), p_idx[str(o["p"])], int(o["start"])
            seen.add((mv, sv, pv))
            starts[(mv * S + sv) * 3 + pv] = st_v

        def _st(m: int, s: int, p: int) -> int:
            return starts[(m * S + s) * 3 + p]

        def _dur(s: int, p: int) -> int:
            return f_dur[s] if p == 0 else (b_dur[s] if p == 1 else w_dur[s])

        def _end(m: int, s: int, p: int) -> int:
            return _st(m, s, p) + _dur(s, p)

        ok = (
            S > 0 and M > 0
            and len(f_dur) == S and len(b_dur) == S and len(w_dur) == S and len(m_cap) == S
            and all(d > 0 for d in f_dur + b_dur + w_dur)
            and all(c > 0 for c in m_cap)
            and len(seen) == 3 * M * S
        )
        err_msg = None if ok else "pipeline_schedule spec/op-count check failed."
        if ok:
            for m in range(M):
                for s in range(S - 1):
                    if _end(m, s, 0) > _st(m, s + 1, 0):
                        ok, err_msg = False, f"Forward precedence violation at m={m}, s={s}."
                        break
                if ok and _end(m, S - 1, 0) > _st(m, S - 1, 1):
                    ok, err_msg = False, f"Turnaround precedence violation at m={m}."
                if ok:
                    for s in range(S - 1):
                        if _end(m, s + 1, 1) > _st(m, s, 1):
                            ok, err_msg = False, f"Backward precedence violation at m={m}, s={s}."
                            break
                if ok:
                    for s in range(S):
                        if _end(m, s, 1) > _st(m, s, 2):
                            ok, err_msg = False, f"B->W precedence violation at m={m}, s={s}."
                            break
                if not ok:
                    break
        if ok:
            for s in range(S):
                ivs = [(_st(m, s, p), _end(m, s, p)) for m in range(M) for p in (0, 1, 2)]
                for i in range(len(ivs)):
                    a1, b1 = ivs[i]
                    for j in range(i + 1, len(ivs)):
                        a2, b2 = ivs[j]
                        if not (b1 <= a2 or b2 <= a1):
                            ok, err_msg = False, f"Overlap on stage {s}: [{a1},{b1}) vs [{a2},{b2})."
                            break
                    if not ok:
                        break
                if not ok:
                    break
        if ok:
            for s in range(S):
                for m0 in range(M):
                    t = _st(m0, s, 0)
                    live = sum(1 for m in range(M) if _st(m, s, 0) <= t < _end(m, s, 2))
                    if live > m_cap[s]:
                        ok, err_msg = False, f"Stage {s} activation cap exceeded at t={t}: {live} > {m_cap[s]}."
                        break
                if not ok:
                    break
        makespan = max((_end(m, s, p) for m in range(M) for s in range(S) for p in (0, 1, 2)), default=0)
        if ok and makespan > max_mk:
            ok, err_msg = False, f"Makespan {makespan} > max_makespan {max_mk}."
        cost = makespan
        thm = "RaceToZero.Families.PipelineMicrobatchSchedule.checkPipelineSchedule_sound"
        exp_b = "true" if ok else "false"
        snippet_lines = [
            "import RaceToZero.Families.PipelineMicrobatchSchedule",
            "open RaceToZero.Families.PipelineMicrobatchSchedule",
            "set_option maxHeartbeats 32000000",
            "set_option maxRecDepth 16384",
            "private def replaySpec : PipelineSpec :=",
            f"  {{ numStages := {S}, numMicrobatches := {M}, "
            f"stageForwardDur := {_lean_nat_list(f_dur)}, "
            f"stageBackwardDur := {_lean_nat_list(b_dur)}, "
            f"stageWeightDur := {_lean_nat_list(w_dur)}, "
            f"stageMemCap := {_lean_nat_list(m_cap)}, "
            f"maxMakespan := {max_mk} }}",
            f"private def replayStarts : List Nat := {_lean_nat_list(starts)}",
            f"theorem replay_check : checkPipelineSchedule replaySpec replayStarts {cost} = {exp_b} := by decide",
            "#print axioms replay_check",
            f"#print axioms {thm}",
            "",
        ]
        return ok, cost, err_msg, "\n".join(snippet_lines), ["replay_check", thm], thm

    # 7. GraphDP primal witness extensions: edit_script, route_plan, multi_path
    if family == "GraphDP" and alg_block == "witness":
        wkind = str(plan.get("kind") or "")
        if wkind == "edit_script":
            src = [int(v) for v in spec["src"]]
            tgt = [int(v) for v in spec["tgt"]]
            script = plan["script"]
            out: list[int] = []
            si = 0
            cost = 0
            ok = True
            lean_ops: list[str] = []
            for op in script:
                k = op if isinstance(op, str) else op[0]
                if k == "match":
                    lean_ops.append("EditOp.matchChar")
                    if si >= len(src):
                        ok = False
                    else:
                        out.append(src[si])
                        si += 1
                elif k == "sub":
                    c = int(op[1])
                    lean_ops.append(f"EditOp.subChar {c}")
                    cost += 1
                    if si >= len(src):
                        ok = False
                    else:
                        out.append(c)
                        si += 1
                elif k == "ins":
                    c = int(op[1])
                    lean_ops.append(f"EditOp.insChar {c}")
                    cost += 1
                    out.append(c)
                elif k == "del":
                    lean_ops.append("EditOp.delChar")
                    cost += 1
                    if si >= len(src):
                        ok = False
                    else:
                        si += 1
                else:
                    raise err_cls(f"Unsupported edit op {k!r}.")
            if si != len(src) or out != tgt:
                ok = False
            thm = "RaceToZero.Families.GraphDP.checkEditScript_sound"
            exp_b = "true" if ok else "false"
            snippet = "\n".join([
                "import RaceToZero.Families.GraphDP",
                "open RaceToZero.Families.GraphDP",
                f"def replayScript : List EditOp := [{', '.join(lean_ops)}]",
                f"theorem replay_check : checkEditScript {_lean_nat_list(src)} {_lean_nat_list(tgt)} replayScript {cost} = {exp_b} := by decide",
                "#print axioms replay_check",
                f"#print axioms {thm}",
                "",
            ])
            return ok, cost, (None if ok else "Rejected by checkEditScript."), snippet, ["replay_check", thm], thm

        if wkind == "route_plan":
            edges = [[int(e[0]), int(e[1]), int(e[2])] for e in spec["edges"]]
            s = int(spec["s"])
            t = int(spec["t"])
            path = [int(v) for v in plan["path"]]
            tot = 0
            ok = bool(path) and path[0] == s and path[-1] == t
            if ok:
                for a, b in zip(path, path[1:]):
                    hit = next((w for u, v, w in edges if u == a and v == b), None)
                    if hit is None:
                        ok = False
                        break
                    tot += hit
            cost = tot if ok else 0
            edges_lit = "[" + ", ".join(f"Edge.mk {u} {v} {w}" for u, v, w in edges) + "]"
            thm = "RaceToZero.Families.GraphDP.checkRoutePlan_sound"
            exp_b = "true" if ok else "false"
            snippet = "\n".join([
                "import RaceToZero.Families.GraphDP",
                "open RaceToZero.Families.GraphDP",
                f"def replayEdges : List Edge := {edges_lit}",
                f"theorem replay_check : checkRoutePlan replayEdges {s} {t} {_lean_nat_list(path)} {cost} = {exp_b} := by decide",
                "#print axioms replay_check",
                f"#print axioms {thm}",
                "",
            ])
            return ok, cost, (None if ok else "Rejected by checkRoutePlan."), snippet, ["replay_check", thm], thm

        if wkind == "multi_path":
            edges = [[int(e[0]), int(e[1]), int(e[2])] for e in spec["edges"]]
            pairs = [(int(p[0]), int(p[1])) for p in spec["pairs"]]
            paths = [[int(v) for v in row] for row in plan["paths"]]
            ok = bool(pairs) and len(paths) == len(pairs)
            tot = 0
            if ok:
                for (s, t), path in zip(pairs, paths):
                    if not path or path[0] != s or path[-1] != t:
                        ok = False
                        break
                    for a, b in zip(path, path[1:]):
                        hit = next((w for u, v, w in edges if u == a and v == b), None)
                        if hit is None:
                            ok = False
                            break
                        tot += hit
                    if not ok:
                        break
            cost = tot if ok else 0
            edges_lit = "[" + ", ".join(f"Edge.mk {u} {v} {w}" for u, v, w in edges) + "]"
            pairs_lit = "[" + ", ".join(f"({s}, {t})" for s, t in pairs) + "]"
            paths_lit = "[" + ", ".join(_lean_nat_list(p) for p in paths) + "]"
            thm = "RaceToZero.Families.GraphDP.checkMultiPathPlan_sound"
            exp_b = "true" if ok else "false"
            snippet = "\n".join([
                "import RaceToZero.Families.GraphDP",
                "open RaceToZero.Families.GraphDP",
                f"def replayEdges : List Edge := {edges_lit}",
                f"def replayPairs : List (Nat × Nat) := {pairs_lit}",
                f"def replayPaths : List (List Nat) := {paths_lit}",
                f"theorem replay_check : checkMultiPathPlan replayEdges replayPairs replayPaths {cost} = {exp_b} := by decide",
                "#print axioms replay_check",
                f"#print axioms {thm}",
                "",
            ])
            return ok, cost, (None if ok else "Rejected by checkMultiPathPlan."), snippet, ["replay_check", thm], thm

    for _, _, _, _, _, _build_fn in _V2_STREAMS:
        _res = _build_fn(
            family, alg_block, submode, rid, case_id, spec, plan, err_cls
        )
        if _res is not None:
            return _res
    return None
