# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Safe Bean v2 (#@kind alg) parsing, formatting, IR lowering, and Lean 4.14.0 replay
adapters for Stream 4 (Hybrid Serving, Pretraining Data, RLVR Batching & Exact Tokenization):

  1. HybridRadixCacheEviction  (`hybrid_radix_cache`)     — ML216, ML217, ML218
  2. AttnFLOPBinPack           (`attn_flop_binpack`)      — ML219, ML220, ML221
  3. PrefixTreeBatchSchedule   (`prefix_tree_batch`)      — ML222, ML223, ML224
  4. DirectVocabCover          (`direct_vocab_cover`)     — ML225
  5. ExhaustiveMergeTable      (`exhaustive_merge_table`) — ML226
  6. SubmodularCoreset         (`submodular_coreset`)     — ML227
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Any, Mapping, Sequence

# ---------------------------------------------------------------------------
# Constants & safety ceilings
# ---------------------------------------------------------------------------

STREAM4_ALG_BLOCKS: frozenset[str] = frozenset({
    "hybrid_radix_cache",
    "attn_flop_binpack",
    "prefix_tree_batch",
    "direct_vocab_cover",
    "exhaustive_merge_table",
    "submodular_coreset",
})

MAX_HYBRID_NODES = 256
MAX_HYBRID_STEPS = 256
MAX_PACK_DOCS = 256
MAX_PACK_BINS = 128
MAX_PREFIX_ROLLOUTS = 256
MAX_PREFIX_BLOCKS = 128
MAX_PREFIX_BATCHES = 128
MAX_VOCAB_BASE = 256
MAX_VOCAB_SELECTED = 256
MAX_VOCAB_DOCS = 128
MAX_VOCAB_SEG_LEN = 512
MAX_MERGE_RULES = 256
MAX_CORESET_ITEMS = 256
MAX_NAT_VAL = 100_000


# ---------------------------------------------------------------------------
# AST Dataclasses for the 6 Stream 4 alg blocks
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class AlgHybridCacheStep:
    restore: int
    promote: tuple[int, ...]
    hbm: tuple[int, ...]
    dram: tuple[int, ...]
    line: int
    col: int


@dataclass(frozen=True)
class AlgHybridRadixCacheDecl:
    name: str
    nodes: int
    steps_count: int
    steps: tuple[AlgHybridCacheStep, ...]
    line: int
    col: int


@dataclass(frozen=True)
class AlgAttnFlopBinPackDecl:
    name: str
    docs: int
    bins: int
    bin_of: tuple[int, ...]
    trunc: tuple[int, ...]
    line: int
    col: int


@dataclass(frozen=True)
class AlgPrefixBatchStep:
    rollouts: tuple[int, ...]
    retain: tuple[int, ...]
    line: int
    col: int


@dataclass(frozen=True)
class AlgPrefixTreeBatchDecl:
    name: str
    rollouts: int
    prefixes: int
    batches: tuple[AlgPrefixBatchStep, ...]
    line: int
    col: int


@dataclass(frozen=True)
class AlgDirectVocabCoverDecl:
    name: str
    base_vocab: int
    docs: int
    selected: tuple[int, ...]
    segmentations: tuple[tuple[int, ...], ...]
    line: int
    col: int


@dataclass(frozen=True)
class AlgExhaustiveMergeTableDecl:
    name: str
    base_vocab: int
    max_merges: int
    rules: tuple[tuple[int, int], ...]
    line: int
    col: int


@dataclass(frozen=True)
class AlgSubmodularCoresetDecl:
    name: str
    items: int
    max_select: int
    selected: tuple[int, ...]
    line: int
    col: int


Stream4AlgDecl = (
    AlgHybridRadixCacheDecl
    | AlgAttnFlopBinPackDecl
    | AlgPrefixTreeBatchDecl
    | AlgDirectVocabCoverDecl
    | AlgExhaustiveMergeTableDecl
    | AlgSubmodularCoresetDecl
)


# ---------------------------------------------------------------------------
# Parsing helpers
# ---------------------------------------------------------------------------

def _parse_nat_list(
    cur: Any,
    label: str,
    err_cls: type[Exception],
    *,
    max_len: int,
    max_val: int = MAX_NAT_VAL,
) -> tuple[int, ...]:
    cur.expect_punct("[")
    out: list[int] = []
    if cur.peek().text != "]":
        while True:
            val, vtok = cur.expect_nat(label, max_val=max_val)
            if len(out) >= max_len:
                raise err_cls(f"{label} exceeds limit {max_len}", line=vtok.line, col=vtok.col)
            out.append(val)
            if cur.peek().text == ",":
                cur.advance()
                continue
            break
    cur.expect_punct("]")
    return tuple(out)


def _lean_nat_list(xs: Sequence[int]) -> str:
    return "[" + ", ".join(str(int(v)) for v in xs) + "]"


def _lean_nat_list_list(xss: Sequence[Sequence[int]]) -> str:
    return "[" + ", ".join(_lean_nat_list(row) for row in xss) + "]"


def _lean_pair_list(pairs: Sequence[tuple[int, int] | Sequence[int]]) -> str:
    return "[" + ", ".join(f"({int(a)}, {int(b)})" for a, b in pairs) + "]"


# ---------------------------------------------------------------------------
# Parser hook
# ---------------------------------------------------------------------------

def parse_stream4_decl(
    kw: str,
    cur: Any,
    tok: Any,
    seen_decl_names: set[str],
    err_cls: type[Exception],
) -> tuple[Stream4AlgDecl, int] | None:
    if kw not in STREAM4_ALG_BLOCKS:
        return None

    if kw == "hybrid_radix_cache":
        cur.advance()
        ntok = cur.expect_ident("hybrid_radix_cache name")
        if ntok.text in seen_decl_names:
            raise err_cls(f"Duplicate declaration name {ntok.text!r}", line=ntok.line, col=ntok.col)
        cur.expect_punct("(")
        cur.expect_kw("nodes")
        cur.expect_punct(":")
        n_nodes, nt = cur.expect_nat("hybrid_radix_cache nodes", max_val=MAX_HYBRID_NODES)
        if n_nodes < 1:
            raise err_cls("hybrid_radix_cache nodes must be >= 1", line=nt.line, col=nt.col)
        cur.expect_punct(",")
        cur.expect_kw("steps")
        cur.expect_punct(":")
        n_steps, stt = cur.expect_nat("hybrid_radix_cache steps", max_val=MAX_HYBRID_STEPS)
        if n_steps < 1:
            raise err_cls("hybrid_radix_cache steps must be >= 1", line=stt.line, col=stt.col)
        cur.expect_punct(")")
        cur.expect_punct("{")

        steps: list[AlgHybridCacheStep] = []
        ast_nodes = 1
        while cur.peek().text != "}":
            st = cur.expect_kw("step")
            if len(steps) >= MAX_HYBRID_STEPS:
                raise err_cls(f"hybrid_radix_cache exceeds {MAX_HYBRID_STEPS} steps", line=st.line, col=st.col)
            cur.expect_punct("(")
            cur.expect_kw("restore")
            cur.expect_punct(":")
            restore_v, _ = cur.expect_nat("step.restore", max_val=MAX_NAT_VAL)
            cur.expect_punct(",")
            cur.expect_kw("promote")
            cur.expect_punct(":")
            prom_v = _parse_nat_list(cur, "step.promote", err_cls, max_len=MAX_HYBRID_NODES)
            cur.expect_punct(",")
            cur.expect_kw("hbm")
            cur.expect_punct(":")
            hbm_v = _parse_nat_list(cur, "step.hbm", err_cls, max_len=MAX_HYBRID_NODES)
            cur.expect_punct(",")
            cur.expect_kw("dram")
            cur.expect_punct(":")
            dram_v = _parse_nat_list(cur, "step.dram", err_cls, max_len=MAX_HYBRID_NODES)
            cur.expect_punct(")")
            cur.expect_punct(";")
            steps.append(AlgHybridCacheStep(restore_v, prom_v, hbm_v, dram_v, st.line, st.col))
            ast_nodes += 1 + len(prom_v) + len(hbm_v) + len(dram_v)
        cur.expect_punct("}")
        return AlgHybridRadixCacheDecl(ntok.text, n_nodes, n_steps, tuple(steps), tok.line, tok.col), ast_nodes

    if kw == "attn_flop_binpack":
        cur.advance()
        ntok = cur.expect_ident("attn_flop_binpack name")
        if ntok.text in seen_decl_names:
            raise err_cls(f"Duplicate declaration name {ntok.text!r}", line=ntok.line, col=ntok.col)
        cur.expect_punct("(")
        cur.expect_kw("docs")
        cur.expect_punct(":")
        n_docs, dt = cur.expect_nat("attn_flop_binpack docs", max_val=MAX_PACK_DOCS)
        if n_docs < 1:
            raise err_cls("attn_flop_binpack docs must be >= 1", line=dt.line, col=dt.col)
        cur.expect_punct(",")
        cur.expect_kw("bins")
        cur.expect_punct(":")
        n_bins, bt = cur.expect_nat("attn_flop_binpack bins", max_val=MAX_PACK_BINS)
        if n_bins < 1:
            raise err_cls("attn_flop_binpack bins must be >= 1", line=bt.line, col=bt.col)
        cur.expect_punct(")")
        cur.expect_punct("{")

        bin_of: tuple[int, ...] | None = None
        trunc: tuple[int, ...] | None = None
        while cur.peek().text != "}":
            st = cur.expect_ident("attn_flop_binpack statement")
            if st.text == "bin_of":
                bin_of = _parse_nat_list(cur, "bin_of", err_cls, max_len=MAX_PACK_DOCS)
                cur.expect_punct(";")
            elif st.text == "trunc":
                trunc = _parse_nat_list(cur, "trunc", err_cls, max_len=MAX_PACK_DOCS)
                cur.expect_punct(";")
            else:
                raise err_cls(f"Unsupported statement {st.text!r} in attn_flop_binpack", line=st.line, col=st.col)
        cur.expect_punct("}")
        if bin_of is None or trunc is None:
            raise err_cls("attn_flop_binpack requires bin_of and trunc", line=tok.line, col=tok.col)
        return (
            AlgAttnFlopBinPackDecl(ntok.text, n_docs, n_bins, bin_of, trunc, tok.line, tok.col),
            1 + len(bin_of) + len(trunc),
        )

    if kw == "prefix_tree_batch":
        cur.advance()
        ntok = cur.expect_ident("prefix_tree_batch name")
        if ntok.text in seen_decl_names:
            raise err_cls(f"Duplicate declaration name {ntok.text!r}", line=ntok.line, col=ntok.col)
        cur.expect_punct("(")
        cur.expect_kw("rollouts")
        cur.expect_punct(":")
        n_roll, rt = cur.expect_nat("prefix_tree_batch rollouts", max_val=MAX_PREFIX_ROLLOUTS)
        if n_roll < 1:
            raise err_cls("prefix_tree_batch rollouts must be >= 1", line=rt.line, col=rt.col)
        cur.expect_punct(",")
        cur.expect_kw("prefixes")
        cur.expect_punct(":")
        n_pref, pt = cur.expect_nat("prefix_tree_batch prefixes", max_val=MAX_PREFIX_BLOCKS)
        if n_pref < 1:
            raise err_cls("prefix_tree_batch prefixes must be >= 1", line=pt.line, col=pt.col)
        cur.expect_punct(")")
        cur.expect_punct("{")

        batches: list[AlgPrefixBatchStep] = []
        ast_nodes = 1
        while cur.peek().text != "}":
            st = cur.expect_kw("batch")
            if len(batches) >= MAX_PREFIX_BATCHES:
                raise err_cls(f"prefix_tree_batch exceeds {MAX_PREFIX_BATCHES} batches", line=st.line, col=st.col)
            cur.expect_punct("(")
            cur.expect_kw("rollouts")
            cur.expect_punct(":")
            r_list = _parse_nat_list(cur, "batch.rollouts", err_cls, max_len=MAX_PREFIX_ROLLOUTS)
            cur.expect_punct(",")
            cur.expect_kw("retain")
            cur.expect_punct(":")
            ret_list = _parse_nat_list(cur, "batch.retain", err_cls, max_len=MAX_PREFIX_BLOCKS)
            cur.expect_punct(")")
            cur.expect_punct(";")
            batches.append(AlgPrefixBatchStep(r_list, ret_list, st.line, st.col))
            ast_nodes += 1 + len(r_list) + len(ret_list)
        cur.expect_punct("}")
        return AlgPrefixTreeBatchDecl(ntok.text, n_roll, n_pref, tuple(batches), tok.line, tok.col), ast_nodes

    if kw == "direct_vocab_cover":
        cur.advance()
        ntok = cur.expect_ident("direct_vocab_cover name")
        if ntok.text in seen_decl_names:
            raise err_cls(f"Duplicate declaration name {ntok.text!r}", line=ntok.line, col=ntok.col)
        cur.expect_punct("(")
        cur.expect_kw("base_vocab")
        cur.expect_punct(":")
        b_voc, bt = cur.expect_nat("direct_vocab_cover base_vocab", max_val=MAX_VOCAB_BASE)
        if b_voc < 1:
            raise err_cls("direct_vocab_cover base_vocab must be >= 1", line=bt.line, col=bt.col)
        cur.expect_punct(",")
        cur.expect_kw("docs")
        cur.expect_punct(":")
        n_docs, dt = cur.expect_nat("direct_vocab_cover docs", max_val=MAX_VOCAB_DOCS)
        if n_docs < 1:
            raise err_cls("direct_vocab_cover docs must be >= 1", line=dt.line, col=dt.col)
        cur.expect_punct(")")
        cur.expect_punct("{")

        selected: tuple[int, ...] | None = None
        segs: list[tuple[int, ...]] = []
        ast_nodes = 1
        while cur.peek().text != "}":
            st = cur.expect_ident("direct_vocab_cover statement")
            if st.text == "selected":
                selected = _parse_nat_list(cur, "selected", err_cls, max_len=MAX_VOCAB_SELECTED)
                cur.expect_punct(";")
                ast_nodes += 1 + len(selected)
            elif st.text == "seg":
                if len(segs) >= MAX_VOCAB_DOCS:
                    raise err_cls(f"direct_vocab_cover exceeds {MAX_VOCAB_DOCS} segs", line=st.line, col=st.col)
                sg = _parse_nat_list(cur, "seg", err_cls, max_len=MAX_VOCAB_SEG_LEN)
                cur.expect_punct(";")
                segs.append(sg)
                ast_nodes += 1 + len(sg)
            else:
                raise err_cls(f"Unsupported statement {st.text!r} in direct_vocab_cover", line=st.line, col=st.col)
        cur.expect_punct("}")
        if selected is None:
            raise err_cls("direct_vocab_cover requires selected [...]", line=tok.line, col=tok.col)
        return (
            AlgDirectVocabCoverDecl(ntok.text, b_voc, n_docs, selected, tuple(segs), tok.line, tok.col),
            ast_nodes,
        )

    if kw == "exhaustive_merge_table":
        cur.advance()
        ntok = cur.expect_ident("exhaustive_merge_table name")
        if ntok.text in seen_decl_names:
            raise err_cls(f"Duplicate declaration name {ntok.text!r}", line=ntok.line, col=ntok.col)
        cur.expect_punct("(")
        cur.expect_kw("base_vocab")
        cur.expect_punct(":")
        b_voc, bt = cur.expect_nat("exhaustive_merge_table base_vocab", max_val=MAX_VOCAB_BASE)
        if b_voc < 1:
            raise err_cls("exhaustive_merge_table base_vocab must be >= 1", line=bt.line, col=bt.col)
        cur.expect_punct(",")
        cur.expect_kw("max_merges")
        cur.expect_punct(":")
        m_merg, _ = cur.expect_nat("exhaustive_merge_table max_merges", max_val=MAX_MERGE_RULES)
        cur.expect_punct(")")
        cur.expect_punct("{")

        rules: list[tuple[int, int]] = []
        while cur.peek().text != "}":
            st = cur.expect_kw("merge")
            if len(rules) >= MAX_MERGE_RULES:
                raise err_cls(f"exhaustive_merge_table exceeds {MAX_MERGE_RULES} rules", line=st.line, col=st.col)
            cur.expect_punct("(")
            a, _ = cur.expect_nat("merge.a", max_val=MAX_NAT_VAL)
            cur.expect_punct(",")
            b, _ = cur.expect_nat("merge.b", max_val=MAX_NAT_VAL)
            cur.expect_punct(")")
            cur.expect_punct(";")
            rules.append((a, b))
        cur.expect_punct("}")
        return (
            AlgExhaustiveMergeTableDecl(ntok.text, b_voc, m_merg, tuple(rules), tok.line, tok.col),
            1 + len(rules),
        )

    if kw == "submodular_coreset":
        cur.advance()
        ntok = cur.expect_ident("submodular_coreset name")
        if ntok.text in seen_decl_names:
            raise err_cls(f"Duplicate declaration name {ntok.text!r}", line=ntok.line, col=ntok.col)
        cur.expect_punct("(")
        cur.expect_kw("items")
        cur.expect_punct(":")
        n_items, it = cur.expect_nat("submodular_coreset items", max_val=MAX_CORESET_ITEMS)
        if n_items < 1:
            raise err_cls("submodular_coreset items must be >= 1", line=it.line, col=it.col)
        cur.expect_punct(",")
        cur.expect_kw("max_select")
        cur.expect_punct(":")
        m_sel, _ = cur.expect_nat("submodular_coreset max_select", max_val=MAX_CORESET_ITEMS)
        cur.expect_punct(")")
        cur.expect_punct("{")

        selected: tuple[int, ...] | None = None
        while cur.peek().text != "}":
            st = cur.expect_kw("selected")
            selected = _parse_nat_list(cur, "selected", err_cls, max_len=MAX_CORESET_ITEMS)
            cur.expect_punct(";")
        cur.expect_punct("}")
        if selected is None:
            raise err_cls("submodular_coreset requires selected [...]", line=tok.line, col=tok.col)
        return (
            AlgSubmodularCoresetDecl(ntok.text, n_items, m_sel, selected, tok.line, tok.col),
            1 + len(selected),
        )

    return None


# ---------------------------------------------------------------------------
# Formatter hook
# ---------------------------------------------------------------------------

def format_stream4_decl(d: Any) -> list[str] | None:
    if isinstance(d, AlgHybridRadixCacheDecl):
        lines = [f"  hybrid_radix_cache {d.name}(nodes: {d.nodes}, steps: {d.steps_count}) {{"]
        for s in d.steps:
            p_s = ", ".join(str(x) for x in s.promote)
            h_s = ", ".join(str(x) for x in s.hbm)
            dr_s = ", ".join(str(x) for x in s.dram)
            lines.append(f"    step(restore: {s.restore}, promote: [{p_s}], hbm: [{h_s}], dram: [{dr_s}]);")
        lines.append("  }")
        return lines

    if isinstance(d, AlgAttnFlopBinPackDecl):
        bo_s = ", ".join(str(x) for x in d.bin_of)
        tr_s = ", ".join(str(x) for x in d.trunc)
        return [
            f"  attn_flop_binpack {d.name}(docs: {d.docs}, bins: {d.bins}) {{",
            f"    bin_of [{bo_s}];",
            f"    trunc [{tr_s}];",
            "  }",
        ]

    if isinstance(d, AlgPrefixTreeBatchDecl):
        lines = [f"  prefix_tree_batch {d.name}(rollouts: {d.rollouts}, prefixes: {d.prefixes}) {{"]
        for b in d.batches:
            r_s = ", ".join(str(x) for x in b.rollouts)
            ret_s = ", ".join(str(x) for x in b.retain)
            lines.append(f"    batch(rollouts: [{r_s}], retain: [{ret_s}]);")
        lines.append("  }")
        return lines

    if isinstance(d, AlgDirectVocabCoverDecl):
        sel_s = ", ".join(str(x) for x in d.selected)
        lines = [
            f"  direct_vocab_cover {d.name}(base_vocab: {d.base_vocab}, docs: {d.docs}) {{",
            f"    selected [{sel_s}];",
        ]
        for sg in d.segmentations:
            sg_s = ", ".join(str(x) for x in sg)
            lines.append(f"    seg [{sg_s}];")
        lines.append("  }")
        return lines

    if isinstance(d, AlgExhaustiveMergeTableDecl):
        lines = [f"  exhaustive_merge_table {d.name}(base_vocab: {d.base_vocab}, max_merges: {d.max_merges}) {{"]
        for a, b in d.rules:
            lines.append(f"    merge({a}, {b});")
        lines.append("  }")
        return lines

    if isinstance(d, AlgSubmodularCoresetDecl):
        sel_s = ", ".join(str(x) for x in d.selected)
        return [
            f"  submodular_coreset {d.name}(items: {d.items}, max_select: {d.max_select}) {{",
            f"    selected [{sel_s}];",
            "  }",
        ]

    return None


# ---------------------------------------------------------------------------
# IR lowering hooks
# ---------------------------------------------------------------------------

def lower_stream4_decl_to_ir(decl: Any) -> dict[str, Any] | None:
    if isinstance(decl, AlgHybridRadixCacheDecl):
        return {
            "decl": "hybrid_radix_cache",
            "name": decl.name,
            "nodes": decl.nodes,
            "steps_count": decl.steps_count,
            "steps": [
                {
                    "restore": s.restore,
                    "promote": list(s.promote),
                    "hbm": list(s.hbm),
                    "dram": list(s.dram),
                }
                for s in decl.steps
            ],
        }

    if isinstance(decl, AlgAttnFlopBinPackDecl):
        return {
            "decl": "attn_flop_binpack",
            "name": decl.name,
            "docs": decl.docs,
            "bins": decl.bins,
            "bin_of": list(decl.bin_of),
            "trunc": list(decl.trunc),
        }

    if isinstance(decl, AlgPrefixTreeBatchDecl):
        return {
            "decl": "prefix_tree_batch",
            "name": decl.name,
            "rollouts": decl.rollouts,
            "prefixes": decl.prefixes,
            "batches": [
                {"rollouts": list(b.rollouts), "retain": list(b.retain)}
                for b in decl.batches
            ],
        }

    if isinstance(decl, AlgDirectVocabCoverDecl):
        return {
            "decl": "direct_vocab_cover",
            "name": decl.name,
            "base_vocab": decl.base_vocab,
            "docs": decl.docs,
            "selected": list(decl.selected),
            "segmentations": [list(sg) for sg in decl.segmentations],
        }

    if isinstance(decl, AlgExhaustiveMergeTableDecl):
        return {
            "decl": "exhaustive_merge_table",
            "name": decl.name,
            "base_vocab": decl.base_vocab,
            "max_merges": decl.max_merges,
            "rules": [[a, b] for a, b in decl.rules],
        }

    if isinstance(decl, AlgSubmodularCoresetDecl):
        return {
            "decl": "submodular_coreset",
            "name": decl.name,
            "items": decl.items,
            "max_select": decl.max_select,
            "selected": list(decl.selected),
        }

    return None


_STREAM4_BLOCK_TO_CLS: dict[str, type[Any]] = {
    "hybrid_radix_cache": AlgHybridRadixCacheDecl,
    "attn_flop_binpack": AlgAttnFlopBinPackDecl,
    "prefix_tree_batch": AlgPrefixTreeBatchDecl,
    "direct_vocab_cover": AlgDirectVocabCoverDecl,
    "exhaustive_merge_table": AlgExhaustiveMergeTableDecl,
    "submodular_coreset": AlgSubmodularCoresetDecl,
}


def lower_open_race_stream4(
    alg_block: str,
    mod: Any,
    case_id: str,
    race: str,
    err_cls: type[Exception],
) -> dict[str, Any] | None:
    cls = _STREAM4_BLOCK_TO_CLS.get(alg_block)
    if cls is None:
        return None
    blocks = [d for d in mod.decls if isinstance(d, cls)]
    if len(blocks) != 1 or len(mod.decls) != 1:
        raise err_cls(
            f"{race} requires exactly 1 {alg_block} declaration",
            line=mod.line,
            col=mod.col,
        )
    ir = lower_stream4_decl_to_ir(blocks[0])
    assert ir is not None
    ir.pop("decl", None)
    ir.pop("name", None)
    return {"case_id": case_id, **ir}


# ---------------------------------------------------------------------------
# Reference Python checkers + Lean 4.14.0 snippet builders
# ---------------------------------------------------------------------------

def _apply_one_merge(a: int, b: int, c: int, seq: Sequence[int]) -> list[int]:
    out: list[int] = []
    i = 0
    n = len(seq)
    while i < n:
        if i + 1 < n and seq[i] == a and seq[i + 1] == b:
            out.append(c)
            i += 2
        else:
            out.append(seq[i])
            i += 1
    return out


def apply_merge_rules_py(base_vocab: int, rules: Sequence[tuple[int, int]], seq: Sequence[int]) -> list[int]:
    cur = list(seq)
    next_id = base_vocab
    for a, b in rules:
        cur = _apply_one_merge(a, b, next_id, cur)
        next_id += 1
    return cur


def build_stream4_lean_snippet(
    family: str,
    alg_block: str,
    submode: str | None,
    rid: str,
    case_id: str,
    spec: Mapping[str, Any],
    plan: Mapping[str, Any],
    err_cls: type[Exception],
) -> tuple[bool, int, str | None, str, list[str], str] | None:
    """Verify a Stream 4 plan in Python and build a self-contained Lean 4.14.0 replay snippet."""

    # 1. HybridRadixCacheEviction
    if family == "HybridRadixCacheEviction" and alg_block == "hybrid_radix_cache":
        num_nodes = int(spec["num_nodes"])
        node_size = [int(x) for x in spec["node_size"]]
        node_load = [int(x) for x in spec["node_load_cost"]]
        requires = [[int(v) for v in row] for row in spec["requires"]]
        cap_hbm = int(spec["cap_hbm"])
        cap_dram = int(spec["cap_dram"])
        requests = spec["requests"]
        max_cost = int(spec["max_cost"])

        if int(plan["nodes"]) != num_nodes or int(plan["steps_count"]) != len(requests):
            raise err_cls("hybrid_radix_cache header nodes/steps mismatch with spec.")
        steps = plan["steps"]

        ok = (
            num_nodes > 0
            and len(node_size) == num_nodes
            and len(node_load) == num_nodes
            and len(requires) == num_nodes
            and len(requests) > 0
            and len(steps) == len(requests)
        )
        err_msg: str | None = None if ok else "hybrid_radix_cache spec/step-count mismatch."
        total_cost = 0
        prev_hbm: list[int] = []
        prev_dram: list[int] = []

        if ok:
            for t, (req, st) in enumerate(zip(requests, steps)):
                u = int(st["restore"])
                prom = [int(v) for v in st["promote"]]
                nhbm = [int(v) for v in st["hbm"]]
                ndram = [int(v) for v in st["dram"]]
                vr_map = {int(r): int(c) for r, c in req["valid_restores"]}
                prod = set(int(v) for v in req["produced"])
                prev_h_set = set(prev_hbm)
                prev_d_set = set(prev_dram)
                if u not in vr_map or not (0 <= u < num_nodes):
                    ok, err_msg = False, f"Step {t}: invalid restore node {u}."
                    break
                if len(prom) != len(set(prom)) or any(not (0 <= v < num_nodes) or v not in prev_d_set for v in prom):
                    ok, err_msg = False, f"Step {t}: invalid promoted set {prom}."
                    break
                avail_serve = prev_h_set | set(prom)
                if any(v not in avail_serve for v in requires[u]):
                    ok, err_msg = False, f"Step {t}: missing required node for restore {u}."
                    break
                avail_keep = prev_h_set | prev_d_set | prod
                if len(nhbm) != len(set(nhbm)) or any(not (0 <= v < num_nodes) or v not in avail_keep for v in nhbm):
                    ok, err_msg = False, f"Step {t}: invalid next_hbm {nhbm}."
                    break
                if len(ndram) != len(set(ndram)) or any(not (0 <= v < num_nodes) or v not in avail_keep for v in ndram):
                    ok, err_msg = False, f"Step {t}: invalid next_dram {ndram}."
                    break
                if set(nhbm) & set(ndram):
                    ok, err_msg = False, f"Step {t}: HBM and DRAM sets overlap."
                    break
                if sum(node_size[v] for v in nhbm) > cap_hbm:
                    ok, err_msg = False, f"Step {t}: HBM capacity exceeded."
                    break
                if sum(node_size[v] for v in ndram) > cap_dram:
                    ok, err_msg = False, f"Step {t}: DRAM capacity exceeded."
                    break
                total_cost += vr_map[u] + sum(node_load[v] for v in prom)
                prev_hbm, prev_dram = nhbm, ndram
        if ok and total_cost > max_cost:
            ok, err_msg = False, f"Total cost {total_cost} exceeds max_cost {max_cost}."

        reqs_lit = ",\n".join(
            f"  {{ target := {int(req['target'])}, "
            f"validRestores := {_lean_pair_list(req['valid_restores'])}, "
            f"produced := {_lean_nat_list(req['produced'])} }}"
            for req in requests
        )
        steps_lit = ",\n".join(
            f"  {{ restoreNode := {int(st['restore'])}, "
            f"promoted := {_lean_nat_list(st['promote'])}, "
            f"nextHBM := {_lean_nat_list(st['hbm'])}, "
            f"nextDRAM := {_lean_nat_list(st['dram'])} }}"
            for st in steps
        )
        thm = "RaceToZero.Families.HybridRadixCacheEviction.checkHybridRadixCache_sound"
        exp_b = "true" if ok else "false"
        snippet_lines = [
            "import RaceToZero.Families.HybridRadixCacheEviction",
            "open RaceToZero.Families.HybridRadixCacheEviction",
            "set_option maxHeartbeats 32000000",
            "set_option maxRecDepth 16384",
            "private def replaySpec : HybridCacheSpec :=",
            f"  {{ numNodes := {num_nodes}, "
            f"nodeSize := {_lean_nat_list(node_size)}, "
            f"nodeLoadCost := {_lean_nat_list(node_load)}, "
            f"requires := {_lean_nat_list_list(requires)}, "
            f"capHBM := {cap_hbm}, capDRAM := {cap_dram},",
            "    requests := [",
            reqs_lit,
            f"    ], maxCost := {max_cost} }}",
            "private def replaySteps : List CacheStep := [",
            steps_lit,
            "]",
            f"theorem replay_check : checkHybridRadixCache replaySpec replaySteps {total_cost} = {exp_b} := by decide",
            "#print axioms replay_check",
            f"#print axioms {thm}",
            "",
        ]
        return ok, total_cost, err_msg, "\n".join(snippet_lines), ["replay_check", thm], thm

    # 2. AttnFLOPBinPack
    if family == "AttnFLOPBinPack" and alg_block == "attn_flop_binpack":
        N = int(spec["num_docs"])
        B = int(spec["num_bins"])
        C = int(spec["bin_cap"])
        doc_lens = [int(x) for x in spec["doc_lens"]]
        max_trunc = [int(x) for x in spec["max_trunc"]]
        max_qload = int(spec.get("max_bin_quad_load", 0))
        alpha = int(spec["alpha"])
        beta = int(spec["beta"])
        gamma = int(spec["gamma"])
        bin_pen = int(spec["bin_penalty"])
        max_cost = int(spec["max_cost"])

        if int(plan["docs"]) != N or int(plan["bins"]) != B:
            raise err_cls("attn_flop_binpack header docs/bins mismatch with spec.")
        bin_of = [int(x) for x in plan["bin_of"]]
        trunc = [int(x) for x in plan["trunc"]]

        ok = (
            N > 0 and B > 0 and C > 0
            and len(doc_lens) == N and len(max_trunc) == N
            and len(bin_of) == N and len(trunc) == N
        )
        err_msg = None if ok else "attn_flop_binpack dimension mismatch."
        if ok:
            for d in range(N):
                if not (max_trunc[d] < doc_lens[d]):
                    ok, err_msg = False, f"Spec doc {d}: max_trunc >= doc_len."
                    break
                if not (0 <= bin_of[d] < B):
                    ok, err_msg = False, f"Doc {d}: invalid bin {bin_of[d]}."
                    break
                if not (0 <= trunc[d] <= max_trunc[d]):
                    ok, err_msg = False, f"Doc {d}: trunc {trunc[d]} > max_trunc {max_trunc[d]}."
                    break
        used = [0] * B
        qload = [0] * B
        for d in range(min(N, len(bin_of), len(trunc))):
            b = bin_of[d]
            if 0 <= b < B:
                eff = max(0, doc_lens[d] - trunc[d])
                used[b] += eff
                qload[b] += eff * eff
        if ok:
            for b in range(B):
                if used[b] > C:
                    ok, err_msg = False, f"Bin {b}: used {used[b]} > bin_cap {C}."
                    break
                if max_qload > 0 and qload[b] > max_qload:
                    ok, err_msg = False, f"Bin {b}: quad_load {qload[b]} > max_bin_quad_load {max_qload}."
                    break
        quad_sum = sum(qload[b] for b in range(B) if used[b] > 0)
        pad_sum = sum(max(0, C - used[b]) for b in range(B) if used[b] > 0)
        active_bins = sum(1 for b in range(B) if used[b] > 0)
        trunc_sum = sum(trunc[:N])
        total_cost = alpha * quad_sum + beta * pad_sum + gamma * trunc_sum + bin_pen * active_bins
        if ok and total_cost > max_cost:
            ok, err_msg = False, f"Total cost {total_cost} > max_cost {max_cost}."

        thm = "RaceToZero.Families.AttnFLOPBinPack.checkAttnFLOPBinPack_sound"
        exp_b = "true" if ok else "false"
        snippet_lines = [
            "import RaceToZero.Families.AttnFLOPBinPack",
            "open RaceToZero.Families.AttnFLOPBinPack",
            "set_option maxHeartbeats 32000000",
            "set_option maxRecDepth 16384",
            "private def replaySpec : AttnBinPackSpec :=",
            f"  {{ numDocs := {N}, numBins := {B}, binCap := {C}, "
            f"docLens := {_lean_nat_list(doc_lens)}, maxTrunc := {_lean_nat_list(max_trunc)}, "
            f"maxBinQuadLoad := {max_qload}, alpha := {alpha}, beta := {beta}, "
            f"gamma := {gamma}, binPenalty := {bin_pen}, maxCost := {max_cost} }}",
            "private def replayPlan : AttnBinPackPlan :=",
            f"  {{ binOf := {_lean_nat_list(bin_of)}, trunc := {_lean_nat_list(trunc)} }}",
            f"theorem replay_check : checkAttnFLOPBinPack replaySpec replayPlan {total_cost} = {exp_b} := by decide",
            "#print axioms replay_check",
            f"#print axioms {thm}",
            "",
        ]
        return ok, total_cost, err_msg, "\n".join(snippet_lines), ["replay_check", thm], thm

    # 3. PrefixTreeBatchSchedule
    if family == "PrefixTreeBatchSchedule" and alg_block == "prefix_tree_batch":
        R = int(spec["num_rollouts"])
        P = int(spec["num_prefixes"])
        G = int(spec["num_groups"])
        max_bt = int(spec["max_batch_tokens"])
        max_cm = int(spec["max_cache_mem"])
        p_size = [int(x) for x in spec["prefix_size"]]
        p_recomp = [int(x) for x in spec["prefix_recompute_cost"]]
        rollouts = spec["rollouts"]
        max_cost = int(spec["max_cost"])

        if int(plan["rollouts"]) != R or int(plan["prefixes"]) != P:
            raise err_cls("prefix_tree_batch header rollouts/prefixes mismatch with spec.")
        batches = plan["batches"]

        ok = (
            R > 0 and P > 0 and G > 0
            and len(rollouts) == R and len(p_size) == P and len(p_recomp) == P
            and all(
                0 <= int(r["prefix_id"]) < P
                and 0 <= int(r["group_id"]) < G
                and int(r["suffix_len"]) <= int(r["total_len"])
                for r in rollouts
            )
        )
        err_msg = None if ok else "prefix_tree_batch spec check failed."

        flat = [int(s) for b in batches for s in b["rollouts"]]
        if ok:
            if any(len(b["rollouts"]) == 0 for b in batches):
                ok, err_msg = False, "Empty micro-batch is forbidden."
            elif len(flat) != R or len(set(flat)) != R or any(not (0 <= s < R) for s in flat):
                ok, err_msg = False, "Micro-batches do not form an exact partition of 0..R-1."
        if ok:
            batch_of: dict[int, int] = {}
            for bi, b in enumerate(batches):
                for s in b["rollouts"]:
                    batch_of[int(s)] = bi
            group_batch: dict[int, int] = {}
            for s in range(R):
                gid = int(rollouts[s]["group_id"])
                if gid in group_batch and group_batch[gid] != batch_of[s]:
                    ok, err_msg = False, f"Semantic group {gid} split across micro-batches."
                    break
                group_batch[gid] = batch_of[s]

        total_cost = 0
        prev_cache: list[int] = []
        if ok:
            for bi, b in enumerate(batches):
                rs = [int(s) for s in b["rollouts"]]
                ret = [int(p) for p in b["retain"]]
                tok_sum = sum(int(rollouts[s]["total_len"]) for s in rs)
                if tok_sum > max_bt:
                    ok, err_msg = False, f"Batch {bi}: tokens {tok_sum} > max_batch_tokens {max_bt}."
                    break
                needed: list[int] = []
                for s in rs:
                    pid = int(rollouts[s]["prefix_id"])
                    if pid not in needed:
                        needed.append(pid)
                live = list(prev_cache)
                for p in needed:
                    if p not in live:
                        live.append(p)
                if sum(p_size[p] for p in live) > max_cm:
                    ok, err_msg = False, f"Batch {bi}: live prefix mem > max_cache_mem {max_cm}."
                    break
                if len(ret) != len(set(ret)) or any(not (0 <= p < P) or p not in live for p in ret):
                    ok, err_msg = False, f"Batch {bi}: invalid retain set {ret}."
                    break
                suf_cost = sum(int(rollouts[s]["suffix_cost"]) for s in rs)
                rec_cost = sum(p_recomp[p] for p in needed if p not in prev_cache)
                total_cost += suf_cost + rec_cost
                prev_cache = ret
        if ok and total_cost > max_cost:
            ok, err_msg = False, f"Total cost {total_cost} > max_cost {max_cost}."

        rollouts_lit = ",\n".join(
            f"  {{ prefixId := {int(r['prefix_id'])}, groupId := {int(r['group_id'])}, "
            f"totalLen := {int(r['total_len'])}, suffixLen := {int(r['suffix_len'])}, "
            f"suffixCost := {int(r['suffix_cost'])} }}"
            for r in rollouts
        )
        batches_lit = ",\n".join(
            f"  {{ rollouts := {_lean_nat_list(b['rollouts'])}, retainAfter := {_lean_nat_list(b['retain'])} }}"
            for b in batches
        )
        thm = "RaceToZero.Families.PrefixTreeBatchSchedule.checkPrefixTreeBatch_sound"
        exp_b = "true" if ok else "false"
        snippet_lines = [
            "import RaceToZero.Families.PrefixTreeBatchSchedule",
            "open RaceToZero.Families.PrefixTreeBatchSchedule",
            "set_option maxHeartbeats 32000000",
            "set_option maxRecDepth 16384",
            "private def replaySpec : PrefixBatchSpec :=",
            f"  {{ numRollouts := {R}, numPrefixes := {P}, numGroups := {G}, "
            f"maxBatchTokens := {max_bt}, maxCacheMem := {max_cm}, "
            f"prefixSize := {_lean_nat_list(p_size)}, "
            f"prefixRecomputeCost := {_lean_nat_list(p_recomp)},",
            "    rollouts := [",
            rollouts_lit,
            f"    ], maxCost := {max_cost} }}",
            "private def replayBatches : List MicroBatchStep := [",
            batches_lit,
            "]",
            f"theorem replay_check : checkPrefixTreeBatch replaySpec replayBatches {total_cost} = {exp_b} := by decide",
            "#print axioms replay_check",
            f"#print axioms {thm}",
            "",
        ]
        return ok, total_cost, err_msg, "\n".join(snippet_lines), ["replay_check", thm], thm

    # 4. DirectVocabCover
    if family == "DirectVocabCover" and alg_block == "direct_vocab_cover":
        base_v = int(spec["base_vocab_size"])
        cands = [[int(ch) for ch in row] for row in spec["candidates"]]
        max_sel = int(spec["max_selected"])
        corpus = [[int(ch) for ch in row] for row in spec["corpus"]]
        max_cost = int(spec["max_cost"])

        if int(plan["base_vocab"]) != base_v or int(plan["docs"]) != len(corpus):
            raise err_cls("direct_vocab_cover header base_vocab/docs mismatch with spec.")
        selected = [int(x) for x in plan["selected"]]
        segs = [[int(t) for t in row] for row in plan["segmentations"]]

        ok = (
            base_v > 0 and len(corpus) > 0
            and all(len(c) > 0 and all(0 <= ch < base_v for ch in c) for c in cands)
            and all(all(0 <= ch < base_v for ch in doc) for doc in corpus)
            and len(selected) == len(set(selected))
            and len(selected) <= max_sel
            and all(0 <= idx < len(cands) for idx in selected)
            and len(segs) == len(corpus)
        )
        err_msg = None if ok else "direct_vocab_cover vocabulary/header check failed."
        sel_set = set(selected)
        if ok:
            for di, (doc, seg) in enumerate(zip(corpus, segs)):
                decoded: list[int] = []
                for tid in seg:
                    if 0 <= tid < base_v:
                        decoded.append(tid)
                    elif tid >= base_v and (tid - base_v) in sel_set:
                        decoded.extend(cands[tid - base_v])
                    else:
                        ok, err_msg = False, f"Doc {di}: unauthorized token id {tid}."
                        break
                if not ok:
                    break
                if decoded != doc:
                    ok, err_msg = False, f"Doc {di}: decoded segmentation does not match corpus string."
                    break
        total_cost = sum(len(seg) for seg in segs)
        if ok and total_cost > max_cost:
            ok, err_msg = False, f"Total tokens {total_cost} > max_cost {max_cost}."

        thm = "RaceToZero.Families.DirectVocabCover.checkDirectVocabCover_sound"
        exp_b = "true" if ok else "false"
        snippet_lines = [
            "import RaceToZero.Families.DirectVocabCover",
            "open RaceToZero.Families.DirectVocabCover",
            "set_option maxHeartbeats 32000000",
            "set_option maxRecDepth 16384",
            "private def replaySpec : VocabCoverSpec :=",
            f"  {{ baseVocabSize := {base_v}, "
            f"candidates := {_lean_nat_list_list(cands)}, "
            f"maxSelected := {max_sel}, "
            f"corpus := {_lean_nat_list_list(corpus)}, "
            f"maxCost := {max_cost} }}",
            "private def replayPlan : VocabCoverPlan :=",
            f"  {{ selected := {_lean_nat_list(selected)}, "
            f"segmentations := {_lean_nat_list_list(segs)} }}",
            f"theorem replay_check : checkDirectVocabCover replaySpec replayPlan {total_cost} = {exp_b} := by decide",
            "#print axioms replay_check",
            f"#print axioms {thm}",
            "",
        ]
        return ok, total_cost, err_msg, "\n".join(snippet_lines), ["replay_check", thm], thm

    # 5. ExhaustiveMergeTable
    if family == "ExhaustiveMergeTable" and alg_block == "exhaustive_merge_table":
        base_v = int(spec["base_vocab_size"])
        max_m = int(spec["max_merges"])
        corpus = [[int(ch) for ch in row] for row in spec["corpus"]]
        max_cost = int(spec["max_cost"])

        if int(plan["base_vocab"]) != base_v or int(plan["max_merges"]) != max_m:
            raise err_cls("exhaustive_merge_table header base_vocab/max_merges mismatch with spec.")
        rules = [(int(a), int(b)) for a, b in plan["rules"]]

        ok = (
            base_v > 0 and len(corpus) > 0
            and all(all(0 <= ch < base_v for ch in s) for s in corpus)
            and len(rules) <= max_m
        )
        err_msg = None if ok else "exhaustive_merge_table spec/length check failed."
        if ok:
            for ri, (a, b) in enumerate(rules):
                if not (0 <= a < base_v + ri and 0 <= b < base_v + ri):
                    ok, err_msg = False, f"Merge rule {ri} ({a}, {b}) references undefined symbol >= {base_v + ri}."
                    break
        total_cost = sum(len(apply_merge_rules_py(base_v, rules, s)) for s in corpus)
        if ok and total_cost > max_cost:
            ok, err_msg = False, f"Total tokens {total_cost} > max_cost {max_cost}."

        thm = "RaceToZero.Families.ExhaustiveMergeTable.checkExhaustiveMergeTable_sound"
        exp_b = "true" if ok else "false"
        snippet_lines = [
            "import RaceToZero.Families.ExhaustiveMergeTable",
            "open RaceToZero.Families.ExhaustiveMergeTable",
            "set_option maxHeartbeats 32000000",
            "set_option maxRecDepth 16384",
            "private def replaySpec : MergeTableSpec :=",
            f"  {{ baseVocabSize := {base_v}, maxMerges := {max_m}, "
            f"corpus := {_lean_nat_list_list(corpus)}, maxCost := {max_cost} }}",
            f"private def replayRules : List (Nat × Nat) := {_lean_pair_list(rules)}",
            f"theorem replay_check : checkExhaustiveMergeTable replaySpec replayRules {total_cost} = {exp_b} := by decide",
            "#print axioms replay_check",
            f"#print axioms {thm}",
            "",
        ]
        return ok, total_cost, err_msg, "\n".join(snippet_lines), ["replay_check", thm], thm

    # 6. SubmodularCoreset
    if family == "SubmodularCoreset" and alg_block == "submodular_coreset":
        N = int(spec["num_items"])
        K = int(spec["max_select"])
        D = int(spec["num_domains"])
        item_dom = [int(x) for x in spec["item_domain"]]
        dom_min = [int(x) for x in spec["domain_min_quota"]]
        dom_max = [int(x) for x in spec["domain_max_quota"]]
        rel = [int(x) for x in spec["relevance"]]
        sim = [[int(v) for v in row] for row in spec["sim_matrix"]]
        scale_v = int(spec["scale_v"])
        scale_w = int(spec["scale_w"])
        offset = int(spec["score_offset"])
        max_cost = int(spec["max_cost"])

        if int(plan["items"]) != N or int(plan["max_select"]) != K:
            raise err_cls("submodular_coreset header items/max_select mismatch with spec.")
        selected = [int(x) for x in plan["selected"]]

        ok = (
            N > 0 and D > 0
            and len(item_dom) == N and len(dom_min) == D and len(dom_max) == D
            and len(rel) == N and len(sim) == N
            and all(len(row) == N for row in sim)
            and all(0 <= d < D for d in item_dom)
            and all(sim[i][j] == sim[j][i] for i in range(N) for j in range(N))
            and len(selected) == len(set(selected))
            and len(selected) <= K
            and all(0 <= i < N for i in selected)
        )
        err_msg = None if ok else "submodular_coreset spec/uniqueness/cardinality check failed."
        if ok:
            for d in range(D):
                cnt = sum(1 for i in selected if item_dom[i] == d)
                if not (dom_min[d] <= cnt <= dom_max[d]):
                    ok, err_msg = False, f"Domain {d} count {cnt} outside [{dom_min[d]}, {dom_max[d]}]."
                    break

        r_sum = sum(rel[i] for i in selected if 0 <= i < N)
        p_sum = 0
        for idx_a in range(len(selected)):
            ia = selected[idx_a]
            for idx_b in range(idx_a + 1, len(selected)):
                ib = selected[idx_b]
                if 0 <= ia < N and 0 <= ib < N:
                    lo, hi = (ia, ib) if ia < ib else (ib, ia)
                    p_sum += sim[lo][hi]
        if ok and scale_v * r_sum > offset + scale_w * p_sum:
            ok, err_msg = False, "Regret underflow (score exceeds score_offset)."
        total_cost = max(0, offset + scale_w * p_sum - scale_v * r_sum)
        if ok and total_cost > max_cost:
            ok, err_msg = False, f"Regret {total_cost} > max_cost {max_cost}."

        thm = "RaceToZero.Families.SubmodularCoreset.checkSubmodularCoreset_sound"
        exp_b = "true" if ok else "false"
        snippet_lines = [
            "import RaceToZero.Families.SubmodularCoreset",
            "open RaceToZero.Families.SubmodularCoreset",
            "set_option maxHeartbeats 32000000",
            "set_option maxRecDepth 16384",
            "private def replaySpec : CoresetSpec :=",
            f"  {{ numItems := {N}, maxSelect := {K}, numDomains := {D}, "
            f"itemDomain := {_lean_nat_list(item_dom)}, "
            f"domainMinQuota := {_lean_nat_list(dom_min)}, "
            f"domainMaxQuota := {_lean_nat_list(dom_max)}, "
            f"relevance := {_lean_nat_list(rel)}, "
            f"simMatrix := {_lean_nat_list_list(sim)}, "
            f"scaleV := {scale_v}, scaleW := {scale_w}, "
            f"scoreOffset := {offset}, maxCost := {max_cost} }}",
            f"private def replaySelected : List Nat := {_lean_nat_list(selected)}",
            f"theorem replay_check : checkSubmodularCoreset replaySpec replaySelected {total_cost} = {exp_b} := by decide",
            "#print axioms replay_check",
            f"#print axioms {thm}",
            "",
        ]
        return ok, total_cost, err_msg, "\n".join(snippet_lines), ["replay_check", thm], thm

    return None
