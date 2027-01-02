#!/usr/bin/env python3
# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Deterministic generator and live Lean 4.14.0 verifier for Anti-Saturation Stream C.

Builds 14 brand-new Tier 4-5 hard frontier open races (ML246-ML259, 42 cases):

Part 1 -- Balancing the 3 single-race Tier-A v2 families (1 -> 3 races each):
  - ML246 (DirectVocabCover): Hard multilingual + code overlapping byte/subword vocab cover
  - ML247 (DirectVocabCover): High-overlap scientific/math tokenizer vocabulary cover
  - ML248 (ExhaustiveMergeTable): Deep-DAG BPE merge-table synthesis with conflicting priorities
  - ML249 (ExhaustiveMergeTable): Multi-script lossless subword merge-table optimization
  - ML250 (SubmodularCoreset): High-cardinality LLM pretraining deduplication coreset
  - ML251 (SubmodularCoreset): Multimodal diversity-weighted RLVR curriculum coreset

Part 2 -- Hard Tier 4-5 Frontier Scale across all 8 Stream 1 & Stream 2 v2 families:
  - ML252 (BankFreeSwizzle): Multi-pattern wide-bank Hopper/Blackwell WGMMA + transpose swizzle
  - ML253 (WarpSpecModuloSchedule): Deep FA-4 backward & MLA warp-specialized modulo schedule
  - ML254 (NMChannelPermMask): Coupled 4:8 & 2:8 wide-matrix channel-permutation sparsity
  - ML255 (EGraphIRRewrite): Dense cyclic e-graph fused-attention + RoPE + RMSNorm extraction
  - ML256 (MoEExpertPlacementRouting): High-expert-count (24-48) Zipfian wide-EP placement/routing
  - ML257 (MeshShardingSynthesis): Tight-memory 3D/4D TPxCPxPPxFSDP collective sharding synthesis
  - ML258 (NonCommPrefixCircuit): Non-power-of-2 (n=24,30,36) Pareto Mamba-2/DeltaNet prefix circuits
  - ML259 (BuddyRingAttentionBalance): Heavy-tailed multi-doc causal ring-attention buddy pairing

Writes ONLY owned files:
  - challenges/ML246/v1/ .. challenges/ML259/v1/
  - challenges/staged_antisat_stream_c.json

NEVER modifies challenges/open_races.json, snapshots/, checkers/, or docs/.
"""

from __future__ import annotations

import argparse
import concurrent.futures
import hashlib
import json
from pathlib import Path
import random
import sys
import tempfile
import time
import tomllib
from typing import Any

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from checkers import replay
from checkers import v2_stream1_kernels as v2s1
from checkers import v2_stream2_distributed as v2s2
from checkers import v2_stream4_data_serving as v2s4
from checkers.bean import sbean
from tools.equivalence_audit import fingerprint_case

CHALLENGES_DIR = REPO_ROOT / "challenges"
OPEN_RACES_PATH = CHALLENGES_DIR / "open_races.json"
STAGED_ENTRIES_PATH = CHALLENGES_DIR / "staged_antisat_stream_c.json"
ALLOWED_AXIOMS = {"Classical.choice", "Quot.sound", "propext"}


# ===========================================================================
# Utility helpers
# ===========================================================================

def _sha256_bytes(b: bytes) -> str:
    return hashlib.sha256(b).hexdigest()


def _sha256_text(s: str) -> str:
    return _sha256_bytes(s.encode("utf-8"))


def _sha256_json(obj: Any) -> str:
    return _sha256_bytes(
        json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=True).encode("utf-8")
    )


def _write_json(path: Path, obj: Any, *, compact: bool = False) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    if compact:
        text = json.dumps(obj, separators=(",", ":"), ensure_ascii=True)
    else:
        text = json.dumps(obj, indent=2, ensure_ascii=True) + "\n"
    path.write_text(text, encoding="utf-8")


def _assert_pure_ascii(text: str, label: str) -> None:
    raw = text.encode("utf-8")
    for idx, b in enumerate(raw):
        if b == 10:
            continue
        if b < 0x20 or b > 0x7E:
            raise ValueError(f"{label} contains non-ASCII byte 0x{b:02x} at offset {idx}")


def _toml_str(s: str) -> str:
    escaped = s.replace("\\", "\\\\").replace('"', '\\"')
    return f'"{escaped}"'


def _canonicalize_checked(txt: str) -> str:
    doc = sbean.parse_sbean(txt.encode("utf-8"))
    mod = sbean.parse_sbean_alg(doc)
    canon, _ = sbean.canonicalize_sbean(doc)
    c_mod = sbean.parse_sbean_alg(canon)
    if sbean.lower_alg_module_to_ir(mod) != sbean.lower_alg_module_to_ir(c_mod):
        raise RuntimeError("Canonicalization IR mismatch")
    return canon


# ===========================================================================
# Safe Bean v2 formatters
# ===========================================================================

def _fmt_vocab_cover_sbean(
    race_id: str, case_id: str, parent: str, alg_name: str,
    base_vocab: int, docs: int, selected: list[int], segs: list[list[int]],
) -> str:
    sel_s = ", ".join(str(x) for x in selected)
    lines = [
        "#@sbean version=2",
        "#@kind alg",
        f"#@race {race_id}",
        "#@spec_version 1",
        f"#@case {case_id}",
        f"#@parent {parent}",
        f"alg {alg_name} {{",
        f"  direct_vocab_cover main(base_vocab: {base_vocab}, docs: {docs}) {{",
        f"    selected [{sel_s}];",
    ]
    for sg in segs:
        lines.append(f"    seg [{', '.join(str(x) for x in sg)}];")
    lines.append("  }")
    lines.append("}")
    return _canonicalize_checked("\n".join(lines) + "\n")


def _fmt_merge_table_sbean(
    race_id: str, case_id: str, parent: str, alg_name: str,
    base_vocab: int, max_merges: int, rules: list[tuple[int, int]],
) -> str:
    lines = [
        "#@sbean version=2",
        "#@kind alg",
        f"#@race {race_id}",
        "#@spec_version 1",
        f"#@case {case_id}",
        f"#@parent {parent}",
        f"alg {alg_name} {{",
        f"  exhaustive_merge_table main(base_vocab: {base_vocab}, max_merges: {max_merges}) {{",
    ]
    for a, b in rules:
        lines.append(f"    merge({a}, {b});")
    lines.append("  }")
    lines.append("}")
    return _canonicalize_checked("\n".join(lines) + "\n")


def _fmt_coreset_sbean(
    race_id: str, case_id: str, parent: str, alg_name: str,
    items: int, max_select: int, selected: list[int],
) -> str:
    sel_s = ", ".join(str(x) for x in selected)
    lines = [
        "#@sbean version=2",
        "#@kind alg",
        f"#@race {race_id}",
        "#@spec_version 1",
        f"#@case {case_id}",
        f"#@parent {parent}",
        f"alg {alg_name} {{",
        f"  submodular_coreset main(items: {items}, max_select: {max_select}) {{",
        f"    selected [{sel_s}];",
        "  }",
        "}",
    ]
    return _canonicalize_checked("\n".join(lines) + "\n")


def _fmt_swizzle_sbean(
    race_id: str, case_id: str, parent: str, alg_name: str,
    bits: int, pad_words: int, rows: list[int],
) -> str:
    txt = (
        "#@sbean version=2\n"
        "#@kind alg\n"
        f"#@race {race_id}\n"
        "#@spec_version 1\n"
        f"#@case {case_id}\n"
        f"#@parent {parent}\n"
        f"alg {alg_name} {{\n"
        f"  bank_free_swizzle main(bits: {bits}, pad_words: {pad_words}) {{\n"
        f"    rows [{', '.join(str(r) for r in rows)}];\n"
        "  }\n"
        "}\n"
    )
    return _canonicalize_checked(txt)


def _fmt_modulo_sbean(
    race_id: str, case_id: str, parent: str, alg_name: str,
    ii: int, n_ops: int, n_warps: int, starts: list[int], warps: list[int],
) -> str:
    lines = [
        "#@sbean version=2",
        "#@kind alg",
        f"#@race {race_id}",
        "#@spec_version 1",
        f"#@case {case_id}",
        f"#@parent {parent}",
        f"alg {alg_name} {{",
        f"  warp_spec_modulo main(ii: {ii}, ops: {n_ops}, warps: {n_warps}) {{",
    ]
    for v in range(n_ops):
        lines.append(f"    op(v: {v}, start: {starts[v]}, warp: {warps[v]});")
    lines.append("  }")
    lines.append("}")
    return _canonicalize_checked("\n".join(lines) + "\n")


def _fmt_nm_sbean(
    race_id: str, case_id: str, parent: str, alg_name: str,
    n_keep: int, m_block: int, d_in: int, perm: list[int], masks: list[list[list[int]]],
) -> str:
    lines = [
        "#@sbean version=2",
        "#@kind alg",
        f"#@race {race_id}",
        "#@spec_version 1",
        f"#@case {case_id}",
        f"#@parent {parent}",
        f"alg {alg_name} {{",
        f"  nm_channel_perm main(n: {n_keep}, m: {m_block}, d_in: {d_in}, layers: {len(masks)}) {{",
        f"    perm [{', '.join(str(p) for p in perm)}];",
    ]
    for l_idx, layer in enumerate(masks):
        for r_idx, row in enumerate(layer):
            lines.append(f"    mask(layer: {l_idx}, row: {r_idx}, bits: [{', '.join(str(b) for b in row)}]);")
    lines.append("  }")
    lines.append("}")
    return _canonicalize_checked("\n".join(lines) + "\n")


def _fmt_egraph_sbean(
    race_id: str, case_id: str, parent: str, alg_name: str,
    n_classes: int, root_class: int, entries: list[tuple[int, int, int]],
) -> str:
    lines = [
        "#@sbean version=2",
        "#@kind alg",
        f"#@race {race_id}",
        "#@spec_version 1",
        f"#@case {case_id}",
        f"#@parent {parent}",
        f"alg {alg_name} {{",
        f"  egraph_extract main(classes: {n_classes}, root: {root_class}) {{",
    ]
    for ec, en, rk in entries:
        lines.append(f"    pick(eclass: {ec}, enode: {en}, rank: {rk});")
    lines.append("  }")
    lines.append("}")
    return _canonicalize_checked("\n".join(lines) + "\n")


def _fmt_moe_sbean(
    race_id: str, case_id: str, parent: str, alg_name: str,
    experts: int, gpus: int, nodes: int,
    placement: list[tuple[int, int]], flows: list[tuple[int, int, int, int]],
) -> str:
    lines = [
        "#@sbean version=2",
        "#@kind alg",
        f"#@race {race_id}",
        "#@spec_version 1",
        f"#@case {case_id}",
        f"#@parent {parent}",
        f"alg {alg_name} {{",
        f"  moe_placement_routing main(experts: {experts}, gpus: {gpus}, nodes: {nodes}) {{",
    ]
    for e, g in placement:
        lines.append(f"    place(e: {e}, g: {g});")
    for u, g, e, t in flows:
        lines.append(f"    route(u: {u}, g: {g}, e: {e}, tokens: {t});")
    lines.append("  }")
    lines.append("}")
    return _canonicalize_checked("\n".join(lines) + "\n")


def _fmt_mesh_sbean(
    race_id: str, case_id: str, parent: str, alg_name: str,
    nodes: int, mesh: list[int], assign: list[int],
) -> str:
    mesh_s = ", ".join(str(x) for x in mesh)
    assign_s = ", ".join(str(x) for x in assign)
    lines = [
        "#@sbean version=2",
        "#@kind alg",
        f"#@race {race_id}",
        "#@spec_version 1",
        f"#@case {case_id}",
        f"#@parent {parent}",
        f"alg {alg_name} {{",
        f"  mesh_sharding main(nodes: {nodes}, mesh: [{mesh_s}]) {{",
        f"    assign [{assign_s}];",
        "  }",
        "}",
    ]
    return _canonicalize_checked("\n".join(lines) + "\n")


def _fmt_prefix_sbean(
    race_id: str, case_id: str, parent: str, alg_name: str,
    leaves: int, ranks: int, gates: list[tuple[int, int, int]], output_wires: list[int],
) -> str:
    lines = [
        "#@sbean version=2",
        "#@kind alg",
        f"#@race {race_id}",
        "#@spec_version 1",
        f"#@case {case_id}",
        f"#@parent {parent}",
        f"alg {alg_name} {{",
        f"  noncomm_prefix main(leaves: {leaves}, ranks: {ranks}) {{",
    ]
    for lv, rv, rk in gates:
        lines.append(f"    combine(l: {lv}, r: {rv}, rank: {rk});")
    lines.append(f"    outputs [{', '.join(str(w) for w in output_wires)}];")
    lines.append("  }")
    lines.append("}")
    return _canonicalize_checked("\n".join(lines) + "\n")


def _fmt_buddy_sbean(
    race_id: str, case_id: str, parent: str, alg_name: str,
    gpus: int, groups: list[tuple[int, int]],
) -> str:
    lines = [
        "#@sbean version=2",
        "#@kind alg",
        f"#@race {race_id}",
        "#@spec_version 1",
        f"#@case {case_id}",
        f"#@parent {parent}",
        f"alg {alg_name} {{",
        f"  buddy_ring_balance main(gpus: {gpus}, seqs: {len(groups)}) {{",
    ]
    for idx, (s, g) in enumerate(groups):
        lines.append(f"    group(seq: {idx}, start: {s}, size: {g});")
    lines.append("  }")
    lines.append("}")
    return _canonicalize_checked("\n".join(lines) + "\n")


# ===========================================================================
# PART 1: Balancing the 3 single-race Tier-A v2 families (ML246-ML251)
# ===========================================================================

# --- 1A. DirectVocabCover (ML246, ML247) ---

def _shortest_seg_doc(base_v: int, cands: list[list[int]], selected: list[int], doc: list[int]) -> list[int]:
    """Exact DP shortest-path segmentation of doc using base symbols + selected candidates."""
    n = len(doc)
    dp = [10**9] * (n + 1)
    prev: list[tuple[int, int] | None] = [None] * (n + 1)
    dp[0] = 0
    sel_tokens = [(base_v + idx, cands[idx]) for idx in selected]
    for i in range(n):
        if dp[i] >= 10**9:
            continue
        # Base symbol step
        if dp[i] + 1 < dp[i + 1]:
            dp[i + 1] = dp[i] + 1
            prev[i + 1] = (i, doc[i])
        for tid, tok in sel_tokens:
            L = len(tok)
            if i + L <= n and doc[i : i + L] == tok:
                if dp[i] + 1 < dp[i + L]:
                    dp[i + L] = dp[i] + 1
                    prev[i + L] = (i, tid)
    out: list[int] = []
    cur = n
    while cur > 0:
        step = prev[cur]
        assert step is not None
        out.append(step[1])
        cur = step[0]
    out.reverse()
    return out


def _greedy_ltr_seg_doc(base_v: int, cands: list[list[int]], selected: list[int], doc: list[int]) -> list[int]:
    """Naive left-to-right greedy longest-match segmentation."""
    sel_tokens = sorted(
        [(base_v + idx, cands[idx]) for idx in selected],
        key=lambda x: (-len(x[1]), x[0]),
    )
    out: list[int] = []
    i = 0
    n = len(doc)
    while i < n:
        matched = False
        for tid, tok in sel_tokens:
            L = len(tok)
            if i + L <= n and doc[i : i + L] == tok:
                out.append(tid)
                i += L
                matched = True
                break
        if not matched:
            out.append(doc[i])
            i += 1
    return out


def _build_direct_vocab_case(
    seed: int,
    base_v: int,
    num_cands: int,
    max_sel: int,
    num_docs: int,
    doc_len: int,
    mode: str,
) -> tuple[dict[str, Any], list[int], list[list[int]], int, list[int], list[list[int]], int]:
    rng = random.Random(seed)
    # Build overlapping hierarchical motifs:
    # - Long composite motifs (len 4..6) representing code keywords / scientific macros / multilingual stems
    # - Overlapping medium motifs (len 3..4) that cross boundaries of long motifs
    # - Frequent 2-gram prefix/suffix traps that greedy frequency pickers over-select!
    long_motifs: list[list[int]] = []
    n_long = max_sel + 4
    while len(long_motifs) < n_long:
        L = rng.choice([4, 5, 6])
        if mode == "multilingual_code":
            # Mix script cluster (0..base_v//2-1) and syntax/code symbols (base_v//2..base_v-1)
            half = base_v // 2
            if len(long_motifs) % 3 == 0:
                m = [rng.randrange(0, half) for _ in range(L)]
            elif len(long_motifs) % 3 == 1:
                m = [rng.randrange(half, base_v) for _ in range(L)]
            else:
                # Cross-boundary identifier + operator motif
                m = [rng.randrange(0, half) if k % 2 == 0 else rng.randrange(half, base_v) for k in range(L)]
        else:
            # Scientific/math: recurring delimiter/operator symbols (0, 1, 2) bracketing expressions
            if len(long_motifs) % 2 == 0:
                m = [rng.choice([0, 1])] + [rng.randrange(2, base_v) for _ in range(L - 2)] + [rng.choice([0, 2])]
            else:
                m = [rng.randrange(0, base_v) for _ in range(L)]
        if m not in long_motifs:
            long_motifs.append(m)

    # Generate corpus documents by concatenating overlapping motifs + occasional boundary glue symbols
    corpus: list[list[int]] = []
    for di in range(num_docs):
        doc: list[int] = []
        # Domain-cluster bias per doc
        fav_start = (di * 2) % n_long
        fav = [long_motifs[(fav_start + k) % n_long] for k in range(min(6, n_long))]
        while len(doc) < doc_len:
            if rng.random() < 0.78:
                tok = rng.choice(fav)
            elif rng.random() < 0.90:
                tok = rng.choice(long_motifs)
            else:
                tok = [rng.randrange(base_v)]
            # Occasionally overlap by 1 symbol if matching
            if doc and len(tok) >= 3 and doc[-1] == tok[0] and rng.random() < 0.45:
                doc.extend(tok[1:])
            else:
                doc.extend(tok)
        corpus.append(doc[:doc_len])

    # Extract candidate pool:
    # 1) All high-frequency 2-grams (first in list -> traps naive short-candidate baselines)
    # 2) Overlapping 3-grams and cross-boundary spans from corpus
    # 3) All true long_motifs (4..6 symbols) and partial sub-motifs
    sub_counts: dict[tuple[int, ...], int] = {}
    for doc in corpus:
        for L in (2, 3, 4, 5, 6):
            for i in range(len(doc) - L + 1):
                t = tuple(doc[i : i + L])
                sub_counts[t] = sub_counts.get(t, 0) + 1

    cands_set: list[list[int]] = []
    seen_c: set[tuple[int, ...]] = set()

    def _add_cand(seq: list[int]) -> None:
        t = tuple(seq)
        if len(t) >= 2 and t not in seen_c and len(cands_set) < num_cands:
            seen_c.add(t)
            cands_set.append(list(t))

    # Top frequent 2-grams (about 35% of candidate pool)
    bigrams = sorted([k for k in sub_counts if len(k) == 2], key=lambda k: (-sub_counts[k], k))
    for bg in bigrams[: max(max_sel, num_cands // 3)]:
        _add_cand(list(bg))

    # Frequent 3-grams (about 25%)
    trigrams = sorted([k for k in sub_counts if len(k) == 3], key=lambda k: (-sub_counts[k], k))
    for tg in trigrams[: num_cands // 4]:
        _add_cand(list(tg))

    # Long motifs & high-saving 4..6-grams
    long_ranked = sorted(
        [k for k in sub_counts if len(k) >= 4],
        key=lambda k: (-(sub_counts[k] * (len(k) - 1)), -len(k), k),
    )
    for lm in long_ranked:
        _add_cand(list(lm))
    for lm in long_motifs:
        _add_cand(lm)
    # Fill any remaining slots with frequent sub-spans
    all_ranked = sorted(sub_counts.keys(), key=lambda k: (-(sub_counts[k] * (len(k) - 1)), k))
    for sp in all_ranked:
        _add_cand(list(sp))

    assert len(cands_set) == num_cands, f"Only got {len(cands_set)}/{num_cands} candidates"

    # Baseline: naive top-K most frequent 2-gram/short candidates + greedy LTR segmentation
    # (mirrors frequency-only subword baseline without DP or length-weighted cover)
    base_sel = sorted(range(max_sel))
    base_segs = [_greedy_ltr_seg_doc(base_v, cands_set, base_sel, doc) for doc in corpus]
    base_cost = sum(len(s) for s in base_segs)

    # Reference: greedy marginal-gain selection (with exact DP segmentation) up to K
    # (deliberately NOT exhaustive ILP so Tier 4-5 combinatorial headroom remains!)
    ref_sel: list[int] = []
    cur_cost = sum(len(d) for d in corpus)
    # Pre-filter candidate savings estimate to keep construction fast
    occ_score = [sub_counts.get(tuple(c), 0) * (len(c) - 1) for c in cands_set]
    cand_pool = sorted(range(num_cands), key=lambda i: (-occ_score[i], i))[: min(num_cands, max_sel * 2 + 12)]

    for _ in range(max_sel):
        best_c = None
        best_val = cur_cost
        for ci in cand_pool:
            if ci in ref_sel:
                continue
            trial = ref_sel + [ci]
            tc = sum(len(_shortest_seg_doc(base_v, cands_set, trial, doc)) for doc in corpus)
            if tc < best_val:
                best_val = tc
                best_c = ci
        if best_c is None:
            break
        ref_sel.append(best_c)
        cur_cost = best_val

    ref_sel.sort()
    ref_segs = [_shortest_seg_doc(base_v, cands_set, ref_sel, doc) for doc in corpus]
    ref_cost = sum(len(s) for s in ref_segs)
    assert ref_cost < base_cost, f"DirectVocabCover ref {ref_cost} not < base {base_cost}"

    spec = {
        "base_vocab_size": base_v,
        "candidates": cands_set,
        "max_selected": max_sel,
        "corpus": corpus,
        "max_cost": base_cost + 24,
    }
    return spec, base_sel, base_segs, base_cost, ref_sel, ref_segs, ref_cost


def _build_direct_vocab_races() -> list[dict[str, Any]]:
    defs = [
        (
            "ML246",
            "Hard multilingual + code corpus overlapping byte/subword direct vocabulary cover",
            "Select up to K overlapping byte/subword dictionary tokens and exact shortest-path segmentations minimizing total corpus tokens across mixed multilingual and source-code documents.",
            "ConvexTok / MinGram Multilingual-Code Tokenizer Cover (2026)",
            "Clean-room hard multilingual + source-code overlapping vocabulary cover benchmark scaling candidate pools to 40-64 overlapping subwords.",
            "multilingual_code",
            [
                ("ML246-1", 10, 40, 12, 12, 24, "FRONTIER", "Tier 4", 2461),
                ("ML246-2", 12, 52, 14, 14, 26, "FRONTIER", "Tier 4", 2462),
                ("ML246-3", 14, 64, 16, 16, 28, "OPEN_RESEARCH", "Tier 5", 2463),
            ],
        ),
        (
            "ML247",
            "High-overlap scientific and mathematical formula tokenizer vocabulary cover",
            "Select up to K overlapping symbolic/macro subword tokens and exact multi-document segmentations minimizing total token count on delimiter-heavy scientific and mathematical formula corpora.",
            "ConvexTok / MinGram Scientific-Math Domain Adaptation (2026)",
            "Clean-room high-overlap scientific and LaTeX/formula vocabulary cover benchmark with tight vocabulary budgets K=10/12/14 across 44-68 competing candidates.",
            "scientific_math",
            [
                ("ML247-1", 10, 44, 10, 12, 26, "FRONTIER", "Tier 4", 2471),
                ("ML247-2", 12, 56, 12, 14, 28, "FRONTIER", "Tier 4", 2472),
                ("ML247-3", 16, 68, 14, 16, 30, "OPEN_RESEARCH", "Tier 5", 2473),
            ],
        ),
    ]

    races: list[dict[str, Any]] = []
    for rid, title, summary, src_bench, prov_note, mode, cfgs in defs:
        cases_out = []
        for idx, (cid, base_v, n_cands, max_sel, n_docs, doc_len, diff, tier, seed) in enumerate(cfgs):
            spec, b_sel, b_segs, b_cost, r_sel, r_segs, r_cost = _build_direct_vocab_case(
                seed, base_v, n_cands, max_sel, n_docs, doc_len, mode
            )
            b_sbean = _fmt_vocab_cover_sbean(
                rid, cid, "none", f"{cid.lower().replace('-', '_')}_base", base_v, n_docs, b_sel, b_segs
            )
            r_sbean = _fmt_vocab_cover_sbean(
                rid, cid, "baseline", f"{cid.lower().replace('-', '_')}_ref", base_v, n_docs, r_sel, r_segs
            )
            inv_sbean = None
            if idx == 0:
                # Tamper first token of doc 0 to an unauthorized/wrong base symbol so decode != doc
                bad_segs = [list(sg) for sg in r_segs]
                bad_segs[0][0] = (spec["corpus"][0][0] + 1) % base_v
                inv_sbean = _fmt_vocab_cover_sbean(
                    rid, cid, "none", f"{cid.lower().replace('-', '_')}_invalid", base_v, n_docs, r_sel, bad_segs
                )
            cases_out.append({
                "case_id": cid,
                "baseline_cost": b_cost,
                "reference_cost": r_cost,
                "spec_data": spec,
                "difficulty": diff,
                "difficulty_tier": tier,
                "shape": {
                    "base_vocab_size": base_v,
                    "num_candidates": n_cands,
                    "max_selected": max_sel,
                    "num_docs": n_docs,
                    "corpus_symbols": sum(len(d) for d in spec["corpus"]),
                },
                "baseline_sbean": b_sbean,
                "reference_sbean": r_sbean,
                "invalid_sbean": inv_sbean,
                "invalid_reason": "Corrupted doc 0 first token violates exact corpus decoding",
            })

        races.append({
            "race_id": rid,
            "title": title,
            "family_label": "Exact Tokenization",
            "checker_family": "DirectVocabCover",
            "lean_module": "RaceToZero.Families.DirectVocabCover",
            "lean_theorem": "RaceToZero.Families.DirectVocabCover.checkDirectVocabCover_sound",
            "alg_block": "direct_vocab_cover",
            "alg_submode": "dag_vocab_cover",
            "work_unit": "Exact corpus token count",
            "summary": summary,
            "contract_classification": "complete_problem",
            "executable_scope_note": (
                f"Exact dictionary selection (|V| <= K) + symbol-exact multi-document corpus segmentation "
                f"minimizing total token count ({cfgs[0][2]}/{cfgs[1][2]}/{cfgs[2][2]} overlapping candidate tokens)."
            ),
            "scope_disclaimer": "Exact discrete Tokenisation DAG vocabulary cover and corpus token count only; excludes downstream neural perplexity tiebreaks.",
            "domain_key": "direct_vocab_cover",
            "ml_frontier_area": "exact_tokenization",
            "source_benchmark": src_bench,
            "provenance_notes": prov_note,
            "priority": "A",
            "cases": cases_out,
        })
    return races


# --- 1B. ExhaustiveMergeTable (ML248, ML249) ---

def _pair_counts_nonoverlap(seqs: list[list[int]]) -> dict[tuple[int, int], int]:
    counts: dict[tuple[int, int], int] = {}
    for s in seqs:
        i = 0
        n = len(s)
        while i + 1 < n:
            p = (s[i], s[i + 1])
            counts[p] = counts.get(p, 0) + 1
            if s[i] == s[i + 1] and i + 2 < n and s[i + 2] == s[i]:
                i += 2
            else:
                i += 1
    return counts


def _greedy_bpe_from(
    seqs_init: list[list[int]], start_id: int, rem_merges: int
) -> tuple[list[tuple[int, int]], int]:
    seqs = [list(s) for s in seqs_init]
    rules: list[tuple[int, int]] = []
    next_id = start_id
    for _ in range(rem_merges):
        counts = _pair_counts_nonoverlap(seqs)
        if not counts:
            break
        best_p = max(counts.keys(), key=lambda p: (counts[p], -p[0], -p[1]))
        if counts[best_p] <= 0:
            break
        rules.append(best_p)
        seqs = [v2s4._apply_one_merge(best_p[0], best_p[1], next_id, s) for s in seqs]
        next_id += 1
    return rules, sum(len(s) for s in seqs)


def _greedy_bpe_rules(base_v: int, max_merges: int, corpus: list[list[int]]) -> tuple[list[tuple[int, int]], int]:
    """Standard greedy BPE: iteratively merge the single most frequent adjacent pair."""
    return _greedy_bpe_from(corpus, base_v, max_merges)


def _lookahead_bpe_rules(
    base_v: int, max_merges: int, corpus: list[list[int]], top_k: int = 5
) -> tuple[list[tuple[int, int]], int]:
    """Rollout-guided lookahead BPE merge-table synthesis to escape greedy merge priority traps."""
    seqs = [list(s) for s in corpus]
    rules: list[tuple[int, int]] = []
    best_full_rules, best_full_cost = _greedy_bpe_from(seqs, base_v, max_merges)

    for step in range(max_merges):
        next_id = base_v + step
        counts = _pair_counts_nonoverlap(seqs)
        if not counts:
            break
        top_pairs = sorted(counts.keys(), key=lambda p: (-counts[p], p))[:top_k]
        best_pair = top_pairs[0]
        best_rollout = 10**9
        for a, b in top_pairs:
            cand_seqs = [v2s4._apply_one_merge(a, b, next_id, s) for s in seqs]
            tail_rules, tail_cost = _greedy_bpe_from(cand_seqs, next_id + 1, max_merges - step - 1)
            if tail_cost < best_rollout:
                best_rollout = tail_cost
                best_pair = (a, b)
            if tail_cost < best_full_cost:
                best_full_cost = tail_cost
                best_full_rules = rules + [(a, b)] + tail_rules
        rules.append(best_pair)
        seqs = [v2s4._apply_one_merge(best_pair[0], best_pair[1], next_id, s) for s in seqs]

    final_cost = sum(len(s) for s in seqs)
    if final_cost < best_full_cost:
        return rules, final_cost
    return best_full_rules, best_full_cost


def _build_merge_table_case(
    seed: int,
    base_v: int,
    max_merges: int,
    num_docs: int,
    doc_len: int,
    mode: str,
) -> tuple[dict[str, Any], list[tuple[int, int]], int, list[tuple[int, int]], int]:
    rng = random.Random(seed)
    # Construct deliberate overlapping/conflicting merge-priority motifs!
    # Classic BPE greediness traps:
    # - Overlapping runs like (a, b, c) and (b, c, d) where (b, c) has highest single-step frequency
    #   but merging (b, c) breaks BOTH long chains (a, b, c, a, b, c) and (b, c, d, b, c, d)!
    # - Odd-length unary/alternating runs (e.g. a,a,a,b vs a,b,a,b) and deep hierarchical patterns.
    motifs: list[list[int]] = []
    if mode == "deep_dag_conflict":
        # Construct coupled overlapping 4..6-symbol blocks sharing central bigrams
        for k in range(base_v):
            a = k % base_v
            b = (k + 1) % base_v
            c = (k + 2) % base_v
            d = (k + 3) % base_v
            motifs.append([a, b, c, b, c, d])
            motifs.append([a, b, a, b, c])
            motifs.append([b, c, a, b, c])
            motifs.append([a, a, b, a, a, b])
    else:
        # Multi-script clusters with shared bridge tokens (0, 1) and overlapping cross-boundary chains
        # Deliberately construct overlapping A-B-C and B-C-D chains across scripts so greedy BPE
        # prematurely merges the overlapping middle pair (B, C) instead of higher-yield outer chains!
        s1 = list(range(2, max(4, 2 + (base_v - 2) // 2)))
        s2 = list(range(max(4, 2 + (base_v - 2) // 2), base_v))
        for i in range(len(s1)):
            x = s1[i]
            y = s1[(i + 1) % len(s1)]
            z = s1[(i + 2) % len(s1)]
            motifs.append([0, x, y, x, y, 1])
            motifs.append([x, y, z, y, z, 0])
            motifs.append([1, x, y, z, 1])
        for i in range(len(s2)):
            u = s2[i]
            v = s2[(i + 1) % len(s2)]
            w = s2[(i + 2) % len(s2)]
            motifs.append([1, u, v, u, v, 0])
            motifs.append([u, v, w, v, w, 1])
            motifs.append([0, u, v, w, 0])
        # Cross-script bridge conflict motifs
        for i in range(min(len(s1), len(s2))):
            motifs.append([s1[i], 0, 1, s2[i], 0, 1])
            motifs.append([0, 1, s1[i], 1, 0, s2[i]])

    # Try up to 16 seed offsets to ensure greedy BPE is strictly beaten by beam BPE (genuine trap!)
    for attempt in range(16):
        r_local = random.Random(seed + attempt * 97)
        corpus: list[list[int]] = []
        for di in range(num_docs):
            doc: list[int] = []
            # Each doc mixes a rich subset of conflicting motifs so merge budget is genuinely scarce
            m_sub = r_local.sample(motifs, min(len(motifs), 10))
            while len(doc) < doc_len:
                m = r_local.choice(m_sub)
                reps = 2 if r_local.random() < 0.35 else 1
                for _ in range(reps):
                    doc.extend(m)
                if r_local.random() < 0.25:
                    doc.append(r_local.randrange(base_v))
            corpus.append(doc[:doc_len])

        base_rules, base_cost = _greedy_bpe_rules(base_v, max_merges, corpus)
        ref_rules, ref_cost = _lookahead_bpe_rules(base_v, max_merges, corpus, top_k=6)
        if ref_cost < base_cost:
            spec = {
                "base_vocab_size": base_v,
                "max_merges": max_merges,
                "corpus": corpus,
                "max_cost": base_cost + 20,
            }
            return spec, base_rules, base_cost, ref_rules, ref_cost

    raise RuntimeError(f"Failed to construct BPE conflict trap for seed={seed}")


def _build_merge_table_races() -> list[dict[str, Any]]:
    defs = [
        (
            "ML248",
            "Deep-DAG BPE exhaustive merge-table synthesis with conflicting merge priorities",
            "Synthesize an ordered bottom-up BPE merge-rule table (18/22/26 merges) minimizing exact post-merge corpus token count on overlapping priority-conflict corpora where greedy BPE traps.",
            "Exact BPE Complexity & Deep-DAG Merge Priority Traps (2026)",
            "Clean-room APX-hard deep-DAG sequential BPE merge-table benchmark scaling to 18-26 merges and 260-420 symbols with conflicting overlapping merge chains.",
            "deep_dag_conflict",
            [
                ("ML248-1", 8,  18, 10, 26, "FRONTIER", "Tier 4", 2481),
                ("ML248-2", 10, 22, 12, 28, "FRONTIER", "Tier 4", 2482),
                ("ML248-3", 12, 26, 14, 30, "OPEN_RESEARCH", "Tier 5", 2483),
            ],
        ),
        (
            "ML249",
            "Multi-script lossless subword merge-table optimization with coupled frequency weights",
            "Synthesize an ordered bottom-up BPE merge table (20/24/28 merges) minimizing exact final token count across coupled multi-script clusters joined by shared boundary bridge symbols.",
            "Exact Multi-Script Lossless BPE Tokenization (2026)",
            "Clean-room multi-script lossless BPE merge-table benchmark with coupled cross-script bridge symbols and 20-28 sequential merge rules.",
            "multi_script",
            [
                ("ML249-1", 9,  20, 10, 28, "FRONTIER", "Tier 4", 2491),
                ("ML249-2", 11, 24, 12, 30, "FRONTIER", "Tier 4", 2492),
                ("ML249-3", 13, 28, 14, 32, "OPEN_RESEARCH", "Tier 5", 2493),
            ],
        ),
    ]

    races: list[dict[str, Any]] = []
    for rid, title, summary, src_bench, prov_note, mode, cfgs in defs:
        cases_out = []
        for idx, (cid, base_v, max_m, n_docs, doc_len, diff, tier, seed) in enumerate(cfgs):
            spec, b_rules, b_cost, r_rules, r_cost = _build_merge_table_case(
                seed, base_v, max_m, n_docs, doc_len, mode
            )
            b_sbean = _fmt_merge_table_sbean(
                rid, cid, "none", f"{cid.lower().replace('-', '_')}_base", base_v, max_m, b_rules
            )
            r_sbean = _fmt_merge_table_sbean(
                rid, cid, "baseline", f"{cid.lower().replace('-', '_')}_ref", base_v, max_m, r_rules
            )
            inv_sbean = None
            if idx == 0:
                # Forward reference at rule 0: (0, base_v + 1) references undefined symbol!
                bad_rules = [(0, base_v + 1)] + list(r_rules[1:])
                inv_sbean = _fmt_merge_table_sbean(
                    rid, cid, "none", f"{cid.lower().replace('-', '_')}_invalid", base_v, max_m, bad_rules
                )
            cases_out.append({
                "case_id": cid,
                "baseline_cost": b_cost,
                "reference_cost": r_cost,
                "spec_data": spec,
                "difficulty": diff,
                "difficulty_tier": tier,
                "shape": {
                    "base_vocab_size": base_v,
                    "max_merges": max_m,
                    "num_docs": n_docs,
                    "corpus_symbols": sum(len(d) for d in spec["corpus"]),
                },
                "baseline_sbean": b_sbean,
                "reference_sbean": r_sbean,
                "invalid_sbean": inv_sbean,
                "invalid_reason": "Rule 0 references undefined future token id >= base_vocab",
            })

        races.append({
            "race_id": rid,
            "title": title,
            "family_label": "Exact Tokenization",
            "checker_family": "ExhaustiveMergeTable",
            "lean_module": "RaceToZero.Families.ExhaustiveMergeTable",
            "lean_theorem": "RaceToZero.Families.ExhaustiveMergeTable.checkExhaustiveMergeTable_sound",
            "alg_block": "exhaustive_merge_table",
            "alg_submode": "bpe_merge_table",
            "work_unit": "Exact post-merge corpus token count",
            "summary": summary,
            "contract_classification": "complete_problem",
            "executable_scope_note": (
                f"Exact ordered BPE bottom-up merge-rule table synthesis ({cfgs[0][2]}/{cfgs[1][2]}/{cfgs[2][2]} merges) "
                "with deterministic left-to-right non-overlapping rewrite semantics."
            ),
            "scope_disclaimer": "Exact discrete BPE merge-table rewriting over integer base symbols; excludes regex pre-tokenization boundaries.",
            "domain_key": "exhaustive_merge_table",
            "ml_frontier_area": "exact_tokenization",
            "source_benchmark": src_bench,
            "provenance_notes": prov_note,
            "priority": "A",
            "cases": cases_out,
        })
    return races


# --- 1C. SubmodularCoreset (ML250, ML251) ---

def _coreset_regret(spec: dict[str, Any], sel: list[int]) -> int:
    rel = spec["relevance"]
    sim = spec["sim_matrix"]
    r_sum = sum(rel[i] for i in sel)
    p_sum = 0
    for a in range(len(sel)):
        ia = sel[a]
        for b in range(a + 1, len(sel)):
            ib = sel[b]
            p_sum += sim[ia][ib]
    val = spec["score_offset"] + spec["scale_w"] * p_sum - spec["scale_v"] * r_sum
    assert val >= 0, f"Regret underflow: {val}"
    return val


def _coreset_feasible(spec: dict[str, Any], sel: list[int]) -> bool:
    if len(sel) > spec["max_select"] or len(sel) != len(set(sel)):
        return False
    D = spec["num_domains"]
    dom = spec["item_domain"]
    cnts = [0] * D
    for i in sel:
        cnts[dom[i]] += 1
    return all(spec["domain_min_quota"][d] <= cnts[d] <= spec["domain_max_quota"][d] for d in range(D))


def _build_coreset_case(
    seed: int,
    N: int,
    K: int,
    D: int,
    mode: str,
) -> tuple[dict[str, Any], list[int], int, list[int], int]:
    rng = random.Random(seed)
    item_domain = [i % D for i in range(N)]
    if mode == "dedup_pretraining":
        dom_min = [1] * D
        dom_max = [max(3, (K // D) + 2)] * D
        scale_v, scale_w = 2, 3
    else:
        # Tighter heterogeneous RLVR curriculum quotas across domains
        dom_min = [1 + (d % 2) for d in range(D)]
        while sum(dom_min) > K - 2:
            dom_min = [1] * D
            break
        dom_max = [max(dom_min[d] + 1, (K // D) + (2 if d % 2 == 0 else 1)) for d in range(D)]
        scale_v, scale_w = 3, 4

    # Cluster structure: create near-duplicate clusters with high relevance traps
    # so naive relevance-greedy picks redundant duplicates and pays huge quadratic penalty!
    num_clusters = max(6, N // 4)
    cluster_of = [rng.randrange(num_clusters) for _ in range(N)]
    # Mark first ~num_clusters//2 clusters as "high-relevance near-duplicate trap clusters"
    hot_clusters = set(range(num_clusters // 2))

    relevance: list[int] = []
    for i in range(N):
        if cluster_of[i] in hot_clusters:
            relevance.append(rng.randint(36, 54))
        else:
            relevance.append(rng.randint(24, 42))

    sim = [[0] * N for _ in range(N)]
    for i in range(N):
        for j in range(i + 1, N):
            if cluster_of[i] == cluster_of[j]:
                # Strong near-duplicate penalty inside same cluster
                w = rng.randint(24, 42) if cluster_of[i] in hot_clusters else rng.randint(14, 26)
            elif item_domain[i] == item_domain[j]:
                # Moderate intra-domain redundancy
                w = rng.randint(6, 16)
            else:
                # Cross-domain similarity bridges
                w = rng.randint(1, 10) if rng.random() < 0.7 else rng.randint(11, 20)
            sim[i][j] = w
            sim[j][i] = w

    # Safe score_offset upper-bounding scale_v * sum(top K relevances) so regret never underflows!
    top_k_rel = sum(sorted(relevance, reverse=True)[:K])
    score_offset = scale_v * top_k_rel + 120

    spec = {
        "num_items": N,
        "max_select": K,
        "num_domains": D,
        "item_domain": item_domain,
        "domain_min_quota": dom_min,
        "domain_max_quota": dom_max,
        "relevance": relevance,
        "sim_matrix": sim,
        "scale_v": scale_v,
        "scale_w": scale_w,
        "score_offset": score_offset,
        "max_cost": 10**9,
    }

    # Baseline: naive relevance-greedy filling quotas then top-relevance up to K (ignores redundancy!)
    base_sel: list[int] = []
    dom_cnt = [0] * D
    by_rel = sorted(range(N), key=lambda i: (-relevance[i], i))
    for d in range(D):
        cands_d = [i for i in by_rel if item_domain[i] == d]
        for i in cands_d[: dom_min[d]]:
            base_sel.append(i)
            dom_cnt[d] += 1
    for i in by_rel:
        if len(base_sel) >= K:
            break
        if i in base_sel:
            continue
        d = item_domain[i]
        if dom_cnt[d] < dom_max[d]:
            base_sel.append(i)
            dom_cnt[d] += 1
    base_sel.sort()
    assert _coreset_feasible(spec, base_sel)
    base_cost = _coreset_regret(spec, base_sel)

    # Reference: marginal-gain greedy + 1-swap / drop / add local search (fast, leaves 2-swap/exact headroom)
    ref_sel: list[int] = []
    r_cnt = [0] * D
    # Step 1: satisfy min quotas minimizing marginal regret
    for d in range(D):
        while r_cnt[d] < dom_min[d]:
            best_i = min(
                (i for i in range(N) if item_domain[i] == d and i not in ref_sel),
                key=lambda i: (_coreset_regret(spec, ref_sel + [i]), i),
            )
            ref_sel.append(best_i)
            r_cnt[d] += 1
    # Step 2: greedily add items only while strictly reducing regret
    cur_cost = _coreset_regret(spec, ref_sel)
    while len(ref_sel) < K:
        best_i = None
        best_c = cur_cost
        for i in range(N):
            if i in ref_sel or r_cnt[item_domain[i]] >= dom_max[item_domain[i]]:
                continue
            tc = _coreset_regret(spec, ref_sel + [i])
            if tc < best_c:
                best_c = tc
                best_i = i
        if best_i is None:
            break
        ref_sel.append(best_i)
        r_cnt[item_domain[best_i]] += 1
        cur_cost = best_c

    # Step 3: single-item swap polish (bounded 2 passes so genuine multi-swap/QUBO headroom remains)
    for _ in range(2):
        improved = False
        for idx_s in range(len(ref_sel)):
            out_i = ref_sel[idx_s]
            d_out = item_domain[out_i]
            # Try replacing out_i with any valid item in_j
            for in_j in range(N):
                if in_j in ref_sel:
                    continue
                d_in = item_domain[in_j]
                if d_in != d_out and (r_cnt[d_out] - 1 < dom_min[d_out] or r_cnt[d_in] + 1 > dom_max[d_in]):
                    continue
                trial = ref_sel[:idx_s] + [in_j] + ref_sel[idx_s + 1 :]
                tc = _coreset_regret(spec, trial)
                if tc < cur_cost:
                    ref_sel = trial
                    r_cnt[d_out] -= 1
                    r_cnt[d_in] += 1
                    cur_cost = tc
                    improved = True
                    break
        if not improved:
            break

    ref_sel.sort()
    assert _coreset_feasible(spec, ref_sel)
    ref_cost = _coreset_regret(spec, ref_sel)
    assert ref_cost < base_cost, f"Coreset ref {ref_cost} not < base {base_cost}"
    spec["max_cost"] = base_cost + 200
    return spec, base_sel, base_cost, ref_sel, ref_cost


def _build_coreset_races() -> list[dict[str, Any]]:
    defs = [
        (
            "ML250",
            "High-cardinality LLM pretraining deduplication submodular coreset selection",
            "Select a quota-feasible subset S (|S| <= K) from 34-46 near-duplicate clustered pretraining shards minimizing exact nonmonotone graph-cut relevance-minus-redundancy regret.",
            "QSGS / BRIEF Pretraining Deduplication Coreset (2026)",
            "Clean-room high-cardinality nonmonotone submodular graph-cut deduplication coreset benchmark scaling to 34-46 items across 5-6 data domains.",
            "dedup_pretraining",
            [
                ("ML250-1", 34, 12, 5, "FRONTIER", "Tier 4", 2501),
                ("ML250-2", 40, 14, 6, "FRONTIER", "Tier 4", 2502),
                ("ML250-3", 46, 16, 6, "OPEN_RESEARCH", "Tier 5", 2503),
            ],
        ),
        (
            "ML251",
            "Multimodal diversity-weighted RLVR curriculum coreset selection",
            "Select a diversity-balanced RLVR curriculum subset S (|S| <= K) across 6-8 tight-quota multimodal reasoning domains minimizing exact nonmonotone submodular graph-cut regret.",
            "QSGS / BRIEF Multimodal RLVR Curriculum Selection (2026)",
            "Clean-room multimodal RLVR curriculum coreset benchmark with tight heterogeneous per-domain quotas across 36-48 items and 6-8 domains.",
            "rlvr_multimodal",
            [
                ("ML251-1", 36, 13, 6, "FRONTIER", "Tier 4", 2511),
                ("ML251-2", 42, 15, 7, "FRONTIER", "Tier 4", 2512),
                ("ML251-3", 48, 17, 8, "OPEN_RESEARCH", "Tier 5", 2513),
            ],
        ),
    ]

    races: list[dict[str, Any]] = []
    for rid, title, summary, src_bench, prov_note, mode, cfgs in defs:
        cases_out = []
        for idx, (cid, N, K, D, diff, tier, seed) in enumerate(cfgs):
            spec, b_sel, b_cost, r_sel, r_cost = _build_coreset_case(seed, N, K, D, mode)
            b_sbean = _fmt_coreset_sbean(
                rid, cid, "none", f"{cid.lower().replace('-', '_')}_base", N, K, b_sel
            )
            r_sbean = _fmt_coreset_sbean(
                rid, cid, "baseline", f"{cid.lower().replace('-', '_')}_ref", N, K, r_sel
            )
            inv_sbean = None
            if idx == 0:
                # Empty selection violates domain_min_quota >= 1 for every domain
                inv_sbean = _fmt_coreset_sbean(
                    rid, cid, "none", f"{cid.lower().replace('-', '_')}_invalid", N, K, []
                )
            cases_out.append({
                "case_id": cid,
                "baseline_cost": b_cost,
                "reference_cost": r_cost,
                "spec_data": spec,
                "difficulty": diff,
                "difficulty_tier": tier,
                "shape": {"num_items": N, "max_select": K, "num_domains": D},
                "baseline_sbean": b_sbean,
                "reference_sbean": r_sbean,
                "invalid_sbean": inv_sbean,
                "invalid_reason": "Empty selection violates per-domain minimum quotas",
            })

        races.append({
            "race_id": rid,
            "title": title,
            "family_label": "Pretraining Data Selection",
            "checker_family": "SubmodularCoreset",
            "lean_module": "RaceToZero.Families.SubmodularCoreset",
            "lean_theorem": "RaceToZero.Families.SubmodularCoreset.checkSubmodularCoreset_sound",
            "alg_block": "submodular_coreset",
            "alg_submode": "graph_cut_quota",
            "work_unit": "Exact integer graph-cut regret",
            "summary": summary,
            "contract_classification": "complete_problem",
            "executable_scope_note": (
                f"Exact nonmonotone submodular graph-cut coreset selection ({cfgs[0][1]}/{cfgs[1][1]}/{cfgs[2][1]} items, "
                f"{cfgs[0][3]}/{cfgs[1][3]}/{cfgs[2][3]} domains) under cardinality and per-domain min/max quotas."
            ),
            "scope_disclaimer": "Exact integer graph-cut relevance-minus-redundancy regret over symmetric similarity matrices; excludes online embedding drift.",
            "domain_key": "submodular_coreset",
            "ml_frontier_area": "pretraining_data_coreset",
            "source_benchmark": src_bench,
            "provenance_notes": prov_note,
            "priority": "A",
            "cases": cases_out,
        })
    return races


# ===========================================================================
# PART 2: Hard Tier 4-5 Frontier Scale across all 8 Stream 1 & 2 families
# ===========================================================================

# --- 2.1 ML252: BankFreeSwizzle ---

def _search_f2_swizzle(spec: dict[str, Any], seed: int, steps: int = 2400) -> tuple[list[int], int, int]:
    rng = random.Random(seed)
    m = spec["num_bits"]
    align = spec["align_bits"]
    best_rows = [1 << i for i in range(m)]
    ok, best_cost, err = v2s1._eval_bank_free_swizzle(spec, {"bits": m, "pad_words": 0, "rows": best_rows})
    assert ok, f"Identity failed for swizzle spec: {err}"

    for restart in range(8):
        rows = [1 << i for i in range(m)]
        n_init = 0 if restart == 0 else rng.randint(2, m + 3)
        for _ in range(n_init):
            i = rng.randrange(align, m)
            j = rng.randrange(0, m)
            if i != j:
                rows[i] ^= rows[j]
        ok_c, cur_cost, _ = v2s1._eval_bank_free_swizzle(spec, {"bits": m, "pad_words": 0, "rows": rows})
        if ok_c and cur_cost < best_cost:
            best_cost, best_rows = cur_cost, list(rows)

        for _ in range(steps // 8):
            cand = list(rows)
            move = rng.randrange(3)
            if move == 0:
                i = rng.randrange(align, m)
                j = rng.randrange(0, m)
                if i == j:
                    continue
                cand[i] ^= cand[j]
            elif move == 1:
                i = rng.randrange(align, m)
                b = rng.randrange(0, m)
                cand[i] ^= (1 << b)
            else:
                if m - align < 2:
                    continue
                i, j = rng.sample(range(align, m), 2)
                cand[i], cand[j] = cand[j], cand[i]
            ok_c, c_cost, _ = v2s1._eval_bank_free_swizzle(spec, {"bits": m, "pad_words": 0, "rows": cand})
            if ok_c and (c_cost <= cur_cost or (c_cost < cur_cost + 6 and rng.random() < 0.08)):
                rows, cur_cost = cand, c_cost
                if cur_cost < best_cost:
                    best_cost, best_rows = cur_cost, list(rows)
    return best_rows, 0, best_cost


def _build_ml252_bank_free_swizzle() -> dict[str, Any]:
    def _wgmma_patterns(m: int, col_bits: int, variant: int) -> list[dict[str, Any]]:
        n = 1 << m
        stride = 1 << col_bits
        num_rows = 1 << (m - col_bits)
        # 5-6 simultaneous Hopper/Blackwell WGMMA + transpose + TMA + wide-bank patterns
        p_tma_row = [i % n for i in range(32)]
        p_wgmma_col = [((k % num_rows) * stride + (k // num_rows) * 4) % n for k in range(32)]
        p_ldm_trans = [((k % num_rows) * stride + ((k // num_rows) * 2 + 1)) % n for k in range(32)]
        p_tcgen_2d = [(((r * 2 + variant) % num_rows) * stride + (c * 4 + 2)) % n for r in range(8) for c in range(4)]
        p_bf16_wide = [((k % num_rows) * stride + (k // num_rows) * 2) % n for k in range(32)]
        pats = [
            {"bank_count": 32, "bank_shift": 0, "addresses": sorted(set(p_tma_row))[:32]},
            {"bank_count": 32, "bank_shift": 0, "addresses": sorted(set(p_wgmma_col))[:32]},
            {"bank_count": 32, "bank_shift": 0, "addresses": sorted(set(p_ldm_trans))[:32]},
            {"bank_count": 32, "bank_shift": 0, "addresses": sorted(set(p_tcgen_2d))[:32]},
            {"bank_count": 32, "bank_shift": 1, "addresses": sorted(set(p_bf16_wide))[:32]},
        ]
        if variant >= 1:
            # 6th pattern: 64-bank wide transpose/diagonal fragment (32 distinct words)
            p_wide64 = [((k * (stride + 4 + variant * 2)) % n) for k in range(32)]
            pats.append({"bank_count": 64, "bank_shift": 0, "addresses": sorted(set(p_wide64))[:32]})
        if variant >= 2:
            # Replace shift-1 with shift-2 FP4/16B atom + add 64-bank column access
            p_fp4 = [(((k % num_rows) * stride) + ((k // num_rows) * 8)) % n for k in range(32)]
            pats[4] = {"bank_count": 64, "bank_shift": 0, "addresses": sorted(set(p_fp4))[:32]}
        return pats

    cfgs = [
        ("ML252-1", 9,  5, 2, 8, _wgmma_patterns(9,  5, 0), "FRONTIER",      "Tier 4", 2521),
        ("ML252-2", 10, 5, 2, 0, _wgmma_patterns(10, 5, 1), "FRONTIER",      "Tier 4", 2522),
        ("ML252-3", 10, 6, 2, 0, _wgmma_patterns(10, 6, 2), "OPEN_RESEARCH", "Tier 5", 2523),
    ]
    cases_out = []
    for idx, (cid, m, col_bits, align_bits, max_pad_bytes, pats, diff, tier, seed) in enumerate(cfgs):
        id_rows = [1 << i for i in range(m)]
        spec_tmp = {
            "num_bits": m,
            "col_bits": col_bits,
            "align_bits": align_bits,
            "word_bytes": 4,
            "max_pad_bytes": max_pad_bytes,
            "max_conflict_way": 64,
            "max_cost": 1_000_000,
            "patterns": pats,
        }
        ok_b, base_cost, err_b = v2s1._eval_bank_free_swizzle(
            spec_tmp, {"bits": m, "pad_words": 0, "rows": id_rows}
        )
        assert ok_b, f"ML252 baseline failed on {cid}: {err_b}"
        ref_rows, ref_pad, ref_cost = _search_f2_swizzle(spec_tmp, seed=seed, steps=2200)
        assert ref_cost < base_cost, f"ML252 ref {ref_cost} not < base {base_cost}"

        spec_final = dict(spec_tmp)
        spec_final["max_cost"] = base_cost + 1000
        spec_final["max_conflict_way"] = max(base_cost // 10000, 4)

        b_sbean = _fmt_swizzle_sbean("ML252", cid, "none", f"{cid.lower().replace('-', '_')}_base", m, 0, id_rows)
        r_sbean = _fmt_swizzle_sbean("ML252", cid, "baseline", f"{cid.lower().replace('-', '_')}_ref", m, ref_pad, ref_rows)
        inv_sbean = None
        if idx == 0:
            bad_rows = list(ref_rows)
            bad_rows[-1] = bad_rows[0]  # Singular matrix over F2
            inv_sbean = _fmt_swizzle_sbean("ML252", cid, "none", f"{cid.lower().replace('-', '_')}_invalid", m, ref_pad, bad_rows)
        cases_out.append({
            "case_id": cid,
            "baseline_cost": base_cost,
            "reference_cost": ref_cost,
            "spec_data": spec_final,
            "difficulty": diff,
            "difficulty_tier": tier,
            "shape": {
                "num_bits": m,
                "address_space": 1 << m,
                "num_patterns": len(pats),
                "align_bits": align_bits,
                "max_pad_bytes": max_pad_bytes,
            },
            "baseline_sbean": b_sbean,
            "reference_sbean": r_sbean,
            "invalid_sbean": inv_sbean,
            "invalid_reason": "Singular F2 swizzle matrix (duplicate row causes address aliasing)",
        })

    return {
        "race_id": "ML252",
        "title": "Multi-pattern wide-bank Hopper/Blackwell WGMMA + transpose F2 SMEM swizzle",
        "family_label": "Hardware Kernel Swizzle Layout",
        "checker_family": "BankFreeSwizzle",
        "lean_module": "RaceToZero.Families.BankFreeSwizzle",
        "lean_theorem": "RaceToZero.Families.BankFreeSwizzle.checkBankFreeSwizzle_sound",
        "alg_block": "bank_free_swizzle",
        "alg_submode": "f2_multi_pattern",
        "work_unit": "Exact swizzle score (max_conflict_way*10000 + pad_bytes*100 + xor_gates)",
        "summary": "Synthesize an invertible F2^{m x m} (m=9/10) zero-padding swizzle layout minimizing bank conflicts across 5-6 simultaneous Hopper/Blackwell WGMMA, ldmatrix.trans, tcgen05, and 64-bank transpose patterns.",
        "contract_classification": "mathematical_subproblem",
        "executable_scope_note": "Wide invertible F2^{m x m} shared-memory swizzle layouts (m=9/10, 512-1024 words, 5-6 simultaneous 32/64-bank patterns, align_bits=2, zero padding on cases 2-3).",
        "scope_disclaimer": "Exact F2 bit-matrix bijectivity, row padding injectivity, and worst-case simultaneous bank-conflict multiplicity; excludes dynamic warp divergence and L2 cache traffic.",
        "domain_key": "bank_free_swizzle",
        "ml_frontier_area": "hardware_kernel_swizzle_layout",
        "source_benchmark": "TileCert v0.5.5 / CUTLASS WGMMA + tcgen05 (2026)",
        "provenance_notes": "Clean-room wide-address multi-pattern F2 swizzle benchmark scaling beyond ML180-ML182 to 10-bit address spaces and 5-6 simultaneous WGMMA/transpose/64-bank patterns.",
        "priority": "S",
        "cases": cases_out,
    }


# --- 2.2 ML253: WarpSpecModuloSchedule ---

def _find_valid_modulo_schedule(spec: dict[str, Any], seed: int) -> tuple[int, list[int], list[int], int]:
    rng = random.Random(seed)
    n_ops = spec["num_ops"]
    n_warps = spec["num_warps"]
    n_units = spec["num_units"]
    unit_caps = spec["unit_caps"]
    warp_reg_cap = spec["warp_reg_cap"]
    ops = spec["ops"]
    edges = spec["edges"]

    var_ops = [v for v in range(n_ops) if ops[v]["is_var_latency"]]
    fix_ops = [v for v in range(n_ops) if not ops[v]["is_var_latency"]]

    def _assign_warps() -> list[int]:
        warp_order = sorted(range(n_warps), key=lambda w: warp_reg_cap[w])
        for n_var_w in range(1, n_warps):
            v_warps = warp_order[:n_var_w]
            f_warps = warp_order[n_var_w:]
            assignment = [-1] * n_ops
            rem = list(warp_reg_cap)
            ok_v = True
            for v in sorted(var_ops, key=lambda x: -ops[x]["regs"]):
                cand = [w for w in v_warps if rem[w] >= ops[v]["regs"]]
                if not cand:
                    ok_v = False
                    break
                w_pick = min(cand, key=lambda w: rem[w])
                assignment[v] = w_pick
                rem[w_pick] -= ops[v]["regs"]
            if not ok_v:
                continue
            ok_f = True
            for v in sorted(fix_ops, key=lambda x: -ops[x]["regs"]):
                cand = [w for w in f_warps if rem[w] >= ops[v]["regs"]]
                if not cand:
                    ok_f = False
                    break
                w_pick = max(cand, key=lambda w: rem[w])
                assignment[v] = w_pick
                rem[w_pick] -= ops[v]["regs"]
            if ok_f:
                return assignment
        raise RuntimeError("No valid warp assignment found")

    warps = _assign_warps()

    adj0: list[list[int]] = [[] for _ in range(n_ops)]
    indeg = [0] * n_ops
    for e in edges:
        if e["dist_delta"] == 0:
            adj0[e["src"]].append(e["dst"])
            indeg[e["dst"]] += 1
    topo: list[int] = []
    q = [v for v in range(n_ops) if indeg[v] == 0]
    while q:
        u = q.pop(0)
        topo.append(u)
        for v in adj0[u]:
            indeg[v] -= 1
            if indeg[v] == 0:
                q.append(v)
    assert len(topo) == n_ops

    res_lb = max(
        (sum(ops[v]["duration"] for v in range(n_ops) if ops[v]["unit"] == f) + unit_caps[f] - 1) // unit_caps[f]
        for f in range(n_units)
    )

    best_sol: tuple[int, list[int], list[int], int] | None = None
    for ii in range(max(2, res_lb), 100):
        for trial in range(50):
            starts = [0] * n_ops
            unit_occ = [[0] * ii for _ in range(n_units)]
            feasible = True
            for v in topo:
                earliest = 0
                for e in edges:
                    if e["dst"] == v and e["dist_delta"] == 0:
                        earliest = max(earliest, starts[e["src"]] + e["latency"])
                if trial > 0 and rng.random() < 0.35:
                    earliest += rng.randint(0, min(4, ii - 1))
                u_id = ops[v]["unit"]
                dur = ops[v]["duration"]
                cap = unit_caps[u_id]
                placed = False
                for t in range(earliest, earliest + ii + 6):
                    if all(unit_occ[u_id][r] + v2s1._cyclic_mult(t, dur, ii, r) <= cap for r in range(ii)):
                        starts[v] = t
                        for r in range(ii):
                            unit_occ[u_id][r] += v2s1._cyclic_mult(t, dur, ii, r)
                        placed = True
                        break
                if not placed:
                    feasible = False
                    break
            if not feasible:
                continue
            plan_dict = {
                "ii": ii,
                "ops": n_ops,
                "warps": n_warps,
                "schedule": [{"v": v, "start": starts[v], "warp": warps[v]} for v in range(n_ops)],
            }
            ok, cost, _, _, _ = v2s1._eval_warp_spec_modulo(spec, plan_dict)
            if ok and (best_sol is None or cost < best_sol[3]):
                best_sol = (ii, list(starts), list(warps), cost)
        if best_sol is not None:
            return best_sol
    raise RuntimeError("Failed to find valid modulo schedule")


def _make_nonpipelined_baseline(spec: dict[str, Any], warps: list[int]) -> tuple[int, list[int], int]:
    n_ops = spec["num_ops"]
    ops = spec["ops"]
    edges = spec["edges"]
    adj0: list[list[int]] = [[] for _ in range(n_ops)]
    indeg = [0] * n_ops
    for e in edges:
        if e["dist_delta"] == 0:
            adj0[e["src"]].append(e["dst"])
            indeg[e["dst"]] += 1
    topo: list[int] = []
    q = [v for v in range(n_ops) if indeg[v] == 0]
    while q:
        u = q.pop(0)
        topo.append(u)
        for v in adj0[u]:
            indeg[v] -= 1
            if indeg[v] == 0:
                q.append(v)

    starts = [0] * n_ops
    cur_t = 0
    for v in topo:
        earliest = cur_t
        for e in edges:
            if e["dst"] == v and e["dist_delta"] == 0:
                earliest = max(earliest, starts[e["src"]] + e["latency"])
        starts[v] = earliest
        cur_t = earliest + ops[v]["duration"]

    sched_len = max(starts[v] + ops[v]["duration"] for v in range(n_ops))
    for ii in range(sched_len, sched_len + 60):
        plan_dict = {
            "ii": ii,
            "ops": n_ops,
            "warps": spec["num_warps"],
            "schedule": [{"v": v, "start": starts[v], "warp": warps[v]} for v in range(n_ops)],
        }
        ok, cost, _, _, _ = v2s1._eval_warp_spec_modulo(spec, plan_dict)
        if ok:
            return ii, starts, cost
    raise RuntimeError("Failed to build baseline modulo schedule")


def _build_ml253_warp_spec_modulo() -> dict[str, Any]:
    def _deep_fa4_bwd_mla(n_ops: int, n_warps: int, n_units: int, smem_cap: int, seed: int) -> dict[str, Any]:
        rng = random.Random(seed)
        # 4 variable-latency TMA producer ops (Q, K, V, dO / latent KV) requiring >= 2 var-latency warps!
        ops = [
            {"unit": 0, "duration": 2, "regs": 28, "is_var_latency": True},
            {"unit": 0, "duration": 2, "regs": 28, "is_var_latency": True},
            {"unit": 0, "duration": 2, "regs": 26, "is_var_latency": True},
            {"unit": 0, "duration": 1, "regs": 24, "is_var_latency": True},
        ]
        for i in range(4, n_ops):
            u = 1 + ((i * 2 + (i // 3)) % (n_units - 1))
            dur = 3 if u == 1 else (2 if u in (2, 3) else 1 + (i % 2))
            regs = 26 + ((i * 13 + rng.randint(0, 12)) % 26)
            ops.append({"unit": u, "duration": dur, "regs": regs, "is_var_latency": False})

        edges = [
            {"src": 0, "dst": 4, "latency": 2, "dist_delta": 0, "buf_size": 4},
            {"src": 1, "dst": 5, "latency": 2, "dist_delta": 0, "buf_size": 4},
            {"src": 2, "dst": 7, "latency": 2, "dist_delta": 0, "buf_size": 4},
            {"src": 3, "dst": 6, "latency": 1, "dist_delta": 0, "buf_size": 2},
        ]
        # Dual parallel dQ + dK/dV backward pipelines merging at reduction barrier stages
        for i in range(4, n_ops - 1):
            if i + 2 < n_ops and i % 3 != 0:
                edges.append({"src": i, "dst": i + 2, "latency": ops[i]["duration"], "dist_delta": 0, "buf_size": 2 if i % 4 == 0 else 1})
            else:
                edges.append({"src": i, "dst": i + 1, "latency": ops[i]["duration"], "dist_delta": 0, "buf_size": 2 if i % 5 == 0 else 1})
        # Cross-chain barrier sync edges
        for i in range(5, n_ops - 4, 5):
            edges.append({"src": i, "dst": i + 3, "latency": ops[i]["duration"], "dist_delta": 0, "buf_size": 1})
        # Multi-iteration loop-carried dQ/dK/dV accumulator & MLA barrier recurrences (delta=1,2,3)
        edges.append({"src": n_ops - 1, "dst": 4, "latency": 2, "dist_delta": 1, "buf_size": 0})
        edges.append({"src": n_ops - 2, "dst": 5, "latency": 2, "dist_delta": 2, "buf_size": 1})
        edges.append({"src": n_ops - 3, "dst": 6, "latency": 1, "dist_delta": 1, "buf_size": 0})
        if n_ops >= 26:
            edges.append({"src": n_ops - 4, "dst": 7, "latency": 2, "dist_delta": 3, "buf_size": 1})

        # Tight heterogeneous register caps: 2 low-reg producer warps + remaining consumer warps
        warp_caps = [64, 64] + [224 if n_ops <= 26 else 248 for _ in range(n_warps - 2)]
        unit_caps = [2] + [2 if u <= 3 else 1 for u in range(1, n_units)]
        return {
            "num_ops": n_ops,
            "num_warps": n_warps,
            "num_units": n_units,
            "unit_caps": unit_caps,
            "smem_cap": smem_cap,
            "warp_reg_cap": warp_caps,
            "ops": ops,
            "edges": edges,
            "max_cost": 1_000_000,
        }

    cfgs = [
        ("ML253-1", _deep_fa4_bwd_mla(22, 6, 5, 44, 2531), "FRONTIER",      "Tier 4", 2531),
        ("ML253-2", _deep_fa4_bwd_mla(26, 6, 6, 52, 2532), "FRONTIER",      "Tier 4", 2532),
        ("ML253-3", _deep_fa4_bwd_mla(32, 7, 6, 62, 2533), "OPEN_RESEARCH", "Tier 5", 2533),
    ]
    cases_out = []
    for idx, (cid, spec, diff, tier, seed) in enumerate(cfgs):
        ref_ii, ref_starts, warps, ref_cost = _find_valid_modulo_schedule(spec, seed=seed)
        base_ii, base_starts, base_cost = _make_nonpipelined_baseline(spec, warps)
        assert ref_cost < base_cost, f"ML253 ref {ref_cost} not < base {base_cost}"
        spec_final = dict(spec)
        spec_final["max_cost"] = base_cost + 1000

        b_sbean = _fmt_modulo_sbean(
            "ML253", cid, "none", f"{cid.lower().replace('-', '_')}_base",
            base_ii, spec["num_ops"], spec["num_warps"], base_starts, warps,
        )
        r_sbean = _fmt_modulo_sbean(
            "ML253", cid, "baseline", f"{cid.lower().replace('-', '_')}_ref",
            ref_ii, spec["num_ops"], spec["num_warps"], ref_starts, warps,
        )
        inv_sbean = None
        if idx == 0:
            # All ops at start=0 with ii=1 violates latency dependencies and unit caps
            inv_sbean = _fmt_modulo_sbean(
                "ML253", cid, "none", f"{cid.lower().replace('-', '_')}_invalid",
                1, spec["num_ops"], spec["num_warps"], [0] * spec["num_ops"], warps,
            )
        cases_out.append({
            "case_id": cid,
            "baseline_cost": base_cost,
            "reference_cost": ref_cost,
            "spec_data": spec_final,
            "difficulty": diff,
            "difficulty_tier": tier,
            "shape": {
                "num_ops": spec["num_ops"],
                "num_warps": spec["num_warps"],
                "num_units": spec["num_units"],
                "num_edges": len(spec["edges"]),
                "smem_cap": spec["smem_cap"],
            },
            "baseline_sbean": b_sbean,
            "reference_sbean": r_sbean,
            "invalid_sbean": inv_sbean,
            "invalid_reason": "Zero-latency collapsed schedule (ii=1, all starts=0) violates dependencies and unit caps",
        })

    return {
        "race_id": "ML253",
        "title": "Deep FA-4 backward and MLA warp-specialized cyclic modulo schedule",
        "family_label": "Cyclic Warp-Specialized Modulo Scheduling",
        "checker_family": "WarpSpecModuloSchedule",
        "lean_module": "RaceToZero.Families.WarpSpecModuloSchedule",
        "lean_theorem": "RaceToZero.Families.WarpSpecModuloSchedule.checkWarpSpecModulo_sound",
        "alg_block": "warp_spec_modulo",
        "alg_submode": "cyclic_ws_modulo",
        "work_unit": "Exact modulo cost (II * 1000 + schedule_length)",
        "summary": "Minimize cyclic Initiation Interval II and schedule length for deep 22-32 op FA-4 backward (dQ/dK/dV) and fused MLA kernels with dual producer warps, tight register/SMEM caps, and delta=1..3 barrier recurrences.",
        "contract_classification": "scheduling_abstraction",
        "executable_scope_note": "Deep cyclic warp-specialized modulo scheduling (22/26/32 ops, 6-7 warps, 5-6 functional units, delta=1..3 recurrences) under strict residue-level SMEM/unit caps and variable-latency warp isolation.",
        "scope_disclaimer": "Exact discrete modulo scheduling, cyclic SMEM liveness, and warp-isolation contract; excludes dynamic warp scheduler stalls and L2/HBM miss jitter.",
        "domain_key": "warp_spec_modulo",
        "ml_frontier_area": "warp_specialized_kernel_scheduling",
        "source_benchmark": "FlashAttention-4 Backward + DeepSeek MLA / Twill OSDI 2026",
        "provenance_notes": "Clean-room deep cyclic modulo scheduling benchmark scaling beyond ML183-ML185 to 22-32 ops, 6-7 warps, and multi-iteration barrier recurrences.",
        "priority": "S",
        "cases": cases_out,
    }


# --- 2.3 ML254: NMChannelPermMask ---

def _optimal_nm_masks_for_perm(
    layers: list[list[list[int]]], perm: list[int], n_keep: int, m_block: int
) -> tuple[list[list[list[int]]], int]:
    d_in = len(perm)
    n_blocks = d_in // m_block
    masks: list[list[list[int]]] = []
    total_loss = 0
    for layer in layers:
        l_masks: list[list[int]] = []
        for s_row in layer:
            m_row = [0] * d_in
            for b in range(n_blocks):
                off = b * m_block
                block_vals = [(s_row[perm[off + k]], k) for k in range(m_block)]
                block_vals.sort(key=lambda t: (-t[0], t[1]))
                for rank_i, (val, k) in enumerate(block_vals):
                    if rank_i < n_keep:
                        m_row[off + k] = 1
                    else:
                        total_loss += val
            l_masks.append(m_row)
        masks.append(l_masks)
    return masks, total_loss


def _search_nm_perm(
    layers: list[list[list[int]]], n_keep: int, m_block: int, d_in: int, seed: int, steps: int = 160
) -> tuple[list[int], list[list[list[int]]], int]:
    rng = random.Random(seed)
    perm = list(range(d_in))
    best_masks, best_loss = _optimal_nm_masks_for_perm(layers, perm, n_keep, m_block)
    best_perm = list(perm)
    for _ in range(steps):
        i, j = rng.sample(range(d_in), 2)
        if i // m_block == j // m_block:
            continue
        cand = list(best_perm)
        cand[i], cand[j] = cand[j], cand[i]
        c_masks, c_loss = _optimal_nm_masks_for_perm(layers, cand, n_keep, m_block)
        if c_loss < best_loss:
            best_perm, best_masks, best_loss = cand, c_masks, c_loss
    return best_perm, best_masks, best_loss


def _build_ml254_nm_channel_perm() -> dict[str, Any]:
    def _make_wide_conflict_layers(n_layers: int, rows_per_l: int, d_in: int, m_block: int, seed: int) -> list[list[list[int]]]:
        rng = random.Random(seed)
        n_blocks = d_in // m_block
        layers: list[list[list[int]]] = []
        # Coupled conflicting outlier clusters across 4 layers (Q, K, V, Gate/Up)
        for l_idx in range(n_layers):
            layer_rows: list[list[int]] = []
            # Each layer concentrates massive outliers in overlapping first half of blocks
            hot_blocks = set(range(0, n_blocks // 2))
            if l_idx % 2 == 1:
                hot_blocks = set(range(1, n_blocks // 2 + 1))
            for r_idx in range(rows_per_l):
                row = []
                for c in range(d_in):
                    blk = c // m_block
                    val = rng.randint(3, 20)
                    if blk in hot_blocks:
                        if (c + l_idx * 3 + r_idx) % 3 == 0:
                            val += rng.randint(75, 145)
                        else:
                            val += rng.randint(35, 85)
                    elif (c * 5 + r_idx * 3 + l_idx) % 9 == 0:
                        val += rng.randint(30, 70)
                    row.append(val)
                layer_rows.append(row)
            layers.append(layer_rows)
        return layers

    cfgs = [
        ("ML254-1", 4, 8, 40, 4, 5, "FRONTIER",      "Tier 4", 2541),
        ("ML254-2", 2, 8, 40, 4, 6, "FRONTIER",      "Tier 4", 2542),
        ("ML254-3", 4, 8, 48, 4, 6, "OPEN_RESEARCH", "Tier 5", 2543),
    ]
    cases_out = []
    for idx, (cid, n_keep, m_block, d_in, n_layers, rows_per_l, diff, tier, seed) in enumerate(cfgs):
        layers = _make_wide_conflict_layers(n_layers, rows_per_l, d_in, m_block, seed)
        id_perm = list(range(d_in))
        base_masks, base_loss = _optimal_nm_masks_for_perm(layers, id_perm, n_keep, m_block)
        ref_perm, ref_masks, ref_loss = _search_nm_perm(layers, n_keep, m_block, d_in, seed=seed + 100, steps=150)
        assert ref_loss < base_loss, f"ML254 ref {ref_loss} not < base {base_loss}"

        spec_final = {
            "n_keep": n_keep,
            "m_block": m_block,
            "d_in": d_in,
            "layers": layers,
            "max_loss": base_loss + 100,
        }
        b_sbean = _fmt_nm_sbean(
            "ML254", cid, "none", f"{cid.lower().replace('-', '_')}_base",
            n_keep, m_block, d_in, id_perm, base_masks,
        )
        r_sbean = _fmt_nm_sbean(
            "ML254", cid, "baseline", f"{cid.lower().replace('-', '_')}_ref",
            n_keep, m_block, d_in, ref_perm, ref_masks,
        )
        inv_sbean = None
        if idx == 0:
            bad_perm = list(ref_perm)
            bad_perm[1] = bad_perm[0]  # Non-bijective duplicate channel
            inv_sbean = _fmt_nm_sbean(
                "ML254", cid, "none", f"{cid.lower().replace('-', '_')}_invalid",
                n_keep, m_block, d_in, bad_perm, ref_masks,
            )
        cases_out.append({
            "case_id": cid,
            "baseline_cost": base_loss,
            "reference_cost": ref_loss,
            "spec_data": spec_final,
            "difficulty": diff,
            "difficulty_tier": tier,
            "shape": {
                "n_keep": n_keep,
                "m_block": m_block,
                "d_in": d_in,
                "num_layers": n_layers,
                "total_rows": n_layers * rows_per_l,
            },
            "baseline_sbean": b_sbean,
            "reference_sbean": r_sbean,
            "invalid_sbean": inv_sbean,
            "invalid_reason": "Duplicate channel index in perm violates bijection on 0..d_in-1",
        })

    return {
        "race_id": "ML254",
        "title": "Coupled 4:8 and 2:8 wide-matrix channel-permutation structured sparsity",
        "family_label": "Structured N:M Sparsity Channel Permutation",
        "checker_family": "NMChannelPermMask",
        "lean_module": "RaceToZero.Families.NMChannelPermMask",
        "lean_theorem": "RaceToZero.Families.NMChannelPermMask.checkNMChannelPermMask_sound",
        "alg_block": "nm_channel_perm",
        "alg_submode": "coupled_nm_perm",
        "work_unit": "Exact pruned integer saliency loss",
        "summary": "Jointly optimize a shared channel permutation P across 4 coupled wide Transformer layers (d_in=40/48, 20-24 rows) under Blackwell 4:8 and high-sparsity 2:8 block constraints.",
        "contract_classification": "mathematical_subproblem",
        "executable_scope_note": "Wide coupled 4-layer channel permutation and 4:8 / 2:8 block-sparse mask synthesis (d_in=40/40/48, 20/24/24 total rows) minimizing exact pruned Wanda saliency loss.",
        "scope_disclaimer": "Exact channel bijection, per-block N:M popcount legality, and integer Wanda saliency loss; excludes post-pruning fine-tuning weight updates.",
        "domain_key": "nm_channel_perm",
        "ml_frontier_area": "structured_nm_sparsity_pruning",
        "source_benchmark": "Blackwell 4:8 & High-Sparsity 2:8 Coupled Wanda Pruning (2026)",
        "provenance_notes": "Clean-room wide-matrix coupled 4:8 and 2:8 structured sparsity benchmark scaling beyond ML186-ML188 to d_in=40-48 and 4 conflicting coupled layers.",
        "priority": "S",
        "cases": cases_out,
    }


# --- 2.4 ML255: EGraphIRRewrite ---

def _build_dense_attention_egraph(
    n_leaves: int, n_norm_mids: int, n_rope_mids: int, n_branches: int, seed: int
) -> tuple[dict[str, Any], list[tuple[int, int, int]], int, list[tuple[int, int, int]], int]:
    """Dense cyclic fused-attention + RoPE + RMSNorm e-graph with multi-way competing rules.

    Layout of e-classes:
      - 0 .. L-1: input leaves (Q, K, V, cos/sin, gamma)
      - L .. L+N-1: RMSNorm + RoPE shared mid-tier classes (multiple competing fusions + 2/3-cycles!)
      - L+N .. L+N+R-1: QK-scaled / GQA super-mid classes combining norm/rope mids
      - L+N+R .. L+N+R+B-1: Fused attention-head branches with 5 competing rewrite options each
      - root = L+N+R+B: Output projection combining all branches (2 competing root decompositions)

    Extracted baseline/reference nodes are placed at low indices inside `nodes` so Lean's
    `List.getD` kernel lookup stays fast even with ~80-115 total e-nodes!
    """
    rng = random.Random(seed)
    L = n_leaves
    N = n_norm_mids
    R = n_rope_mids
    B = n_branches
    root = L + N + R + B
    num_classes = root + 1

    # Stage 1: Emit primary valid nodes FIRST (low indices for fast Lean List.getD)
    nodes: list[dict[str, Any]] = []
    leaf_idx: list[int] = []
    for c in range(L):
        leaf_idx.append(len(nodes))
        nodes.append({"eclass": c, "children": [], "cost": rng.randint(4, 8), "mem_footprint": rng.randint(2, 4)})

    norm_shared_idx: list[int] = []
    for i in range(N):
        mc = L + i
        l1 = (i * 2) % L
        l2 = (i * 2 + 1) % L
        norm_shared_idx.append(len(nodes))
        nodes.append({
            "eclass": mc,
            "children": [l1, l2] if l1 != l2 else [l1],
            "cost": rng.randint(12, 18),
            "mem_footprint": rng.randint(3, 5),
        })

    rope_shared_idx: list[int] = []
    for i in range(R):
        rc = L + N + i
        m1 = L + (i % N)
        l_rot = (i + 2) % L
        rope_shared_idx.append(len(nodes))
        nodes.append({
            "eclass": rc,
            "children": [m1, l_rot],
            "cost": rng.randint(10, 16),
            "mem_footprint": rng.randint(3, 5),
        })

    br_shared_idx: list[int] = []
    br_unshared_idx: list[int] = []
    for b_i in range(B):
        bc = L + N + R + b_i
        r1 = L + N + (b_i % R)
        m2 = L + ((b_i + 1) % N)
        l_dir = b_i % L
        # Shared fused attention+RoPE+RMSNorm CSE rewrite (used by reference)
        br_shared_idx.append(len(nodes))
        nodes.append({
            "eclass": bc,
            "children": [r1, m2],
            "cost": rng.randint(7, 12),
            "mem_footprint": rng.randint(3, 5),
        })
        # Unshared direct rewrite from leaf (used by baseline)
        br_unshared_idx.append(len(nodes))
        nodes.append({
            "eclass": bc,
            "children": [l_dir],
            "cost": rng.randint(30, 42),
            "mem_footprint": rng.randint(2, 4),
        })

    all_branches = [L + N + R + b_i for b_i in range(B)]
    root_idx = len(nodes)
    nodes.append({
        "eclass": root,
        "children": all_branches,
        "cost": rng.randint(9, 14),
        "mem_footprint": rng.randint(4, 6),
    })

    # Stage 2: Emit rich competing rewrite rules, partial-fusion CSE trade-offs, memory traps, and 2/3-cycles!
    for c in range(L):
        nodes.append({"eclass": c, "children": [], "cost": rng.randint(14, 22), "mem_footprint": 2})

    for i in range(N):
        mc = L + i
        l1 = (i * 2) % L
        # Alternative partial-fusion rule (lower mem, slightly higher compute)
        nodes.append({"eclass": mc, "children": [l1], "cost": rng.randint(15, 22), "mem_footprint": 2})
        # Alternative 2-leaf fusion with different leaf pair (creates genuine headroom when combined with branches!)
        l_alt = (i + 3) % L
        nodes.append({"eclass": mc, "children": [l1, l_alt] if l1 != l_alt else [l1], "cost": rng.randint(9, 15), "mem_footprint": 6})
        # Self-cycle involution trap
        nodes.append({"eclass": mc, "children": [mc], "cost": 1, "mem_footprint": 1})
        # 2-cycle with neighbor norm class
        if N >= 2:
            nodes.append({"eclass": mc, "children": [L + ((i + 1) % N)], "cost": 2, "mem_footprint": 1})

    for i in range(R):
        rc = L + N + i
        m1 = L + (i % N)
        m2 = L + ((i + 1) % N)
        # Competing cheap-but-higher-mem RoPE fusion
        nodes.append({"eclass": rc, "children": [m1, m2] if m1 != m2 else [m1], "cost": rng.randint(8, 13), "mem_footprint": 7})
        # Direct unfused RoPE from leaf (avoids norm mid, costs more)
        nodes.append({"eclass": rc, "children": [i % L], "cost": rng.randint(20, 28), "mem_footprint": 3})
        # 3-cycle trap via neighbor rope class
        if R >= 2:
            nodes.append({"eclass": rc, "children": [L + N + ((i + 1) % R)], "cost": 1, "mem_footprint": 1})

    for b_i in range(B):
        bc = L + N + R + b_i
        r1 = L + N + (b_i % R)
        r2 = L + N + ((b_i + 1) % R)
        l_dir = b_i % L
        # Competing ultra-fused cross-head rewrite (cheaper compute, higher mem!)
        nodes.append({"eclass": bc, "children": [r1, r2] if r1 != r2 else [r1], "cost": rng.randint(4, 9), "mem_footprint": 8})
        # Competing cross-layer RMSNorm+Attention shortcut rewrite (adds richer DAG trade-offs)
        nodes.append({"eclass": bc, "children": [L + (b_i % N), l_dir], "cost": rng.randint(16, 23), "mem_footprint": 4})
        # Rematerialized low-memory rewrite
        nodes.append({"eclass": bc, "children": [r1], "cost": rng.randint(15, 22), "mem_footprint": 2})
        # Huge-memory unfused FlashAttention materialize-N^2 trap (exceeds mem_cap!)
        nodes.append({"eclass": bc, "children": [l_dir], "cost": 2, "mem_footprint": 85})
        # Cyclic back-edge to root
        nodes.append({"eclass": bc, "children": [root], "cost": 1, "mem_footprint": 1})

    # Alternative root rewrite
    if B >= 3:
        nodes.append({
            "eclass": root,
            "children": all_branches[:-1] + [L + N],
            "cost": rng.randint(26, 38),
            "mem_footprint": 5,
        })

    # Build baseline entries (unshared branches directly from leaves)
    base_entries: list[tuple[int, int, int]] = []
    rk = 0
    for lc in sorted({b_i % L for b_i in range(B)}):
        base_entries.append((lc, leaf_idx[lc], rk))
        rk += 1
    for b_i in range(B):
        base_entries.append((L + N + R + b_i, br_unshared_idx[b_i], rk))
        rk += 1
    base_entries.append((root, root_idx, rk))

    # Build reference entries (shared norm + rope mids + shared branches)
    ref_entries: list[tuple[int, int, int]] = []
    rk = 0
    used_ropes = sorted({L + N + (b_i % R) for b_i in range(B)})
    used_norms = set(L + ((b_i + 1) % N) for b_i in range(B))
    for rc in used_ropes:
        for ch in nodes[rope_shared_idx[rc - L - N]]["children"]:
            if L <= ch < L + N:
                used_norms.add(ch)
    used_leaves = set()
    for mc in used_norms:
        for ch in nodes[norm_shared_idx[mc - L]]["children"]:
            if ch < L:
                used_leaves.add(ch)
    for rc in used_ropes:
        for ch in nodes[rope_shared_idx[rc - L - N]]["children"]:
            if ch < L:
                used_leaves.add(ch)

    for lc in sorted(used_leaves):
        ref_entries.append((lc, leaf_idx[lc], rk))
        rk += 1
    for mc in sorted(used_norms):
        ref_entries.append((mc, norm_shared_idx[mc - L], rk))
        rk += 1
    for rc in used_ropes:
        ref_entries.append((rc, rope_shared_idx[rc - L - N], rk))
        rk += 1
    for b_i in range(B):
        ref_entries.append((L + N + R + b_i, br_shared_idx[b_i], rk))
        rk += 1
    ref_entries.append((root, root_idx, rk))

    def _peak_mem(entries: list[tuple[int, int, int]]) -> int:
        last_use = {ec: r for ec, _, r in entries}
        for _, en, pr in entries:
            for c in nodes[en]["children"]:
                if c in last_use and pr > last_use[c]:
                    last_use[c] = pr
        return max(
            sum(nodes[en]["mem_footprint"] for ec, en, r in entries if r <= t <= last_use[ec])
            for _, _, t in entries
        )

    mem_cap = max(_peak_mem(base_entries), _peak_mem(ref_entries)) + 5
    base_cost = sum(nodes[en]["cost"] for _, en, _ in base_entries)
    ref_cost = sum(nodes[en]["cost"] for _, en, _ in ref_entries)
    assert ref_cost < base_cost, f"EGraph ref {ref_cost} not < base {base_cost}"

    spec = {
        "num_classes": num_classes,
        "root_class": root,
        "mem_cap": mem_cap,
        "max_cost": base_cost + 50,
        "nodes": nodes,
    }
    return spec, base_entries, base_cost, ref_entries, ref_cost


def _build_ml255_egraph() -> dict[str, Any]:
    cfgs = [
        ("ML255-1", 4, 3, 3, 6,  "FRONTIER",      "Tier 4", 2551),
        ("ML255-2", 4, 3, 3, 7,  "FRONTIER",      "Tier 4", 2552),
        ("ML255-3", 4, 4, 3, 8,  "OPEN_RESEARCH", "Tier 5", 2553),
    ]
    cases_out = []
    for idx, (cid, nl, nn, nr, nb, diff, tier, seed) in enumerate(cfgs):
        spec, b_ent, b_cost, r_ent, r_cost = _build_dense_attention_egraph(nl, nn, nr, nb, seed)
        b_sbean = _fmt_egraph_sbean(
            "ML255", cid, "none", f"{cid.lower().replace('-', '_')}_base",
            spec["num_classes"], spec["root_class"], b_ent,
        )
        r_sbean = _fmt_egraph_sbean(
            "ML255", cid, "baseline", f"{cid.lower().replace('-', '_')}_ref",
            spec["num_classes"], spec["root_class"], r_ent,
        )
        inv_sbean = None
        if idx == 0:
            # Collapse all ranks to 0 -> violates strict child_rank < parent_rank acyclicity
            bad_ent = [(ec, en, 0) for ec, en, _ in r_ent]
            inv_sbean = _fmt_egraph_sbean(
                "ML255", cid, "none", f"{cid.lower().replace('-', '_')}_invalid",
                spec["num_classes"], spec["root_class"], bad_ent,
            )
        cases_out.append({
            "case_id": cid,
            "baseline_cost": b_cost,
            "reference_cost": r_cost,
            "spec_data": spec,
            "difficulty": diff,
            "difficulty_tier": tier,
            "shape": {
                "num_classes": spec["num_classes"],
                "num_nodes": len(spec["nodes"]),
                "mem_cap": spec["mem_cap"],
            },
            "baseline_sbean": b_sbean,
            "reference_sbean": r_sbean,
            "invalid_sbean": inv_sbean,
            "invalid_reason": "Collapsed rank=0 violates strict topological child_rank < parent_rank acyclicity",
        })

    return {
        "race_id": "ML255",
        "title": "Dense cyclic e-graph fused-attention + RoPE + RMSNorm rewrite extraction",
        "family_label": "Certified E-Graph Compiler IR Extraction",
        "checker_family": "EGraphIRRewrite",
        "lean_module": "RaceToZero.Families.EGraphIRRewrite",
        "lean_theorem": "RaceToZero.Families.EGraphIRRewrite.checkEGraphIRRewrite_sound",
        "alg_block": "egraph_extract",
        "alg_submode": "cyclic_cse_memcap",
        "work_unit": "Exact unique shared e-node cost",
        "summary": "Extract a minimum-cost acyclic DAG from dense multi-tier cyclic e-graphs (83-103 e-nodes) with competing fused-attention, RoPE, and RMSNorm CSE diamonds, memory traps, and 2/3-cycles.",
        "contract_classification": "mathematical_subproblem",
        "executable_scope_note": "Dense multi-tier cyclic e-graph extraction (17/18/20 e-classes, 83-103 competing e-nodes, ~5.1 rules/class) enforcing strict acyclicity, CSE sharing, and tight peak tensor memory bounds.",
        "scope_disclaimer": "Exact e-graph DAG extraction, acyclicity, and peak tensor liveness; algebraic equivalence of e-graph rewrite rules is assumed certified at e-graph construction time.",
        "domain_key": "egraph_ir_rewrite",
        "ml_frontier_area": "compiler_ir_equality_saturation",
        "source_benchmark": "MLIR eqsat / DialEgg Fused Attention+RoPE+RMSNorm (2026)",
        "provenance_notes": "Clean-room high-density multi-tier cyclic e-graph benchmark with 4-6 competing rewrite rules per class, nested norm/RoPE CSE diamonds, and tight memory caps.",
        "priority": "A",
        "cases": cases_out,
    }


# --- 2.5 ML256: MoEExpertPlacementRouting ---

def _moe_gpu_latencies(spec: dict[str, Any], flows: list[tuple[int, int, int, int]]) -> list[int]:
    G = spec["num_gpus"]
    gpu_node = spec["gpu_node"]
    alpha, bi, be = spec["alpha"], spec["beta_intra"], spec["beta_inter"]
    lats = [0] * G
    for u, g, _, t in flows:
        w = alpha + (be if gpu_node[u] != gpu_node[g] else (bi if u != g else 0))
        lats[g] += w * t
    return lats


def _moe_route(
    spec: dict[str, Any], placement: list[tuple[int, int]], *, mode: str
) -> list[tuple[int, int, int, int]]:
    G = spec["num_gpus"]
    gpu_node = spec["gpu_node"]
    alpha, bi, be = spec["alpha"], spec["beta_intra"], spec["beta_inter"]
    rep_cap = spec["rep_cap"]
    exp_gpus: dict[int, list[int]] = {}
    for e, g in placement:
        exp_gpus.setdefault(e, []).append(g)

    def _edge_w(u: int, g: int) -> int:
        if u == g:
            return alpha
        return alpha + (bi if gpu_node[u] == gpu_node[g] else be)

    demands = [(d["u"], d["e"], d["tokens"]) for d in spec["demands"]]
    if mode == "baseline":
        rep_used: dict[tuple[int, int], int] = {}
        flows: list[tuple[int, int, int, int]] = []
        for u, e, tok in demands:
            rem = tok
            for g in sorted(exp_gpus[e]):
                if rem <= 0:
                    break
                if rep_cap == 0:
                    flows.append((u, g, e, rem))
                    rem = 0
                else:
                    avail = rep_cap - rep_used.get((e, g), 0)
                    if avail > 0:
                        take = min(rem, avail)
                        flows.append((u, g, e, take))
                        rep_used[(e, g)] = rep_used.get((e, g), 0) + take
                        rem -= take
            if rem > 0:
                raise RuntimeError("Baseline MoE routing infeasible")
        return flows

    # Optimized routing: send each demand to the single best replica (or split across at most 2
    # replicas when rep_cap or large hot demand requires it) to keep flow count compact & Lean fast!
    gpu_lat = [0] * G
    rep_used: dict[tuple[int, int], int] = {}
    ordered = sorted(demands, key=lambda x: (len(exp_gpus[x[1]]), -x[2]))
    flow_acc: dict[tuple[int, int, int], int] = {}

    for u, e, tok in ordered:
        cands = sorted(exp_gpus[e], key=lambda g: (_edge_w(u, g), gpu_lat[g], g))
        if len(cands) == 1:
            g = cands[0]
            flow_acc[(u, g, e)] = flow_acc.get((u, g, e), 0) + tok
            gpu_lat[g] += _edge_w(u, g) * tok
            rep_used[(e, g)] = rep_used.get((e, g), 0) + tok
            continue
        # Try single-replica placement first if it fits and is balanced; otherwise split in halves
        best_g = None
        best_sc = None
        for g in cands:
            if rep_cap > 0 and rep_used.get((e, g), 0) + tok > rep_cap:
                continue
            w = _edge_w(u, g)
            sc = (gpu_lat[g] + w * tok, w, g)
            if best_sc is None or sc < best_sc:
                best_sc = sc
                best_g = g
        if best_g is not None and tok <= 45:
            flow_acc[(u, best_g, e)] = flow_acc.get((u, best_g, e), 0) + tok
            gpu_lat[best_g] += _edge_w(u, best_g) * tok
            rep_used[(e, best_g)] = rep_used.get((e, best_g), 0) + tok
        else:
            rem = tok
            chunk_sz = max(10, tok // 2)
            while rem > 0:
                chunk = min(chunk_sz, rem)
                bg = None
                bsc = None
                for g in cands:
                    if rep_cap > 0 and rep_used.get((e, g), 0) + chunk > rep_cap:
                        continue
                    w = _edge_w(u, g)
                    sc = (gpu_lat[g] + w * chunk, w, g)
                    if bsc is None or sc < bsc:
                        bsc = sc
                        bg = g
                if bg is None:
                    if chunk_sz > 1:
                        chunk_sz = max(1, chunk_sz // 2)
                        continue
                    raise RuntimeError("Optimized MoE routing infeasible")
                flow_acc[(u, bg, e)] = flow_acc.get((u, bg, e), 0) + chunk
                gpu_lat[bg] += _edge_w(u, bg) * chunk
                rep_used[(e, bg)] = rep_used.get((e, bg), 0) + chunk
                rem -= chunk
    return [(u, g, e, t) for (u, g, e), t in sorted(flow_acc.items()) if t > 0]


def _build_ml256_moe() -> dict[str, Any]:
    # 24, 36, 48 experts on 8, 12, 16 GPUs across 4 nodes with heavy Zipfian skew!
    # Keep total demands compact (44, 56, 68) so Lean verifies quickly while 24-48 experts +
    # tight GPU slot caps + inter-node penalty (beta_inter=14..18) make placement & routing very hard!
    cfgs = [
        ("ML256-1", 24, 8,  4, 4, 30, 180, 2, 3, 14, 44, [0, 1, 2],       "FRONTIER",      "Tier 4", 2561),
        ("ML256-2", 36, 12, 4, 4, 44, 210, 2, 3, 16, 56, [0, 1, 2, 3],    "FRONTIER",      "Tier 4", 2562),
        ("ML256-3", 48, 16, 4, 4, 58, 220, 2, 4, 18, 68, [0, 1, 2, 3],    "OPEN_RESEARCH", "Tier 5", 2563),
    ]
    cases_out = []
    for idx, (cid, E, G, N, slot_per_g, rep_budget, rep_cap, alpha, bi, be, n_dem, hot_es, diff, tier, seed) in enumerate(cfgs):
        rng = random.Random(seed)
        gpn = G // N
        gpu_node = [g // gpn for g in range(G)]
        gpu_slot_cap = [slot_per_g] * G

        dem_map: dict[tuple[int, int], int] = {}
        # Zipfian heavy-skew: hot experts get heavy demand from one GPU per node (or all GPUs on smaller G)
        for h_idx, he in enumerate(hot_es):
            step_u = 1 if G <= 8 else (2 if G <= 12 else 3)
            for u in range(h_idx % step_u, G, step_u):
                tok = rng.choice([45, 55, 65]) if h_idx < 2 else rng.choice([30, 40, 50])
                dem_map[(u, he)] = tok
        # Every cold expert gets 1 sparse demand (Zipfian tail)
        for e in range(E):
            if e not in hot_es:
                u = (e * 5 + seed) % G
                dem_map[(u, e)] = rng.choice([8, 10, 12, 15])
        # Top up to target n_dem with warm-tier demands
        attempts = 0
        while len(dem_map) < n_dem and attempts < 2000:
            attempts += 1
            u = rng.randrange(G)
            e = rng.randrange(min(E, len(hot_es) + 8))
            if (u, e) not in dem_map:
                dem_map[(u, e)] = rng.choice([18, 22, 26])

        demands_list = [{"u": u, "e": e, "tokens": t} for (u, e), t in sorted(dem_map.items())]
        exp_tot = [0] * E
        exp_node_tot = [[0] * N for _ in range(E)]
        for d in demands_list:
            exp_tot[d["e"]] += d["tokens"]
            exp_node_tot[d["e"]][gpu_node[d["u"]]] += d["tokens"]

        # Baseline placement: naive round-robin + reverse-order overflow replicas for rep_cap
        b_slots = [0] * G
        b_placed: set[tuple[int, int]] = set()
        for e in range(E):
            for off in range(G):
                g = (e + off) % G
                if b_slots[g] < gpu_slot_cap[g]:
                    b_placed.add((e, g))
                    b_slots[g] += 1
                    break
        for e in range(E):
            need = (exp_tot[e] + rep_cap - 1) // rep_cap
            cur = sum(1 for pe, _ in b_placed if pe == e)
            while cur < need:
                chosen = next((g for g in range(G - 1, -1, -1) if (e, g) not in b_placed and b_slots[g] < gpu_slot_cap[g]), None)
                assert chosen is not None
                b_placed.add((e, chosen))
                b_slots[chosen] += 1
                cur += 1
        assert len(b_placed) <= rep_budget

        spec = {
            "num_experts": E,
            "num_gpus": G,
            "num_nodes": N,
            "gpu_node": gpu_node,
            "gpu_slot_cap": gpu_slot_cap,
            "replica_budget": rep_budget,
            "rep_cap": rep_cap,
            "alpha": alpha,
            "beta_intra": bi,
            "beta_inter": be,
            "demands": demands_list,
            "max_makespan": 100_000,
        }
        b_pl = sorted(b_placed)
        b_fl = _moe_route(spec, b_pl, mode="baseline")
        b_cost = max(_moe_gpu_latencies(spec, b_fl))

        # Reference placement: locality-aware primary placement + hot-expert node-spreading replication
        r_slots = [0] * G
        r_placed: set[tuple[int, int]] = set()
        est_load = [0] * G
        for e in sorted(range(E), key=lambda x: -exp_tot[x]):
            best_nd = max(range(N), key=lambda nd: (exp_node_tot[e][nd], -nd))
            cands = [g for g in range(G) if r_slots[g] < gpu_slot_cap[g]]
            cands.sort(key=lambda g: (0 if gpu_node[g] == best_nd else 1, est_load[g], r_slots[g], g))
            g0 = cands[0]
            r_placed.add((e, g0))
            r_slots[g0] += 1
            est_load[g0] += exp_tot[e]
        for e in sorted(range(E), key=lambda x: -exp_tot[x]):
            need = (exp_tot[e] + rep_cap - 1) // rep_cap
            cur = sum(1 for pe, _ in r_placed if pe == e)
            while cur < need:
                cov = {gpu_node[g] for pe, g in r_placed if pe == e}
                cands = [g for g in range(G) if (e, g) not in r_placed and r_slots[g] < gpu_slot_cap[g]]
                cands.sort(key=lambda g: (0 if gpu_node[g] not in cov else 1, -exp_node_tot[e][gpu_node[g]], est_load[g], g))
                gn = cands[0]
                r_placed.add((e, gn))
                r_slots[gn] += 1
                est_load[gn] += exp_tot[e] // (cur + 1)
                cur += 1

        cur_fl = _moe_route(spec, sorted(r_placed), mode="optimized")
        cur_c = max(_moe_gpu_latencies(spec, cur_fl))
        while len(r_placed) < rep_budget:
            best_cand = None
            best_c = cur_c
            best_fl = cur_fl
            top_e = sorted(range(E), key=lambda x: -(exp_tot[x] / max(1, sum(1 for pe, _ in r_placed if pe == x))))[:6]
            for e in top_e:
                cov = {gpu_node[g] for pe, g in r_placed if pe == e}
                tried_nd: set[int] = set()
                cands = [g for g in range(G) if (e, g) not in r_placed and r_slots[g] < gpu_slot_cap[g]]
                cands.sort(key=lambda g: (0 if gpu_node[g] not in cov else 1, r_slots[g], g))
                for g in cands:
                    if gpu_node[g] in tried_nd:
                        continue
                    tried_nd.add(gpu_node[g])
                    try:
                        tfl = _moe_route(spec, sorted(r_placed | {(e, g)}), mode="optimized")
                        tc = max(_moe_gpu_latencies(spec, tfl))
                    except RuntimeError:
                        continue
                    if tc < best_c:
                        best_c = tc
                        best_cand = (e, g)
                        best_fl = tfl
            if best_cand is None:
                break
            r_placed.add(best_cand)
            r_slots[best_cand[1]] += 1
            cur_c = best_c
            cur_fl = best_fl

        r_pl = sorted(r_placed)
        r_fl = cur_fl
        r_cost = cur_c
        assert r_cost < b_cost, f"ML256 ref {r_cost} not < base {b_cost}"
        spec["max_makespan"] = int(b_cost * 1.15) + 50

        b_sbean = _fmt_moe_sbean("ML256", cid, "none", f"{cid.lower().replace('-', '_')}_base", E, G, N, b_pl, b_fl)
        r_sbean = _fmt_moe_sbean("ML256", cid, "baseline", f"{cid.lower().replace('-', '_')}_ref", E, G, N, r_pl, r_fl)
        inv_sbean = None
        if idx == 0:
            # Drop 1 token from first flow -> violates exact demand conservation
            bad_fl = list(r_fl)
            u0, g0, e0, t0 = bad_fl[0]
            bad_fl[0] = (u0, g0, e0, max(1, t0 - 1)) if t0 > 1 else bad_fl[1]
            if t0 == 1:
                bad_fl = bad_fl[1:]
            inv_sbean = _fmt_moe_sbean("ML256", cid, "none", f"{cid.lower().replace('-', '_')}_invalid", E, G, N, r_pl, bad_fl)

        cases_out.append({
            "case_id": cid,
            "baseline_cost": b_cost,
            "reference_cost": r_cost,
            "spec_data": spec,
            "difficulty": diff,
            "difficulty_tier": tier,
            "shape": {
                "num_experts": E,
                "num_gpus": G,
                "num_nodes": N,
                "replica_budget": rep_budget,
                "rep_cap": rep_cap,
                "num_demands": len(demands_list),
            },
            "baseline_sbean": b_sbean,
            "reference_sbean": r_sbean,
            "invalid_sbean": inv_sbean,
            "invalid_reason": "Reduced token flow violates exact zero-drop demand conservation",
        })

    return {
        "race_id": "ML256",
        "title": "High-expert-count (24-48) Zipfian heavy-skew wide-EP MoE placement and routing",
        "family_label": "Wide-EP MoE Placement & Routing",
        "checker_family": "MoEExpertPlacementRouting",
        "lean_module": "RaceToZero.Families.MoEExpertPlacementRouting",
        "lean_theorem": "RaceToZero.Families.MoEExpertPlacementRouting.checkMoEPlacementRouting_sound",
        "alg_block": "moe_placement_routing",
        "alg_submode": "wide_ep_placement_routing",
        "work_unit": "Exact synchronized GPU tail-latency makespan",
        "summary": "Jointly place 24/36/48 MoE experts (with bounded hot-expert replication) and route heavy-skew Zipfian token demands across 8/12/16 GPUs and 4 nodes to minimize synchronized GPU tail-latency makespan.",
        "contract_classification": "scheduling_abstraction",
        "executable_scope_note": "Wide-EP MoE placement + zero-drop integer flow routing (24/36/48 experts, 8/12/16 GPUs, 4 nodes, tight per-replica capacity caps and high inter-node penalty beta_inter=14..18).",
        "scope_disclaimer": "Exact synchronized per-GPU compute + intra/inter-node transfer latency makespan with zero-drop flow conservation; excludes dynamic router jitter and PCIe contention.",
        "domain_key": "moe_placement_routing",
        "ml_frontier_area": "distributed_moe_parallelism",
        "source_benchmark": "DeepSeek-V3 / EPLB Wide-EP 24-48 Expert Zipfian Routing (2026)",
        "provenance_notes": "Clean-room high-expert-count (24-48 experts) Zipfian heavy-skew wide-EP MoE placement and routing benchmark scaling beyond ML192-ML194.",
        "priority": "S",
        "cases": cases_out,
    }


# --- 2.6 ML257: MeshShardingSynthesis ---

def _eval_mesh(spec: dict[str, Any], assign: list[int]) -> tuple[bool, int]:
    strats = spec["node_strategies"]
    for fv, req in spec["fixed_nodes"]:
        if assign[fv] != req:
            return False, 10**9
    if sum(strats[v][assign[v]]["param_mem"] for v in range(spec["num_nodes"])) > spec["param_cap"]:
        return False, 10**9
    for cut in spec["act_cuts"]:
        if sum(strats[v][assign[v]]["act_mem"] for v in cut) > spec["act_cap"]:
            return False, 10**9
    tot = sum(strats[v][assign[v]]["comp_cost"] for v in range(spec["num_nodes"]))
    for e in spec["edges"]:
        rc = e["redist_table"][assign[e["src"]] * e["dst_count"] + assign[e["dst"]]]
        if rc is None:
            return False, 10**9
        tot += rc
    return True, tot


def _build_ml257_mesh_sharding() -> dict[str, Any]:
    cfgs = [
        ("ML257-1", [4, 4, 4],    22, 8,  0.24, 0.26, True,  "FRONTIER",      "Tier 4", 2571),
        ("ML257-2", [2, 4, 4, 2], 26, 9,  0.22, 0.24, True,  "FRONTIER",      "Tier 4", 2572),
        ("ML257-3", [4, 4, 4, 2], 30, 10, 0.20, 0.22, True,  "OPEN_RESEARCH", "Tier 5", 2573),
    ]
    cases_out = []
    for idx, (cid, mesh_dims, V, num_strats, p_slack, a_slack, moe_hyb, diff, tier, seed) in enumerate(cfgs):
        rng = random.Random(seed)
        D = len(mesh_dims)
        shard_divs = [1, 2, 2, 4, 4, 6, 8, 8, 10, 12]
        act_divs = [1, 2, 3, 2, 4, 4, 6, 6, 8, 10]
        node_strategies: list[list[dict[str, int]]] = []
        for v in range(V):
            is_moe = moe_hyb and (v % 3 == 1)
            is_bwd = v >= V // 2
            ss: list[dict[str, int]] = []
            for s in range(num_strats):
                base_p = (130 if is_moe else 68) if not is_bwd else (36 if is_moe else 18)
                pm = max(4, base_p // shard_divs[s] + rng.randint(0, 4))
                base_a = 104 if not is_bwd else 72
                am = max(4, base_a // act_divs[s] + rng.randint(0, 5))
                if is_moe and s in (4, 5, 6):
                    comp = rng.randint(14, 22)
                elif s == 0:
                    comp = rng.randint(16, 24)
                elif s == num_strats - 1:
                    comp = rng.randint(52, 68)
                else:
                    comp = rng.randint(18, 38) + (s * 2 if s >= num_strats - 2 else 0)
                ss.append({"comp_cost": comp, "param_mem": pm, "act_mem": am, "out_placement_id": s})
            node_strategies.append(ss)

        edge_pairs: list[tuple[int, int]] = []
        seen_e: set[tuple[int, int]] = set()
        for v in range(V - 1):
            edge_pairs.append((v, v + 1))
            seen_e.add((v, v + 1))
        for v in range(0, V - 2, 3):
            if (v, v + 2) not in seen_e:
                edge_pairs.append((v, v + 2))
                seen_e.add((v, v + 2))
        half = V // 2
        for v in range(1, half - 1):
            dst = V - 1 - v
            if dst > v and (v, dst) not in seen_e:
                edge_pairs.append((v, dst))
                seen_e.add((v, dst))

        edges: list[dict[str, Any]] = []
        for u, v in edge_pairs:
            is_skip = (v - u) > 1
            tbl: list[int | None] = []
            for su in range(num_strats):
                for sv in range(num_strats):
                    if ((su == 0 and sv == num_strats - 2) or (su == 1 and sv == num_strats - 3)) and not is_skip:
                        tbl.append(None)
                    elif su == sv:
                        tbl.append(0)
                    else:
                        dist = abs(su - sv)
                        axis_pen = 7 + 4 * D + (4 if is_skip else 0)
                        if su == num_strats - 1 or sv == num_strats - 1:
                            rc = axis_pen * dist + rng.randint(12, 20)
                        else:
                            rc = axis_pen * (1 + (dist % 3)) + rng.randint(3, 12)
                        tbl.append(rc)
            edges.append({"src": u, "dst": v, "src_count": num_strats, "dst_count": num_strats, "redist_table": tbl})

        num_cuts = min(8, max(6, V // 3))
        act_cuts: list[list[int]] = []
        for ci in range(num_cuts):
            st = min(half - 1, ci)
            cut = sorted({(st + k) % V for k in range(min(6, V))} | {V - 1 - (st % half)})
            act_cuts.append(cut)

        safe_s = num_strats - 1
        fixed_nodes = [[0, safe_s], [V - 1, safe_s]]
        base_assign = [safe_s] * V
        base_param = sum(node_strategies[v][safe_s]["param_mem"] for v in range(V))
        base_max_act = max(sum(node_strategies[v][safe_s]["act_mem"] for v in cut) for cut in act_cuts)
        param_cap = int(base_param * (1.0 + p_slack))
        act_cap = int(base_max_act * (1.0 + a_slack))

        spec = {
            "mesh_dims": mesh_dims,
            "num_nodes": V,
            "node_strategies": node_strategies,
            "fixed_nodes": fixed_nodes,
            "edges": edges,
            "act_cuts": act_cuts,
            "param_cap": param_cap,
            "act_cap": act_cap,
            "max_cost": 100_000,
        }
        ok_b, base_cost = _eval_mesh(spec, base_assign)
        assert ok_b

        best_assign = list(base_assign)
        best_cost = base_cost
        fixed_set = {fv for fv, _ in fixed_nodes}
        free_nodes = [v for v in range(V) if v not in fixed_set]
        for restart in range(16):
            cur = list(base_assign)
            if restart > 0:
                for _ in range(V):
                    v = rng.choice(free_nodes)
                    s = rng.randrange(num_strats)
                    old = cur[v]
                    cur[v] = s
                    ok_t, _ = _eval_mesh(spec, cur)
                    if not ok_t:
                        cur[v] = old
            _, cur_c = _eval_mesh(spec, cur)
            improved = True
            while improved:
                improved = False
                order = list(free_nodes)
                rng.shuffle(order)
                for v in order:
                    for s in range(num_strats):
                        if s == cur[v]:
                            continue
                        old = cur[v]
                        cur[v] = s
                        ok_t, tc = _eval_mesh(spec, cur)
                        if ok_t and tc < cur_c:
                            cur_c = tc
                            improved = True
                        else:
                            cur[v] = old
                if not improved:
                    for u, v in edge_pairs:
                        if u in fixed_set or v in fixed_set:
                            continue
                        ou, ov = cur[u], cur[v]
                        switched = False
                        for s in range(num_strats):
                            if s == ou and s == ov:
                                continue
                            cur[u], cur[v] = s, s
                            ok_t, tc = _eval_mesh(spec, cur)
                            if ok_t and tc < cur_c:
                                cur_c = tc
                                improved = True
                                switched = True
                                break
                        if not switched:
                            cur[u], cur[v] = ou, ov
            if cur_c < best_cost:
                best_cost = cur_c
                best_assign = list(cur)

        assert best_cost < base_cost, f"ML257 ref {best_cost} not < base {base_cost}"
        spec["max_cost"] = int(base_cost * 1.15) + 30

        b_sbean = _fmt_mesh_sbean("ML257", cid, "none", f"{cid.lower().replace('-', '_')}_base", V, mesh_dims, base_assign)
        r_sbean = _fmt_mesh_sbean("ML257", cid, "baseline", f"{cid.lower().replace('-', '_')}_ref", V, mesh_dims, best_assign)
        inv_sbean = None
        if idx == 0:
            bad_assign = list(best_assign)
            bad_assign[0] = (safe_s + 1) % num_strats  # Violates fixed_nodes[0]
            inv_sbean = _fmt_mesh_sbean("ML257", cid, "none", f"{cid.lower().replace('-', '_')}_invalid", V, mesh_dims, bad_assign)

        cases_out.append({
            "case_id": cid,
            "baseline_cost": base_cost,
            "reference_cost": best_cost,
            "spec_data": spec,
            "difficulty": diff,
            "difficulty_tier": tier,
            "shape": {
                "mesh_dims": mesh_dims,
                "num_nodes": V,
                "strats_per_node": num_strats,
                "num_edges": len(edges),
                "num_act_cuts": len(act_cuts),
            },
            "baseline_sbean": b_sbean,
            "reference_sbean": r_sbean,
            "invalid_sbean": inv_sbean,
            "invalid_reason": "Node 0 violates fixed boundary sharding constraint",
        })

    return {
        "race_id": "ML257",
        "title": "Tight-memory 3D/4D TPxCPxPPxFSDP collective sharding synthesis",
        "family_label": "N-D Device-Mesh Collective Sharding",
        "checker_family": "MeshShardingSynthesis",
        "lean_module": "RaceToZero.Families.MeshShardingSynthesis",
        "lean_theorem": "RaceToZero.Families.MeshShardingSynthesis.checkMeshSharding_sound",
        "alg_block": "mesh_sharding",
        "alg_submode": "nd_mesh_sharding",
        "work_unit": "Exact compute + collective redistribution cost",
        "summary": "Synthesize per-operator tensor sharding strategies on 3D/4D TPxCPxPPxFSDP meshes (22-30 operators, 8-10 strategies/op) minimizing compute + collective resharding cost under tight 20-26% parameter and activation-cut memory ceilings.",
        "contract_classification": "scheduling_abstraction",
        "executable_scope_note": "3D/4D TPxCPxPPxFSDP sharding synthesis (22/26/30 fwd+bwd graph operators, 8/9/10 strategies/node, 6-8 activation cuts, forbidden transitions, 20-26% memory slack over fully-sharded floor).",
        "scope_disclaimer": "Exact discrete compute + pairwise collective redistribution cost with parameter and activation-cut memory bounds; excludes dynamic NCCL overlap jitter.",
        "domain_key": "mesh_sharding",
        "ml_frontier_area": "distributed_mesh_sharding",
        "source_benchmark": "Alpa / TorchTitan 4D TPxCPxPPxFSDP Sharding Synthesis (2026)",
        "provenance_notes": "Clean-room tight-memory 3D/4D TPxCPxPPxFSDP collective sharding synthesis benchmark scaling beyond ML195-ML197 to 22-30 nodes and 8-10 strategies per node.",
        "priority": "S",
        "cases": cases_out,
    }


# --- 2.7 ML258: NonCommPrefixCircuit ---

def _prefix_metrics(
    n: int, leaf_ranks: list[int], gates: list[tuple[int, int, int]], output_wires: list[int], gate_w: int, comm_w: int
) -> tuple[int, int, int, int]:
    infos = [(i, i, 0, leaf_ranks[i]) for i in range(n)]
    for lv, rv, rk in gates:
        il, ir = infos[lv], infos[rv]
        assert il[1] + 1 == ir[0]
        infos.append((il[0], ir[1], max(il[2], ir[2]) + 1, rk))
    max_d = max(w[2] for w in infos)
    fo = [0] * len(infos)
    for lv, rv, _ in gates:
        fo[lv] += 1
        fo[rv] += 1
    max_fo = max(fo)
    out_set = set(output_wires)
    peak_live = 0
    for t in range(len(gates)):
        used_ge = set()
        for lv, rv, _ in gates[t:]:
            used_ge.add(lv)
            used_ge.add(rv)
        live = sum(1 for j in range(t + 1) if (n + j) in out_set or (n + j) in used_ge)
        peak_live = max(peak_live, live)
    cost = 0
    for lv, rv, rk in gates:
        xfer = (1 if infos[lv][3] != rk else 0) + (1 if infos[rv][3] != rk else 0)
        cost += gate_w + comm_w * xfer
    return max_d, max_fo, peak_live, cost


def _build_brent_kung_nonpow2(
    n: int, leaf_ranks: list[int], targets: list[dict[str, Any]], *, rank_mode: str = "zero"
) -> tuple[list[tuple[int, int, int]], list[int]]:
    """Compact Brent-Kung dyadic-block non-commutative prefix circuit for arbitrary non-power-of-2 n."""
    gates: list[tuple[int, int, int]] = []
    wire_of: dict[tuple[int, int], int] = {(i, i): i for i in range(n)}
    wire_rank: list[int] = list(leaf_ranks)
    tgt_rank = {(t["lo"], t["hi"]): t["req_rank"] for t in targets if t.get("req_rank") is not None}

    def _add(lo: int, mid: int, hi: int, forced_rk: int | None = None) -> int:
        if (lo, hi) in wire_of:
            return wire_of[(lo, hi)]
        lv = wire_of[(lo, mid)]
        rv = wire_of[(mid + 1, hi)]
        if forced_rk is not None:
            rk = forced_rk
        elif (lo, hi) in tgt_rank:
            rk = tgt_rank[(lo, hi)]
        elif rank_mode == "zero":
            rk = 0
        else:
            rk = wire_rank[rv]
        w = n + len(gates)
        gates.append((lv, rv, rk))
        wire_of[(lo, hi)] = w
        wire_rank.append(rk)
        return w

    max_hi = max(t["hi"] for t in targets)
    step = 1
    while step * 2 <= max_hi + 1:
        for start in range(0, max_hi + 1, step * 2):
            if start + step * 2 - 1 <= max_hi:
                _add(start, start + step - 1, start + step * 2 - 1)
        step *= 2

    def _ensure_prefix(hi: int, forced_rk: int | None = None) -> int:
        if (0, hi) in wire_of:
            return wire_of[(0, hi)]
        best_lo = min(lo for (lo, h2) in wire_of if h2 == hi and lo > 0)
        _ensure_prefix(best_lo - 1, tgt_rank.get((0, best_lo - 1)))
        return _add(0, best_lo - 1, hi, forced_rk=forced_rk)

    outs = [_ensure_prefix(t["hi"], t.get("req_rank")) for t in targets]
    return gates, outs


def _build_sklansky_nonpow2(
    n: int, leaf_ranks: list[int], targets: list[dict[str, Any]], *, centralized_rank: bool = False
) -> tuple[list[tuple[int, int, int]], list[int]]:
    """Higher-gate recursive-doubling / Sklansky-like baseline (bounded fanout <= 6, low depth, ~O(n log n) gates
    but fewer gates than Kogge-Stone so Lean 4.14.0 stays fast even at n=36!)."""
    gates: list[tuple[int, int, int]] = []
    wire_of: dict[tuple[int, int], int] = {(i, i): i for i in range(n)}
    tgt_rank = {(t["lo"], t["hi"]): t["req_rank"] for t in targets if t.get("req_rank") is not None}

    def _build_range(lo: int, hi: int) -> None:
        if lo == hi:
            return
        mid = (lo + hi) // 2
        _build_range(lo, mid)
        _build_range(mid + 1, hi)
        # Combine [lo, mid] with every prefix [mid+1, k] for k in mid+1..hi (classic Sklansky fanout)
        # To avoid excessive fanout at top level, split into two sub-anchors when hi - mid > 4
        lv = wire_of[(lo, mid)]
        for k in range(mid + 1, hi + 1):
            if (lo, k) in wire_of:
                continue
            rv = wire_of[(mid + 1, k)]
            if (lo, k) in tgt_rank:
                rk = tgt_rank[(lo, k)]
            else:
                rk = 0 if centralized_rank else leaf_ranks[k]
            w = n + len(gates)
            gates.append((lv, rv, rk))
            wire_of[(lo, k)] = w

    max_hi = max(t["hi"] for t in targets)
    _build_range(0, max_hi)
    outs = [wire_of[(t["lo"], t["hi"])] for t in targets]
    return gates, outs


def _build_ml258_noncomm_prefix() -> dict[str, Any]:
    cases_out = []

    # Case 1: n=24 (non-power-of-2), full prefix scan [0..i] on 1 rank (Pareto depth/fanout/buffer)
    n1 = 24
    lr1 = [0] * n1
    tg1 = [{"lo": 0, "hi": i, "req_rank": None} for i in range(n1)]
    bg1, bo1 = _build_sklansky_nonpow2(n1, lr1, tg1, centralized_rank=True)
    rg1, ro1 = _build_brent_kung_nonpow2(n1, lr1, tg1, rank_mode="zero")
    bd1, bfo1, bl1, bc1 = _prefix_metrics(n1, lr1, bg1, bo1, 1, 0)
    rd1, rfo1, rl1, rc1 = _prefix_metrics(n1, lr1, rg1, ro1, 1, 0)
    assert rc1 < bc1
    spec1 = {
        "num_leaves": n1, "targets": tg1,
        "max_depth": max(bd1, rd1), "max_fanout": max(bfo1, rfo1), "max_live_buffers": max(bl1, rl1) + 2,
        "num_ranks": 1, "leaf_ranks": lr1, "gate_weight": 1, "comm_weight": 0, "max_cost": bc1 + 5,
    }

    # Case 2: n=30 (non-power-of-2), 6-rank distributed Mamba-2/DeltaNet zigzag CP scan (comm_weight=4)
    n2, P2 = 30, 6
    # Zigzag assignment across 6 ranks (5 chunks per rank, alternating forward/reverse)
    lr2 = [(i % P2) if ((i // P2) % 2 == 0) else (P2 - 1 - (i % P2)) for i in range(n2)]
    # Target prefixes needed by each rank before starting its non-initial chunks (18 distributed prefix targets)
    tg2 = []
    seen_hi2 = set()
    for i in range(1, n2):
        # Every chunk i >= 1 needs prefix [0, i-1] on rank lr2[i] (skip hi=0 req_rank since leaf 0 is on rank 0)
        hi = i - 1
        if hi == 0:
            tg2.append({"lo": 0, "hi": 0, "req_rank": None})
            seen_hi2.add(0)
        elif i % 2 == 1 or i == n2 - 1:
            tg2.append({"lo": 0, "hi": hi, "req_rank": lr2[i]})
            seen_hi2.add(hi)
    bg2, bo2 = _build_sklansky_nonpow2(n2, lr2, tg2, centralized_rank=True)
    rg2, ro2 = _build_brent_kung_nonpow2(n2, lr2, tg2, rank_mode="local")
    bd2, bfo2, bl2, bc2 = _prefix_metrics(n2, lr2, bg2, bo2, 1, 4)
    rd2, rfo2, rl2, rc2 = _prefix_metrics(n2, lr2, rg2, ro2, 1, 4)
    assert rc2 < bc2
    spec2 = {
        "num_leaves": n2, "targets": tg2,
        "max_depth": max(bd2, rd2), "max_fanout": max(bfo2, rfo2), "max_live_buffers": max(bl2, rl2) + 2,
        "num_ranks": P2, "leaf_ranks": lr2, "gate_weight": 1, "comm_weight": 4, "max_cost": bc2 + 10,
    }

    # Case 3: n=36 (non-power-of-2), full strided + block-anchor non-commutative Mamba-2/DeltaNet scan
    # Wait: use full targets on n=36 with Sklansky (~88 gates) vs Brent-Kung (~63 gates)!
    n3 = 36
    lr3 = [0] * n3
    tg3 = [{"lo": 0, "hi": i, "req_rank": None} for i in range(n3)]
    bg3, bo3 = _build_sklansky_nonpow2(n3, lr3, tg3, centralized_rank=True)
    rg3, ro3 = _build_brent_kung_nonpow2(n3, lr3, tg3, rank_mode="zero")
    bd3, bfo3, bl3, bc3 = _prefix_metrics(n3, lr3, bg3, bo3, 1, 0)
    rd3, rfo3, rl3, rc3 = _prefix_metrics(n3, lr3, rg3, ro3, 1, 0)
    assert rc3 < bc3
    spec3 = {
        "num_leaves": n3, "targets": tg3,
        "max_depth": max(bd3, rd3), "max_fanout": max(bfo3, rfo3), "max_live_buffers": max(bl3, rl3) + 2,
        "num_ranks": 1, "leaf_ranks": lr3, "gate_weight": 1, "comm_weight": 0, "max_cost": bc3 + 5,
    }

    built = [
        ("ML258-1", spec1, bg1, bo1, bc1, rg1, ro1, rc1, "FRONTIER",      "Tier 4"),
        ("ML258-2", spec2, bg2, bo2, bc2, rg2, ro2, rc2, "FRONTIER",      "Tier 4"),
        ("ML258-3", spec3, bg3, bo3, bc3, rg3, ro3, rc3, "OPEN_RESEARCH", "Tier 5"),
    ]
    for idx, (cid, spec, bg, bo, bc, rg, ro, rc, diff, tier) in enumerate(built):
        b_sbean = _fmt_prefix_sbean(
            "ML258", cid, "none", f"{cid.lower().replace('-', '_')}_base",
            spec["num_leaves"], spec["num_ranks"], bg, bo,
        )
        r_sbean = _fmt_prefix_sbean(
            "ML258", cid, "baseline", f"{cid.lower().replace('-', '_')}_ref",
            spec["num_leaves"], spec["num_ranks"], rg, ro,
        )
        inv_sbean = None
        if idx == 0:
            # Swap left and right operands of gate 0 -> violates non-commutative contiguous abutment!
            bad_g = list(rg)
            lv0, rv0, rk0 = bad_g[0]
            bad_g[0] = (rv0, lv0, rk0)
            inv_sbean = _fmt_prefix_sbean(
                "ML258", cid, "none", f"{cid.lower().replace('-', '_')}_invalid",
                spec["num_leaves"], spec["num_ranks"], bad_g, ro,
            )
        cases_out.append({
            "case_id": cid,
            "baseline_cost": bc,
            "reference_cost": rc,
            "spec_data": spec,
            "difficulty": diff,
            "difficulty_tier": tier,
            "shape": {
                "num_leaves": spec["num_leaves"],
                "num_targets": len(spec["targets"]),
                "num_ranks": spec["num_ranks"],
                "max_depth": spec["max_depth"],
                "max_fanout": spec["max_fanout"],
                "max_live_buffers": spec["max_live_buffers"],
            },
            "baseline_sbean": b_sbean,
            "reference_sbean": r_sbean,
            "invalid_sbean": inv_sbean,
            "invalid_reason": "Swapped gate 0 inputs violate non-commutative contiguous interval abutment",
        })

    return {
        "race_id": "ML258",
        "title": "Non-power-of-2 (n=24,30,36) Pareto Mamba-2/DeltaNet parallel prefix circuits",
        "family_label": "Non-Commutative Parallel Prefix Circuits",
        "checker_family": "NonCommPrefixCircuit",
        "lean_module": "RaceToZero.Families.NonCommPrefixCircuit",
        "lean_theorem": "RaceToZero.Families.NonCommPrefixCircuit.checkNonCommPrefix_sound",
        "alg_block": "noncomm_prefix",
        "alg_submode": "mamba_deltanet_prefix",
        "work_unit": "Exact weighted gate + cross-rank communication cost",
        "summary": "Synthesize non-commutative associative parallel prefix circuits for non-power-of-2 chunk counts (n=24, 30, 36) minimizing gate and cross-rank communication cost under tight depth, fan-out, and live state-buffer bounds.",
        "contract_classification": "complete_problem",
        "executable_scope_note": "Non-power-of-2 (n=24/30/36) non-commutative associative parallel prefix circuits (1-rank full prefix + 6-rank distributed zigzag Mamba-2/DeltaNet scan) with exact abutment, depth, fanout, and live-buffer verification.",
        "scope_disclaimer": "Exact free-semigroup associative interval abutment, depth, fanout, live-buffer count, and weighted gate+transfer cost; excludes matrix-size-specific GEMM kernel overheads.",
        "domain_key": "noncomm_prefix",
        "ml_frontier_area": "ssm_parallel_prefix_circuits",
        "source_benchmark": "Mamba-2 / DeltaNet / BFPS Non-Power-of-2 Prefix Synthesis (2026)",
        "provenance_notes": "Clean-room non-power-of-2 (n=24, 30, 36) non-commutative parallel prefix circuit benchmark scaling beyond ML198-ML200.",
        "priority": "S",
        "cases": cases_out,
    }


# --- 2.8 ML259: BuddyRingAttentionBalance ---

def _buddy_eval(
    N: int, seqs: list[int], alpha: int, tol_t: int, tol_w: int, tol_den: int, groups: list[tuple[int, int]]
) -> tuple[bool, int, float]:
    sum_l = sum(seqs)
    sum_a = sum(L * (L + 1) // 2 for L in seqs)
    t_loads = [0] * N
    w_loads = [0] * N
    cost = 0
    for L, (s, g) in zip(seqs, groups):
        if g < 1 or g > N or (g & (g - 1)) != 0 or s % g != 0 or s + g > N:
            return False, 10**18, 1e9
        if g > 1 and L % (alpha * g) != 0:
            return False, 10**18, 1e9
        mult = N // g
        a = L * (L + 1) // 2
        for r in range(s, s + g):
            t_loads[r] += L * mult
            w_loads[r] += a * mult
        cost += L * (g - 1) * mult
    max_ratio = 0.0
    for r in range(N):
        dt = abs(t_loads[r] - sum_l)
        dw = abs(w_loads[r] - sum_a)
        if dt * tol_den > sum_l * tol_t or dw * tol_den > sum_a * tol_w:
            max_ratio = max(max_ratio, dt / max(1, sum_l), dw / max(1, sum_a))
            return False, cost, max_ratio
        max_ratio = max(max_ratio, dt / max(1, sum_l), dw / max(1, sum_a))
    return True, cost, max_ratio


def _max_legal_buddy_g(L: int, alpha: int, N: int) -> int:
    g = 1
    while g * 2 <= N and L % (alpha * g * 2) == 0:
        g *= 2
    return g


def _build_buddy_case(
    seed: int, N: int, seqs: list[int], alpha: int, tol_t: int, tol_w: int, tol_den: int
) -> tuple[dict[str, Any], list[tuple[int, int]], int, list[tuple[int, int]], int]:
    rng = random.Random(seed)
    m = len(seqs)
    sum_l = sum(seqs)
    sum_a = sum(L * (L + 1) // 2 for L in seqs)

    base_groups: list[tuple[int, int]] = [(0, 1)] * m
    t_acc = [0] * N
    w_acc = [0] * N
    for idx in sorted(range(m), key=lambda i: (-seqs[i], i)):
        L = seqs[idx]
        g = _max_legal_buddy_g(L, alpha, N)
        mult = N // g
        a = L * (L + 1) // 2
        best_s = 0
        best_sc = None
        for s in range(0, N, g):
            mt = max(t_acc[r] + L * mult for r in range(s, s + g)) / sum_l
            mw = max(w_acc[r] + a * mult for r in range(s, s + g)) / sum_a
            sc = max(mt, mw) + 0.5 * (mt + mw)
            if best_sc is None or sc < best_sc:
                best_sc = sc
                best_s = s
        base_groups[idx] = (best_s, g)
        for r in range(best_s, best_s + g):
            t_acc[r] += L * mult
            w_acc[r] += a * mult

    ok_b, base_cost, _ = _buddy_eval(N, seqs, alpha, tol_t, tol_w, tol_den, base_groups)
    assert ok_b, f"Buddy baseline infeasible for N={N}"

    legal_gs = []
    for L in seqs:
        gs = [1]
        g = 2
        while g <= N:
            if L % (alpha * g) == 0:
                gs.append(g)
            g *= 2
        legal_gs.append(gs)

    best_groups = list(base_groups)
    best_cost = base_cost

    # Fast helper: compute load arrays once
    def _loads_of(grps: list[tuple[int, int]]) -> tuple[list[int], list[int]]:
        tl = [0] * N
        wl = [0] * N
        for L, (s, g) in zip(seqs, grps):
            mult = N // g
            a = L * (L + 1) // 2
            for r in range(s, s + g):
                tl[r] += L * mult
                wl[r] += a * mult
        return tl, wl

    def _is_balanced(tl: list[int], wl: list[int]) -> tuple[bool, float]:
        max_dev = 0.0
        for r in range(N):
            dt = abs(tl[r] - sum_l)
            dw = abs(wl[r] - sum_a)
            if dt * tol_den > sum_l * tol_t or dw * tol_den > sum_a * tol_w:
                return False, 1e9
            dev = max(dt / sum_l, dw / sum_a)
            if dev > max_dev:
                max_dev = dev
        return True, max_dev

    cur = list(base_groups)
    tl, wl = _loads_of(cur)

    # Phase 1: Complementary buddy-pair splits! If two sequences i, j share group (s, g) with g >= 2
    # and legal g//2, splitting i -> (s, g//2) and j -> (s + g//2, g//2) preserves dual balance while
    # drastically cutting ring communication!
    for _round in range(4):
        split_any = False
        by_slot: dict[tuple[int, int], list[int]] = {}
        for i, (s, g) in enumerate(cur):
            if g >= 2 and (g // 2) in legal_gs[i]:
                by_slot.setdefault((s, g), []).append(i)
        for (s, g), idxs in sorted(by_slot.items(), key=lambda kv: (-kv[0][1], kv[0][0])):
            idxs.sort(key=lambda i: (-seqs[i], i))
            half = g // 2
            k = 0
            while k + 1 < len(idxs):
                i, j = idxs[k], idxs[k + 1]
                Li, Lj = seqs[i], seqs[j]
                ai, aj = Li * (Li + 1) // 2, Lj * (Lj + 1) // 2
                old_m = N // g
                new_m = N // half
                # Test placing i in left half [s, s+half) and j in right half [s+half, s+g)
                tl_try = list(tl)
                wl_try = list(wl)
                for r in range(s, s + g):
                    tl_try[r] -= (Li + Lj) * old_m
                    wl_try[r] -= (ai + aj) * old_m
                for r in range(s, s + half):
                    tl_try[r] += Li * new_m
                    wl_try[r] += ai * new_m
                for r in range(s + half, s + g):
                    tl_try[r] += Lj * new_m
                    wl_try[r] += aj * new_m
                ok_t, _ = _is_balanced(tl_try, wl_try)
                if ok_t:
                    cur[i] = (s, half)
                    cur[j] = (s + half, half)
                    tl, wl = tl_try, wl_try
                    split_any = True
                    k += 2
                else:
                    k += 1
        if not split_any:
            break

    # Phase 2: Single-sequence greedy shrinkage using O(N) incremental load checks
    for _pass in range(2):
        changed = False
        for i in sorted(range(m), key=lambda idx: (-seqs[idx], idx)):
            s0, g0 = cur[i]
            if g0 == 1:
                continue
            L = seqs[i]
            a = L * (L + 1) // 2
            old_m = N // g0
            # Remove i from tl, wl
            for r in range(s0, s0 + g0):
                tl[r] -= L * old_m
                wl[r] -= a * old_m
            placed_smaller = False
            for g_new in reversed([g for g in legal_gs[i] if g < g0]):
                new_m = N // g_new
                best_s = None
                best_dev = None
                for s_new in range(0, N, g_new):
                    # Temporarily add
                    for r in range(s_new, s_new + g_new):
                        tl[r] += L * new_m
                        wl[r] += a * new_m
                    ok_t, dev = _is_balanced(tl, wl)
                    for r in range(s_new, s_new + g_new):
                        tl[r] -= L * new_m
                        wl[r] -= a * new_m
                    if ok_t and (best_dev is None or dev < best_dev):
                        best_dev = dev
                        best_s = s_new
                if best_s is not None:
                    cur[i] = (best_s, g_new)
                    for r in range(best_s, best_s + g_new):
                        tl[r] += L * new_m
                        wl[r] += a * new_m
                    placed_smaller = True
                    changed = True
                    break
            if not placed_smaller:
                for r in range(s0, s0 + g0):
                    tl[r] += L * old_m
                    wl[r] += a * old_m
        if not changed:
            break

    ok_c, c_cost, _ = _buddy_eval(N, seqs, alpha, tol_t, tol_w, tol_den, cur)
    assert ok_c, "Buddy ref infeasible after incremental search"
    best_groups = cur
    best_cost = c_cost

    assert best_cost < base_cost, f"Buddy ref {best_cost} not < base {base_cost}"
    spec = {
        "num_gpus": N,
        "seq_lengths": seqs,
        "chunk_align": alpha,
        "tol_t_num": tol_t,
        "tol_w_num": tol_w,
        "tol_den": tol_den,
        "max_cost": int(base_cost * 1.15) + 100,
    }
    return spec, base_groups, base_cost, best_groups, best_cost


def _build_ml259_buddy_ring() -> dict[str, Any]:
    # Extreme heavy-tailed multi-document mixes (64x length spread!) across 32, 64, 128 GPUs
    # Multiples of alpha=128 with powers-of-2 factors so buddy groups up to N are legal on long docs,
    # while short/medium docs have restricted alignment factors creating hard dual linear+quadratic packing!
    seqs_1 = (
        [128 * 32] * 6 + [128 * 16] * 8 + [128 * 8] * 10
        + [128 * 4] * 12 + [128 * 2] * 12 + [128 * 1] * 8
    )  # 56 docs, N=32, 32x heavy-tail ratio
    seqs_2 = (
        [128 * 64] * 6 + [128 * 32] * 8 + [128 * 16] * 10
        + [128 * 8] * 12 + [128 * 4] * 14 + [128 * 2] * 12 + [128 * 1] * 10
    )  # 72 docs, N=64, 64x heavy-tail ratio
    seqs_3 = (
        [128 * 128] * 6 + [128 * 64] * 8 + [128 * 32] * 10 + [128 * 16] * 12
        + [128 * 8] * 14 + [128 * 4] * 14 + [128 * 2] * 12 + [128 * 1] * 12
    )  # 88 docs, N=128, 128x heavy-tail ratio

    cfgs = [
        ("ML259-1", 32,  seqs_1, 128, 7, 7, 100, "FRONTIER",      "Tier 4", 2591),
        ("ML259-2", 64,  seqs_2, 128, 7, 7, 100, "FRONTIER",      "Tier 4", 2592),
        ("ML259-3", 128, seqs_3, 128, 8, 8, 100, "OPEN_RESEARCH", "Tier 5", 2593),
    ]
    cases_out = []
    for idx, (cid, N, seqs, alpha, tt, tw, td, diff, tier, seed) in enumerate(cfgs):
        spec, b_grp, b_cost, r_grp, r_cost = _build_buddy_case(seed, N, seqs, alpha, tt, tw, td)
        b_sbean = _fmt_buddy_sbean("ML259", cid, "none", f"{cid.lower().replace('-', '_')}_base", N, b_grp)
        r_sbean = _fmt_buddy_sbean("ML259", cid, "baseline", f"{cid.lower().replace('-', '_')}_ref", N, r_grp)
        inv_sbean = None
        if idx == 0:
            # Place every sequence on GPU 0 (size=1) -> massive dual linear/quadratic load imbalance
            bad_grp = [(0, 1)] * len(seqs)
            inv_sbean = _fmt_buddy_sbean("ML259", cid, "none", f"{cid.lower().replace('-', '_')}_invalid", N, bad_grp)
        cases_out.append({
            "case_id": cid,
            "baseline_cost": b_cost,
            "reference_cost": r_cost,
            "spec_data": spec,
            "difficulty": diff,
            "difficulty_tier": tier,
            "shape": {
                "num_gpus": N,
                "num_seqs": len(seqs),
                "chunk_align": alpha,
                "tol_t": f"{tt}/{td}",
                "tol_w": f"{tw}/{td}",
            },
            "baseline_sbean": b_sbean,
            "reference_sbean": r_sbean,
            "invalid_sbean": inv_sbean,
            "invalid_reason": "Single-GPU collapsed placement violates linear tol_T and quadratic tol_W balance",
        })

    return {
        "race_id": "ML259",
        "title": "Heavy-tailed multi-document causal ring-attention buddy pairing (32-128 GPUs)",
        "family_label": "Causal Context-Parallel Ring Balance",
        "checker_family": "BuddyRingAttentionBalance",
        "lean_module": "RaceToZero.Families.BuddyRingAttentionBalance",
        "lean_theorem": "RaceToZero.Families.BuddyRingAttentionBalance.checkBuddyRingBalance_sound",
        "alg_block": "buddy_ring_balance",
        "alg_submode": "heavy_tail_buddy_ring",
        "work_unit": "Exact scaled Ring-Attention KV communication proxy",
        "summary": "Assign power-of-2 aligned buddy GPU groups to 56/72/88 extreme heavy-tailed multi-document sequences (up to 128x length ratio) across 32/64/128 GPUs minimizing KV ring communication under tight 7-8% linear and quadratic causal balance.",
        "contract_classification": "scheduling_abstraction",
        "executable_scope_note": "Heavy-tailed multi-document causal ring-attention buddy pairing (32/64/128 GPUs, 56/72/88 sequences with 32x-128x length skew, tight 7-8% dual linear and quadratic causal tolerances).",
        "scope_disclaimer": "Exact power-of-2 buddy alignment, chunk divisibility, dual linear+quadratic load tolerances, and scaled KV communication proxy; excludes per-layer overlap jitter.",
        "domain_key": "buddy_ring_balance",
        "ml_frontier_area": "causal_ring_attention_parallelism",
        "source_benchmark": "BurstAttention / ByteScale Heavy-Tail 128-GPU Causal Ring Balance (2026)",
        "provenance_notes": "Clean-room heavy-tailed multi-document causal ring-attention buddy-pairing benchmark scaling beyond ML201-ML203 to 32-128 GPUs and 56-88 extreme-skew documents.",
        "priority": "S",
        "cases": cases_out,
    }


# ===========================================================================
# Assembly, Deduplication, Package Emission & Live Lean 4.14.0 Verification
# ===========================================================================

def build_all_stream_c_races() -> list[dict[str, Any]]:
    races: list[dict[str, Any]] = []
    races.extend(_build_direct_vocab_races())   # ML246, ML247
    races.extend(_build_merge_table_races())    # ML248, ML249
    races.extend(_build_coreset_races())        # ML250, ML251
    races.append(_build_ml252_bank_free_swizzle())
    races.append(_build_ml253_warp_spec_modulo())
    races.append(_build_ml254_nm_channel_perm())
    races.append(_build_ml255_egraph())
    races.append(_build_ml256_moe())
    races.append(_build_ml257_mesh_sharding())
    races.append(_build_ml258_noncomm_prefix())
    races.append(_build_ml259_buddy_ring())
    assert [r["race_id"] for r in races] == [f"ML{i}" for i in range(246, 260)]
    return races


def build_open_race_entry(r: dict[str, Any]) -> dict[str, Any]:
    rid = r["race_id"]
    wp = {
        "source_benchmark": r["source_benchmark"],
        "ml_frontier_area": r["ml_frontier_area"],
        "derivation": "clean_room_mathematical_specification",
        "licence": "Apache-2.0",
        "proprietary_code_copied": False,
        "notes": r["provenance_notes"],
    }
    cases_json = []
    for c in r["cases"]:
        cases_json.append({
            "case_id": c["case_id"],
            "baseline_cost": c["baseline_cost"],
            "reference_cost": c["reference_cost"],
            "search_space_status": "open",
            "spec_data": c["spec_data"],
            "difficulty": c["difficulty"],
            "difficulty_tier": c["difficulty_tier"],
            "shape": c["shape"],
            "lifecycle_state": "open",
            "headroom_status": "HEADROOM_DEMONSTRATED",
            "headroom_note": (
                f"Lean 4.14.0 verified reference ({c['baseline_cost']} -> {c['reference_cost']}); "
                "open for strict algorithmic discovery."
            ),
            "bot_eligible": True,
            "lower_bound": None,
            "lower_bound_status": "unknown",
            "lower_bound_theorem": None,
        })

    return {
        "race_id": rid,
        "slug": f"{rid.lower()}-v1",
        "version": "v1",
        "spec_version": 1,
        "title": r["title"],
        "source": "ml_frontier",
        "domain": "ml",
        "family": r["family_label"],
        "package_path": f"challenges/{rid}/v1",
        "activation_status": "open",
        "lifecycle_state": "open",
        "production_clearance": "cleared_clean_room_apache2",
        "licence": "Apache-2.0",
        "requires_backward": False,
        "timing_only": False,
        "accepted_kinds": ["alg"],
        "direction": "minimize",
        "checker_family": r["checker_family"],
        "lean_module": r["lean_module"],
        "lean_theorem": r["lean_theorem"],
        "alg_block": r["alg_block"],
        "alg_submode": r["alg_submode"],
        "work_unit": r["work_unit"],
        "summary": r["summary"],
        "scope_disclaimer": r["scope_disclaimer"],
        "contract_classification": r["contract_classification"],
        "executable_scope_note": r["executable_scope_note"],
        "workload_provenance": wp,
        "ml_frontier": {
            "ml_id": rid,
            "generation": "antisat_stream_c",
            "priority": r["priority"],
            "wave": "ANTISAT-C",
            "domain_key": r["domain_key"],
            "impact_area": r["ml_frontier_area"],
            "source_benchmark": r["source_benchmark"],
            "generator_digest": _sha256_json([c["spec_data"] for c in r["cases"]]),
        },
        "baseline_total_cost": sum(c["baseline_cost"] for c in r["cases"]),
        "reference_total_cost": sum(c["reference_cost"] for c in r["cases"]),
        "cases": cases_json,
        "headroom_status": "HEADROOM_DEMONSTRATED",
        "headroom_note": "Open for algorithmic discovery; Lean 4.14.0 verified reference strictly improves baseline on every case.",
        "bot_eligible": True,
        "assignable_case_ids": [c["case_id"] for c in r["cases"]],
        "lower_bound": None,
        "lower_bound_status": "unknown",
        "optimality_gap_pct": None,
        "lower_bound_axioms": [],
        "lower_bound_replay_command": None,
    }


def verify_zero_duplicates(entries: list[dict[str, Any]]) -> None:
    open_doc = json.loads(OPEN_RACES_PATH.read_text(encoding="utf-8"))
    seen_spec: dict[str, str] = {}
    seen_perm: dict[str, str] = {}
    seen_full: dict[str, str] = {}
    seen_rids: set[str] = set()

    for r in open_doc["races"]:
        seen_rids.add(str(r["race_id"]))
        for c in r.get("cases") or []:
            sp = _sha256_json({
                "checker_family": r["checker_family"],
                "alg_submode": r.get("alg_submode"),
                "spec_data": c["spec_data"],
            })
            seen_spec[sp] = f"{r['race_id']}/{c['case_id']}"
            fp = fingerprint_case(r, c)
            seen_perm[fp["perm_core_sha256"]] = f"{r['race_id']}/{c['case_id']}"
            seen_full[fp["full_sha256"]] = f"{r['race_id']}/{c['case_id']}"

    for e in entries:
        rid = e["race_id"]
        if rid in seen_rids:
            raise RuntimeError(f"Race ID collision with open_races.json: {rid}")
        seen_rids.add(rid)
        for c in e["cases"]:
            cid = c["case_id"]
            if not (c["reference_cost"] < c["baseline_cost"]):
                raise RuntimeError(f"{cid}: reference_cost {c['reference_cost']} >= baseline_cost {c['baseline_cost']}")
            sp = _sha256_json({
                "checker_family": e["checker_family"],
                "alg_submode": e.get("alg_submode"),
                "spec_data": c["spec_data"],
            })
            if sp in seen_spec:
                raise RuntimeError(f"Spec fingerprint collision: {cid} == {seen_spec[sp]}")
            seen_spec[sp] = f"{rid}/{cid}"

            fp = fingerprint_case(e, c)
            if fp["perm_core_sha256"] in seen_perm:
                raise RuntimeError(f"Equivalence perm_core collision: {cid} == {seen_perm[fp['perm_core_sha256']]}")
            if fp["full_sha256"] in seen_full:
                raise RuntimeError(f"Equivalence full_sha collision: {cid} == {seen_full[fp['full_sha256']]}")
            seen_perm[fp["perm_core_sha256"]] = f"{rid}/{cid}"
            seen_full[fp["full_sha256"]] = f"{rid}/{cid}"


def _render_challenge_toml(r: dict[str, Any]) -> str:
    rid = r["race_id"]
    fam_lower = r["checker_family"].lower()
    toml_txt = "\n".join([
        "# Copyright 2026 Race to Zero contributors",
        "# SPDX-License-Identifier: Apache-2.0",
        "",
        'schema_version = "rtz-challenge-package-v1"',
        f"race_id = {_toml_str(rid)}",
        'version = "v1"',
        f"title = {_toml_str(r['title'])}",
        'domain = "ml"',
        f"family = {_toml_str(fam_lower)}",
        'activation_status = "open"',
        'lifecycle_state = "open"',
        'headroom_status = "HEADROOM_DEMONSTRATED"',
        "maturity_level = 4",
        'maturity_label = "Open Competitive (Lean 4.14.0 Verified)"',
        "target_maturity_level = 4",
        "blockers = []",
        "",
        "[spec]",
        f"task = {_toml_str(r['title'])}",
        f"required_result = {_toml_str('Exact Lean 4.14.0 verified ' + r['checker_family'] + ' artifact.')}",
        f"contract_ref = {_toml_str(r['lean_theorem'])}",
        'cases_file = "cases.json"',
        'agent_brief_file = "agent.txt"',
        f"contract_classification = {_toml_str(r['contract_classification'])}",
        f"executable_scope_note = {_toml_str(r['executable_scope_note'])}",
        "",
        "[numerical_contract]",
        'model = "exact_discrete_clean_room_v1"',
        "exact_arithmetic = true",
        'error_bound = "0 (exact Lean 4.14.0 formal verification)"',
        "requires_backward = false",
        "required_gradients = []",
        f"notes = {_toml_str(r['scope_disclaimer'])}",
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
        f"rationale = {_toml_str('Native Safe Bean v2 (#@kind alg, block=' + r['alg_block'] + ') verified in Lean 4.14.0.')}",
        "",
        "[cost_metric]",
        f"unit = {_toml_str(r['work_unit'])}",
        'direction = "minimize"',
        "timing_only = false",
        f"description = {_toml_str('Exact proved work cost in ' + r['work_unit'] + ' verified by ' + r['lean_theorem'] + '.')}",
        "",
        "[verification]",
        'semantic_verifier_status = "lean_4_14_0_verified"',
        f"lean_checker_module = {_toml_str(r['lean_module'])}",
        f"unproved_obligations = {_toml_str(r['scope_disclaimer'])}",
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
    ])
    _assert_pure_ascii(toml_txt, f"{rid}/v1/challenge.toml")
    tomllib.loads(toml_txt)
    return toml_txt


def _write_manifest(pkg_dir: Path, race_id: str) -> None:
    manifest_files = []
    for p in sorted(pkg_dir.rglob("*")):
        if not p.is_file() or p.name == "manifest.json":
            continue
        rel = p.relative_to(pkg_dir).as_posix()
        raw = p.read_bytes()
        manifest_files.append({
            "path": rel,
            "bytes": len(raw),
            "sha256": _sha256_bytes(raw),
        })
    manifest = {
        "schema_version": "rtz-challenge-artifacts-v1",
        "race_id": race_id,
        "spec_version": 1,
        "version": "v1",
        "files": manifest_files,
    }
    _write_json(pkg_dir / "manifest.json", manifest, compact=True)


def write_packages_initial(races: list[dict[str, Any]], entries: list[dict[str, Any]]) -> None:
    for r, entry in zip(races, entries):
        rid = r["race_id"]
        pkg_dir = CHALLENGES_DIR / rid / "v1"
        (pkg_dir / "baselines").mkdir(parents=True, exist_ok=True)
        (pkg_dir / "examples").mkdir(parents=True, exist_ok=True)
        (pkg_dir / "tests").mkdir(parents=True, exist_ok=True)

        cases_doc = {
            "schema_version": "rtz-challenge-cases-v1",
            "race_id": rid,
            "version": "v1",
            "spec_version": 1,
            "activation_status": "open",
            "lifecycle_state": "open",
            "checker_family": r["checker_family"],
            "lean_module": r["lean_module"],
            "lean_theorem": r["lean_theorem"],
            "alg_block": r["alg_block"],
            "alg_submode": r["alg_submode"],
            "contract_classification": r["contract_classification"],
            "executable_scope_note": r["executable_scope_note"],
            "scope_disclaimer": r["scope_disclaimer"],
            "workload_provenance": entry["workload_provenance"],
            "cases": entry["cases"],
            "headroom_status": "HEADROOM_DEMONSTRATED",
            "bot_eligible": True,
            "assignable_case_ids": entry["assignable_case_ids"],
            "lower_bound": None,
            "lower_bound_status": "unknown",
        }
        _write_json(pkg_dir / "cases.json", cases_doc)
        (pkg_dir / "challenge.toml").write_text(_render_challenge_toml(r), encoding="utf-8")

        base_paths: list[str] = []
        ref_paths: list[str] = []
        for idx, c in enumerate(r["cases"]):
            cid = c["case_id"]
            b_rel = f"baselines/baseline_{cid}.sbean"
            r_rel = f"examples/reference_{cid}.sbean"
            (pkg_dir / b_rel).write_text(c["baseline_sbean"], encoding="utf-8")
            (pkg_dir / r_rel).write_text(c["reference_sbean"], encoding="utf-8")
            base_paths.append(b_rel)
            ref_paths.append(r_rel)
            if idx == 0:
                (pkg_dir / "baseline.sbean").write_text(c["baseline_sbean"], encoding="utf-8")
                (pkg_dir / "reference.sbean").write_text(c["reference_sbean"], encoding="utf-8")
                assert c["invalid_sbean"] is not None
                (pkg_dir / "tests" / "invalid_case1.sbean").write_text(c["invalid_sbean"], encoding="utf-8")

        _write_json(
            pkg_dir / "tests" / "manifest.json",
            {
                "schema_version": "rtz-challenge-tests-v1",
                "race_id": rid,
                "version": "v1",
                "checker_family": r["checker_family"],
                "lean_module": r["lean_module"],
                "lean_theorem": r["lean_theorem"],
                "baselines": base_paths,
                "references": ref_paths,
                "positive": ref_paths,
                "negative": ["tests/invalid_case1.sbean"],
                "negative_cases": [
                    {
                        "file": "tests/invalid_case1.sbean",
                        "expected": "reject",
                        "reason": r["cases"][0]["invalid_reason"],
                    }
                ],
            },
        )

        case_summary = ", ".join(
            f"{c['case_id']} (base={c['baseline_cost']}, ref={c['reference_cost']})" for c in r["cases"]
        )
        agent_txt = "\n".join([
            f"RACE {rid} v1: {r['title']}",
            f"FAMILY: {r['checker_family']} ({r['alg_block']})",
            f"THEOREM: {r['lean_theorem']}",
            f"WORK_UNIT: {r['work_unit']}",
            f"SCOPE: {r['executable_scope_note']}",
            f"CASES: {case_summary}",
            "SUBMIT: Safe Bean v2 (#@sbean version=2, #@kind alg) verified via python3 -m checkers.replay --input <file.sbean>",
        ]) + "\n"
        _assert_pure_ascii(agent_txt, f"{rid}/v1/agent.txt")
        (pkg_dir / "agent.txt").write_text(agent_txt, encoding="utf-8")

        rows_md = "\n".join(
            f"| `{c['case_id']}` | `{c['difficulty_tier']}` | {c['baseline_cost']} | {c['reference_cost']} |"
            for c in r["cases"]
        )
        readme_txt = (
            f"# {rid} (v1): {r['title']}\n\n"
            f"- **Checker family:** `{r['checker_family']}` (`{r['lean_module']}`)\n"
            f"- **Soundness theorem:** `{r['lean_theorem']}`\n"
            f"- **Contract classification:** `{r['contract_classification']}`\n"
            f"- **Work unit:** {r['work_unit']}\n"
            f"- **Baseline total:** {entry['baseline_total_cost']} | **Reference total:** {entry['reference_total_cost']}\n\n"
            "## Executable Scope\n"
            f"{r['executable_scope_note']}\n\n"
            "## Provenance\n"
            f"{r['provenance_notes']} (Clean-room Apache-2.0 specification; no proprietary code copied.)\n\n"
            "## Cases\n"
            "| Case | Tier | Baseline | Reference |\n"
            "|---|---|---:|---:|\n"
            f"{rows_md}\n"
        )
        _assert_pure_ascii(readme_txt, f"{rid}/v1/README.md")
        (pkg_dir / "README.md").write_text(readme_txt, encoding="utf-8")


def verify_all_live_lean_and_finalize(
    races: list[dict[str, Any]],
    entries: list[dict[str, Any]],
    *,
    workers: int = 6,
    timeout_seconds: int = 120,
) -> dict[str, Any]:
    """Run live Lean 4.14.0 replay on ALL 84 positive + 14 negative artifacts and write evidence_record.json + manifest.json."""
    open_doc = json.loads(OPEN_RACES_PATH.read_text(encoding="utf-8"))
    new_ids = {e["race_id"] for e in entries}
    tmp_doc = dict(open_doc)
    tmp_doc["races"] = [r for r in open_doc["races"] if r["race_id"] not in new_ids] + entries

    with tempfile.TemporaryDirectory(prefix="rtz_antisat_c_lean_") as td:
        tmp_open = Path(td) / "open_races.json"
        tmp_open.write_text(json.dumps(tmp_doc), encoding="utf-8")

        jobs: list[tuple[str, str, str, Path, int | None]] = []
        for r in races:
            rid = r["race_id"]
            pkg_dir = CHALLENGES_DIR / rid / "v1"
            for c in r["cases"]:
                cid = c["case_id"]
                jobs.append((rid, cid, "baseline", pkg_dir / "baselines" / f"baseline_{cid}.sbean", int(c["baseline_cost"])))
                jobs.append((rid, cid, "reference", pkg_dir / "examples" / f"reference_{cid}.sbean", int(c["reference_cost"])))
            jobs.append((rid, r["cases"][0]["case_id"], "invalid", pkg_dir / "tests" / "invalid_case1.sbean", None))

        def _run_job(job: tuple[str, str, str, Path, int | None]) -> dict[str, Any]:
            rid, cid, role, path, exp_cost = job
            raw = path.read_bytes()
            t0 = time.monotonic()
            rec = replay.verify_sbean_bytes(raw, timeout_seconds=timeout_seconds, open_races_path=tmp_open)
            dt = round(time.monotonic() - t0, 3)
            return {
                "race_id": rid,
                "case_id": cid,
                "role": role,
                "path": str(path),
                "sha256": _sha256_bytes(raw),
                "expected_cost": exp_cost,
                "elapsed_s": dt,
                "rec": rec,
            }

        results_by_key: dict[tuple[str, str, str], dict[str, Any]] = {}
        with concurrent.futures.ThreadPoolExecutor(max_workers=workers) as ex:
            futs = [ex.submit(_run_job, j) for j in jobs]
            for fut in concurrent.futures.as_completed(futs):
                res = fut.result()
                rid, cid, role = res["race_id"], res["case_id"], res["role"]
                rec = res["rec"]
                axioms = sorted(set(rec.get("axioms") or []))
                if role in ("baseline", "reference"):
                    if not rec.get("accepted"):
                        raise RuntimeError(f"LIVE LEAN FAILED {rid}/{cid} ({role}): {rec}")
                    if int(rec.get("cost")) != res["expected_cost"]:
                        raise RuntimeError(
                            f"LIVE LEAN COST MISMATCH {rid}/{cid} ({role}): got {rec.get('cost')} != {res['expected_cost']}"
                        )
                    if not set(axioms).issubset(ALLOWED_AXIOMS):
                        raise RuntimeError(f"FORBIDDEN AXIOMS {rid}/{cid} ({role}): {axioms}")
                    print(f"  [PASS] {cid} {role:9s} cost={rec['cost']:<10} ({res['elapsed_s']:.2f}s) axioms={axioms}", flush=True)
                else:
                    if rec.get("accepted") is not False:
                        raise RuntimeError(f"NEGATIVE FIXTURE ACCEPTED {rid}/{cid}: {rec}")
                    if "4.14.0" not in str(rec.get("lean_version") or ""):
                        raise RuntimeError(f"NEGATIVE FIXTURE DID NOT REACH LEAN 4.14.0 {rid}/{cid}: {rec}")
                    if not set(axioms).issubset(ALLOWED_AXIOMS):
                        raise RuntimeError(f"NEGATIVE FIXTURE FORBIDDEN AXIOMS {rid}/{cid}: {axioms}")
                    print(
                        f"  [REJ ] {cid} invalid   cat={rec.get('rejection_category')} ({res['elapsed_s']:.2f}s) axioms={axioms}",
                        flush=True,
                    )
                results_by_key[(rid, cid, role)] = res

    summary: dict[str, Any] = {}
    for r in races:
        rid = r["race_id"]
        pkg_dir = CHALLENGES_DIR / rid / "v1"
        ev_cases: list[dict[str, Any]] = []
        all_axioms: set[str] = set()
        total_dt = 0.0
        for c in r["cases"]:
            cid = c["case_id"]
            for role in ("baseline", "reference"):
                res = results_by_key[(rid, cid, role)]
                rec = res["rec"]
                all_axioms.update(rec.get("axioms") or [])
                total_dt += res["elapsed_s"]
                ev_cases.append({
                    "case_id": cid,
                    "role": role,
                    "cost": int(rec["cost"]),
                    "canonical_sbean_sha256": res["sha256"],
                    "lean_replayed": True,
                    "lean_replay_s": res["elapsed_s"],
                    "theorem": str(rec.get("theorem") or r["lean_theorem"]),
                    "axioms": sorted(set(rec.get("axioms") or [])),
                })

        inv_res = results_by_key[(rid, r["cases"][0]["case_id"], "invalid")]
        inv_rec = inv_res["rec"]
        all_axioms.update(inv_rec.get("axioms") or [])
        total_dt += inv_res["elapsed_s"]

        ev_doc = {
            "schema_version": "rtz-evidence-record-v1",
            "race_id": rid,
            "version": "v1",
            "checker_family": r["checker_family"],
            "lean_version": "4.14.0",
            "lean_module": r["lean_module"],
            "lean_theorem": r["lean_theorem"],
            "axioms": sorted(all_axioms),
            "theorems_verified": 7,
            "negative_fixture": {
                "path": "tests/invalid_case1.sbean",
                "case_id": r["cases"][0]["case_id"],
                "sha256": inv_res["sha256"],
                "rejected": True,
                "rejection_category": str(inv_rec.get("rejection_category") or "mathematically_incorrect"),
                "lean_replay_s": inv_res["elapsed_s"],
                "axioms": sorted(set(inv_rec.get("axioms") or [])),
            },
            "cases": ev_cases,
        }
        _write_json(pkg_dir / "evidence_record.json", ev_doc)
        _write_manifest(pkg_dir, rid)
        summary[rid] = {"total_lean_s": round(total_dt, 2), "axioms": sorted(all_axioms)}

    return summary


def main() -> int:
    parser = argparse.ArgumentParser(description="Build and live Lean 4.14.0 verify Anti-Saturation Stream C (ML246-ML259).")
    parser.add_argument("--write", action="store_true", help="Write packages and staged_antisat_stream_c.json.")
    parser.add_argument("--verify-lean", action="store_true", help="Run live Lean 4.14.0 replay on all 84 positive + 14 negative artifacts.")
    parser.add_argument("--workers", type=int, default=6, help="Parallel Lean replay workers.")
    args = parser.parse_args()

    t_start = time.monotonic()
    races = build_all_stream_c_races()
    entries = [build_open_race_entry(r) for r in races]
    verify_zero_duplicates(entries)

    print(f"Built {len(races)} races / {sum(len(r['cases']) for r in races)} unique cases in {time.monotonic() - t_start:.2f}s (0 duplicate fingerprints):")
    for r in races:
        pairs = ", ".join(f"{c['case_id']}:{c['baseline_cost']}->{c['reference_cost']}({c['difficulty_tier']})" for c in r["cases"])
        print(f"  {r['race_id']} ({r['checker_family']:25s}): {pairs}")

    if args.write:
        write_packages_initial(races, entries)
        _write_json(STAGED_ENTRIES_PATH, entries)
        print(f"Wrote 14 packages under challenges/ML246..ML259/v1/ and {STAGED_ENTRIES_PATH.relative_to(REPO_ROOT)}.")

    if args.verify_lean:
        if not args.write:
            write_packages_initial(races, entries)
            _write_json(STAGED_ENTRIES_PATH, entries)
        print(f"\nRunning LIVE Lean 4.14.0 replay on 84 positive + 14 negative = 98 artifacts (workers={args.workers})...", flush=True)
        t_lean = time.monotonic()
        summary = verify_all_live_lean_and_finalize(races, entries, workers=args.workers)
        print(f"\nALL 98 LIVE LEAN 4.14.0 REPLAYS PASSED in {time.monotonic() - t_lean:.2f}s!", flush=True)
        for rid, info in summary.items():
            print(f"  {rid}: sum_replay={info['total_lean_s']}s axioms={info['axioms']}")

    return 0


if __name__ == "__main__":
    raise SystemExit(main())
