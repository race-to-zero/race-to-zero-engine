# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Safe Bean v2 (#@kind alg) parsing, formatting, IR lowering, and Lean 4.14.0 replay
adapters for Stream 2 — Distributed Pretraining Parallelism & Non-Commutative Scans:

  1. MoEExpertPlacementRouting  (`moe_placement_routing`) — ML192, ML193, ML194
  2. MeshShardingSynthesis      (`mesh_sharding`)         — ML195, ML196, ML197
  3. NonCommPrefixCircuit       (`noncomm_prefix`)        — ML198, ML199, ML200
  4. BuddyRingAttentionBalance  (`buddy_ring_balance`)    — ML201, ML202, ML203
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Any, Mapping, Sequence

# ---------------------------------------------------------------------------
# Constants & safety ceilings
# ---------------------------------------------------------------------------

STREAM2_ALG_BLOCKS: frozenset[str] = frozenset({
    "moe_placement_routing",
    "mesh_sharding",
    "noncomm_prefix",
    "buddy_ring_balance",
})

MAX_MOE_EXPERTS = 64
MAX_MOE_GPUS = 64
MAX_MOE_NODES = 16
MAX_MOE_PLACEMENTS = 256
MAX_MOE_FLOWS = 512
MAX_MOE_TOKENS = 1_000_000

MAX_MESH_DIMS = 8
MAX_MESH_NODES = 128
MAX_MESH_STRAT_IDX = 256

MAX_PREFIX_LEAVES = 128
MAX_PREFIX_RANKS = 64
MAX_PREFIX_GATES = 512
MAX_PREFIX_TARGETS = 256

MAX_BUDDY_GPUS = 256
MAX_BUDDY_SEQS = 128


# ---------------------------------------------------------------------------
# AST Dataclasses
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class AlgMoEPlacementRoutingDecl:
    name: str
    experts: int
    gpus: int
    nodes: int
    placement: tuple[tuple[int, int], ...]          # (expert, gpu)
    flows: tuple[tuple[int, int, int, int], ...]    # (src_gpu, dst_gpu, expert, tokens)
    line: int
    col: int


@dataclass(frozen=True)
class AlgMeshShardingDecl:
    name: str
    nodes: int
    mesh: tuple[int, ...]
    assign: tuple[int, ...]
    line: int
    col: int


@dataclass(frozen=True)
class AlgNonCommPrefixDecl:
    name: str
    leaves: int
    ranks: int
    gates: tuple[tuple[int, int, int], ...]         # (left, right, rank)
    output_wires: tuple[int, ...]
    line: int
    col: int


@dataclass(frozen=True)
class AlgBuddyRingBalanceDecl:
    name: str
    gpus: int
    seqs: int
    groups: tuple[tuple[int, int, int], ...]        # (seq_idx, start, size)
    line: int
    col: int


Stream2AlgDecl = (
    AlgMoEPlacementRoutingDecl
    | AlgMeshShardingDecl
    | AlgNonCommPrefixDecl
    | AlgBuddyRingBalanceDecl
)


# ---------------------------------------------------------------------------
# Helpers
# ---------------------------------------------------------------------------

def _parse_nat_list(
    cur: Any, label: str, err_cls: type[Exception], *, max_len: int, max_val: int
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


def _lean_opt_nat(v: int | None) -> str:
    return "none" if v is None else f"some {int(v)}"


# ---------------------------------------------------------------------------
# Parser hook
# ---------------------------------------------------------------------------

def parse_stream2_decl(
    kw: str,
    cur: Any,
    tok: Any,
    seen_decl_names: set[str],
    err_cls: type[Exception],
) -> tuple[Stream2AlgDecl, int] | None:
    if kw not in STREAM2_ALG_BLOCKS:
        return None

    if kw == "moe_placement_routing":
        cur.advance()
        ntok = cur.expect_ident("moe_placement_routing name")
        if ntok.text in seen_decl_names:
            raise err_cls(f"Duplicate declaration name {ntok.text!r}", line=ntok.line, col=ntok.col)
        cur.expect_punct("(")
        cur.expect_kw("experts")
        cur.expect_punct(":")
        n_exp, et = cur.expect_nat("moe_placement_routing experts", max_val=MAX_MOE_EXPERTS)
        if n_exp < 1:
            raise err_cls("moe_placement_routing experts must be >= 1", line=et.line, col=et.col)
        cur.expect_punct(",")
        cur.expect_kw("gpus")
        cur.expect_punct(":")
        n_gpu, gt = cur.expect_nat("moe_placement_routing gpus", max_val=MAX_MOE_GPUS)
        if n_gpu < 1:
            raise err_cls("moe_placement_routing gpus must be >= 1", line=gt.line, col=gt.col)
        cur.expect_punct(",")
        cur.expect_kw("nodes")
        cur.expect_punct(":")
        n_nodes, ndt = cur.expect_nat("moe_placement_routing nodes", max_val=MAX_MOE_NODES)
        if n_nodes < 1:
            raise err_cls("moe_placement_routing nodes must be >= 1", line=ndt.line, col=ndt.col)
        cur.expect_punct(")")
        cur.expect_punct("{")

        placement: list[tuple[int, int]] = []
        flows: list[tuple[int, int, int, int]] = []
        while cur.peek().text != "}":
            st = cur.expect_ident("moe_placement_routing statement")
            if st.text == "place":
                cur.expect_punct("(")
                cur.expect_kw("e")
                cur.expect_punct(":")
                ev, _ = cur.expect_nat("place.e", max_val=MAX_MOE_EXPERTS)
                cur.expect_punct(",")
                cur.expect_kw("g")
                cur.expect_punct(":")
                gv, _ = cur.expect_nat("place.g", max_val=MAX_MOE_GPUS)
                cur.expect_punct(")")
                cur.expect_punct(";")
                if len(placement) >= MAX_MOE_PLACEMENTS:
                    raise err_cls(f"moe_placement_routing exceeds {MAX_MOE_PLACEMENTS} placements", line=st.line, col=st.col)
                placement.append((ev, gv))
            elif st.text == "route":
                cur.expect_punct("(")
                cur.expect_kw("u")
                cur.expect_punct(":")
                uv, _ = cur.expect_nat("route.u", max_val=MAX_MOE_GPUS)
                cur.expect_punct(",")
                cur.expect_kw("g")
                cur.expect_punct(":")
                gv, _ = cur.expect_nat("route.g", max_val=MAX_MOE_GPUS)
                cur.expect_punct(",")
                cur.expect_kw("e")
                cur.expect_punct(":")
                ev, _ = cur.expect_nat("route.e", max_val=MAX_MOE_EXPERTS)
                cur.expect_punct(",")
                cur.expect_kw("tokens")
                cur.expect_punct(":")
                tv, _ = cur.expect_nat("route.tokens", max_val=MAX_MOE_TOKENS)
                cur.expect_punct(")")
                cur.expect_punct(";")
                if len(flows) >= MAX_MOE_FLOWS:
                    raise err_cls(f"moe_placement_routing exceeds {MAX_MOE_FLOWS} route entries", line=st.line, col=st.col)
                flows.append((uv, gv, ev, tv))
            else:
                raise err_cls(f"Unsupported statement {st.text!r} in moe_placement_routing", line=st.line, col=st.col)
        cur.expect_punct("}")
        decl = AlgMoEPlacementRoutingDecl(
            ntok.text, n_exp, n_gpu, n_nodes, tuple(placement), tuple(flows), tok.line, tok.col
        )
        return decl, 1 + len(placement) + len(flows)

    if kw == "mesh_sharding":
        cur.advance()
        ntok = cur.expect_ident("mesh_sharding name")
        if ntok.text in seen_decl_names:
            raise err_cls(f"Duplicate declaration name {ntok.text!r}", line=ntok.line, col=ntok.col)
        cur.expect_punct("(")
        cur.expect_kw("nodes")
        cur.expect_punct(":")
        n_nodes, nt = cur.expect_nat("mesh_sharding nodes", max_val=MAX_MESH_NODES)
        if n_nodes < 1:
            raise err_cls("mesh_sharding nodes must be >= 1", line=nt.line, col=nt.col)
        cur.expect_punct(",")
        cur.expect_kw("mesh")
        cur.expect_punct(":")
        mesh = _parse_nat_list(cur, "mesh_sharding mesh", err_cls, max_len=MAX_MESH_DIMS, max_val=1024)
        if not mesh or any(d < 1 for d in mesh):
            raise err_cls("mesh_sharding mesh must be non-empty positive dimensions", line=tok.line, col=tok.col)
        cur.expect_punct(")")
        cur.expect_punct("{")

        assign: tuple[int, ...] | None = None
        while cur.peek().text != "}":
            st = cur.expect_ident("mesh_sharding statement")
            if st.text == "assign":
                if assign is not None:
                    raise err_cls("Duplicate assign statement in mesh_sharding", line=st.line, col=st.col)
                assign = _parse_nat_list(cur, "mesh_sharding assign", err_cls, max_len=MAX_MESH_NODES, max_val=MAX_MESH_STRAT_IDX)
                cur.expect_punct(";")
            else:
                raise err_cls(f"Unsupported statement {st.text!r} in mesh_sharding", line=st.line, col=st.col)
        cur.expect_punct("}")
        if assign is None:
            raise err_cls("mesh_sharding requires an assign statement", line=tok.line, col=tok.col)
        decl_m = AlgMeshShardingDecl(ntok.text, n_nodes, mesh, assign, tok.line, tok.col)
        return decl_m, 1 + len(mesh) + len(assign)

    if kw == "noncomm_prefix":
        cur.advance()
        ntok = cur.expect_ident("noncomm_prefix name")
        if ntok.text in seen_decl_names:
            raise err_cls(f"Duplicate declaration name {ntok.text!r}", line=ntok.line, col=ntok.col)
        cur.expect_punct("(")
        cur.expect_kw("leaves")
        cur.expect_punct(":")
        n_leaves, lt = cur.expect_nat("noncomm_prefix leaves", max_val=MAX_PREFIX_LEAVES)
        if n_leaves < 2:
            raise err_cls("noncomm_prefix leaves must be >= 2", line=lt.line, col=lt.col)
        cur.expect_punct(",")
        cur.expect_kw("ranks")
        cur.expect_punct(":")
        n_ranks, rt = cur.expect_nat("noncomm_prefix ranks", max_val=MAX_PREFIX_RANKS)
        if n_ranks < 1:
            raise err_cls("noncomm_prefix ranks must be >= 1", line=rt.line, col=rt.col)
        cur.expect_punct(")")
        cur.expect_punct("{")

        gates: list[tuple[int, int, int]] = []
        output_wires: tuple[int, ...] | None = None
        while cur.peek().text != "}":
            st = cur.expect_ident("noncomm_prefix statement")
            if st.text == "combine":
                cur.expect_punct("(")
                cur.expect_kw("l")
                cur.expect_punct(":")
                lv, _ = cur.expect_nat("combine.l", max_val=MAX_PREFIX_LEAVES + MAX_PREFIX_GATES)
                cur.expect_punct(",")
                cur.expect_kw("r")
                cur.expect_punct(":")
                rv, _ = cur.expect_nat("combine.r", max_val=MAX_PREFIX_LEAVES + MAX_PREFIX_GATES)
                cur.expect_punct(",")
                cur.expect_kw("rank")
                cur.expect_punct(":")
                rkv, _ = cur.expect_nat("combine.rank", max_val=MAX_PREFIX_RANKS)
                cur.expect_punct(")")
                cur.expect_punct(";")
                if len(gates) >= MAX_PREFIX_GATES:
                    raise err_cls(f"noncomm_prefix exceeds {MAX_PREFIX_GATES} gates", line=st.line, col=st.col)
                gates.append((lv, rv, rkv))
            elif st.text == "outputs":
                if output_wires is not None:
                    raise err_cls("Duplicate outputs statement in noncomm_prefix", line=st.line, col=st.col)
                output_wires = _parse_nat_list(
                    cur, "noncomm_prefix outputs", err_cls,
                    max_len=MAX_PREFIX_TARGETS, max_val=MAX_PREFIX_LEAVES + MAX_PREFIX_GATES
                )
                cur.expect_punct(";")
            else:
                raise err_cls(f"Unsupported statement {st.text!r} in noncomm_prefix", line=st.line, col=st.col)
        cur.expect_punct("}")
        if output_wires is None or not output_wires:
            raise err_cls("noncomm_prefix requires non-empty outputs", line=tok.line, col=tok.col)
        decl_p = AlgNonCommPrefixDecl(ntok.text, n_leaves, n_ranks, tuple(gates), output_wires, tok.line, tok.col)
        return decl_p, 1 + len(gates) + len(output_wires)

    if kw == "buddy_ring_balance":
        cur.advance()
        ntok = cur.expect_ident("buddy_ring_balance name")
        if ntok.text in seen_decl_names:
            raise err_cls(f"Duplicate declaration name {ntok.text!r}", line=ntok.line, col=ntok.col)
        cur.expect_punct("(")
        cur.expect_kw("gpus")
        cur.expect_punct(":")
        n_gpus, gt = cur.expect_nat("buddy_ring_balance gpus", max_val=MAX_BUDDY_GPUS)
        if n_gpus < 2:
            raise err_cls("buddy_ring_balance gpus must be >= 2", line=gt.line, col=gt.col)
        cur.expect_punct(",")
        cur.expect_kw("seqs")
        cur.expect_punct(":")
        n_seqs, st_tok = cur.expect_nat("buddy_ring_balance seqs", max_val=MAX_BUDDY_SEQS)
        if n_seqs < 1:
            raise err_cls("buddy_ring_balance seqs must be >= 1", line=st_tok.line, col=st_tok.col)
        cur.expect_punct(")")
        cur.expect_punct("{")

        groups: list[tuple[int, int, int]] = []
        seen_seqs: set[int] = set()
        while cur.peek().text != "}":
            cur.expect_kw("group")
            cur.expect_punct("(")
            cur.expect_kw("seq")
            cur.expect_punct(":")
            sq, sqt = cur.expect_nat("group.seq", max_val=n_seqs - 1)
            cur.expect_punct(",")
            cur.expect_kw("start")
            cur.expect_punct(":")
            sv, _ = cur.expect_nat("group.start", max_val=MAX_BUDDY_GPUS)
            cur.expect_punct(",")
            cur.expect_kw("size")
            cur.expect_punct(":")
            gv, _ = cur.expect_nat("group.size", max_val=MAX_BUDDY_GPUS)
            cur.expect_punct(")")
            cur.expect_punct(";")
            if sq in seen_seqs:
                raise err_cls(f"Duplicate group entry for seq {sq}", line=sqt.line, col=sqt.col)
            seen_seqs.add(sq)
            groups.append((sq, sv, gv))
        cur.expect_punct("}")
        if len(groups) != n_seqs:
            raise err_cls(
                f"buddy_ring_balance requires exactly {n_seqs} group entries (got {len(groups)})",
                line=tok.line,
                col=tok.col,
            )
        groups.sort(key=lambda item: item[0])
        decl_b = AlgBuddyRingBalanceDecl(ntok.text, n_gpus, n_seqs, tuple(groups), tok.line, tok.col)
        return decl_b, 1 + len(groups)

    return None


# ---------------------------------------------------------------------------
# Formatter hook
# ---------------------------------------------------------------------------

def format_stream2_decl(d: Any) -> list[str] | None:
    if isinstance(d, AlgMoEPlacementRoutingDecl):
        lines = [
            f"  moe_placement_routing {d.name}(experts: {d.experts}, gpus: {d.gpus}, nodes: {d.nodes}) {{"
        ]
        for e, g in d.placement:
            lines.append(f"    place(e: {e}, g: {g});")
        for u, g, e, t in d.flows:
            lines.append(f"    route(u: {u}, g: {g}, e: {e}, tokens: {t});")
        lines.append("  }")
        return lines

    if isinstance(d, AlgMeshShardingDecl):
        mesh_s = ", ".join(str(x) for x in d.mesh)
        assign_s = ", ".join(str(x) for x in d.assign)
        return [
            f"  mesh_sharding {d.name}(nodes: {d.nodes}, mesh: [{mesh_s}]) {{",
            f"    assign [{assign_s}];",
            "  }",
        ]

    if isinstance(d, AlgNonCommPrefixDecl):
        lines = [f"  noncomm_prefix {d.name}(leaves: {d.leaves}, ranks: {d.ranks}) {{"]
        for lv, rv, rkv in d.gates:
            lines.append(f"    combine(l: {lv}, r: {rv}, rank: {rkv});")
        lines.append(f"    outputs [{', '.join(str(w) for w in d.output_wires)}];")
        lines.append("  }")
        return lines

    if isinstance(d, AlgBuddyRingBalanceDecl):
        lines = [f"  buddy_ring_balance {d.name}(gpus: {d.gpus}, seqs: {d.seqs}) {{"]
        for sq, sv, gv in d.groups:
            lines.append(f"    group(seq: {sq}, start: {sv}, size: {gv});")
        lines.append("  }")
        return lines

    return None


# ---------------------------------------------------------------------------
# IR lowering hooks
# ---------------------------------------------------------------------------

def lower_stream2_decl_to_ir(decl: Any) -> dict[str, Any] | None:
    if isinstance(decl, AlgMoEPlacementRoutingDecl):
        return {
            "decl": "moe_placement_routing",
            "name": decl.name,
            "experts": decl.experts,
            "gpus": decl.gpus,
            "nodes": decl.nodes,
            "placement": [[e, g] for e, g in decl.placement],
            "flows": [{"u": u, "g": g, "e": e, "tokens": t} for u, g, e, t in decl.flows],
        }

    if isinstance(decl, AlgMeshShardingDecl):
        return {
            "decl": "mesh_sharding",
            "name": decl.name,
            "nodes": decl.nodes,
            "mesh": list(decl.mesh),
            "assign": list(decl.assign),
        }

    if isinstance(decl, AlgNonCommPrefixDecl):
        return {
            "decl": "noncomm_prefix",
            "name": decl.name,
            "leaves": decl.leaves,
            "ranks": decl.ranks,
            "gates": [{"l": lv, "r": rv, "rank": rkv} for lv, rv, rkv in decl.gates],
            "output_wires": list(decl.output_wires),
        }

    if isinstance(decl, AlgBuddyRingBalanceDecl):
        return {
            "decl": "buddy_ring_balance",
            "name": decl.name,
            "gpus": decl.gpus,
            "seqs": decl.seqs,
            "groups": [{"seq": sq, "start": sv, "size": gv} for sq, sv, gv in decl.groups],
        }

    return None


_STREAM2_BLOCK_TO_CLS: dict[str, type[Any]] = {
    "moe_placement_routing": AlgMoEPlacementRoutingDecl,
    "mesh_sharding": AlgMeshShardingDecl,
    "noncomm_prefix": AlgNonCommPrefixDecl,
    "buddy_ring_balance": AlgBuddyRingBalanceDecl,
}


def lower_open_race_stream2(
    alg_block: str,
    mod: Any,
    case_id: str,
    race: str,
    err_cls: type[Exception],
) -> dict[str, Any] | None:
    cls = _STREAM2_BLOCK_TO_CLS.get(alg_block)
    if cls is None:
        return None
    blocks = [d for d in mod.decls if isinstance(d, cls)]
    if len(blocks) != 1 or len(mod.decls) != 1:
        raise err_cls(
            f"{race} requires exactly 1 {alg_block} declaration",
            line=mod.line,
            col=mod.col,
        )
    ir = lower_stream2_decl_to_ir(blocks[0])
    assert ir is not None
    ir.pop("decl", None)
    ir.pop("name", None)
    return {"case_id": case_id, **ir}


# ---------------------------------------------------------------------------
# Python reference semantics + Lean 4.14.0 replay snippet builder
# ---------------------------------------------------------------------------

def _is_pow2(n: int) -> bool:
    return n > 0 and (n & (n - 1)) == 0


def build_stream2_lean_snippet(
    family: str,
    alg_block: str,
    submode: str | None,
    rid: str,
    case_id: str,
    spec: Mapping[str, Any],
    plan: Mapping[str, Any],
    err_cls: type[Exception],
) -> tuple[bool, int, str | None, str, list[str], str] | None:
    """Verify a Stream 2 plan in Python and build a self-contained Lean 4.14.0 replay snippet."""

    # 1. MoEExpertPlacementRouting
    if family == "MoEExpertPlacementRouting" and alg_block == "moe_placement_routing":
        E = int(spec["num_experts"])
        G = int(spec["num_gpus"])
        N = int(spec["num_nodes"])
        gpu_node = [int(x) for x in spec["gpu_node"]]
        gpu_slot_cap = [int(x) for x in spec["gpu_slot_cap"]]
        rep_budget = int(spec["replica_budget"])
        rep_cap = int(spec.get("rep_cap", 0))
        alpha = int(spec["alpha"])
        beta_intra = int(spec["beta_intra"])
        beta_inter = int(spec["beta_inter"])
        demands = [(int(d["u"]), int(d["e"]), int(d["tokens"])) for d in spec["demands"]]
        max_mk = int(spec["max_makespan"])

        if int(plan["experts"]) != E or int(plan["gpus"]) != G or int(plan["nodes"]) != N:
            raise err_cls("moe_placement_routing experts/gpus/nodes mismatch with spec.")

        placement = [(int(p[0]), int(p[1])) for p in plan["placement"]]
        flows = [(int(f["u"]), int(f["g"]), int(f["e"]), int(f["tokens"])) for f in plan["flows"]]

        dem_map: dict[tuple[int, int], int] = {}
        ok = (
            E > 0 and G > 0 and N > 0
            and len(gpu_node) == G and all(0 <= nd < N for nd in gpu_node)
            and len(gpu_slot_cap) == G and all(c > 0 for c in gpu_slot_cap)
            and rep_budget >= E
        )
        err_msg: str | None = None if ok else "MoE spec invalid."
        if ok:
            for u, e, t in demands:
                if not (0 <= u < G and 0 <= e < E and t > 0) or (u, e) in dem_map:
                    ok, err_msg = False, "Duplicate or invalid demand in spec."
                    break
                dem_map[(u, e)] = t
        placed_set: set[tuple[int, int]] = set()
        if ok:
            for e, g in placement:
                if not (0 <= e < E and 0 <= g < G):
                    ok, err_msg = False, f"Placement ({e}, {g}) out of bounds."
                    break
                if (e, g) in placed_set:
                    ok, err_msg = False, f"Duplicate placement ({e}, {g})."
                    break
                placed_set.add((e, g))
        if ok and len(placement) > rep_budget:
            ok, err_msg = False, f"Replica count {len(placement)} exceeds budget {rep_budget}."
        if ok:
            for e in range(E):
                if sum(1 for pe, _ in placement if pe == e) < 1:
                    ok, err_msg = False, f"Expert {e} is not placed on any GPU."
                    break
        if ok:
            for g in range(G):
                cnt = sum(1 for _, pg in placement if pg == g)
                if cnt > gpu_slot_cap[g]:
                    ok, err_msg = False, f"GPU {g} hosts {cnt} experts > slot cap {gpu_slot_cap[g]}."
                    break
        flow_sums: dict[tuple[int, int], int] = {}
        rep_loads: dict[tuple[int, int], int] = {}
        if ok:
            for u, g, e, t in flows:
                if not (0 <= u < G and 0 <= g < G and 0 <= e < E and t > 0):
                    ok, err_msg = False, f"Invalid flow ({u},{g},{e},{t})."
                    break
                if (e, g) not in placed_set:
                    ok, err_msg = False, f"Flow routes expert {e} to unplaced GPU {g}."
                    break
                if (u, e) not in dem_map:
                    ok, err_msg = False, f"Flow for zero-demand pair ({u}, {e})."
                    break
                flow_sums[(u, e)] = flow_sums.get((u, e), 0) + t
                rep_loads[(e, g)] = rep_loads.get((e, g), 0) + t
        if ok:
            for (u, e), d_tok in dem_map.items():
                if flow_sums.get((u, e), 0) != d_tok:
                    ok, err_msg = False, f"Demand conservation failed for ({u},{e}): got {flow_sums.get((u,e),0)} != {d_tok}."
                    break
        if ok and rep_cap > 0:
            for e, g in placement:
                if rep_loads.get((e, g), 0) > rep_cap:
                    ok, err_msg = False, f"Replica ({e},{g}) load {rep_loads[(e,g)]} > rep_cap {rep_cap}."
                    break

        makespan = 0
        for g in range(G):
            comp = sum(t for _, dg, _, t in flows if dg == g)
            intra = sum(t for u, dg, _, t in flows if dg == g and u != g and gpu_node[u] == gpu_node[g])
            inter = sum(t for u, dg, _, t in flows if dg == g and gpu_node[u] != gpu_node[g])
            lat = alpha * comp + beta_intra * intra + beta_inter * inter
            if lat > makespan:
                makespan = lat
        if ok and makespan > max_mk:
            ok, err_msg = False, f"Makespan {makespan} > max_makespan {max_mk}."

        cost = makespan
        dem_lit = "[" + ", ".join(
            f"{{ srcGpu := {u}, expert := {e}, tokens := {t} }}" for u, e, t in demands
        ) + "]"
        pl_lit = "[" + ", ".join(f"({e}, {g})" for e, g in placement) + "]"
        fl_lit = "[" + ", ".join(
            f"{{ srcGpu := {u}, dstGpu := {g}, expert := {e}, tokens := {t} }}" for u, g, e, t in flows
        ) + "]"
        thm = "RaceToZero.Families.MoEExpertPlacementRouting.checkMoEPlacementRouting_sound"
        exp_b = "true" if ok else "false"
        snippet_lines = [
            "import RaceToZero.Families.MoEExpertPlacementRouting",
            "open RaceToZero.Families.MoEExpertPlacementRouting",
            "set_option maxHeartbeats 32000000",
            "set_option maxRecDepth 16384",
            "private def replaySpec : MoESpec :=",
            f"  {{ numExperts := {E}, numGpus := {G}, numNodes := {N}, "
            f"gpuNode := {_lean_nat_list(gpu_node)}, gpuSlotCap := {_lean_nat_list(gpu_slot_cap)}, "
            f"replicaBudget := {rep_budget}, repCap := {rep_cap}, "
            f"alpha := {alpha}, betaIntra := {beta_intra}, betaInter := {beta_inter}, "
            f"demands := {dem_lit}, maxMakespan := {max_mk} }}",
            "private def replayPlan : MoEPlan :=",
            f"  {{ placement := {pl_lit}, flows := {fl_lit} }}",
            f"theorem replay_check : checkMoEPlacementRouting replaySpec replayPlan {cost} = {exp_b} := by decide",
            "#print axioms replay_check",
            f"#print axioms {thm}",
            "",
        ]
        return ok, cost, err_msg, "\n".join(snippet_lines), ["replay_check", thm], thm

    # 2. MeshShardingSynthesis
    if family == "MeshShardingSynthesis" and alg_block == "mesh_sharding":
        mesh_dims = [int(x) for x in spec["mesh_dims"]]
        V = int(spec["num_nodes"])
        node_strats = spec["node_strategies"]
        fixed_nodes = [(int(p[0]), int(p[1])) for p in spec["fixed_nodes"]]
        edges = spec["edges"]
        act_cuts = [[int(v) for v in cut] for cut in spec["act_cuts"]]
        param_cap = int(spec["param_cap"])
        act_cap = int(spec["act_cap"])
        max_cost = int(spec["max_cost"])

        if int(plan["nodes"]) != V or [int(x) for x in plan["mesh"]] != mesh_dims:
            raise err_cls("mesh_sharding nodes/mesh mismatch with spec.")
        assign = [int(x) for x in plan["assign"]]

        ok = (
            bool(mesh_dims) and all(d > 0 for d in mesh_dims)
            and V > 0 and len(node_strats) == V and all(len(ss) > 0 for ss in node_strats)
            and len(assign) == V
        )
        err_msg = None if ok else "mesh_sharding spec or assignment length mismatch."
        if ok:
            for v, s in enumerate(assign):
                if not (0 <= s < len(node_strats[v])):
                    ok, err_msg = False, f"Node {v} strategy {s} out of range [0, {len(node_strats[v])})."
                    break
        if ok:
            for fv, req in fixed_nodes:
                if assign[fv] != req:
                    ok, err_msg = False, f"Fixed node {fv} requires strategy {req}, got {assign[fv]}."
                    break
        tot_param = 0
        tot_comp = 0
        if ok:
            for v, s in enumerate(assign):
                st = node_strats[v][s]
                tot_param += int(st["param_mem"])
                tot_comp += int(st["comp_cost"])
            if tot_param > param_cap:
                ok, err_msg = False, f"Parameter memory {tot_param} exceeds cap {param_cap}."
        if ok:
            for ci, cut in enumerate(act_cuts):
                c_act = sum(int(node_strats[v][assign[v]]["act_mem"]) for v in cut)
                if c_act > act_cap:
                    ok, err_msg = False, f"Activation cut {ci} memory {c_act} exceeds cap {act_cap}."
                    break
        tot_redist = 0
        if ok:
            for ei, e in enumerate(edges):
                u, v = int(e["src"]), int(e["dst"])
                sc, dc = int(e["src_count"]), int(e["dst_count"])
                tbl = e["redist_table"]
                su, sv = assign[u], assign[v]
                if not (0 <= su < sc and 0 <= sv < dc) or len(tbl) != sc * dc:
                    ok, err_msg = False, f"Edge {ei} table/index mismatch."
                    break
                rc = tbl[su * dc + sv]
                if rc is None:
                    ok, err_msg = False, f"Forbidden sharding transition ({su} -> {sv}) on edge ({u} -> {v})."
                    break
                tot_redist += int(rc)
        cost = tot_comp + tot_redist if ok else 0
        if ok and cost > max_cost:
            ok, err_msg = False, f"Total cost {cost} exceeds max_cost {max_cost}."

        strats_lit = "[" + ", ".join(
            "[" + ", ".join(
                f"{{ compCost := {int(st['comp_cost'])}, paramMem := {int(st['param_mem'])}, "
                f"actMem := {int(st['act_mem'])}, outPlacementId := {int(st['out_placement_id'])} }}"
                for st in ss
            ) + "]"
            for ss in node_strats
        ) + "]"
        fixed_lit = "[" + ", ".join(f"({fv}, {req})" for fv, req in fixed_nodes) + "]"
        edges_lit = "[" + ", ".join(
            f"{{ src := {int(e['src'])}, dst := {int(e['dst'])}, "
            f"srcCount := {int(e['src_count'])}, dstCount := {int(e['dst_count'])}, "
            f"redistTable := [" + ", ".join(_lean_opt_nat(x) for x in e["redist_table"]) + "] }"
            for e in edges
        ) + "]"
        cuts_lit = "[" + ", ".join(_lean_nat_list(c) for c in act_cuts) + "]"
        thm = "RaceToZero.Families.MeshShardingSynthesis.checkMeshSharding_sound"
        exp_b = "true" if ok else "false"
        snippet_lines = [
            "import RaceToZero.Families.MeshShardingSynthesis",
            "open RaceToZero.Families.MeshShardingSynthesis",
            "set_option maxHeartbeats 32000000",
            "set_option maxRecDepth 16384",
            "private def replaySpec : MeshSpec :=",
            f"  {{ meshDims := {_lean_nat_list(mesh_dims)}, numNodes := {V}, "
            f"nodeStrategies := {strats_lit}, fixedNodes := {fixed_lit}, "
            f"edges := {edges_lit}, actCuts := {cuts_lit}, "
            f"paramCap := {param_cap}, actCap := {act_cap}, maxCost := {max_cost} }}",
            f"private def replayAssign : List Nat := {_lean_nat_list(assign)}",
            f"theorem replay_check : checkMeshSharding replaySpec replayAssign {cost} = {exp_b} := by decide",
            "#print axioms replay_check",
            f"#print axioms {thm}",
            "",
        ]
        return ok, cost, err_msg, "\n".join(snippet_lines), ["replay_check", thm], thm

    # 3. NonCommPrefixCircuit
    if family == "NonCommPrefixCircuit" and alg_block == "noncomm_prefix":
        n_leaves = int(spec["num_leaves"])
        targets = spec["targets"]
        max_depth = int(spec["max_depth"])
        max_fanout = int(spec["max_fanout"])
        max_live = int(spec["max_live_buffers"])
        num_ranks = int(spec["num_ranks"])
        leaf_ranks = [int(x) for x in spec["leaf_ranks"]]
        gate_w = int(spec["gate_weight"])
        comm_w = int(spec["comm_weight"])
        max_cost = int(spec["max_cost"])

        if int(plan["leaves"]) != n_leaves or int(plan["ranks"]) != num_ranks:
            raise err_cls("noncomm_prefix leaves/ranks mismatch with spec.")
        gates = [(int(g["l"]), int(g["r"]), int(g["rank"])) for g in plan["gates"]]
        out_wires = [int(w) for w in plan["output_wires"]]

        ok = (
            n_leaves >= 2 and bool(targets) and num_ranks >= 1
            and max_fanout >= 1 and max_live >= 1 and gate_w >= 1
            and len(leaf_ranks) == n_leaves and all(0 <= rk < num_ranks for rk in leaf_ranks)
            and len(out_wires) == len(targets)
        )
        err_msg = None if ok else "noncomm_prefix spec or output length invalid."

        infos: list[tuple[int, int, int, int]] = [(i, i, 0, leaf_ranks[i]) for i in range(n_leaves)]
        if ok:
            for gi, (lv, rv, rk) in enumerate(gates):
                if not (0 <= rk < num_ranks):
                    ok, err_msg = False, f"Gate {gi} rank {rk} out of range."
                    break
                if not (0 <= lv < len(infos) and 0 <= rv < len(infos)):
                    ok, err_msg = False, f"Gate {gi} wire reference ({lv}, {rv}) not strictly acyclic."
                    break
                il_lo, il_hi, il_d, _ = infos[lv]
                ir_lo, ir_hi, ir_d, _ = infos[rv]
                if il_hi + 1 != ir_lo:
                    ok, err_msg = False, f"Gate {gi} violates non-commutative contiguous abutment: [{il_lo},{il_hi}] ⊗ [{ir_lo},{ir_hi}]."
                    break
                infos.append((il_lo, ir_hi, max(il_d, ir_d) + 1, rk))

        if ok:
            for oi, (ow, tg) in enumerate(zip(out_wires, targets)):
                if not (0 <= ow < len(infos)):
                    ok, err_msg = False, f"Output {oi} wire {ow} out of range."
                    break
                lo, hi, _, rk = infos[ow]
                if lo != int(tg["lo"]) or hi != int(tg["hi"]):
                    ok, err_msg = False, f"Output {oi} interval [{lo},{hi}] != [{tg['lo']},{tg['hi']}]."
                    break
                req_rk = tg.get("req_rank")
                if req_rk is not None and rk != int(req_rk):
                    ok, err_msg = False, f"Output {oi} rank {rk} != required rank {req_rk}."
                    break
        if ok:
            for wi, (_, _, d, _) in enumerate(infos):
                if d > max_depth:
                    ok, err_msg = False, f"Wire {wi} depth {d} exceeds max_depth {max_depth}."
                    break
        if ok:
            total_w = n_leaves + len(gates)
            fanout = [0] * total_w
            for lv, rv, _ in gates:
                fanout[lv] += 1
                fanout[rv] += 1
            for wi, fo in enumerate(fanout):
                if fo > max_fanout:
                    ok, err_msg = False, f"Wire {wi} fanout {fo} exceeds max_fanout {max_fanout}."
                    break
        if ok:
            out_set = set(out_wires)
            for t in range(len(gates)):
                used_ge = set()
                for lv, rv, _ in gates[t:]:
                    used_ge.add(lv)
                    used_ge.add(rv)
                live = sum(
                    1 for j in range(t + 1)
                    if (n_leaves + j) in out_set or (n_leaves + j) in used_ge
                )
                if live > max_live:
                    ok, err_msg = False, f"Step {t} live buffers {live} exceeds max_live_buffers {max_live}."
                    break

        cost = 0
        if ok:
            for lv, rv, rk in gates:
                rl = infos[lv][3]
                rr = infos[rv][3]
                xfer = (1 if rl != rk else 0) + (1 if rr != rk else 0)
                cost += gate_w + comm_w * xfer
            if cost > max_cost:
                ok, err_msg = False, f"Circuit cost {cost} exceeds max_cost {max_cost}."

        targets_lit = "[" + ", ".join(
            f"{{ lo := {int(tg['lo'])}, hi := {int(tg['hi'])}, reqRank := {_lean_opt_nat(tg.get('req_rank'))} }}"
            for tg in targets
        ) + "]"
        gates_lit = "[" + ", ".join(
            f"{{ left := {lv}, right := {rv}, rank := {rk} }}" for lv, rv, rk in gates
        ) + "]"
        thm = "RaceToZero.Families.NonCommPrefixCircuit.checkNonCommPrefix_sound"
        exp_b = "true" if ok else "false"
        snippet_lines = [
            "import RaceToZero.Families.NonCommPrefixCircuit",
            "open RaceToZero.Families.NonCommPrefixCircuit",
            "set_option maxHeartbeats 32000000",
            "set_option maxRecDepth 16384",
            "private def replaySpec : NonCommPrefixSpec :=",
            f"  {{ numLeaves := {n_leaves}, targets := {targets_lit}, "
            f"maxDepth := {max_depth}, maxFanout := {max_fanout}, maxLiveBuffers := {max_live}, "
            f"numRanks := {num_ranks}, leafRanks := {_lean_nat_list(leaf_ranks)}, "
            f"gateWeight := {gate_w}, commWeight := {comm_w}, maxCost := {max_cost} }}",
            "private def replayCirc : PrefixCircuit :=",
            f"  {{ gates := {gates_lit}, outputWires := {_lean_nat_list(out_wires)} }}",
            f"theorem replay_check : checkNonCommPrefix replaySpec replayCirc {cost} = {exp_b} := by decide",
            "#print axioms replay_check",
            f"#print axioms {thm}",
            "",
        ]
        return ok, cost, err_msg, "\n".join(snippet_lines), ["replay_check", thm], thm

    # 4. BuddyRingAttentionBalance
    if family == "BuddyRingAttentionBalance" and alg_block == "buddy_ring_balance":
        N = int(spec["num_gpus"])
        seq_lengths = [int(x) for x in spec["seq_lengths"]]
        alpha = int(spec["chunk_align"])
        tol_t = int(spec["tol_t_num"])
        tol_w = int(spec["tol_w_num"])
        tol_den = int(spec["tol_den"])
        max_cost = int(spec["max_cost"])

        if int(plan["gpus"]) != N or int(plan["seqs"]) != len(seq_lengths):
            raise err_cls("buddy_ring_balance gpus/seqs mismatch with spec.")
        groups = [(int(g["start"]), int(g["size"])) for g in sorted(plan["groups"], key=lambda x: int(x["seq"]))]

        ok = (
            _is_pow2(N) and N >= 2 and alpha > 0 and tol_den > 0
            and bool(seq_lengths) and all(L > 0 for L in seq_lengths)
            and len(groups) == len(seq_lengths)
        )
        err_msg = None if ok else "buddy_ring_balance spec invalid."
        if ok:
            for i, (L, (s, g)) in enumerate(zip(seq_lengths, groups)):
                if not (_is_pow2(g) and 1 <= g <= N):
                    ok, err_msg = False, f"Seq {i} group size {g} is not a power of 2 in [1, {N}]."
                    break
                if s % g != 0 or s + g > N:
                    ok, err_msg = False, f"Seq {i} buddy group ({s}, {g}) misaligned for N={N}."
                    break
                if g > 1 and L % (alpha * g) != 0:
                    ok, err_msg = False, f"Seq {i} length {L} not divisible by alpha*g={alpha*g}."
                    break
        sum_l = sum(seq_lengths)
        sum_a = sum(L * (L + 1) // 2 for L in seq_lengths)
        if ok:
            for r in range(N):
                t_load = sum(L * (N // g) for L, (s, g) in zip(seq_lengths, groups) if s <= r < s + g and g > 0)
                w_load = sum((L * (L + 1) // 2) * (N // g) for L, (s, g) in zip(seq_lengths, groups) if s <= r < s + g and g > 0)
                if abs(t_load - sum_l) * tol_den > sum_l * tol_t:
                    ok, err_msg = False, f"Rank {r} linear token load deviation exceeds tol_T."
                    break
                if abs(w_load - sum_a) * tol_den > sum_a * tol_w:
                    ok, err_msg = False, f"Rank {r} quadratic causal load deviation exceeds tol_W."
                    break
        cost = sum(L * (g - 1) * (N // g) for L, (_, g) in zip(seq_lengths, groups) if g > 0)
        if ok and cost > max_cost:
            ok, err_msg = False, f"Scaled comm proxy {cost} exceeds max_cost {max_cost}."

        groups_lit = "[" + ", ".join(f"({s}, {g})" for s, g in groups) + "]"
        thm = "RaceToZero.Families.BuddyRingAttentionBalance.checkBuddyRingBalance_sound"
        exp_b = "true" if ok else "false"
        snippet_lines = [
            "import RaceToZero.Families.BuddyRingAttentionBalance",
            "open RaceToZero.Families.BuddyRingAttentionBalance",
            "set_option maxHeartbeats 32000000",
            "set_option maxRecDepth 16384",
            "private def replaySpec : BuddyRingSpec :=",
            f"  {{ numGpus := {N}, seqLengths := {_lean_nat_list(seq_lengths)}, "
            f"chunkAlign := {alpha}, tolTNum := {tol_t}, tolWNum := {tol_w}, "
            f"tolDen := {tol_den}, maxCost := {max_cost} }}",
            f"private def replayGroups : List (Nat × Nat) := {groups_lit}",
            f"theorem replay_check : checkBuddyRingBalance replaySpec replayGroups {cost} = {exp_b} := by decide",
            "#print axioms replay_check",
            f"#print axioms {thm}",
            "",
        ]
        return ok, cost, err_msg, "\n".join(snippet_lines), ["replay_check", thm], thm

    return None
