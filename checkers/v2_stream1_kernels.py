# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Safe Bean v2 (#@kind alg) parsing, formatting, IR lowering, and Lean 4.14.0 replay
adapters for Stream 1: Hardware Kernels & Compiler IR (4 non-overlapping families):

  1. BankFreeSwizzle        (`bank_free_swizzle`)  — ML180, ML181, ML182
  2. WarpSpecModuloSchedule (`warp_spec_modulo`)   — ML183, ML184, ML185
  3. NMChannelPermMask      (`nm_channel_perm`)    — ML186, ML187, ML188
  4. EGraphIRRewrite        (`egraph_extract`)     — ML189, ML190, ML191

Hooked minimally from `checkers/new_family_adapters.py` so `checkers/bean/sbean.py`
and `checkers/replay.py` require zero edits.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Any, Mapping, Sequence

# ---------------------------------------------------------------------------
# Constants & safety ceilings
# ---------------------------------------------------------------------------

STREAM1_ALG_BLOCKS: frozenset[str] = frozenset({
    "bank_free_swizzle",
    "warp_spec_modulo",
    "nm_channel_perm",
    "egraph_extract",
})

MAX_SWIZZLE_BITS = 12
MAX_SWIZZLE_PAD_WORDS = 1024
MAX_MODULO_II = 10_000
MAX_MODULO_OPS = 64
MAX_MODULO_WARPS = 16
MAX_MODULO_START = 100_000
MAX_NM_DIN = 128
MAX_NM_LAYERS = 16
MAX_NM_TOTAL_ROWS = 256
MAX_EGRAPH_CLASSES = 256
MAX_EGRAPH_NODES = 2048
MAX_EGRAPH_RANK = 10_000


# ---------------------------------------------------------------------------
# AST Dataclasses
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class AlgBankFreeSwizzleDecl:
    name: str
    bits: int
    pad_words: int
    rows: tuple[int, ...]
    line: int
    col: int


@dataclass(frozen=True)
class AlgWarpSpecModuloDecl:
    name: str
    ii: int
    ops: int
    warps: int
    schedule: tuple[tuple[int, int, int], ...]  # (v, start, warp)
    line: int
    col: int


@dataclass(frozen=True)
class AlgNMChannelPermDecl:
    name: str
    n_keep: int
    m_block: int
    d_in: int
    layers: int
    perm: tuple[int, ...]
    masks: tuple[tuple[int, int, tuple[int, ...]], ...]  # (layer, row, bits 0/1)
    line: int
    col: int


@dataclass(frozen=True)
class AlgEGraphExtractDecl:
    name: str
    classes: int
    root: int
    entries: tuple[tuple[int, int, int], ...]  # (eclass, enode, rank)
    line: int
    col: int


Stream1AlgDecl = (
    AlgBankFreeSwizzleDecl
    | AlgWarpSpecModuloDecl
    | AlgNMChannelPermDecl
    | AlgEGraphExtractDecl
)


# ---------------------------------------------------------------------------
# Local parsing helpers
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


# ---------------------------------------------------------------------------
# Parser hook
# ---------------------------------------------------------------------------

def parse_stream1_decl(
    kw: str,
    cur: Any,
    tok: Any,
    seen_decl_names: set[str],
    err_cls: type[Exception],
) -> tuple[Stream1AlgDecl, int] | None:
    if kw not in STREAM1_ALG_BLOCKS:
        return None

    if kw == "bank_free_swizzle":
        cur.advance()
        ntok = cur.expect_ident("bank_free_swizzle name")
        if ntok.text in seen_decl_names:
            raise err_cls(f"Duplicate declaration name {ntok.text!r}", line=ntok.line, col=ntok.col)
        cur.expect_punct("(")
        cur.expect_kw("bits")
        cur.expect_punct(":")
        bits, bt = cur.expect_nat("bank_free_swizzle bits", max_val=MAX_SWIZZLE_BITS)
        if bits < 2:
            raise err_cls("bank_free_swizzle bits must be >= 2", line=bt.line, col=bt.col)
        cur.expect_punct(",")
        cur.expect_kw("pad_words")
        cur.expect_punct(":")
        pad_words, _ = cur.expect_nat("bank_free_swizzle pad_words", max_val=MAX_SWIZZLE_PAD_WORDS)
        cur.expect_punct(")")
        cur.expect_punct("{")

        rows: tuple[int, ...] | None = None
        while cur.peek().text != "}":
            st = cur.expect_ident("bank_free_swizzle statement")
            if st.text == "rows":
                rows = _parse_nat_list(
                    cur, "rows", err_cls, max_len=MAX_SWIZZLE_BITS, max_val=(1 << MAX_SWIZZLE_BITS) - 1
                )
                cur.expect_punct(";")
            else:
                raise err_cls(
                    f"Unsupported statement {st.text!r} in bank_free_swizzle", line=st.line, col=st.col
                )
        cur.expect_punct("}")
        if rows is None:
            raise err_cls("bank_free_swizzle requires rows [...];", line=tok.line, col=tok.col)
        return (
            AlgBankFreeSwizzleDecl(ntok.text, bits, pad_words, rows, tok.line, tok.col),
            1 + len(rows),
        )

    if kw == "warp_spec_modulo":
        cur.advance()
        ntok = cur.expect_ident("warp_spec_modulo name")
        if ntok.text in seen_decl_names:
            raise err_cls(f"Duplicate declaration name {ntok.text!r}", line=ntok.line, col=ntok.col)
        cur.expect_punct("(")
        cur.expect_kw("ii")
        cur.expect_punct(":")
        ii, _ = cur.expect_nat("warp_spec_modulo ii", max_val=MAX_MODULO_II)
        cur.expect_punct(",")
        cur.expect_kw("ops")
        cur.expect_punct(":")
        n_ops, ot = cur.expect_nat("warp_spec_modulo ops", max_val=MAX_MODULO_OPS)
        if n_ops < 1:
            raise err_cls("warp_spec_modulo ops must be >= 1", line=ot.line, col=ot.col)
        cur.expect_punct(",")
        cur.expect_kw("warps")
        cur.expect_punct(":")
        n_warps, wt = cur.expect_nat("warp_spec_modulo warps", max_val=MAX_MODULO_WARPS)
        if n_warps < 1:
            raise err_cls("warp_spec_modulo warps must be >= 1", line=wt.line, col=wt.col)
        cur.expect_punct(")")
        cur.expect_punct("{")

        sched: list[tuple[int, int, int]] = []
        seen_v: set[int] = set()
        while cur.peek().text != "}":
            cur.expect_kw("op")
            cur.expect_punct("(")
            cur.expect_kw("v")
            cur.expect_punct(":")
            vv, vtok = cur.expect_nat("op.v", max_val=n_ops - 1)
            cur.expect_punct(",")
            cur.expect_kw("start")
            cur.expect_punct(":")
            sv, _ = cur.expect_nat("op.start", max_val=MAX_MODULO_START)
            cur.expect_punct(",")
            cur.expect_kw("warp")
            cur.expect_punct(":")
            wv, _ = cur.expect_nat("op.warp", max_val=MAX_MODULO_WARPS * 2)
            cur.expect_punct(")")
            cur.expect_punct(";")
            if vv in seen_v:
                raise err_cls(f"Duplicate warp_spec_modulo op v={vv}", line=vtok.line, col=vtok.col)
            seen_v.add(vv)
            sched.append((vv, sv, wv))
        cur.expect_punct("}")
        if len(sched) != n_ops:
            raise err_cls(
                f"warp_spec_modulo requires exactly {n_ops} ops (got {len(sched)})",
                line=tok.line,
                col=tok.col,
            )
        sched.sort(key=lambda t: t[0])
        return (
            AlgWarpSpecModuloDecl(ntok.text, ii, n_ops, n_warps, tuple(sched), tok.line, tok.col),
            1 + len(sched),
        )

    if kw == "nm_channel_perm":
        cur.advance()
        ntok = cur.expect_ident("nm_channel_perm name")
        if ntok.text in seen_decl_names:
            raise err_cls(f"Duplicate declaration name {ntok.text!r}", line=ntok.line, col=ntok.col)
        cur.expect_punct("(")
        cur.expect_kw("n")
        cur.expect_punct(":")
        n_keep, nt = cur.expect_nat("nm_channel_perm n", max_val=32)
        if n_keep < 1:
            raise err_cls("nm_channel_perm n must be >= 1", line=nt.line, col=nt.col)
        cur.expect_punct(",")
        cur.expect_kw("m")
        cur.expect_punct(":")
        m_block, mt = cur.expect_nat("nm_channel_perm m", max_val=32)
        if m_block < 1:
            raise err_cls("nm_channel_perm m must be >= 1", line=mt.line, col=mt.col)
        cur.expect_punct(",")
        cur.expect_kw("d_in")
        cur.expect_punct(":")
        d_in, dt = cur.expect_nat("nm_channel_perm d_in", max_val=MAX_NM_DIN)
        if d_in < 1:
            raise err_cls("nm_channel_perm d_in must be >= 1", line=dt.line, col=dt.col)
        cur.expect_punct(",")
        cur.expect_kw("layers")
        cur.expect_punct(":")
        n_layers, lt = cur.expect_nat("nm_channel_perm layers", max_val=MAX_NM_LAYERS)
        if n_layers < 1:
            raise err_cls("nm_channel_perm layers must be >= 1", line=lt.line, col=lt.col)
        cur.expect_punct(")")
        cur.expect_punct("{")

        perm: tuple[int, ...] | None = None
        masks: list[tuple[int, int, tuple[int, ...]]] = []
        seen_lr: set[tuple[int, int]] = set()
        while cur.peek().text != "}":
            st = cur.expect_ident("nm_channel_perm statement")
            if st.text == "perm":
                perm = _parse_nat_list(cur, "perm", err_cls, max_len=MAX_NM_DIN, max_val=MAX_NM_DIN)
                cur.expect_punct(";")
            elif st.text == "mask":
                cur.expect_punct("(")
                cur.expect_kw("layer")
                cur.expect_punct(":")
                lv, ltok = cur.expect_nat("mask.layer", max_val=n_layers - 1)
                cur.expect_punct(",")
                cur.expect_kw("row")
                cur.expect_punct(":")
                rv, _ = cur.expect_nat("mask.row", max_val=MAX_NM_TOTAL_ROWS)
                cur.expect_punct(",")
                cur.expect_kw("bits")
                cur.expect_punct(":")
                bits = _parse_nat_list(cur, "mask.bits", err_cls, max_len=MAX_NM_DIN, max_val=1)
                cur.expect_punct(")")
                cur.expect_punct(";")
                if (lv, rv) in seen_lr:
                    raise err_cls(f"Duplicate mask (layer={lv}, row={rv})", line=ltok.line, col=ltok.col)
                if len(masks) >= MAX_NM_TOTAL_ROWS:
                    raise err_cls(f"nm_channel_perm exceeds {MAX_NM_TOTAL_ROWS} rows", line=ltok.line, col=ltok.col)
                seen_lr.add((lv, rv))
                masks.append((lv, rv, bits))
            else:
                raise err_cls(
                    f"Unsupported statement {st.text!r} in nm_channel_perm", line=st.line, col=st.col
                )
        cur.expect_punct("}")
        if perm is None or not masks:
            raise err_cls("nm_channel_perm requires perm and at least one mask", line=tok.line, col=tok.col)
        masks.sort(key=lambda t: (t[0], t[1]))
        return (
            AlgNMChannelPermDecl(ntok.text, n_keep, m_block, d_in, n_layers, perm, tuple(masks), tok.line, tok.col),
            1 + len(perm) + len(masks),
        )

    if kw == "egraph_extract":
        cur.advance()
        ntok = cur.expect_ident("egraph_extract name")
        if ntok.text in seen_decl_names:
            raise err_cls(f"Duplicate declaration name {ntok.text!r}", line=ntok.line, col=ntok.col)
        cur.expect_punct("(")
        cur.expect_kw("classes")
        cur.expect_punct(":")
        n_cls, ct = cur.expect_nat("egraph_extract classes", max_val=MAX_EGRAPH_CLASSES)
        if n_cls < 1:
            raise err_cls("egraph_extract classes must be >= 1", line=ct.line, col=ct.col)
        cur.expect_punct(",")
        cur.expect_kw("root")
        cur.expect_punct(":")
        root_cls, _ = cur.expect_nat("egraph_extract root", max_val=n_cls - 1)
        cur.expect_punct(")")
        cur.expect_punct("{")

        entries: list[tuple[int, int, int]] = []
        while cur.peek().text != "}":
            cur.expect_kw("pick")
            cur.expect_punct("(")
            cur.expect_kw("eclass")
            cur.expect_punct(":")
            ec, etok = cur.expect_nat("pick.eclass", max_val=MAX_EGRAPH_CLASSES)
            cur.expect_punct(",")
            cur.expect_kw("enode")
            cur.expect_punct(":")
            en, _ = cur.expect_nat("pick.enode", max_val=MAX_EGRAPH_NODES)
            cur.expect_punct(",")
            cur.expect_kw("rank")
            cur.expect_punct(":")
            rk, _ = cur.expect_nat("pick.rank", max_val=MAX_EGRAPH_RANK)
            cur.expect_punct(")")
            cur.expect_punct(";")
            if len(entries) >= MAX_EGRAPH_CLASSES:
                raise err_cls(
                    f"egraph_extract exceeds {MAX_EGRAPH_CLASSES} entries", line=etok.line, col=etok.col
                )
            entries.append((ec, en, rk))
        cur.expect_punct("}")
        if not entries:
            raise err_cls("egraph_extract requires at least one pick(...)", line=tok.line, col=tok.col)
        return (
            AlgEGraphExtractDecl(ntok.text, n_cls, root_cls, tuple(entries), tok.line, tok.col),
            1 + len(entries),
        )

    return None


# ---------------------------------------------------------------------------
# Formatter hook
# ---------------------------------------------------------------------------

def format_stream1_decl(d: Any) -> list[str] | None:
    if isinstance(d, AlgBankFreeSwizzleDecl):
        return [
            f"  bank_free_swizzle {d.name}(bits: {d.bits}, pad_words: {d.pad_words}) {{",
            f"    rows [{', '.join(str(r) for r in d.rows)}];",
            "  }",
        ]

    if isinstance(d, AlgWarpSpecModuloDecl):
        lines = [f"  warp_spec_modulo {d.name}(ii: {d.ii}, ops: {d.ops}, warps: {d.warps}) {{"]
        for v, st, wp in d.schedule:
            lines.append(f"    op(v: {v}, start: {st}, warp: {wp});")
        lines.append("  }")
        return lines

    if isinstance(d, AlgNMChannelPermDecl):
        lines = [
            f"  nm_channel_perm {d.name}(n: {d.n_keep}, m: {d.m_block}, d_in: {d.d_in}, layers: {d.layers}) {{",
            f"    perm [{', '.join(str(p) for p in d.perm)}];",
        ]
        for lv, rv, bits in d.masks:
            lines.append(f"    mask(layer: {lv}, row: {rv}, bits: [{', '.join(str(b) for b in bits)}]);")
        lines.append("  }")
        return lines

    if isinstance(d, AlgEGraphExtractDecl):
        lines = [f"  egraph_extract {d.name}(classes: {d.classes}, root: {d.root}) {{"]
        for ec, en, rk in d.entries:
            lines.append(f"    pick(eclass: {ec}, enode: {en}, rank: {rk});")
        lines.append("  }")
        return lines

    return None


# ---------------------------------------------------------------------------
# IR lowering hooks
# ---------------------------------------------------------------------------

def lower_stream1_decl_to_ir(decl: Any) -> dict[str, Any] | None:
    if isinstance(decl, AlgBankFreeSwizzleDecl):
        return {
            "decl": "bank_free_swizzle",
            "name": decl.name,
            "bits": decl.bits,
            "pad_words": decl.pad_words,
            "rows": list(decl.rows),
        }

    if isinstance(decl, AlgWarpSpecModuloDecl):
        return {
            "decl": "warp_spec_modulo",
            "name": decl.name,
            "ii": decl.ii,
            "ops": decl.ops,
            "warps": decl.warps,
            "schedule": [{"v": v, "start": st, "warp": wp} for v, st, wp in decl.schedule],
        }

    if isinstance(decl, AlgNMChannelPermDecl):
        return {
            "decl": "nm_channel_perm",
            "name": decl.name,
            "n": decl.n_keep,
            "m": decl.m_block,
            "d_in": decl.d_in,
            "layers": decl.layers,
            "perm": list(decl.perm),
            "masks": [{"layer": lv, "row": rv, "bits": list(bits)} for lv, rv, bits in decl.masks],
        }

    if isinstance(decl, AlgEGraphExtractDecl):
        return {
            "decl": "egraph_extract",
            "name": decl.name,
            "classes": decl.classes,
            "root": decl.root,
            "entries": [{"eclass": ec, "enode": en, "rank": rk} for ec, en, rk in decl.entries],
        }

    return None


_STREAM1_BLOCK_TO_CLS: dict[str, type[Any]] = {
    "bank_free_swizzle": AlgBankFreeSwizzleDecl,
    "warp_spec_modulo": AlgWarpSpecModuloDecl,
    "nm_channel_perm": AlgNMChannelPermDecl,
    "egraph_extract": AlgEGraphExtractDecl,
}


def lower_open_race_stream1(
    alg_block: str,
    mod: Any,
    case_id: str,
    race: str,
    err_cls: type[Exception],
) -> dict[str, Any] | None:
    cls = _STREAM1_BLOCK_TO_CLS.get(alg_block)
    if cls is None:
        return None
    blocks = [d for d in mod.decls if isinstance(d, cls)]
    if len(blocks) != 1 or len(mod.decls) != 1:
        raise err_cls(
            f"{race} requires exactly 1 {alg_block} declaration",
            line=mod.line,
            col=mod.col,
        )
    ir = lower_stream1_decl_to_ir(blocks[0])
    assert ir is not None
    ir.pop("decl", None)
    ir.pop("name", None)
    return {"case_id": case_id, **ir}


# ---------------------------------------------------------------------------
# Pure-Python reference evaluators mirroring Lean 4.14.0 bit-for-bit
# ---------------------------------------------------------------------------

def _lean_nat_list(xs: Sequence[int]) -> str:
    return "[" + ", ".join(str(int(v)) for v in xs) + "]"


def _lean_bool_list(xs: Sequence[bool]) -> str:
    return "[" + ", ".join("true" if b else "false" for b in xs) + "]"


def _popcount(x: int) -> int:
    return bin(x).count("1")


def _f2_apply(m: int, rows: Sequence[int], x: int) -> int:
    out = 0
    for i in range(m):
        r = rows[i] if i < len(rows) else 0
        if (_popcount(r & x) & 1) == 1:
            out |= 1 << i
    return out


def _f2_is_invertible(m: int, rows: Sequence[int]) -> bool:
    if len(rows) != m or any(r < 0 or r >= (1 << m) for r in rows):
        return False
    aug = [[rows[i], 1 << i] for i in range(m)]
    for col in range(m):
        piv = None
        for r in range(col, m):
            if (aug[r][0] >> col) & 1:
                piv = r
                break
        if piv is None:
            return False
        if piv != col:
            aug[col], aug[piv] = aug[piv], aug[col]
        for r in range(m):
            if r != col and ((aug[r][0] >> col) & 1):
                aug[r][0] ^= aug[col][0]
                aug[r][1] ^= aug[col][1]
    return True


def _eval_bank_free_swizzle(
    spec: Mapping[str, Any], plan: Mapping[str, Any]
) -> tuple[bool, int, str | None]:
    m = int(spec["num_bits"])
    col_bits = int(spec["col_bits"])
    align_bits = int(spec["align_bits"])
    word_bytes = int(spec["word_bytes"])
    max_pad_bytes = int(spec["max_pad_bytes"])
    max_cw_cap = int(spec["max_conflict_way"])
    max_cost = int(spec["max_cost"])
    patterns = spec["patterns"]

    rows = [int(r) for r in plan["rows"]]
    pad_words = int(plan["pad_words"])

    stride = 1 << col_bits
    pad_bytes = pad_words * word_bytes
    xor_gates = sum(max(0, _popcount(r & ((1 << m) - 1)) - 1) for r in rows)

    def _phys(a: int) -> int:
        y = _f2_apply(m, rows, a)
        return (y // stride) * (stride + pad_words) + (y % stride)

    max_cw = 0
    for pat in patterns:
        bc = int(pat["bank_count"])
        bs = int(pat["bank_shift"])
        addrs = [int(a) for a in pat["addresses"]]
        if bc <= 0:
            cw = 0
        else:
            seen_w = set()
            bank_cnts: dict[int, int] = {}
            for a in addrs:
                w = _phys(a) >> bs
                if w not in seen_w:
                    seen_w.add(w)
                    b = w % bc
                    bank_cnts[b] = bank_cnts.get(b, 0) + 1
            cw = max(bank_cnts.values(), default=0)
        if cw > max_cw:
            max_cw = cw

    cost = max_cw * 10000 + pad_bytes * 100 + xor_gates

    ok = True
    err_msg: str | None = None
    if int(plan["bits"]) != m:
        ok, err_msg = False, f"bits mismatch: plan {plan['bits']} != spec {m}."
    elif not (m >= 2 and col_bits <= m and align_bits <= col_bits and word_bytes > 0 and patterns):
        ok, err_msg = False, "Invalid BankFreeSwizzle spec parameters."
    elif any(
        int(p["bank_count"]) <= 0
        or not p["addresses"]
        or any(int(a) < 0 or int(a) >= (1 << m) for a in p["addresses"])
        for p in patterns
    ):
        ok, err_msg = False, "Out-of-range access pattern in spec."
    elif not _f2_is_invertible(m, rows):
        ok, err_msg = False, "F2 swizzle matrix is singular / non-bijective (address aliasing)."
    elif any(rows[i] != (1 << i) for i in range(align_bits)):
        ok, err_msg = False, f"Lowest align_bits={align_bits} rows must be identity."
    elif (pad_words % (1 << align_bits)) != 0:
        ok, err_msg = False, f"pad_words={pad_words} violates 2^{align_bits} alignment."
    elif pad_bytes > max_pad_bytes:
        ok, err_msg = False, f"padding_bytes {pad_bytes} exceeds max_pad_bytes {max_pad_bytes}."
    elif max_cw > max_cw_cap:
        ok, err_msg = False, f"max_conflict_way {max_cw} exceeds cap {max_cw_cap}."
    elif cost > max_cost:
        ok, err_msg = False, f"swizzle cost {cost} exceeds max_cost {max_cost}."

    return ok, cost, err_msg


def _cyclic_mult(start: int, span: int, ii: int, r: int) -> int:
    if ii <= 0:
        return 0
    s0 = start % ii
    offset = (r + ii - s0) % ii
    return (span // ii) + (1 if offset < (span % ii) else 0)


def _eval_warp_spec_modulo(
    spec: Mapping[str, Any], plan: Mapping[str, Any]
) -> tuple[bool, int, str | None, list[int], list[int]]:
    n_ops = int(spec["num_ops"])
    n_warps = int(spec["num_warps"])
    n_units = int(spec["num_units"])
    unit_caps = [int(x) for x in spec["unit_caps"]]
    smem_cap = int(spec["smem_cap"])
    warp_reg_cap = [int(x) for x in spec["warp_reg_cap"]]
    ops = spec["ops"]
    edges = spec["edges"]
    max_cost = int(spec["max_cost"])

    ii = int(plan["ii"])
    sched = plan["schedule"]
    starts = [0] * n_ops
    warps = [0] * n_ops
    seen: set[int] = set()
    for item in sched:
        v = int(item["v"])
        if 0 <= v < n_ops:
            starts[v] = int(item["start"])
            warps[v] = int(item["warp"])
            seen.add(v)

    sched_len = max((starts[v] + int(ops[v]["duration"]) for v in range(n_ops)), default=0)
    cost = ii * 1000 + sched_len

    ok = True
    err_msg: str | None = None
    if int(plan["ops"]) != n_ops or int(plan["warps"]) != n_warps or len(seen) != n_ops:
        ok, err_msg = False, "warp_spec_modulo ops/warps header mismatch."
    elif ii <= 0:
        ok, err_msg = False, "Initiation Interval ii must be >= 1."
    elif any(warps[v] < 0 or warps[v] >= n_warps for v in range(n_ops)):
        ok, err_msg = False, "Warp assignment out of range."

    if ok:
        for e in edges:
            u, v, lat, dd = int(e["src"]), int(e["dst"]), int(e["latency"]), int(e["dist_delta"])
            if starts[u] + lat > starts[v] + dd * ii:
                ok, err_msg = False, f"Loop-carried dependence ({u}->{v}, lat={lat}, delta={dd}) violated."
                break
    if ok:
        for r in range(ii):
            for f in range(n_units):
                load = sum(
                    _cyclic_mult(starts[v], int(ops[v]["duration"]), ii, r)
                    for v in range(n_ops)
                    if int(ops[v]["unit"]) == f
                )
                if load > unit_caps[f]:
                    ok, err_msg = False, f"Unit {f} capacity exceeded at residue {r}: {load} > {unit_caps[f]}."
                    break
            if not ok:
                break
    if ok:
        for r in range(ii):
            live = 0
            for e in edges:
                bs = int(e["buf_size"])
                if bs == 0:
                    continue
                su = starts[int(e["src"])]
                sv = starts[int(e["dst"])]
                span = max(0, sv + int(e["dist_delta"]) * ii - su)
                live += _cyclic_mult(su, span, ii, r) * bs
            if live > smem_cap:
                ok, err_msg = False, f"Cyclic SMEM cap exceeded at residue {r}: {live} > {smem_cap}."
                break
    if ok:
        for w in range(n_warps):
            reg_use = sum(int(ops[v]["regs"]) for v in range(n_ops) if warps[v] == w)
            if reg_use > warp_reg_cap[w]:
                ok, err_msg = False, f"Warp {w} register cap exceeded: {reg_use} > {warp_reg_cap[w]}."
                break
    if ok:
        for u in range(n_ops):
            for v in range(u + 1, n_ops):
                if warps[u] == warps[v] and bool(ops[u]["is_var_latency"]) != bool(ops[v]["is_var_latency"]):
                    ok, err_msg = False, f"Variable-latency warp isolation violated on warp {warps[u]} (ops {u}, {v})."
                    break
            if not ok:
                break
    if ok and cost > max_cost:
        ok, err_msg = False, f"Modulo schedule cost {cost} exceeds max_cost {max_cost}."

    return ok, cost, err_msg, starts, warps


def _eval_nm_channel_perm(
    spec: Mapping[str, Any], plan: Mapping[str, Any]
) -> tuple[bool, int, str | None, list[list[list[bool]]]]:
    n_keep = int(spec["n_keep"])
    m_block = int(spec["m_block"])
    d_in = int(spec["d_in"])
    layers = spec["layers"]
    max_loss = int(spec["max_loss"])

    perm = [int(x) for x in plan["perm"]]
    mask_map: dict[tuple[int, int], list[bool]] = {}
    for entry in plan["masks"]:
        mask_map[(int(entry["layer"]), int(entry["row"]))] = [bool(b) for b in entry["bits"]]

    nested_masks: list[list[list[bool]]] = []
    for l_idx, layer in enumerate(layers):
        l_rows: list[list[bool]] = []
        for r_idx in range(len(layer)):
            l_rows.append(mask_map.get((l_idx, r_idx), []))
        nested_masks.append(l_rows)

    loss = 0
    for l_idx, layer in enumerate(layers):
        for r_idx, s_row in enumerate(layer):
            m_row = nested_masks[l_idx][r_idx]
            for c in range(d_in):
                kept = m_row[c] if c < len(m_row) else False
                if not kept:
                    pc = perm[c] if c < len(perm) else 0
                    loss += int(s_row[pc]) if 0 <= pc < len(s_row) else 0

    ok = True
    err_msg: str | None = None
    if (
        int(plan["n"]) != n_keep
        or int(plan["m"]) != m_block
        or int(plan["d_in"]) != d_in
        or int(plan["layers"]) != len(layers)
    ):
        ok, err_msg = False, "nm_channel_perm header mismatch with spec."
    elif len(perm) != d_in or sorted(perm) != list(range(d_in)):
        ok, err_msg = False, f"perm is not a bijection on 0..{d_in - 1}."
    else:
        for l_idx, layer in enumerate(layers):
            for r_idx in range(len(layer)):
                m_row = nested_masks[l_idx][r_idx]
                if len(m_row) != d_in:
                    ok, err_msg = False, f"Missing or wrong-length mask for layer {l_idx}, row {r_idx}."
                    break
                for b in range(d_in // m_block):
                    cnt = sum(1 for k in range(m_block) if m_row[b * m_block + k])
                    if cnt > n_keep:
                        ok, err_msg = (
                            False,
                            f"N:M block violation at layer {l_idx}, row {r_idx}, block {b}: {cnt} > {n_keep}.",
                        )
                        break
                if not ok:
                    break
            if not ok:
                break
    if ok and loss > max_loss:
        ok, err_msg = False, f"Pruned saliency loss {loss} exceeds max_loss {max_loss}."

    return ok, loss, err_msg, nested_masks


def _eval_egraph_extract(
    spec: Mapping[str, Any], plan: Mapping[str, Any]
) -> tuple[bool, int, str | None]:
    n_cls = int(spec["num_classes"])
    root_cls = int(spec["root_class"])
    mem_cap = int(spec["mem_cap"])
    max_cost = int(spec["max_cost"])
    nodes = spec["nodes"]

    entries = [(int(e["eclass"]), int(e["enode"]), int(e["rank"])) for e in plan["entries"]]
    cost = sum(
        int(nodes[en]["cost"]) if 0 <= en < len(nodes) else 0
        for _, en, _ in entries
    )

    ok = True
    err_msg: str | None = None
    if int(plan["classes"]) != n_cls or int(plan["root"]) != root_cls:
        ok, err_msg = False, "egraph_extract classes/root header mismatch with spec."

    by_cls: dict[int, tuple[int, int]] = {}
    if ok:
        for ec, en, rk in entries:
            if ec in by_cls:
                ok, err_msg = False, f"Duplicate extraction entry for eclass {ec}."
                break
            by_cls[ec] = (en, rk)

    if ok and root_cls not in by_cls:
        ok, err_msg = False, f"Root eclass {root_cls} not extracted."

    if ok:
        for ec, en, rk in entries:
            if not (0 <= ec < n_cls) or not (0 <= en < len(nodes)):
                ok, err_msg = False, f"Out-of-range eclass/enode ({ec}, {en})."
                break
            nd = nodes[en]
            if int(nd["eclass"]) != ec:
                ok, err_msg = False, f"E-node {en} belongs to eclass {nd['eclass']}, not {ec}."
                break
            for c in nd["children"]:
                ci = int(c)
                if ci not in by_cls:
                    ok, err_msg = False, f"Child eclass {ci} of enode {en} is not extracted."
                    break
                _, c_rk = by_cls[ci]
                if not (c_rk < rk):
                    ok, err_msg = (
                        False,
                        f"Acyclicity/rank violation: child eclass {ci} rank {c_rk} >= parent eclass {ec} rank {rk}.",
                    )
                    break
            if not ok:
                break

    if ok:
        # Compute last_use_rank for each extracted entry
        last_use: dict[int, int] = {ec: rk for ec, _, rk in entries}
        for _, en, p_rk in entries:
            for c in nodes[en]["children"]:
                ci = int(c)
                if ci in last_use and p_rk > last_use[ci]:
                    last_use[ci] = p_rk
        for _, _, t in entries:
            live = sum(
                int(nodes[en]["mem_footprint"])
                for ec, en, rk in entries
                if rk <= t <= last_use[ec]
            )
            if live > mem_cap:
                ok, err_msg = False, f"Peak tensor memory exceeded at rank {t}: {live} > {mem_cap}."
                break

    if ok and cost > max_cost:
        ok, err_msg = False, f"Extracted e-graph cost {cost} exceeds max_cost {max_cost}."

    return ok, cost, err_msg


# ---------------------------------------------------------------------------
# Lean 4.14.0 replay snippet builder
# ---------------------------------------------------------------------------

def build_stream1_lean_snippet(
    family: str,
    alg_block: str,
    submode: str | None,
    rid: str,
    case_id: str,
    spec: Mapping[str, Any],
    plan: Mapping[str, Any],
    err_cls: type[Exception],
) -> tuple[bool, int, str | None, str, list[str], str] | None:
    """Verify a Stream 1 plan in Python and emit a self-contained Lean 4.14.0 replay snippet."""

    # 1. BankFreeSwizzle
    if family == "BankFreeSwizzle" and alg_block == "bank_free_swizzle":
        ok, cost, err_msg = _eval_bank_free_swizzle(spec, plan)
        pats_lit = ", ".join(
            f"{{ bankCount := {int(p['bank_count'])}, bankShift := {int(p['bank_shift'])}, "
            f"addresses := {_lean_nat_list(p['addresses'])} }}"
            for p in spec["patterns"]
        )
        thm = "RaceToZero.Families.BankFreeSwizzle.checkBankFreeSwizzle_sound"
        exp_b = "true" if ok else "false"
        snippet_lines = [
            "import RaceToZero.Families.BankFreeSwizzle",
            "open RaceToZero.Families.BankFreeSwizzle",
            "set_option maxHeartbeats 32000000",
            "set_option maxRecDepth 16384",
            "private def replaySpec : SwizzleSpec :=",
            f"  {{ numBits := {int(spec['num_bits'])}, colBits := {int(spec['col_bits'])}, "
            f"alignBits := {int(spec['align_bits'])}, wordBytes := {int(spec['word_bytes'])}, "
            f"maxPadBytes := {int(spec['max_pad_bytes'])}, maxConflictWay := {int(spec['max_conflict_way'])}, "
            f"maxCost := {int(spec['max_cost'])}, patterns := [{pats_lit}] }}",
            "private def replayPlan : SwizzlePlan :=",
            f"  {{ rows := {_lean_nat_list(plan['rows'])}, padWords := {int(plan['pad_words'])} }}",
            f"theorem replay_check : checkBankFreeSwizzle replaySpec replayPlan {cost} = {exp_b} := by decide",
            "#print axioms replay_check",
            f"#print axioms {thm}",
            "",
        ]
        return ok, cost, err_msg, "\n".join(snippet_lines), ["replay_check", thm], thm

    # 2. WarpSpecModuloSchedule
    if family == "WarpSpecModuloSchedule" and alg_block == "warp_spec_modulo":
        ok, cost, err_msg, starts, warps = _eval_warp_spec_modulo(spec, plan)
        ops_lit = ", ".join(
            f"{{ unit := {int(op['unit'])}, duration := {int(op['duration'])}, "
            f"regs := {int(op['regs'])}, isVarLatency := {'true' if op['is_var_latency'] else 'false'} }}"
            for op in spec["ops"]
        )
        edges_lit = ", ".join(
            f"{{ src := {int(e['src'])}, dst := {int(e['dst'])}, latency := {int(e['latency'])}, "
            f"distDelta := {int(e['dist_delta'])}, bufSize := {int(e['buf_size'])} }}"
            for e in spec["edges"]
        )
        thm = "RaceToZero.Families.WarpSpecModuloSchedule.checkWarpSpecModulo_sound"
        exp_b = "true" if ok else "false"
        snippet_lines = [
            "import RaceToZero.Families.WarpSpecModuloSchedule",
            "open RaceToZero.Families.WarpSpecModuloSchedule",
            "set_option maxHeartbeats 32000000",
            "set_option maxRecDepth 16384",
            "private def replaySpec : WarpSpecModuloSpec :=",
            f"  {{ numOps := {int(spec['num_ops'])}, numWarps := {int(spec['num_warps'])}, "
            f"numUnits := {int(spec['num_units'])}, unitCaps := {_lean_nat_list(spec['unit_caps'])}, "
            f"smemCap := {int(spec['smem_cap'])}, warpRegCap := {_lean_nat_list(spec['warp_reg_cap'])}, "
            f"ops := [{ops_lit}], edges := [{edges_lit}], maxCost := {int(spec['max_cost'])} }}",
            "private def replayPlan : WarpSpecModuloPlan :=",
            f"  {{ ii := {int(plan['ii'])}, starts := {_lean_nat_list(starts)}, warps := {_lean_nat_list(warps)} }}",
            f"theorem replay_check : checkWarpSpecModulo replaySpec replayPlan {cost} = {exp_b} := by decide",
            "#print axioms replay_check",
            f"#print axioms {thm}",
            "",
        ]
        return ok, cost, err_msg, "\n".join(snippet_lines), ["replay_check", thm], thm

    # 3. NMChannelPermMask
    if family == "NMChannelPermMask" and alg_block == "nm_channel_perm":
        ok, cost, err_msg, nested_masks = _eval_nm_channel_perm(spec, plan)
        layers_lit = "[" + ", ".join(
            "[" + ", ".join(_lean_nat_list(row) for row in layer) + "]"
            for layer in spec["layers"]
        ) + "]"
        masks_lit = "[" + ", ".join(
            "[" + ", ".join(_lean_bool_list(row) for row in layer) + "]"
            for layer in nested_masks
        ) + "]"
        thm = "RaceToZero.Families.NMChannelPermMask.checkNMChannelPermMask_sound"
        exp_b = "true" if ok else "false"
        snippet_lines = [
            "import RaceToZero.Families.NMChannelPermMask",
            "open RaceToZero.Families.NMChannelPermMask",
            "set_option maxHeartbeats 32000000",
            "set_option maxRecDepth 16384",
            "private def replaySpec : NMChannelPermSpec :=",
            f"  {{ nKeep := {int(spec['n_keep'])}, mBlock := {int(spec['m_block'])}, "
            f"dIn := {int(spec['d_in'])}, layers := {layers_lit}, maxLoss := {int(spec['max_loss'])} }}",
            "private def replayPlan : NMChannelPermPlan :=",
            f"  {{ perm := {_lean_nat_list(plan['perm'])}, masks := {masks_lit} }}",
            f"theorem replay_check : checkNMChannelPermMask replaySpec replayPlan {cost} = {exp_b} := by decide",
            "#print axioms replay_check",
            f"#print axioms {thm}",
            "",
        ]
        return ok, cost, err_msg, "\n".join(snippet_lines), ["replay_check", thm], thm

    # 4. EGraphIRRewrite
    if family == "EGraphIRRewrite" and alg_block == "egraph_extract":
        ok, cost, err_msg = _eval_egraph_extract(spec, plan)
        nodes_lit = ", ".join(
            f"{{ eclass := {int(nd['eclass'])}, children := {_lean_nat_list(nd['children'])}, "
            f"cost := {int(nd['cost'])}, memFootprint := {int(nd['mem_footprint'])} }}"
            for nd in spec["nodes"]
        )
        entries_lit = ", ".join(
            f"{{ eclass := {int(e['eclass'])}, enode := {int(e['enode'])}, rank := {int(e['rank'])} }}"
            for e in plan["entries"]
        )
        thm = "RaceToZero.Families.EGraphIRRewrite.checkEGraphIRRewrite_sound"
        exp_b = "true" if ok else "false"
        snippet_lines = [
            "import RaceToZero.Families.EGraphIRRewrite",
            "open RaceToZero.Families.EGraphIRRewrite",
            "set_option maxHeartbeats 32000000",
            "set_option maxRecDepth 16384",
            "private def replaySpec : EGraphSpec :=",
            f"  {{ numClasses := {int(spec['num_classes'])}, rootClass := {int(spec['root_class'])}, "
            f"memCap := {int(spec['mem_cap'])}, maxCost := {int(spec['max_cost'])}, nodes := [{nodes_lit}] }}",
            "private def replayPlan : EGraphExtractPlan :=",
            f"  {{ entries := [{entries_lit}] }}",
            f"theorem replay_check : checkEGraphIRRewrite replaySpec replayPlan {cost} = {exp_b} := by decide",
            "#print axioms replay_check",
            f"#print axioms {thm}",
            "",
        ]
        return ok, cost, err_msg, "\n".join(snippet_lines), ["replay_check", thm], thm

    return None
