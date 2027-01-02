# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Safe Bean v2 (#@kind alg) parsing, formatting, IR lowering, and Lean 4.14.0 replay
adapters for Stream 3 (Pretraining Numerics, Orthogonal Rotations & Structured Factorizations):

  1. RNSAlphabetGEMM           (`rns_alphabet_gemm`)
  2. AdaptiveWeightEncoding    (`adaptive_weight_enc`)
  3. HadamardOrthogonalCircuit (`hadamard_orthogonal`)
  4. StructuredFactorCircuit   (`structured_factor`)

Hooked minimally into `checkers/new_family_adapters.py` so `checkers/bean/sbean.py`
and `checkers/replay.py` remain untouched.
"""

from __future__ import annotations

from dataclasses import dataclass
import math
from typing import Any, Mapping, Sequence

# ---------------------------------------------------------------------------
# Constants & safety ceilings
# ---------------------------------------------------------------------------

STREAM3_ALG_BLOCKS: frozenset[str] = frozenset({
    "rns_alphabet_gemm",
    "adaptive_weight_enc",
    "hadamard_orthogonal",
    "structured_factor",
})

MAX_RNS_MODULI = 16
MAX_RNS_MODULUS = 64
MAX_RNS_FORMS_PER_MOD = 16
MAX_RNS_VAL_ABS = 1_000_000

MAX_AWE_LIMBS = 8
MAX_AWE_PLANES = 32
MAX_AWE_COVER_LEN = 1025
MAX_AWE_VAL_ABS = 1_000_000

MAX_HAD_DIM = 128
MAX_HAD_STAGES = 8

MAX_SF_DIM = 64
MAX_SF_FACTORS = 12
MAX_SF_FACTOR_NNZ = 2048
MAX_SF_VAL_ABS = 1_000_000


# ---------------------------------------------------------------------------
# AST Dataclasses
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class AlgRNSForm:
    lam: int
    group: int
    alpha: tuple[int, ...]
    beta: tuple[int, ...]
    line: int
    col: int


@dataclass(frozen=True)
class AlgRNSModEntry:
    modulus: int
    forms: tuple[AlgRNSForm, ...]
    line: int
    col: int


@dataclass(frozen=True)
class AlgRNSAlphabetGEMMDecl:
    name: str
    entries: tuple[AlgRNSModEntry, ...]
    line: int
    col: int


@dataclass(frozen=True)
class AlgAWEPlane:
    lam: int
    alpha: tuple[int, ...]
    beta: tuple[int, ...]
    line: int
    col: int


@dataclass(frozen=True)
class AlgAdaptiveWeightEncDecl:
    name: str
    denom: int
    limbs_p: int
    limbs_q: int
    w: tuple[int, ...]
    v: tuple[int, ...]
    planes: tuple[AlgAWEPlane, ...]
    cover_a: tuple[tuple[int, ...], ...]
    cover_b: tuple[tuple[int, ...], ...]
    line: int
    col: int


@dataclass(frozen=True)
class AlgHadamardStage:
    block_size: int
    perm: tuple[int, ...]
    signs: tuple[int, ...]
    line: int
    col: int


@dataclass(frozen=True)
class AlgHadamardOrthogonalDecl:
    name: str
    dim: int
    stages: tuple[AlgHadamardStage, ...]
    line: int
    col: int


@dataclass(frozen=True)
class AlgSparseFactor:
    in_dim: int
    out_dim: int
    entries: tuple[tuple[int, int, int], ...]
    line: int
    col: int


@dataclass(frozen=True)
class AlgStructuredFactorDecl:
    name: str
    rows: int
    cols: int
    factors: tuple[AlgSparseFactor, ...]
    line: int
    col: int


Stream3AlgDecl = (
    AlgRNSAlphabetGEMMDecl
    | AlgAdaptiveWeightEncDecl
    | AlgHadamardOrthogonalDecl
    | AlgStructuredFactorDecl
)


# ---------------------------------------------------------------------------
# Local parsing helpers
# ---------------------------------------------------------------------------

def _parse_sint_list(
    cur: Any, label: str, err_cls: type[Exception], *, max_len: int, max_abs: int
) -> tuple[int, ...]:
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


def _parse_tuple_list(
    cur: Any, label: str, err_cls: type[Exception], *, max_rows: int, max_cols: int, max_abs: int
) -> tuple[tuple[int, ...], ...]:
    cur.expect_punct("[")
    rows: list[tuple[int, ...]] = []
    if cur.peek().text != "]":
        while True:
            if len(rows) >= max_rows:
                t = cur.peek()
                raise err_cls(f"{label} exceeds row limit {max_rows}", line=t.line, col=t.col)
            rows.append(_parse_sint_list(cur, f"{label} row", err_cls, max_len=max_cols, max_abs=max_abs))
            if cur.peek().text == ",":
                cur.advance()
                continue
            break
    cur.expect_punct("]")
    return tuple(rows)


# ---------------------------------------------------------------------------
# Parser hook
# ---------------------------------------------------------------------------

def parse_stream3_decl(
    kw: str,
    cur: Any,
    tok: Any,
    seen_decl_names: set[str],
    err_cls: type[Exception],
) -> tuple[Stream3AlgDecl, int] | None:
    if kw not in STREAM3_ALG_BLOCKS:
        return None

    if kw == "rns_alphabet_gemm":
        cur.advance()
        ntok = cur.expect_ident("rns_alphabet_gemm name")
        if ntok.text in seen_decl_names:
            raise err_cls(f"Duplicate declaration name {ntok.text!r}", line=ntok.line, col=ntok.col)
        cur.expect_punct("{")
        entries: list[AlgRNSModEntry] = []
        nodes = 1
        while cur.peek().text != "}":
            mtok = cur.expect_kw("mod")
            if len(entries) >= MAX_RNS_MODULI:
                raise err_cls(f"rns_alphabet_gemm exceeds {MAX_RNS_MODULI} moduli", line=mtok.line, col=mtok.col)
            cur.expect_punct("(")
            cur.expect_kw("m")
            cur.expect_punct(":")
            m_val, mvt = cur.expect_nat("mod m", max_val=MAX_RNS_MODULUS)
            if m_val < 2:
                raise err_cls("rns_alphabet_gemm modulus must be >= 2", line=mvt.line, col=mvt.col)
            cur.expect_punct(")")
            cur.expect_punct("{")
            forms: list[AlgRNSForm] = []
            while cur.peek().text != "}":
                ftok = cur.expect_kw("form")
                if len(forms) >= MAX_RNS_FORMS_PER_MOD:
                    raise err_cls(f"mod({m_val}) exceeds {MAX_RNS_FORMS_PER_MOD} forms", line=ftok.line, col=ftok.col)
                cur.expect_punct("(")
                cur.expect_kw("lam")
                cur.expect_punct(":")
                lam_v, _ = cur.expect_sint("form lam", max_abs=MAX_RNS_VAL_ABS)
                cur.expect_punct(",")
                cur.expect_kw("group")
                cur.expect_punct(":")
                grp_v, _ = cur.expect_nat("form group", max_val=64)
                cur.expect_punct(",")
                cur.expect_kw("alpha")
                cur.expect_punct(":")
                alpha_v = _parse_sint_list(cur, "form alpha", err_cls, max_len=MAX_RNS_MODULUS, max_abs=MAX_RNS_VAL_ABS)
                cur.expect_punct(",")
                cur.expect_kw("beta")
                cur.expect_punct(":")
                beta_v = _parse_sint_list(cur, "form beta", err_cls, max_len=MAX_RNS_MODULUS, max_abs=MAX_RNS_VAL_ABS)
                cur.expect_punct(")")
                cur.expect_punct(";")
                forms.append(AlgRNSForm(lam_v, grp_v, alpha_v, beta_v, ftok.line, ftok.col))
                nodes += 1
            cur.expect_punct("}")
            cur.expect_punct(";")
            if not forms:
                raise err_cls(f"mod({m_val}) requires at least one form", line=mtok.line, col=mtok.col)
            entries.append(AlgRNSModEntry(m_val, tuple(forms), mtok.line, mtok.col))
            nodes += 1
        cur.expect_punct("}")
        if not entries:
            raise err_cls("rns_alphabet_gemm requires at least one mod entry", line=tok.line, col=tok.col)
        return AlgRNSAlphabetGEMMDecl(ntok.text, tuple(entries), tok.line, tok.col), nodes

    if kw == "adaptive_weight_enc":
        cur.advance()
        ntok = cur.expect_ident("adaptive_weight_enc name")
        if ntok.text in seen_decl_names:
            raise err_cls(f"Duplicate declaration name {ntok.text!r}", line=ntok.line, col=ntok.col)
        cur.expect_punct("(")
        cur.expect_kw("denom")
        cur.expect_punct(":")
        denom_v, dvt = cur.expect_nat("adaptive_weight_enc denom", max_val=1024)
        if denom_v < 1:
            raise err_cls("adaptive_weight_enc denom must be >= 1", line=dvt.line, col=dvt.col)
        cur.expect_punct(",")
        cur.expect_kw("limbs_p")
        cur.expect_punct(":")
        lp_v, lpt = cur.expect_nat("adaptive_weight_enc limbs_p", max_val=MAX_AWE_LIMBS)
        if lp_v < 1:
            raise err_cls("adaptive_weight_enc limbs_p must be >= 1", line=lpt.line, col=lpt.col)
        cur.expect_punct(",")
        cur.expect_kw("limbs_q")
        cur.expect_punct(":")
        lq_v, lqt = cur.expect_nat("adaptive_weight_enc limbs_q", max_val=MAX_AWE_LIMBS)
        if lq_v < 1:
            raise err_cls("adaptive_weight_enc limbs_q must be >= 1", line=lqt.line, col=lqt.col)
        cur.expect_punct(")")
        cur.expect_punct("{")

        w_v: tuple[int, ...] | None = None
        v_v: tuple[int, ...] | None = None
        planes: list[AlgAWEPlane] = []
        cover_a: tuple[tuple[int, ...], ...] | None = None
        cover_b: tuple[tuple[int, ...], ...] | None = None

        while cur.peek().text != "}":
            st = cur.expect_ident("adaptive_weight_enc statement")
            if st.text == "w":
                w_v = _parse_sint_list(cur, "w", err_cls, max_len=MAX_AWE_LIMBS, max_abs=MAX_AWE_VAL_ABS)
                cur.expect_punct(";")
            elif st.text == "v":
                v_v = _parse_sint_list(cur, "v", err_cls, max_len=MAX_AWE_LIMBS, max_abs=MAX_AWE_VAL_ABS)
                cur.expect_punct(";")
            elif st.text == "plane":
                if len(planes) >= MAX_AWE_PLANES:
                    raise err_cls(f"adaptive_weight_enc exceeds {MAX_AWE_PLANES} planes", line=st.line, col=st.col)
                cur.expect_punct("(")
                cur.expect_kw("lam")
                cur.expect_punct(":")
                lam_v, _ = cur.expect_sint("plane lam", max_abs=MAX_AWE_VAL_ABS)
                cur.expect_punct(",")
                cur.expect_kw("alpha")
                cur.expect_punct(":")
                alpha_v = _parse_sint_list(cur, "plane alpha", err_cls, max_len=MAX_AWE_LIMBS, max_abs=MAX_AWE_VAL_ABS)
                cur.expect_punct(",")
                cur.expect_kw("beta")
                cur.expect_punct(":")
                beta_v = _parse_sint_list(cur, "plane beta", err_cls, max_len=MAX_AWE_LIMBS, max_abs=MAX_AWE_VAL_ABS)
                cur.expect_punct(")")
                cur.expect_punct(";")
                planes.append(AlgAWEPlane(lam_v, alpha_v, beta_v, st.line, st.col))
            elif st.text == "cover_a":
                cover_a = _parse_tuple_list(
                    cur, "cover_a", err_cls, max_rows=MAX_AWE_COVER_LEN, max_cols=MAX_AWE_LIMBS, max_abs=MAX_AWE_VAL_ABS
                )
                cur.expect_punct(";")
            elif st.text == "cover_b":
                cover_b = _parse_tuple_list(
                    cur, "cover_b", err_cls, max_rows=MAX_AWE_COVER_LEN, max_cols=MAX_AWE_LIMBS, max_abs=MAX_AWE_VAL_ABS
                )
                cur.expect_punct(";")
            else:
                raise err_cls(f"Unsupported statement {st.text!r} in adaptive_weight_enc", line=st.line, col=st.col)
        cur.expect_punct("}")
        if w_v is None or v_v is None or not planes or cover_a is None or cover_b is None:
            raise err_cls(
                "adaptive_weight_enc requires w, v, at least one plane, cover_a, and cover_b",
                line=tok.line,
                col=tok.col,
            )
        nodes = 1 + len(planes) + len(cover_a) + len(cover_b)
        return (
            AlgAdaptiveWeightEncDecl(
                ntok.text, denom_v, lp_v, lq_v, w_v, v_v, tuple(planes), cover_a, cover_b, tok.line, tok.col
            ),
            nodes,
        )

    if kw == "hadamard_orthogonal":
        cur.advance()
        ntok = cur.expect_ident("hadamard_orthogonal name")
        if ntok.text in seen_decl_names:
            raise err_cls(f"Duplicate declaration name {ntok.text!r}", line=ntok.line, col=ntok.col)
        cur.expect_punct("(")
        cur.expect_kw("dim")
        cur.expect_punct(":")
        dim_v, dvt = cur.expect_nat("hadamard_orthogonal dim", max_val=MAX_HAD_DIM)
        if dim_v < 1:
            raise err_cls("hadamard_orthogonal dim must be >= 1", line=dvt.line, col=dvt.col)
        cur.expect_punct(")")
        cur.expect_punct("{")
        stages: list[AlgHadamardStage] = []
        while cur.peek().text != "}":
            st = cur.expect_kw("stage")
            if len(stages) >= MAX_HAD_STAGES:
                raise err_cls(f"hadamard_orthogonal exceeds {MAX_HAD_STAGES} stages", line=st.line, col=st.col)
            cur.expect_punct("(")
            cur.expect_kw("block")
            cur.expect_punct(":")
            blk_v, _ = cur.expect_nat("stage block", max_val=MAX_HAD_DIM)
            cur.expect_punct(",")
            cur.expect_kw("perm")
            cur.expect_punct(":")
            perm_v = _parse_nat_list(cur, "stage perm", err_cls, max_len=MAX_HAD_DIM, max_val=MAX_HAD_DIM)
            cur.expect_punct(",")
            cur.expect_kw("signs")
            cur.expect_punct(":")
            signs_v = _parse_sint_list(cur, "stage signs", err_cls, max_len=MAX_HAD_DIM, max_abs=16)
            cur.expect_punct(")")
            cur.expect_punct(";")
            stages.append(AlgHadamardStage(blk_v, perm_v, signs_v, st.line, st.col))
        cur.expect_punct("}")
        if not stages:
            raise err_cls("hadamard_orthogonal requires at least one stage", line=tok.line, col=tok.col)
        return AlgHadamardOrthogonalDecl(ntok.text, dim_v, tuple(stages), tok.line, tok.col), 1 + len(stages) * 2

    if kw == "structured_factor":
        cur.advance()
        ntok = cur.expect_ident("structured_factor name")
        if ntok.text in seen_decl_names:
            raise err_cls(f"Duplicate declaration name {ntok.text!r}", line=ntok.line, col=ntok.col)
        cur.expect_punct("(")
        cur.expect_kw("rows")
        cur.expect_punct(":")
        rows_v, rt = cur.expect_nat("structured_factor rows", max_val=MAX_SF_DIM)
        if rows_v < 1:
            raise err_cls("structured_factor rows must be >= 1", line=rt.line, col=rt.col)
        cur.expect_punct(",")
        cur.expect_kw("cols")
        cur.expect_punct(":")
        cols_v, ct = cur.expect_nat("structured_factor cols", max_val=MAX_SF_DIM)
        if cols_v < 1:
            raise err_cls("structured_factor cols must be >= 1", line=ct.line, col=ct.col)
        cur.expect_punct(")")
        cur.expect_punct("{")
        factors: list[AlgSparseFactor] = []
        nodes = 1
        while cur.peek().text != "}":
            ft = cur.expect_kw("factor")
            if len(factors) >= MAX_SF_FACTORS:
                raise err_cls(f"structured_factor exceeds {MAX_SF_FACTORS} factors", line=ft.line, col=ft.col)
            cur.expect_punct("(")
            cur.expect_kw("in_dim")
            cur.expect_punct(":")
            in_d, _ = cur.expect_nat("factor in_dim", max_val=MAX_SF_DIM)
            cur.expect_punct(",")
            cur.expect_kw("out_dim")
            cur.expect_punct(":")
            out_d, _ = cur.expect_nat("factor out_dim", max_val=MAX_SF_DIM)
            cur.expect_punct(")")
            cur.expect_punct("[")
            ents: list[tuple[int, int, int]] = []
            if cur.peek().text != "]":
                while True:
                    if len(ents) >= MAX_SF_FACTOR_NNZ:
                        et = cur.peek()
                        raise err_cls(f"factor exceeds {MAX_SF_FACTOR_NNZ} entries", line=et.line, col=et.col)
                    cur.expect_punct("(")
                    rv, _ = cur.expect_nat("entry row", max_val=MAX_SF_DIM)
                    cur.expect_punct(",")
                    cv, _ = cur.expect_nat("entry col", max_val=MAX_SF_DIM)
                    cur.expect_punct(",")
                    vv, _ = cur.expect_sint("entry val", max_abs=MAX_SF_VAL_ABS)
                    cur.expect_punct(")")
                    ents.append((rv, cv, vv))
                    if cur.peek().text == ",":
                        cur.advance()
                        continue
                    break
            cur.expect_punct("]")
            cur.expect_punct(";")
            factors.append(AlgSparseFactor(in_d, out_d, tuple(ents), ft.line, ft.col))
            nodes += 1 + len(ents)
        cur.expect_punct("}")
        if not factors:
            raise err_cls("structured_factor requires at least one factor", line=tok.line, col=tok.col)
        return AlgStructuredFactorDecl(ntok.text, rows_v, cols_v, tuple(factors), tok.line, tok.col), nodes

    return None


# ---------------------------------------------------------------------------
# Formatter hook
# ---------------------------------------------------------------------------

def _chunk_items(items: Sequence[str], per_line: int, indent: str) -> list[str]:
    lines: list[str] = []
    for i in range(0, len(items), per_line):
        chunk = ", ".join(items[i : i + per_line])
        suffix = "," if i + per_line < len(items) else ""
        lines.append(f"{indent}{chunk}{suffix}")
    return lines


def format_stream3_decl(d: Any) -> list[str] | None:
    if isinstance(d, AlgRNSAlphabetGEMMDecl):
        lines = [f"  rns_alphabet_gemm {d.name} {{"]
        for ent in d.entries:
            lines.append(f"    mod(m: {ent.modulus}) {{")
            for f in ent.forms:
                a_s = ", ".join(str(x) for x in f.alpha)
                b_s = ", ".join(str(x) for x in f.beta)
                lines.append(f"      form(lam: {f.lam}, group: {f.group}, alpha: [{a_s}], beta: [{b_s}]);")
            lines.append("    };")
        lines.append("  }")
        return lines

    if isinstance(d, AlgAdaptiveWeightEncDecl):
        lines = [
            f"  adaptive_weight_enc {d.name}(denom: {d.denom}, limbs_p: {d.limbs_p}, limbs_q: {d.limbs_q}) {{",
            f"    w [{', '.join(str(x) for x in d.w)}];",
            f"    v [{', '.join(str(x) for x in d.v)}];",
        ]
        for pl in d.planes:
            a_s = ", ".join(str(x) for x in pl.alpha)
            b_s = ", ".join(str(x) for x in pl.beta)
            lines.append(f"    plane(lam: {pl.lam}, alpha: [{a_s}], beta: [{b_s}]);")
        ca_items = ["[" + ", ".join(str(x) for x in row) + "]" for row in d.cover_a]
        lines.append("    cover_a [")
        lines.extend(_chunk_items(ca_items, 8, "      "))
        lines.append("    ];")
        cb_items = ["[" + ", ".join(str(x) for x in row) + "]" for row in d.cover_b]
        lines.append("    cover_b [")
        lines.extend(_chunk_items(cb_items, 8, "      "))
        lines.append("    ];")
        lines.append("  }")
        return lines

    if isinstance(d, AlgHadamardOrthogonalDecl):
        lines = [f"  hadamard_orthogonal {d.name}(dim: {d.dim}) {{"]
        for st in d.stages:
            p_s = ", ".join(str(x) for x in st.perm)
            s_s = ", ".join(str(x) for x in st.signs)
            lines.append(f"    stage(block: {st.block_size}, perm: [{p_s}], signs: [{s_s}]);")
        lines.append("  }")
        return lines

    if isinstance(d, AlgStructuredFactorDecl):
        lines = [f"  structured_factor {d.name}(rows: {d.rows}, cols: {d.cols}) {{"]
        for f in d.factors:
            ent_items = [f"({r}, {c}, {v})" for r, c, v in f.entries]
            lines.append(f"    factor(in_dim: {f.in_dim}, out_dim: {f.out_dim}) [")
            if ent_items:
                lines.extend(_chunk_items(ent_items, 8, "      "))
            lines.append("    ];")
        lines.append("  }")
        return lines

    return None


# ---------------------------------------------------------------------------
# IR lowering hooks
# ---------------------------------------------------------------------------

def lower_stream3_decl_to_ir(decl: Any) -> dict[str, Any] | None:
    if isinstance(decl, AlgRNSAlphabetGEMMDecl):
        return {
            "decl": "rns_alphabet_gemm",
            "name": decl.name,
            "entries": [
                {
                    "modulus": ent.modulus,
                    "forms": [
                        {
                            "lam": f.lam,
                            "group": f.group,
                            "alpha": list(f.alpha),
                            "beta": list(f.beta),
                        }
                        for f in ent.forms
                    ],
                }
                for ent in decl.entries
            ],
        }

    if isinstance(decl, AlgAdaptiveWeightEncDecl):
        return {
            "decl": "adaptive_weight_enc",
            "name": decl.name,
            "denom": decl.denom,
            "limbs_p": decl.limbs_p,
            "limbs_q": decl.limbs_q,
            "w": list(decl.w),
            "v": list(decl.v),
            "planes": [
                {"lam": pl.lam, "alpha": list(pl.alpha), "beta": list(pl.beta)}
                for pl in decl.planes
            ],
            "cover_a": [list(row) for row in decl.cover_a],
            "cover_b": [list(row) for row in decl.cover_b],
        }

    if isinstance(decl, AlgHadamardOrthogonalDecl):
        return {
            "decl": "hadamard_orthogonal",
            "name": decl.name,
            "dim": decl.dim,
            "stages": [
                {"block": st.block_size, "perm": list(st.perm), "signs": list(st.signs)}
                for st in decl.stages
            ],
        }

    if isinstance(decl, AlgStructuredFactorDecl):
        return {
            "decl": "structured_factor",
            "name": decl.name,
            "rows": decl.rows,
            "cols": decl.cols,
            "factors": [
                {
                    "in_dim": f.in_dim,
                    "out_dim": f.out_dim,
                    "entries": [[r, c, v] for r, c, v in f.entries],
                }
                for f in decl.factors
            ],
        }

    return None


_STREAM3_BLOCK_TO_CLS: dict[str, type[Any]] = {
    "rns_alphabet_gemm": AlgRNSAlphabetGEMMDecl,
    "adaptive_weight_enc": AlgAdaptiveWeightEncDecl,
    "hadamard_orthogonal": AlgHadamardOrthogonalDecl,
    "structured_factor": AlgStructuredFactorDecl,
}


def lower_open_race_stream3(
    alg_block: str,
    mod: Any,
    case_id: str,
    race: str,
    err_cls: type[Exception],
) -> dict[str, Any] | None:
    cls = _STREAM3_BLOCK_TO_CLS.get(alg_block)
    if cls is None:
        return None
    blocks = [d for d in mod.decls if isinstance(d, cls)]
    if len(blocks) != 1 or len(mod.decls) != 1:
        raise err_cls(
            f"{race} requires exactly 1 {alg_block} declaration",
            line=mod.line,
            col=mod.col,
        )
    ir = lower_stream3_decl_to_ir(blocks[0])
    assert ir is not None
    ir.pop("decl", None)
    ir.pop("name", None)
    return {"case_id": case_id, **ir}


# ---------------------------------------------------------------------------
# Lean literal formatting helpers
# ---------------------------------------------------------------------------

def _lean_int(v: int) -> str:
    return f"({v})" if v < 0 else str(v)


def _lean_nat_list(xs: Sequence[int]) -> str:
    return "[" + ", ".join(str(int(v)) for v in xs) + "]"


def _lean_int_list(xs: Sequence[int]) -> str:
    return "[" + ", ".join(_lean_int(int(v)) for v in xs) + "]"


def _lean_chunked_list_defs(
    prefix: str, elem_type: str, item_lits: Sequence[str], chunk_size: int = 24
) -> tuple[list[str], str]:
    """Emit chunked `private def`s of at most `chunk_size` elements to avoid
    Lean 4's quadratic list-literal elaborator overhead on large lists."""
    if len(item_lits) <= chunk_size:
        return [], "[" + ", ".join(item_lits) + "]"
    lines: list[str] = []
    names: list[str] = []
    for idx in range(0, len(item_lits), chunk_size):
        cname = f"{prefix}_{idx // chunk_size}"
        chunk = ", ".join(item_lits[idx : idx + chunk_size])
        lines.append(f"private def {cname} : List ({elem_type}) := [{chunk}]")
        names.append(cname)
    lines.append(f"private def {prefix} : List ({elem_type}) := " + " ++ ".join(names))
    return lines, prefix


def _is_power_of_two(n: int) -> bool:
    return n >= 1 and (n & (n - 1)) == 0


def _apply_sylvester_py(xs: list[int]) -> list[int]:
    n = len(xs)
    if n <= 1:
        return list(xs)
    half = n // 2
    a = _apply_sylvester_py(xs[:half])
    b = _apply_sylvester_py(xs[half:])
    return [x + y for x, y in zip(a, b)] + [x - y for x, y in zip(a, b)]


# ---------------------------------------------------------------------------
# Python reference semantics + Lean 4.14.0 replay snippet builder
# ---------------------------------------------------------------------------

def build_stream3_lean_snippet(
    family: str,
    alg_block: str,
    submode: str | None,
    rid: str,
    case_id: str,
    spec: Mapping[str, Any],
    plan: Mapping[str, Any],
    err_cls: type[Exception],
) -> tuple[bool, int, str | None, str, list[str], str] | None:
    """Verify a Stream 3 plan in Python and build a self-contained Lean 4.14.0 replay snippet."""

    # 1. RNSAlphabetGEMM
    if family == "RNSAlphabetGEMM" and alg_block == "rns_alphabet_gemm":
        alphabet = [int(v) for v in spec["alphabet"]]
        alpha_set = set(alphabet)
        inner_k = int(spec["inner_k"])
        crt_bound = int(spec["crt_bound"])
        acc_cap = int(spec["acc_cap"])
        max_total_rank = int(spec["max_total_rank"])
        entries = plan["entries"]

        moduli = [int(e["modulus"]) for e in entries]
        total_rank = sum(len(e["forms"]) for e in entries)
        ok = inner_k > 0 and len(entries) > 0 and total_rank <= max_total_rank
        err_msg: str | None = None if ok else "rns_alphabet_gemm header/rank bound failed."

        if ok:
            for i in range(len(moduli)):
                if moduli[i] < 2:
                    ok, err_msg = False, f"Modulus {moduli[i]} < 2."
                    break
                for j in range(i + 1, len(moduli)):
                    if math.gcd(moduli[i], moduli[j]) != 1:
                        ok, err_msg = False, f"Non-coprime moduli {moduli[i]} and {moduli[j]}."
                        break
                if not ok:
                    break

        if ok:
            prod = 1
            for m in moduli:
                prod *= m
            if prod <= crt_bound:
                ok, err_msg = False, f"CRT product {prod} <= crt_bound {crt_bound}."

        if ok:
            for e in entries:
                m = int(e["modulus"])
                forms = e["forms"]
                if not forms:
                    ok, err_msg = False, f"Modulus {m} has empty forms."
                    break
                for fi, f in enumerate(forms):
                    al = [int(x) for x in f["alpha"]]
                    be = [int(x) for x in f["beta"]]
                    if len(al) != m or len(be) != m:
                        ok, err_msg = False, f"Modulus {m} form {fi} length mismatch."
                        break
                    if any(v not in alpha_set for v in al) or any(v not in alpha_set for v in be):
                        ok, err_msg = False, f"Modulus {m} form {fi} contains value outside alphabet."
                        break
                if not ok:
                    break
                # Bilinear congruence
                for t in range(m):
                    for u in range(m):
                        s = 0
                        for f in forms:
                            s += int(f["lam"]) * int(f["alpha"][t]) * int(f["beta"][u])
                        if (s - t * u) % m != 0:
                            ok, err_msg = False, f"Modulus {m} congruence mismatch at ({t}, {u}): {s} != {t*u} mod {m}."
                            break
                    if not ok:
                        break
                if not ok:
                    break
                # Per-group accumulator bound
                groups = {int(f["group"]) for f in forms}
                for g in groups:
                    load = 0
                    for f in forms:
                        if int(f["group"]) == g:
                            ma = max((abs(int(x)) for x in f["alpha"]), default=0)
                            mb = max((abs(int(x)) for x in f["beta"]), default=0)
                            load += ma * mb
                    if inner_k * load > acc_cap:
                        ok, err_msg = False, f"Modulus {m} group {g} accumulator {inner_k * load} > {acc_cap}."
                        break
                if not ok:
                    break

        cost = total_rank
        thm = "RaceToZero.Families.RNSAlphabetGEMM.checkRNSAlphabetGEMM_sound"
        exp_b = "true" if ok else "false"
        entries_lit: list[str] = []
        for e in entries:
            flits = []
            for f in e["forms"]:
                flits.append(
                    f"{{ lam := {_lean_int(int(f['lam']))}, "
                    f"alpha := {_lean_int_list(f['alpha'])}, "
                    f"beta := {_lean_int_list(f['beta'])}, "
                    f"group := {int(f['group'])} }}"
                )
            entries_lit.append(f"{{ modulus := {int(e['modulus'])}, forms := [{', '.join(flits)}] }}")
        snippet_lines = [
            "import RaceToZero.Families.RNSAlphabetGEMM",
            "open RaceToZero.Families.RNSAlphabetGEMM",
            "set_option maxHeartbeats 32000000",
            "set_option maxRecDepth 16384",
            "private def replaySpec : RNSAlphabetSpec :=",
            f"  {{ alphabet := {_lean_int_list(alphabet)}, innerK := {inner_k}, "
            f"crtBound := {crt_bound}, accCap := {acc_cap}, maxTotalRank := {max_total_rank} }}",
            "private def replayPlan : RNSAlphabetPlan :=",
            f"  {{ entries := [{', '.join(entries_lit)}] }}",
            f"theorem replay_check : checkRNSAlphabetGEMM replaySpec replayPlan {cost} = {exp_b} := by decide",
            "#print axioms replay_check",
            f"#print axioms {thm}",
            "",
        ]
        return ok, cost, err_msg, "\n".join(snippet_lines), ["replay_check", thm], thm

    # 2. AdaptiveWeightEncoding
    if family == "AdaptiveWeightEncoding" and alg_block == "adaptive_weight_enc":
        alphabet = [int(v) for v in spec["alphabet"]]
        alpha_set = set(alphabet)
        p = int(spec["limbs_p"])
        q = int(spec["limbs_q"])
        tx_a = int(spec["target_x_a"])
        tx_b = int(spec["target_x_b"])
        max_denom = int(spec["max_denom"])
        max_rank = int(spec["max_rank"])

        denom = int(plan["denom"])
        w = [int(x) for x in plan["w"]]
        v = [int(x) for x in plan["v"]]
        planes = plan["planes"]
        cover_a = [[int(x) for x in row] for row in plan["cover_a"]]
        cover_b = [[int(x) for x in row] for row in plan["cover_b"]]

        if int(plan["limbs_p"]) != p or int(plan["limbs_q"]) != q:
            raise err_cls("adaptive_weight_enc limbs_p/limbs_q mismatch with spec.")

        ok = (
            p > 0 and q > 0
            and _is_power_of_two(denom) and denom <= max_denom
            and len(w) == p and len(v) == q
            and 1 <= len(planes) <= max_rank
            and all(len(pl["alpha"]) == p and len(pl["beta"]) == q for pl in planes)
            and len(cover_a) == 2 * tx_a + 1
            and len(cover_b) == 2 * tx_b + 1
        )
        err_msg = None if ok else "adaptive_weight_enc header/dimension/power-of-2 check failed."

        if ok:
            for i in range(p):
                for j in range(q):
                    lhs = sum(int(pl["lam"]) * int(pl["alpha"][i]) * int(pl["beta"][j]) for pl in planes)
                    rhs = denom * w[i] * v[j]
                    if lhs != rhs:
                        ok, err_msg = False, f"Matrix identity mismatch at ({i},{j}): {lhs} != {rhs}."
                        break
                if not ok:
                    break

        if ok:
            for idx, a in enumerate(cover_a):
                target = idx - tx_a
                if len(a) != p or any(c not in alpha_set for c in a):
                    ok, err_msg = False, f"cover_a[{target}] has invalid length or non-alphabet entry."
                    break
                if sum(wi * ai for wi, ai in zip(w, a)) != target:
                    ok, err_msg = False, f"cover_a[{target}] does not reconstruct {target}."
                    break
                for pi, pl in enumerate(planes):
                    proj = sum(int(ai_c) * ai for ai_c, ai in zip(pl["alpha"], a))
                    if proj not in alpha_set:
                        ok, err_msg = False, f"cover_a[{target}] plane {pi} projection {proj} not in alphabet."
                        break
                if not ok:
                    break

        if ok:
            for idx, b in enumerate(cover_b):
                target = idx - tx_b
                if len(b) != q or any(c not in alpha_set for c in b):
                    ok, err_msg = False, f"cover_b[{target}] has invalid length or non-alphabet entry."
                    break
                if sum(vi * bi for vi, bi in zip(v, b)) != target:
                    ok, err_msg = False, f"cover_b[{target}] does not reconstruct {target}."
                    break
                for pi, pl in enumerate(planes):
                    proj = sum(int(bi_c) * bi for bi_c, bi in zip(pl["beta"], b))
                    if proj not in alpha_set:
                        ok, err_msg = False, f"cover_b[{target}] plane {pi} projection {proj} not in alphabet."
                        break
                if not ok:
                    break

        acc_peak = 0
        for pl in planes:
            al = [int(x) for x in pl["alpha"]]
            be = [int(x) for x in pl["beta"]]
            ma = max((abs(sum(x * y for x, y in zip(al, a))) for a in cover_a), default=0)
            mb = max((abs(sum(x * y for x, y in zip(be, b))) for b in cover_b), default=0)
            acc_peak = max(acc_peak, ma * mb)
        cost = len(planes) * 1000 + acc_peak

        thm = "RaceToZero.Families.AdaptiveWeightEncoding.checkAdaptiveWeightEncoding_sound"
        exp_b = "true" if ok else "false"
        planes_lit = ", ".join(
            f"{{ lam := {_lean_int(int(pl['lam']))}, alpha := {_lean_int_list(pl['alpha'])}, beta := {_lean_int_list(pl['beta'])} }}"
            for pl in planes
        )
        cov_a_defs, cov_a_expr = _lean_chunked_list_defs(
            "replayCoverA", "List Int", [_lean_int_list(row) for row in cover_a], chunk_size=24
        )
        cov_b_defs, cov_b_expr = _lean_chunked_list_defs(
            "replayCoverB", "List Int", [_lean_int_list(row) for row in cover_b], chunk_size=24
        )
        snippet_lines = [
            "import RaceToZero.Families.AdaptiveWeightEncoding",
            "open RaceToZero.Families.AdaptiveWeightEncoding",
            "set_option maxHeartbeats 32000000",
            "set_option maxRecDepth 16384",
            *cov_a_defs,
            *cov_b_defs,
            "private def replaySpec : AWESpec :=",
            f"  {{ alphabet := {_lean_int_list(alphabet)}, limbsP := {p}, limbsQ := {q}, "
            f"targetXA := {tx_a}, targetXB := {tx_b}, maxDenom := {max_denom}, maxRank := {max_rank} }}",
            "private def replayPlan : AWEPlan :=",
            f"  {{ denom := {denom}, w := {_lean_int_list(w)}, v := {_lean_int_list(v)}, "
            f"planes := [{planes_lit}], coverA := {cov_a_expr}, coverB := {cov_b_expr} }}",
            f"theorem replay_check : checkAdaptiveWeightEncoding replaySpec replayPlan {cost} = {exp_b} := by decide",
            "#print axioms replay_check",
            f"#print axioms {thm}",
            "",
        ]
        return ok, cost, err_msg, "\n".join(snippet_lines), ["replay_check", thm], thm

    # 3. HadamardOrthogonalCircuit
    if family == "HadamardOrthogonalCircuit" and alg_block == "hadamard_orthogonal":
        dim = int(spec["dim"])
        allowed_blocks = [int(b) for b in spec["allowed_blocks"]]
        max_depth = int(spec["max_depth"])
        scale_denom = int(spec["scale_denom"])
        vectors = [[int(v) for v in row] for row in spec["vectors"]]

        if int(plan["dim"]) != dim:
            raise err_cls("hadamard_orthogonal dim mismatch with spec.")
        stages = plan["stages"]

        ok = (
            dim > 0 and scale_denom > 0 and len(vectors) > 0
            and all(len(x) == dim and sum(v * v for v in x) > 0 for x in vectors)
            and 1 <= len(stages) <= max_depth
        )
        err_msg = None if ok else "hadamard_orthogonal spec/depth check failed."

        if ok:
            for si, st in enumerate(stages):
                k = int(st["block"])
                perm = [int(x) for x in st["perm"]]
                signs = [int(x) for x in st["signs"]]
                if k not in allowed_blocks or not _is_power_of_two(k) or dim % k != 0:
                    ok, err_msg = False, f"Stage {si} invalid block size {k}."
                    break
                if len(perm) != dim or sorted(perm) != list(range(dim)):
                    ok, err_msg = False, f"Stage {si} perm is not a bijection on 0..{dim - 1}."
                    break
                if len(signs) != dim or any(s not in (1, -1) for s in signs):
                    ok, err_msg = False, f"Stage {si} signs must be in {{+1, -1}}."
                    break

        # Compute exact circuitCost even when ok is False (matching Lean)
        s_prod = 1
        for st in stages:
            s_prod *= int(st["block"])

        worst_cost = 0
        for x in vectors:
            cur_v = list(x)
            for st in stages:
                k = int(st["block"])
                perm = [int(idx) for idx in st["perm"]]
                signs = [int(s) for s in st["signs"]]
                permed = [cur_v[idx] if 0 <= idx < len(cur_v) else 0 for idx in perm]
                if _is_power_of_two(k) and k > 0:
                    had: list[int] = []
                    for blk_i in range(len(permed) // k):
                        had.extend(_apply_sylvester_py(permed[blk_i * k : (blk_i + 1) * k]))
                else:
                    had = permed
                cur_v = [s * val for s, val in zip(signs, had)]
            norm_sq = sum(v * v for v in x)
            denom_v = s_prod * norm_sq
            max_sq = max((v * v for v in cur_v), default=0)
            vc = 0 if denom_v == 0 else (dim * max_sq * scale_denom + denom_v - 1) // denom_v
            worst_cost = max(worst_cost, vc)

        cost = worst_cost
        thm = "RaceToZero.Families.HadamardOrthogonalCircuit.checkHadamardOrthogonal_sound"
        exp_b = "true" if ok else "false"
        vecs_lit = ", ".join(_lean_int_list(x) for x in vectors)
        stages_lit = ", ".join(
            f"{{ blockSize := {int(st['block'])}, perm := {_lean_nat_list(st['perm'])}, signs := {_lean_int_list(st['signs'])} }}"
            for st in stages
        )
        snippet_lines = [
            "import RaceToZero.Families.HadamardOrthogonalCircuit",
            "open RaceToZero.Families.HadamardOrthogonalCircuit",
            "set_option maxHeartbeats 32000000",
            "set_option maxRecDepth 16384",
            "private def replaySpec : HadamardSpec :=",
            f"  {{ dim := {dim}, allowedBlocks := {_lean_nat_list(allowed_blocks)}, "
            f"maxDepth := {max_depth}, scaleDenom := {scale_denom}, vectors := [{vecs_lit}] }}",
            "private def replayCirc : HadamardCircuit :=",
            f"  {{ stages := [{stages_lit}] }}",
            f"theorem replay_check : checkHadamardOrthogonal replaySpec replayCirc {cost} = {exp_b} := by decide",
            "#print axioms replay_check",
            f"#print axioms {thm}",
            "",
        ]
        return ok, cost, err_msg, "\n".join(snippet_lines), ["replay_check", thm], thm

    # 4. StructuredFactorCircuit
    if family == "StructuredFactorCircuit" and alg_block == "structured_factor":
        rows = int(spec["rows"])
        cols = int(spec["cols"])
        scale = int(spec["scale"])
        target_mat = [[int(v) for v in row] for row in spec["target_matrix"]]
        max_depth = int(spec["max_depth"])
        max_row_nnz = int(spec["max_row_nnz"])
        max_total_nnz = int(spec["max_total_nnz"])

        if int(plan["rows"]) != rows or int(plan["cols"]) != cols:
            raise err_cls("structured_factor rows/cols mismatch with spec.")
        factors = plan["factors"]
        total_nnz = sum(len(f["entries"]) for f in factors)

        ok = (
            rows > 0 and cols > 0 and scale != 0
            and len(target_mat) == rows and all(len(r) == cols for r in target_mat)
            and 1 <= len(factors) <= max_depth
            and total_nnz <= max_total_nnz
        )
        err_msg = None if ok else "structured_factor spec/depth/nnz bound failed."

        if ok:
            exp_in = cols
            for fi, f in enumerate(factors):
                in_d = int(f["in_dim"])
                out_d = int(f["out_dim"])
                if in_d <= 0 or out_d <= 0 or in_d != exp_in:
                    ok, err_msg = False, f"Factor {fi} dimension mismatch: in_dim={in_d}, expected {exp_in}."
                    break
                exp_in = out_d
                ents = [(int(e[0]), int(e[1]), int(e[2])) for e in f["entries"]]
                prev_coord: tuple[int, int] | None = None
                row_counts: dict[int, int] = {}
                for r, c, v in ents:
                    if not (0 <= r < out_d and 0 <= c < in_d and v != 0):
                        ok, err_msg = False, f"Factor {fi} invalid entry ({r},{c},{v})."
                        break
                    if prev_coord is not None and not (prev_coord < (r, c)):
                        ok, err_msg = False, f"Factor {fi} entries must be strictly sorted by (row, col)."
                        break
                    prev_coord = (r, c)
                    row_counts[r] = row_counts.get(r, 0) + 1
                    if max_row_nnz > 0 and row_counts[r] > max_row_nnz:
                        ok, err_msg = False, f"Factor {fi} row {r} exceeds max_row_nnz {max_row_nnz}."
                        break
                if not ok:
                    break
            if ok and exp_in != rows:
                ok, err_msg = False, f"Final factor out_dim={exp_in} != rows={rows}."

        if ok:
            for j in range(cols):
                vec = [1 if i == j else 0 for i in range(cols)]
                for f in factors:
                    nxt = [0] * int(f["out_dim"])
                    for r, c, v in f["entries"]:
                        nxt[int(r)] += int(v) * vec[int(c)]
                    vec = nxt
                expected_col = [scale * target_mat[i][j] for i in range(rows)]
                if vec != expected_col:
                    ok, err_msg = False, f"Matrix product mismatch on column {j}."
                    break

        cost = total_nnz
        thm = "RaceToZero.Families.StructuredFactorCircuit.checkStructuredFactor_sound"
        exp_b = "true" if ok else "false"
        mat_defs, mat_expr = _lean_chunked_list_defs(
            "replayTargetMat", "List Int", [_lean_int_list(row) for row in target_mat], chunk_size=16
        )
        fac_defs: list[str] = []
        facs_lit: list[str] = []
        for fi, f in enumerate(factors):
            elits = [f"({int(r)}, {int(c)}, {_lean_int(int(v))})" for r, c, v in f["entries"]]
            edefs, eexpr = _lean_chunked_list_defs(
                f"replayFacEnts_{fi}", "Nat × Nat × Int", elits, chunk_size=32
            )
            fac_defs.extend(edefs)
            facs_lit.append(f"{{ inDim := {int(f['in_dim'])}, outDim := {int(f['out_dim'])}, entries := {eexpr} }}")
        snippet_lines = [
            "import RaceToZero.Families.StructuredFactorCircuit",
            "open RaceToZero.Families.StructuredFactorCircuit",
            "set_option maxHeartbeats 32000000",
            "set_option maxRecDepth 16384",
            *mat_defs,
            *fac_defs,
            "private def replaySpec : StructuredFactorSpec :=",
            f"  {{ rows := {rows}, cols := {cols}, scale := {_lean_int(scale)}, "
            f"targetMatrix := {mat_expr}, maxDepth := {max_depth}, "
            f"maxRowNnz := {max_row_nnz}, maxTotalNnz := {max_total_nnz} }}",
            "private def replayCirc : FactorCircuit :=",
            f"  {{ factors := [{', '.join(facs_lit)}] }}",
            f"theorem replay_check : checkStructuredFactor replaySpec replayCirc {cost} = {exp_b} := by decide",
            "#print axioms replay_check",
            f"#print axioms {thm}",
            "",
        ]
        return ok, cost, err_msg, "\n".join(snippet_lines), ["replay_check", thm], thm

    return None
