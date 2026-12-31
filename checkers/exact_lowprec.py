# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Exact low-precision FP4 E2M1 bilinear decomposition checker and reference library.

Pure Python stdlib implementation matching
``checkers/lean/RaceToZero/Families/ExactLowPrecArith.lean``.

FP4 E2M1 exact numerical values ``{0, +/-0.5, +/-1, +/-1.5, +/-2, +/-3, +/-4, +/-6}``
are represented exactly as integers scaled by 2:

    FP4_SCALED2 = (0, 1, -1, 2, -2, 3, -3, 4, -4, 6, -6, 8, -8, 12, -12)

Notice that there are 15 distinct numerical values (``+0`` and ``-0`` both equal ``0``).
Every decomposition is checked exhaustively over the FULL declared Cartesian product
``[lo_a, hi_a] x [lo_b, hi_b]``, including asymmetric two's-complement endpoints
``-8`` and ``-128``, verifying:

1. Every emitted slice lies in ``FP4_SCALED2``.
2. Exact integer reconstruction
   ``sum_i scales[i] * enc_a(a)[i] * enc_b(b)[i] == recon_den * a * b``.
3. Every partial and final accumulator stays within signed two's-complement
   ``[-2^(acc_bits - 1), 2^(acc_bits - 1) - 1]``.

Tracks both ``fp4_product_count`` and ``total_charged_ops`` (FP4 products + operand
encoding ops + reconstruction shifts/adds, with slice storage reported separately).
"""

from __future__ import annotations

from dataclasses import dataclass, field
import json
from typing import Any, Mapping

FP4_SCALED2: tuple[int, ...] = (
    0,
    1,
    -1,
    2,
    -2,
    3,
    -3,
    4,
    -4,
    6,
    -6,
    8,
    -8,
    12,
    -12,
)
FP4_SCALED2_SET: frozenset[int] = frozenset(FP4_SCALED2)
FP4_CARDINALITY: int = len(FP4_SCALED2)  # 15 distinct numerical values


def _is_strict_int(x: Any) -> bool:
    return isinstance(x, int) and not isinstance(x, bool)


def signed_min(acc_bits: int) -> int:
    return -(1 << (acc_bits - 1))


def signed_max(acc_bits: int) -> int:
    return (1 << (acc_bits - 1)) - 1


def min_signed_bits_for(value_abs_max: int, has_positive_eq_pow2: bool = False) -> int:
    """Minimum signed two's-complement bit-width accommodating ``[-M, +M]`` (or ``[-M, M-1]``)."""
    if value_abs_max < 0:
        raise ValueError("value_abs_max must be non-negative")
    bits = 1
    while True:
        hi = signed_max(bits)
        lo = signed_min(bits)
        if has_positive_eq_pow2:
            if lo <= -value_abs_max and value_abs_max - 1 <= hi:
                return bits
        elif lo <= -value_abs_max and value_abs_max <= hi:
            return bits
        bits += 1


def _scale_recon_ops(scale: int) -> int:
    """Charge shift/add cost for multiplying a slice accumulator by integer ``scale``."""
    mag = abs(scale)
    if mag <= 1:
        return 0
    # Power of 2: single bit-shift
    if mag & (mag - 1) == 0:
        return 1
    # General constant: approximate shift-add cost via binary popcount + shift count - 1
    # (for example, 3 = (x << 1) + x -> 2 ops; conservative transparent proxy)
    return mag.bit_length() + mag.bit_count() - 2


@dataclass(frozen=True)
class LowPrecDecomp:
    """Declarative exact FP4 E2M1 bilinear decomposition specification."""

    name: str
    dom_a: tuple[int, int]
    dom_b: tuple[int, int]
    num_products: int
    enc_a: Mapping[int, tuple[int, ...]]
    enc_b: Mapping[int, tuple[int, ...]]
    scales: tuple[int, ...]
    recon_den: int
    acc_bits: int
    encode_ops_a: int = 0
    encode_ops_b: int = 0
    notes: str = ""

    def recon_ops(self) -> int:
        adds = max(0, self.num_products - 1)
        scale_ops = sum(_scale_recon_ops(s) for s in self.scales)
        return adds + scale_ops

    def total_charged_ops(self) -> int:
        return self.num_products + self.encode_ops_a + self.encode_ops_b + self.recon_ops()

    def slice_storage_bits(self) -> int:
        """4 bits per FP4 slice for both operand A and operand B."""
        return 4 * self.num_products * 2


@dataclass
class VerificationResult:
    valid: bool
    name: str
    fp4_product_count: int
    total_charged_ops: int
    pairs_checked: int
    max_abs_partial_acc: int
    min_signed_acc_bits_needed: int
    acc_bits: int
    cost_breakdown: dict[str, int]
    asymmetric_endpoints_verified: dict[str, bool]
    errors: list[str] = field(default_factory=list)

    def to_dict(self) -> dict[str, Any]:
        return {
            "valid": self.valid,
            "name": self.name,
            "fp4_product_count": self.fp4_product_count,
            "total_charged_ops": self.total_charged_ops,
            "pairs_checked": self.pairs_checked,
            "max_abs_partial_acc": self.max_abs_partial_acc,
            "min_signed_acc_bits_needed": self.min_signed_acc_bits_needed,
            "acc_bits": self.acc_bits,
            "cost_breakdown": self.cost_breakdown,
            "asymmetric_endpoints_verified": self.asymmetric_endpoints_verified,
            "errors": list(self.errors),
        }


def pigeonhole_min_products(dom_a: tuple[int, int], dom_b: tuple[int, int]) -> dict[str, Any]:
    """Elementary lower bound on FP4 E2M1 products for any exact bilinear decomposition.

    Since FP4 E2M1 has 15 distinct numerical values (``+0 == -0``), for any nonzero
    ``a`` in ``dom_a``, the map ``b -> (enc_b(b)[0], ..., enc_b(b)[p-1])`` must be
    injective on ``dom_b``, forcing ``15^p >= |dom_b|`` (and symmetrically for ``dom_a``).
    Moreover, if both ``|dom_a| > 15`` and ``|dom_b| > 15``, then no rank-1 outer product
    fits in a single FP4 slice and no rank-2 sum can equal a rank-1 matrix without one
    factor lying in a 1D FP4 span, yielding ``p >= 3``.
    """
    len_a = dom_a[1] - dom_a[0] + 1
    len_b = dom_b[1] - dom_b[0] + 1
    need = max(len_a, len_b)
    p = 1
    while FP4_CARDINALITY ** p < need:
        p += 1
    rank_lb = 3 if (len_a > FP4_CARDINALITY and len_b > FP4_CARDINALITY) else p
    lb = max(p, rank_lb)
    return {
        "len_a": len_a,
        "len_b": len_b,
        "fp4_distinct_values": FP4_CARDINALITY,
        "pigeonhole_lb": p,
        "rank_enhanced_lb": lb,
    }


def check_ternary_int8_2prod_impossible(symmetric: bool = False) -> dict[str, Any]:
    """Formal pigeonhole proof summary that 2-product pure FP4 E2M1 TERNARY x INT8 is impossible."""
    lo_b = -127 if symmetric else -128
    dom_b = (lo_b, 127)
    size_b = dom_b[1] - dom_b[0] + 1
    capacity_2_slices = FP4_CARDINALITY ** 2  # 225
    assert capacity_2_slices < size_b
    return {
        "domain_a": [-1, 1],
        "domain_b": [lo_b, 127],
        "domain_b_size": size_b,
        "fp4_distinct_values": FP4_CARDINALITY,
        "max_2slice_pairs": capacity_2_slices,
        "impossible_in_2_products": True,
        "reason": (
            f"At a=1, (enc_b(b)[0], enc_b(b)[1]) must be injective on {size_b} values "
            f"into FP4_E2M1^2 of size {FP4_CARDINALITY}^2 = {capacity_2_slices} < {size_b}."
        ),
    }


def verify_lowprec_decomp(
    d: LowPrecDecomp,
    *,
    required_dom_a: tuple[int, int] | None = None,
    required_dom_b: tuple[int, int] | None = None,
) -> VerificationResult:
    """Exhaustively verify a ``LowPrecDecomp`` over its full declared domain.

    If ``required_dom_a`` / ``required_dom_b`` are supplied, also rejects any
    decomposition whose declared domain fails to cover the required domain
    (anti-partial-domain-cheating check).
    """
    errors: list[str] = []

    if not _is_strict_int(d.num_products) or d.num_products <= 0:
        errors.append("num_products must be a positive integer")
    if not _is_strict_int(d.recon_den) or d.recon_den <= 0:
        errors.append("recon_den must be a positive integer")
    if not _is_strict_int(d.acc_bits) or d.acc_bits <= 0:
        errors.append("acc_bits must be a positive integer")
    if len(d.scales) != d.num_products or not all(_is_strict_int(s) for s in d.scales):
        errors.append(f"scales must contain exactly {d.num_products} strict integers")

    lo_a, hi_a = d.dom_a
    lo_b, hi_b = d.dom_b
    if not (_is_strict_int(lo_a) and _is_strict_int(hi_a) and lo_a <= hi_a):
        errors.append(f"invalid dom_a: {d.dom_a}")
    if not (_is_strict_int(lo_b) and _is_strict_int(hi_b) and lo_b <= hi_b):
        errors.append(f"invalid dom_b: {d.dom_b}")

    if required_dom_a is not None and (lo_a > required_dom_a[0] or hi_a < required_dom_a[1]):
        errors.append(
            f"dom_a {d.dom_a} does not cover required domain {required_dom_a} (partial-domain rejected)"
        )
    if required_dom_b is not None and (lo_b > required_dom_b[0] or hi_b < required_dom_b[1]):
        errors.append(
            f"dom_b {d.dom_b} does not cover required domain {required_dom_b} (partial-domain rejected)"
        )

    cost_breakdown = {
        "fp4_products": d.num_products,
        "encode_ops_a": d.encode_ops_a,
        "encode_ops_b": d.encode_ops_b,
        "recon_ops": d.recon_ops(),
        "slice_storage_bits_per_pair": d.slice_storage_bits(),
    }

    if errors:
        return VerificationResult(
            valid=False,
            name=d.name,
            fp4_product_count=d.num_products,
            total_charged_ops=d.total_charged_ops(),
            pairs_checked=0,
            max_abs_partial_acc=0,
            min_signed_acc_bits_needed=0,
            acc_bits=d.acc_bits,
            cost_breakdown=cost_breakdown,
            asymmetric_endpoints_verified={"dom_a_lo": False, "dom_b_lo": False},
            errors=errors,
        )

    # Check enc_a and enc_b completeness and FP4 E2M1 representability
    for a in range(lo_a, hi_a + 1):
        if a not in d.enc_a:
            errors.append(f"missing enc_a entry for a={a}")
            continue
        sl = d.enc_a[a]
        if len(sl) != d.num_products:
            errors.append(f"enc_a[{a}] has length {len(sl)}, expected {d.num_products}")
            continue
        for idx, v in enumerate(sl):
            if not _is_strict_int(v) or v not in FP4_SCALED2_SET:
                errors.append(f"enc_a[{a}][{idx}]={v!r} is not in FP4_SCALED2")

    for b in range(lo_b, hi_b + 1):
        if b not in d.enc_b:
            errors.append(f"missing enc_b entry for b={b}")
            continue
        sl = d.enc_b[b]
        if len(sl) != d.num_products:
            errors.append(f"enc_b[{b}] has length {len(sl)}, expected {d.num_products}")
            continue
        for idx, v in enumerate(sl):
            if not _is_strict_int(v) or v not in FP4_SCALED2_SET:
                errors.append(f"enc_b[{b}][{idx}]={v!r} is not in FP4_SCALED2")

    if errors:
        return VerificationResult(
            valid=False,
            name=d.name,
            fp4_product_count=d.num_products,
            total_charged_ops=d.total_charged_ops(),
            pairs_checked=0,
            max_abs_partial_acc=0,
            min_signed_acc_bits_needed=0,
            acc_bits=d.acc_bits,
            cost_breakdown=cost_breakdown,
            asymmetric_endpoints_verified={"dom_a_lo": False, "dom_b_lo": False},
            errors=errors[:32],
        )

    acc_lo = signed_min(d.acc_bits)
    acc_hi = signed_max(d.acc_bits)
    pairs_checked = 0
    max_abs_acc = 0
    min_acc_seen = 0
    max_acc_seen = 0
    lo_a_ok = True
    lo_b_ok = True

    n = d.num_products
    scales = d.scales
    recon_den = d.recon_den

    for a in range(lo_a, hi_a + 1):
        ua = d.enc_a[a]
        for b in range(lo_b, hi_b + 1):
            ub = d.enc_b[b]
            acc = 0
            pair_ok = True
            for i in range(n):
                acc += scales[i] * ua[i] * ub[i]
                if acc < min_acc_seen:
                    min_acc_seen = acc
                if acc > max_acc_seen:
                    max_acc_seen = acc
                abs_acc = -acc if acc < 0 else acc
                if abs_acc > max_abs_acc:
                    max_abs_acc = abs_acc
                if acc < acc_lo or acc > acc_hi:
                    if len(errors) < 32:
                        errors.append(
                            f"accumulator overflow at (a={a}, b={b}, step={i + 1}): "
                            f"{acc} not in [{acc_lo}, {acc_hi}]"
                        )
                    pair_ok = False
            expected = recon_den * a * b
            if acc != expected:
                if len(errors) < 32:
                    errors.append(
                        f"reconstruction mismatch at (a={a}, b={b}): got {acc}, expected {expected}"
                    )
                pair_ok = False
            if a == lo_a and not pair_ok:
                lo_a_ok = False
            if b == lo_b and not pair_ok:
                lo_b_ok = False
            pairs_checked += 1

    # Minimum signed bits accommodating [min_acc_seen, max_acc_seen]
    min_bits = 1
    while signed_min(min_bits) > min_acc_seen or signed_max(min_bits) < max_acc_seen:
        min_bits += 1

    return VerificationResult(
        valid=len(errors) == 0,
        name=d.name,
        fp4_product_count=d.num_products,
        total_charged_ops=d.total_charged_ops(),
        pairs_checked=pairs_checked,
        max_abs_partial_acc=max_abs_acc,
        min_signed_acc_bits_needed=min_bits,
        acc_bits=d.acc_bits,
        cost_breakdown=cost_breakdown,
        asymmetric_endpoints_verified={
            "dom_a_lo": lo_a_ok,
            "dom_b_lo": lo_b_ok,
        },
        errors=errors,
    )


def verify_gemm_lift(
    d: LowPrecDecomp,
    mat_a: list[list[int]],
    mat_b: list[list[int]],
) -> dict[str, Any]:
    """Verify exact scalar-to-GEMM lifting on concrete integer matrices ``A (M x K)`` and ``B (K x N)``."""
    m = len(mat_a)
    k = len(mat_a[0]) if m else 0
    if len(mat_b) != k:
        raise ValueError("matrix inner dimensions do not match")
    n = len(mat_b[0]) if k else 0

    for i in range(m):
        for j in range(k):
            v = mat_a[i][j]
            if not (d.dom_a[0] <= v <= d.dom_a[1]):
                raise ValueError(f"mat_a[{i}][{j}]={v} outside dom_a {d.dom_a}")
    for j in range(k):
        for l in range(n):
            v = mat_b[j][l]
            if not (d.dom_b[0] <= v <= d.dom_b[1]):
                raise ValueError(f"mat_b[{j}][{l}]={v} outside dom_b {d.dom_b}")

    # Direct exact scaled GEMM
    expected = [[0 for _ in range(n)] for _ in range(m)]
    for i in range(m):
        for l in range(n):
            expected[i][l] = sum(d.recon_den * mat_a[i][j] * mat_b[j][l] for j in range(k))

    # Lifted per-slice FP4 GEMMs + weighted reconstruction
    lifted = [[0 for _ in range(n)] for _ in range(m)]
    for s in range(d.num_products):
        w = d.scales[s]
        for i in range(m):
            for l in range(n):
                slice_dot = sum(
                    d.enc_a[mat_a[i][j]][s] * d.enc_b[mat_b[j][l]][s]
                    for j in range(k)
                )
                lifted[i][l] += w * slice_dot

    exact_match = lifted == expected
    return {
        "exact_match": exact_match,
        "shape": [m, k, n],
        "num_slice_gemms": d.num_products,
        "expected": expected,
        "lifted": lifted,
    }


# ---------------------------------------------------------------------------
# Reference Constructors for the 4 Wave 1 Families
# ---------------------------------------------------------------------------

def _min_bits_for_enc(
    dom_a: tuple[int, int],
    dom_b: tuple[int, int],
    enc_a: Mapping[int, tuple[int, ...]],
    enc_b: Mapping[int, tuple[int, ...]],
    scales: tuple[int, ...],
) -> int:
    lo_seen = 0
    hi_seen = 0
    n = len(scales)
    for a in range(dom_a[0], dom_a[1] + 1):
        ua = enc_a[a]
        for b in range(dom_b[0], dom_b[1] + 1):
            ub = enc_b[b]
            acc = 0
            for i in range(n):
                acc += scales[i] * ua[i] * ub[i]
                if acc < lo_seen:
                    lo_seen = acc
                if acc > hi_seen:
                    hi_seen = acc
    bits = 1
    while signed_min(bits) > lo_seen or signed_max(bits) < hi_seen:
        bits += 1
    return bits


def _encode_int4_hi_lo(a: int) -> tuple[int, int]:
    """Return ``(2*hi, 2*lo)`` where ``a = 2*hi + lo``, ``lo in {0, 1}``."""
    hi = a >> 1
    lo = a & 1
    return (2 * hi, 2 * lo)


def _find_3slice_table(
    lo: int,
    hi: int,
    c: tuple[int, int, int],
    *,
    require_all_pair_sums: bool = False,
    require_01_sum: bool = False,
) -> dict[int, tuple[int, int, int]]:
    c0, c1, c2 = c
    table: dict[int, tuple[int, int, int]] = {}
    for u2 in FP4_SCALED2:
        for u1 in FP4_SCALED2:
            if require_all_pair_sums and (u1 + u2) not in FP4_SCALED2_SET:
                continue
            for u0 in FP4_SCALED2:
                if require_all_pair_sums:
                    if (u0 + u1) not in FP4_SCALED2_SET or (u0 + u2) not in FP4_SCALED2_SET:
                        continue
                elif require_01_sum and (u0 + u1) not in FP4_SCALED2_SET:
                    continue
                v = c0 * u0 + c1 * u1 + c2 * u2
                if v % 2 == 0:
                    val = v // 2
                    if lo <= val <= hi and val not in table:
                        table[val] = (u0, u1, u2)
    if len(table) != hi - lo + 1:
        missing = [x for x in range(lo, hi + 1) if x not in table]
        raise ValueError(f"scales {c} miss {len(missing)} values in [{lo}, {hi}]: {missing[:8]}")
    return table


def _find_2slice_karatsuba_table(lo: int, hi: int, c1: int) -> dict[int, tuple[int, int]]:
    table: dict[int, tuple[int, int]] = {}
    for u1 in FP4_SCALED2:
        for u0 in FP4_SCALED2:
            if (u0 + u1) not in FP4_SCALED2_SET:
                continue
            v = u0 + c1 * u1
            if v % 2 == 0:
                val = v // 2
                if lo <= val <= hi and val not in table:
                    table[val] = (u0, u1)
    if len(table) != hi - lo + 1:
        missing = [x for x in range(lo, hi + 1) if x not in table]
        raise ValueError(f"c1={c1} misses {len(missing)} values in [{lo}, {hi}]: {missing[:8]}")
    return table


def build_int4_x_int4_baseline() -> LowPrecDecomp:
    """Naive 4-product 2x2 outer-product FP4 E2M1 decomposition for INT4 x INT4 [-8, 7]."""
    dom = (-8, 7)
    enc_a: dict[int, tuple[int, ...]] = {}
    enc_b: dict[int, tuple[int, ...]] = {}
    for x in range(dom[0], dom[1] + 1):
        h, l = _encode_int4_hi_lo(x)
        enc_a[x] = (h, h, l, l)
        enc_b[x] = (h, l, h, l)
    scales = (4, 2, 2, 1)
    acc_bits = _min_bits_for_enc(dom, dom, enc_a, enc_b, scales)
    return LowPrecDecomp(
        name="int4_x_int4_baseline_4prod",
        dom_a=dom,
        dom_b=dom,
        num_products=4,
        enc_a=enc_a,
        enc_b=enc_b,
        scales=scales,
        recon_den=4,
        acc_bits=acc_bits,
        encode_ops_a=2,
        encode_ops_b=2,
        notes="Naive 2x2 outer product: a=2*hi+lo, b=2*hi+lo.",
    )


def build_int4_x_int4_reference() -> LowPrecDecomp:
    """Exact 3-product Karatsuba FP4 E2M1 decomposition for INT4 x INT4 [-8, 7].

    Covers the full asymmetric two's-complement range including ``-8``.
    Proven optimal (p >= 3) over pure FP4 E2M1 (|FP4|=15 < 16).
    Matches ``int4xInt4Decomp`` in ``ExactLowPrecArith.lean``.
    """
    dom = (-8, 7)
    enc: dict[int, tuple[int, ...]] = {}
    for x in range(dom[0], dom[1] + 1):
        h, l = _encode_int4_hi_lo(x)
        enc[x] = (h, l, h + l)
    scales = (2, -1, 2)
    return LowPrecDecomp(
        name="int4_x_int4_karatsuba_3prod",
        dom_a=dom,
        dom_b=dom,
        num_products=3,
        enc_a=enc,
        enc_b=enc,
        scales=scales,
        recon_den=4,
        acc_bits=10,
        encode_ops_a=3,
        encode_ops_b=3,
        notes="Exact Karatsuba: a=2*hi+lo (incl. -8); 2*p0 - p1 + 2*p2 = 4*a*b.",
    )


def build_int4_x_int8_baseline() -> LowPrecDecomp:
    """Naive 6-product 2x3 outer-product FP4 E2M1 decomposition for INT4 [-8,7] x INT8 [-128,127]."""
    dom_a = (-8, 7)
    dom_b = (-128, 127)
    c = (1, 4, 32)
    a_tbl = _find_2slice_karatsuba_table(dom_a[0], dom_a[1], c[1])
    b_tbl = _find_3slice_table(dom_b[0], dom_b[1], c, require_01_sum=True)
    enc_a = {
        a: (u0, u0, u0, u1, u1, u1)
        for a, (u0, u1) in a_tbl.items()
    }
    enc_b = {
        b: (v0, v1, v2, v0, v1, v2)
        for b, (v0, v1, v2) in b_tbl.items()
    }
    scales = (1, c[1], c[2], c[1], c[1] * c[1], c[1] * c[2])
    acc_bits = _min_bits_for_enc(dom_a, dom_b, enc_a, enc_b, scales)
    return LowPrecDecomp(
        name="int4_x_int8_baseline_6prod",
        dom_a=dom_a,
        dom_b=dom_b,
        num_products=6,
        enc_a=enc_a,
        enc_b=enc_b,
        scales=scales,
        recon_den=4,
        acc_bits=acc_bits,
        encode_ops_a=2,
        encode_ops_b=3,
        notes="Naive 2x3 outer product using power-of-2 radix c=(1, 4, 32).",
    )


def build_int4_x_int8_reference() -> LowPrecDecomp:
    """Exact 5-product hybrid Karatsuba FP4 E2M1 decomposition for INT4 [-8,7] x INT8 [-128,127].

    Uses pure power-of-2 radix ``c = (1, 4, 32)`` so:
      ``2*a = u0 + 4*u1``, ``2*b = v0 + 4*v1 + 32*v2``
    with ``u0, u1, u0+u1, v0, v1, v2, v0+v1`` all in ``FP4_SCALED2``.
    Applies Karatsuba on ``(u0, u1) x (v0, v1)`` (3 products) plus 2 products for ``v2``.
    Exhaustively covers all 16 x 256 = 4,096 pairs including ``-8`` and ``-128``.
    """
    dom_a = (-8, 7)
    dom_b = (-128, 127)
    c = (1, 4, 32)
    c0, c1, c2 = c
    a_tbl = _find_2slice_karatsuba_table(dom_a[0], dom_a[1], c1)
    b_tbl = _find_3slice_table(dom_b[0], dom_b[1], c, require_01_sum=True)
    enc_a = {
        a: (u0, u1, u0 + u1, u0, u1)
        for a, (u0, u1) in a_tbl.items()
    }
    enc_b = {
        b: (v0, v1, v0 + v1, v2, v2)
        for b, (v0, v1, v2) in b_tbl.items()
    }
    scales = (c0 - c1, c1 * c1 - c1, c1, c2, c1 * c2)  # (-3, 12, 4, 32, 128)
    acc_bits = _min_bits_for_enc(dom_a, dom_b, enc_a, enc_b, scales)
    return LowPrecDecomp(
        name="int4_x_int8_hybrid_karatsuba_5prod",
        dom_a=dom_a,
        dom_b=dom_b,
        num_products=5,
        enc_a=enc_a,
        enc_b=enc_b,
        scales=scales,
        recon_den=4,
        acc_bits=acc_bits,
        encode_ops_a=3,
        encode_ops_b=4,
        notes=(
            "Exact 5-product hybrid Karatsuba with pure power-of-2 radix c=(1, 4, 32). "
            "Open headroom: pigeonhole lower bound is 3; 4-product exact FP4 E2M1 remains open."
        ),
    )


def build_int8_x_int8_baseline(symmetric: bool = False) -> LowPrecDecomp:
    """Naive 9-product 3x3 outer-product FP4 E2M1 decomposition for INT8 x INT8."""
    lo = -127 if symmetric else -128
    dom = (lo, 127)
    c = (1, 4, 32)
    c0, c1, c2 = c
    tbl = _find_3slice_table(lo, 127, c)
    enc_a = {
        x: (u0, u0, u0, u1, u1, u1, u2, u2, u2)
        for x, (u0, u1, u2) in tbl.items()
    }
    enc_b = {
        x: (v0, v1, v2, v0, v1, v2, v0, v1, v2)
        for x, (v0, v1, v2) in tbl.items()
    }
    scales = (
        c0 * c0, c0 * c1, c0 * c2,
        c1 * c0, c1 * c1, c1 * c2,
        c2 * c0, c2 * c1, c2 * c2,
    )
    acc_bits = _min_bits_for_enc(dom, dom, enc_a, enc_b, scales)
    tag = "sym" if symmetric else "asym"
    return LowPrecDecomp(
        name=f"int8_x_int8_{tag}_baseline_9prod",
        dom_a=dom,
        dom_b=dom,
        num_products=9,
        enc_a=enc_a,
        enc_b=enc_b,
        scales=scales,
        recon_den=4,
        acc_bits=acc_bits,
        encode_ops_a=3,
        encode_ops_b=3,
        notes=f"Naive 3x3 outer product using power-of-2 radix c=(1, 4, 32) ({tag}).",
    )


def build_int8_x_int8_reference(
    symmetric: bool = False,
    radix: tuple[int, int, int] = (1, 29, 37),
) -> LowPrecDecomp:
    """Exact 6-product 3-way Karatsuba FP4 E2M1 decomposition for INT8 x INT8.

    Default radix ``c = (1, 29, 37)`` achieves the smallest maximum reconstruction
    weight (``1073``) while covering ALL 256 values ``[-128, 127]`` including ``-128``
    (all 65,536/65,536 pairs exact). Alternative verified radix ``(1, 7, 56)`` also
    covers all 256 values. Note: pure power-of-2 Karatsuba ``(1, 4, 32)`` misses 2 values
    (``-117`` and ``+117``) in pure FP4 E2M1.
    """
    lo = -127 if symmetric else -128
    dom = (lo, 127)
    c0, c1, c2 = radix
    tbl = _find_3slice_table(lo, 127, radix, require_all_pair_sums=True)
    enc = {
        x: (u0, u1, u2, u0 + u1, u0 + u2, u1 + u2)
        for x, (u0, u1, u2) in tbl.items()
    }
    scales = (
        c0 * c0 - c0 * c1 - c0 * c2,
        c1 * c1 - c0 * c1 - c1 * c2,
        c2 * c2 - c0 * c2 - c1 * c2,
        c0 * c1,
        c0 * c2,
        c1 * c2,
    )
    acc_bits = _min_bits_for_enc(dom, dom, enc, enc, scales)
    tag = "sym" if symmetric else "asym"
    rtag = f"r{c0}_{c1}_{c2}"
    return LowPrecDecomp(
        name=f"int8_x_int8_{tag}_karatsuba_6prod_{rtag}",
        dom_a=dom,
        dom_b=dom,
        num_products=6,
        enc_a=enc,
        enc_b=enc,
        scales=scales,
        recon_den=4,
        acc_bits=acc_bits,
        encode_ops_a=6,
        encode_ops_b=6,
        notes=(
            f"Exact 6-product 3-way Karatsuba with radix c={radix} ({tag}). "
            "Covers full domain including -128 (when symmetric=False)."
        ),
    )


def build_ternary_x_int8_reference(symmetric: bool = False) -> LowPrecDecomp:
    """Exact 3-product FP4 E2M1 decomposition for TERNARY {-1, 0, 1} x INT8.

    By pigeonhole (``15^2 = 225 < 255 <= |domB|``), NO 2-product pure FP4 E2M1
    decomposition exists for either symmetric ``[-127, 127]`` or asymmetric
    ``[-128, 127]``. Therefore 3 products is proven optimal over pure FP4 E2M1.
    """
    dom_a = (-1, 1)
    lo_b = -127 if symmetric else -128
    dom_b = (lo_b, 127)
    c = (1, 4, 32)
    b_tbl = _find_3slice_table(lo_b, 127, c)
    enc_a = {a: (2 * a, 2 * a, 2 * a) for a in (-1, 0, 1)}
    enc_b = {b: (v0, v1, v2) for b, (v0, v1, v2) in b_tbl.items()}
    scales = c
    acc_bits = _min_bits_for_enc(dom_a, dom_b, enc_a, enc_b, scales)
    tag = "sym" if symmetric else "asym"
    return LowPrecDecomp(
        name=f"ternary_x_int8_{tag}_3prod",
        dom_a=dom_a,
        dom_b=dom_b,
        num_products=3,
        enc_a=enc_a,
        enc_b=enc_b,
        scales=scales,
        recon_den=4,
        acc_bits=acc_bits,
        encode_ops_a=0,
        encode_ops_b=3,
        notes=(
            f"Exact 3-product power-of-2 radix c=(1, 4, 32) ({tag}). "
            "Proven optimal over pure FP4 E2M1 since 15^2 = 225 < 255."
        ),
    )


def run_all_verifications() -> dict[str, Any]:
    """Verify all Wave 1 reference and baseline constructions and return structured report."""
    items = [
        build_int4_x_int4_baseline(),
        build_int4_x_int4_reference(),
        build_int4_x_int8_baseline(),
        build_int4_x_int8_reference(),
        build_int8_x_int8_baseline(symmetric=False),
        build_int8_x_int8_reference(symmetric=False),
        build_int8_x_int8_reference(symmetric=True),
        build_int8_x_int8_reference(symmetric=False, radix=(1, 7, 56)),
        build_ternary_x_int8_reference(symmetric=False),
        build_ternary_x_int8_reference(symmetric=True),
    ]
    results = [verify_lowprec_decomp(item).to_dict() for item in items]
    return {
        "fp4_scaled2": list(FP4_SCALED2),
        "fp4_cardinality": FP4_CARDINALITY,
        "ternary_int8_2prod_impossibility": {
            "asymmetric": check_ternary_int8_2prod_impossible(symmetric=False),
            "symmetric": check_ternary_int8_2prod_impossible(symmetric=True),
        },
        "lower_bounds": {
            "INT4xINT4": pigeonhole_min_products((-8, 7), (-8, 7)),
            "INT4xINT8": pigeonhole_min_products((-8, 7), (-128, 127)),
            "INT8xINT8_asym": pigeonhole_min_products((-128, 127), (-128, 127)),
            "INT8xINT8_sym": pigeonhole_min_products((-127, 127), (-127, 127)),
            "TERNARYxINT8_asym": pigeonhole_min_products((-1, 1), (-128, 127)),
            "TERNARYxINT8_sym": pigeonhole_min_products((-1, 1), (-127, 127)),
        },
        "results": results,
    }


if __name__ == "__main__":
    print(json.dumps(run_all_verifications(), indent=2))
