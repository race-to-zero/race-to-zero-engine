# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""CL-19 draft pilot: exact unit-cost Levenshtein edit distance + script witness.

Baselines:
- Wagner–Fischer DP (rolling row for distance, bounded table for witness traceback).
- Myers 64-bit bit-parallel algorithm (pure Python 64-bit limbs `MASK_64 = (1<<64)-1`)
  supporting arbitrary bounded lengths including 63, 64, 65, and 128 chars!

Work metric: fixed-width primitive operations including bitwise instructions.
"""

from __future__ import annotations

from typing import Any, Mapping, Sequence

from .common import emit_pilot_receipt

MASK_64 = (1 << 64) - 1
MAX_STR_LEN = 256
WORK_METRIC = "fixed_width_primitive_and_bitwise_ops"


def solve_cl19_wagner_fischer(
    a: str,
    b: str,
    *,
    max_table_cells: int = 100_000,
) -> dict[str, Any]:
    """Exact Wagner–Fischer Levenshtein solver with edit-script witness."""
    m, n = len(a), len(b)
    if m > MAX_STR_LEN or n > MAX_STR_LEN:
        raise ValueError(f"String length exceeds MAX_STR_LEN={MAX_STR_LEN}.")
    table_cells = (m + 1) * (n + 1)
    ops = 0

    dp = [[0] * (n + 1) for _ in range(m + 1)]
    for i in range(1, m + 1):
        dp[i][0] = i
        ops += 1
    for j in range(1, n + 1):
        dp[0][j] = j
        ops += 1
    for i in range(1, m + 1):
        ca = a[i - 1]
        row = dp[i]
        prev = dp[i - 1]
        for j in range(1, n + 1):
            cost = 0 if ca == b[j - 1] else 1
            sub = prev[j - 1] + cost
            dele = prev[j] + 1
            ins = row[j - 1] + 1
            best = sub if sub <= dele else dele
            row[j] = best if best <= ins else ins
            ops += 6

    script: list[tuple[str, ...]] = []
    i, j = m, n
    while i > 0 or j > 0:
        if i > 0 and j > 0:
            cost = 0 if a[i - 1] == b[j - 1] else 1
            if dp[i][j] == dp[i - 1][j - 1] + cost:
                if cost == 0:
                    script.append(("match", a[i - 1]))
                else:
                    script.append(("sub", a[i - 1], b[j - 1]))
                i -= 1
                j -= 1
                continue
        if i > 0 and dp[i][j] == dp[i - 1][j] + 1:
            script.append(("del", a[i - 1]))
            i -= 1
        else:
            script.append(("ins", b[j - 1]))
            j -= 1
    script.reverse()

    return {
        "method": "wagner_fischer_dp",
        "distance": dp[m][n],
        "edit_script": [list(op) for op in script],
        "table_cells": table_cells,
        "max_table_cells": max_table_cells,
        "derived_cost": ops,
        "scratch_bytes": table_cells * 4,
    }


def _myers_word_step(
    peq_words: Sequence[int],
    vp: list[int],
    vn: list[int],
    num_words: int,
    top_shift: int,
) -> tuple[list[int], list[int], list[int], list[int], int, int]:
    """Advance multi-word 64-bit Myers state by one text character.

    Returns `(new_vp, new_vn, hp_words, hn_words, delta_score, ops)`.
    """
    ops = 0
    new_vp = [0] * num_words
    new_vn = [0] * num_words
    hp_words = [0] * num_words
    hn_words = [0] * num_words

    add_carry = 0
    shift_hp_carry = 1  # LSB of word 0 receives 1 (first-row horizontal delta +1)
    shift_hn_carry = 0

    for w in range(num_words):
        pm = peq_words[w]
        vp_w = vp[w]
        vn_w = vn[w]

        x = pm | vn_w
        # ((x & vp) + vp + add_carry) propagated across 64-bit limbs.
        s = (x & vp_w) + vp_w + add_carry
        add_carry = s >> 64
        d0 = ((s & MASK_64) ^ vp_w) | x

        hn = vp_w & d0
        hp = vn_w | (~(vp_w | d0) & MASK_64)
        hp_words[w] = hp
        hn_words[w] = hn

        x2 = ((hp << 1) | shift_hp_carry) & MASK_64
        shift_hp_carry = (hp >> 63) & 1

        hn_sh = ((hn << 1) | shift_hn_carry) & MASK_64
        shift_hn_carry = (hn >> 63) & 1

        new_vn[w] = x2 & d0
        new_vp[w] = hn_sh | (~(x2 | d0) & MASK_64)
        ops += 16  # bitwise + 64-bit add/shift ops per limb

    top_bit = 1 << top_shift
    if hp_words[num_words - 1] & top_bit:
        delta = 1
    elif hn_words[num_words - 1] & top_bit:
        delta = -1
    else:
        delta = 0
    ops += 2
    return new_vp, new_vn, hp_words, hn_words, delta, ops


def solve_cl19_myers64(
    a: str,
    b: str,
    *,
    max_table_cells: int = 100_000,
) -> dict[str, Any]:
    """Exact multi-word 64-bit Myers bit-parallel Levenshtein solver + edit script."""
    m, n = len(a), len(b)
    if m > MAX_STR_LEN or n > MAX_STR_LEN:
        raise ValueError(f"String length exceeds MAX_STR_LEN={MAX_STR_LEN}.")

    if m == 0:
        return {
            "method": "myers_64bit",
            "distance": n,
            "edit_script": [["ins", ch] for ch in b],
            "table_cells": 0,
            "max_table_cells": max_table_cells,
            "derived_cost": n,
            "scratch_bytes": 0,
            "num_words": 0,
        }

    num_words = (m + 63) // 64
    top_shift = (m - 1) % 64
    ops = 0

    # Precompute 64-bit pattern bitmasks Peq[ch].
    peq: dict[str, list[int]] = {}
    for idx, ch in enumerate(a):
        arr = peq.get(ch)
        if arr is None:
            arr = [0] * num_words
            peq[ch] = arr
        arr[idx // 64] |= 1 << (idx % 64)
        ops += 2
    zero_words = [0] * num_words

    vp = [MASK_64] * num_words
    vn = [0] * num_words
    score = m

    # Store compact 64-bit column delta masks (2 * num_words * n words total) for witness traceback.
    vp_hist: list[list[int]] = []
    vn_hist: list[list[int]] = []
    hp_hist: list[list[int]] = []
    hn_hist: list[list[int]] = []
    for ch in b:
        peq_w = peq.get(ch, zero_words)
        vp, vn, hp_w, hn_w, delta, step_ops = _myers_word_step(peq_w, vp, vn, num_words, top_shift)
        vp_hist.append(vp)
        vn_hist.append(vn)
        hp_hist.append(hp_w)
        hn_hist.append(hn_w)
        score += delta
        ops += step_ops

    # Backtrack exact edit script from Myers column delta bitvectors.
    # For cell (i, j) (1-indexed: i in 0..m, j in 0..n):
    #   vertical delta D[i, j] - D[i-1, j] is bit (i-1) of vp_hist[j-1] (+1) / vn_hist[j-1] (-1)
    #   horizontal delta D[i, j] - D[i, j-1] is bit (i-1) of hp_hist[j-1] (+1) / hn_hist[j-1] (-1)
    script: list[tuple[str, ...]] = []
    i, j = m, n
    while i > 0 or j > 0:
        if i == 0:
            script.append(("ins", b[j - 1]))
            j -= 1
            continue
        if j == 0:
            script.append(("del", a[i - 1]))
            i -= 1
            continue
        w_idx = (i - 1) // 64
        bit = 1 << ((i - 1) % 64)
        # Note: v(i, j) = +1 means D[i, j] == D[i-1, j] + 1 -> valid del step!
        if vp_hist[j - 1][w_idx] & bit:
            script.append(("del", a[i - 1]))
            i -= 1
        elif hp_hist[j - 1][w_idx] & bit:
            script.append(("ins", b[j - 1]))
            j -= 1
        else:
            if a[i - 1] == b[j - 1]:
                script.append(("match", a[i - 1]))
            else:
                script.append(("sub", a[i - 1], b[j - 1]))
            i -= 1
            j -= 1
    script.reverse()

    table_cells = 4 * num_words * n
    return {
        "method": "myers_64bit",
        "distance": score,
        "edit_script": [list(op) for op in script],
        "table_cells": table_cells,
        "max_table_cells": max_table_cells,
        "derived_cost": ops,
        "scratch_bytes": table_cells * 8,
        "num_words": num_words,
    }


def verify_cl19_result(
    a: str,
    b: str,
    candidate: Mapping[str, Any],
    *,
    max_table_cells: int | None = None,
) -> tuple[bool, list[str]]:
    """Verify exact Levenshtein distance, edit-script witness, and table-size cap."""
    errors: list[str] = []
    cells = candidate.get("table_cells")
    cap = max_table_cells if max_table_cells is not None else candidate.get("max_table_cells")
    if isinstance(cells, bool) or not isinstance(cells, int) or cells < 0:
        errors.append("table_cells must be a non-negative integer.")
    elif cap is not None and cells > cap:
        errors.append(f"Table-size cap violated: {cells} > {cap} cells.")

    dist = candidate.get("distance")
    if isinstance(dist, bool) or not isinstance(dist, int) or dist < 0:
        return False, errors + ["distance must be a non-negative integer."]

    script = candidate.get("edit_script")
    if not isinstance(script, (list, tuple)):
        return False, errors + ["edit_script must be a list of operations."]

    src_out: list[str] = []
    dst_out: list[str] = []
    edit_ops = 0
    for idx, step in enumerate(script):
        if not isinstance(step, (list, tuple)) or not step:
            errors.append(f"edit_script[{idx}] malformed.")
            continue
        kind = step[0]
        if kind == "match" and len(step) == 2:
            src_out.append(step[1])
            dst_out.append(step[1])
        elif kind == "sub" and len(step) == 3:
            if step[1] == step[2]:
                errors.append(f"edit_script[{idx}] sub with equal characters {step[1]!r}.")
            src_out.append(step[1])
            dst_out.append(step[2])
            edit_ops += 1
        elif kind == "ins" and len(step) == 2:
            dst_out.append(step[1])
            edit_ops += 1
        elif kind == "del" and len(step) == 2:
            src_out.append(step[1])
            edit_ops += 1
        else:
            errors.append(f"edit_script[{idx}] invalid op: {step!r}.")

    if "".join(src_out) != a:
        errors.append("edit_script does not consume source string a exactly.")
    if "".join(dst_out) != b:
        errors.append("edit_script does not reconstruct target string b exactly.")
    if edit_ops != dist:
        errors.append(f"edit_script non-match op count {edit_ops} != claimed distance {dist}.")

    ref = solve_cl19_wagner_fischer(a, b)
    if dist != ref["distance"]:
        errors.append(f"Distance {dist} != exact reference Levenshtein distance {ref['distance']}.")

    return len(errors) == 0, errors


def _make_cases() -> dict[str, dict[str, Any]]:
    return {
        "empty_both": {"a": "", "b": "", "max_table_cells": 100_000},
        "empty_left": {"a": "", "b": "abc", "max_table_cells": 100_000},
        "empty_right": {"a": "abc", "b": "", "max_table_cells": 100_000},
        "repeated_chars": {"a": "a" * 30, "b": "a" * 18 + "b" + "a" * 5, "max_table_cells": 100_000},
        "word_boundary_63": {
            "a": ("acgt" * 16)[:63],
            "b": ("agct" * 16)[:61],
            "max_table_cells": 100_000,
        },
        "word_boundary_64": {
            "a": "acgt" * 16,
            "b": "acgt" * 15 + "tgca",
            "max_table_cells": 100_000,
        },
        "word_boundary_65": {
            "a": "acgt" * 16 + "x",
            "b": "y" + "acgt" * 16 + "z",
            "max_table_cells": 100_000,
        },
        "word_boundary_128": {
            "a": ("abcdefg" * 19)[:128],
            "b": ("abcxefg" * 19)[:124],
            "max_table_cells": 100_000,
        },
    }


CL19_CASES = _make_cases()


def run_cl19_pilot(case_id: str, *, method: str = "wagner_fischer") -> dict[str, Any]:
    case = CL19_CASES[case_id]
    a, b, cap = case["a"], case["b"], case["max_table_cells"]
    if method == "wagner_fischer":
        res = solve_cl19_wagner_fischer(a, b, max_table_cells=cap)
    elif method == "myers64":
        res = solve_cl19_myers64(a, b, max_table_cells=cap)
    else:
        raise ValueError(f"Unknown CL-19 method: {method!r}.")
    ok, errs = verify_cl19_result(a, b, res, max_table_cells=cap)
    return emit_pilot_receipt(
        pilot_id="CL-19",
        case_id=case_id,
        method=res["method"],
        work_metric=WORK_METRIC,
        derived_cost=res["derived_cost"],
        scratch_bytes=res["scratch_bytes"],
        reference_match=ok,
        errors=errs,
        payload={"a": a, "b": b, "result": res},
        extra={"distance": res["distance"], "table_cells": res["table_cells"]},
    )
