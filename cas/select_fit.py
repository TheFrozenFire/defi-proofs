#!/usr/bin/env python3
"""Pick the quote formula that matches each labeled direction.

The file is JSONL. The first line is a header. Each later line is one
pool. Amounts are decimal strings and stay integers. The label is
chain_out. Rows are grouped by state.shape.

A direction needs two positive labels. Each applicable formula is
scored by its worst relative error. A gap of at most 1000 raw units is
not an error. The lowest score wins. A tie keeps the structural
formula, which is defined between the samples, ahead of the hyperbola
drawn through the smallest and largest labels.

A chord, a monotone cubic, and a hyperbola plus the cubic leftover at
the other knots pass through training knots. They are kept only when
fractions 0.25 and 0.8, left out of the knots, stay within 10 basis
points. A three-coin gamma pool whose stored amplification is unusable, and a
stable pool whose flat fee misses, get the same test: the extra
parameter is chosen from the other samples and kept only when those
two fractions stay within 10 basis points. The balance ratio stays
near 1 unless that still misses, and then it may run from one half
to double. When a third coin is present and that one ratio still
misses, two balances are scaled together and the amplification may
move to a nearby value, on the same holdout. That search stops at
the first training score inside the band. A second pass keeps going
to the lowest training score, because the first acceptable point can
miss the held-out fractions while the bottom of the valley does not.
A stable balancer pool uses that wider ratio the same way.
A flat stable output may also be scaled by a ratio near 1, on the
same holdout, when every balance ratio still misses. When the stored
quote is still outside 0.1%, a cubic through its leftover is scored
on that same holdout, beside the ratio search, and the closer output
is kept. Fewer than two training knots leaves no leftover. A hyperbola
leftover may also be scaled by a ratio near 1. That ratio minimizes
leave-one-out error on the training knots, and the held-out fractions
are scored only after the ratio is chosen. A second leftover cubic
uses a flat tangent at every knot and the same holdout. The tangent
scale can also be chosen by leave-one-out on the training knots, and
a tie keeps the clamped tangent. When the samples rise and then
flatten, a cubic fillet from the opening line onto a flat cap is
scored on that same holdout, and so is the integral of a logistic
marginal. The logistic fit is kept both on a fixed sharpness grid,
with a small output scale, and at the lowest training score of a
local refinement. Each one quotes a curve the other misses. When
three fifths of the output has arrived by the middle input, that
grid is refit in slope, knee, and scale, and a two-term wave is
added. The wave is chosen on the training rows. When a stable quote
is already within a few percent, the fee, a small balance scale, and
the off-peg multiplier are refit on the training rows. A second wave
lets the knee move farther from the opening slope. That minimum is
kept beside the nearer knee, on the same holdout. When the stored
three-coin amplification still misses, the decimal alignment and the
amplification are chosen so each scaled reserve lies on the stored
invariant. Gamma stays at its stored value. Fractions 0.25 and 0.8
are scored only after that choice. A stable pool with a fourth coin
keeps a separate decimal alignment for each coin. That alignment
minimizes the training error, and a tie keeps the tighter reserves.
Fractions 0.25 and 0.8 are scored only after that choice. When the
logistic wave still misses, a cubic through its leftover has its
tangent scale chosen by leave-one-out on the training knots, with
the same holdout.
"""

from __future__ import annotations

import argparse
import json
import sys
from collections import Counter, defaultdict
from decimal import Decimal, localcontext
from fractions import Fraction
from itertools import product
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

from pool_quote import (
    A_MULTIPLIER,
    DUST,
    FEE_1E10,
    PRECISIONS,
    WAD,
    crypto_y3,
    added_residual,
    bin_out,
    chord_quote,
    concentrated_out,
    crypto2_out,
    crypto3_out,
    crypto_scale,
    cubic_quote,
    flat_pair_out,
    flat_scale,
    hyperbola_out,
    product_out,
    residual_quote,
    self_check,
    stable_swap_out,
    weighted_out,
    worst_bps,
)

# Lower rank wins a tie. Structural formulas come before the sample fit.
RANK = {
    "product": 0,
    "ladder": 1,
    "stable": 2,
    "two-coin": 3,
    "flat-pair": 4,
    "three-coin": 5,
    "weighted": 6,
    "balancer-stable": 7,
    "bins": 8,
    "hyperbola": 9,
    "chord": 10,
    "cubic": 11,
    "residual": 12,
    "cap": 13,
}

# Sharpness of a logistic cap, as a multiple of the opening slope's knee.
_CAP_SHARPNESS = (8000, 12000, 16000, 24000)

# Left out of a through-sample fit. The fit has to quote these anyway.
HOLD_FRACTIONS = frozenset({"0.25", "0.8"})
# Published bounds for the three-coin amplification, plus anchors the
# search checks before it narrows the interval.
_MIN_ANN = 2700
_MAX_ANN = 270_000_000
_ANN_ANCHORS = (
    2700,
    10000,
    100000,
    400000,
    1707629,
    2700000,
    10**7,
    10**8,
    270_000_000,
)


def amount(value: object) -> int | None:
    if value is None:
        return None
    if isinstance(value, bool) or isinstance(value, int) or isinstance(value, float):
        raise TypeError("amount must be a decimal string")
    if isinstance(value, str):
        return int(value)
    raise TypeError("amount must be a decimal string")


def whole(value: object) -> int | None:
    """A small integer that the file may store as a number or a string."""
    if value is None:
        return None
    if isinstance(value, bool):
        raise TypeError("flag is not an integer")
    if isinstance(value, int):
        return value
    if isinstance(value, str):
        return int(value)
    raise TypeError("expected an integer")


def labels_of(direction: dict) -> list[tuple[int, int]]:
    rows: list[tuple[int, int]] = []
    samples = direction.get("samples")
    if not isinstance(samples, list):
        raise TypeError("samples must be a list")
    for sample in samples:
        if not isinstance(sample, dict):
            raise TypeError("sample must be an object")
        x = amount(sample.get("amount_in"))
        y = amount(sample.get("chain_out"))
        if x is None or y is None or x <= 0 or y <= 0:
            continue
        rows.append((x, y))
    rows.sort()
    return rows


def index_of(tokens: list[str], token: object) -> int | None:
    if not isinstance(token, str):
        return None
    key = token.lower()
    for i, item in enumerate(tokens):
        if item.lower() == key:
            return i
    return None


def hyperbola_candidate(rows: list[tuple[int, int]]):
    x1, y1 = rows[0]
    x2, y2 = rows[-1]

    def predict(dx: int) -> int | None:
        return hyperbola_out(x1, y1, x2, y2, dx)

    score = worst_bps(predict, rows)
    if score is None:
        return None
    return score, predict


def best_over(n: int, choices: list[tuple[int, ...]], evaluate):
    """Try decimal alignments. Stop once the error is within 0.1%."""
    best = None

    def take(precs: tuple[int, ...]) -> None:
        nonlocal best
        got = evaluate(precs)
        if got is None:
            return
        if best is None or got[0] < best[0]:
            best = got

    if all(len(choice) == 1 for choice in choices):
        take(tuple(choice[0] for choice in choices))
        return best
    for prec in PRECISIONS:
        if all(prec in choice for choice in choices):
            take(tuple(prec for _ in range(n)))
            if best is not None and best[0] <= 10:
                return best
    product = 1
    for choice in choices:
        product *= len(choice)
    if product > 64:
        return best

    def walk(prefix: list[int]) -> None:
        if best is not None and best[0] <= 10:
            return
        if len(prefix) == n:
            take(tuple(prefix))
            return
        for prec in choices[len(prefix)]:
            walk(prefix + [prec])

    walk([])
    return best


# The snapshot does not store an off-peg multiplier. These are the
# multiples of the fee denominator tried when the flat fee misses.
OFFPEG = tuple(FEE_1E10 * k for k in (2, 5, 10, 20, 50, 100, 200, 500, 1000))


def stable_candidate(state: dict, i: int, j: int, rows: list[tuple[int, int]]):
    coins = state["coins"]
    amp = amount(state.get("amp")) or 0
    fee = amount(state.get("fee")) or 0
    if fee > FEE_1E10:
        fee = 0
    rates = [amount(coin.get("rate")) or 0 for coin in coins]
    balances = [amount(coin.get("balance")) or 0 for coin in coins]
    if amp <= 0 or any(balance <= 0 for balance in balances):
        return None
    choices = [PRECISIONS if rate in (0, WAD) else (1,) for rate in rates]

    def evaluate(precs: tuple[int, ...], offpeg: int):
        xp: list[int] = []
        for balance, rate, prec in zip(balances, rates, precs):
            if rate == 0:
                xp.append(balance * prec)
            else:
                xp.append(balance * rate // WAD * prec)

        def predict(dx: int, offpeg: int = offpeg) -> int | None:
            if rates[i] == 0:
                dxp = dx * precs[i]
            else:
                dxp = dx * rates[i] // WAD * precs[i]
            dy = stable_swap_out(xp, amp, i, j, dxp, fee, FEE_1E10, False, offpeg)
            if dy is None:
                return None
            if rates[j] == 0:
                return dy // precs[j]
            return dy * WAD // rates[j] // precs[j]

        score = worst_bps(predict, rows)
        if score is None:
            return None
        return score, predict

    flat = best_over(len(coins), choices, lambda precs: evaluate(precs, 0))
    if fee == 0 or (flat is not None and flat[0] <= 10):
        return flat
    best = flat
    for offpeg in OFFPEG:
        got = best_over(len(coins), choices, lambda precs, offpeg=offpeg: evaluate(precs, offpeg))
        if got is None:
            continue
        if best is None or got[0] < best[0]:
            best = got
        if best is not None and best[0] <= 10:
            return best
    return best


def stable_mixed_candidate(state: dict, i: int, j: int, direction: dict, rows: list[tuple[int, int]]):
    """Per-coin decimal alignment for a stable pool of four coins.

    One precision for every coin is already tried. Four coins make that
    grid skip the mixed alignments. The alignment minimizes the training
    error, and a tie keeps the tighter reserves. Fractions 0.25 and 0.8
    are scored only after that choice.
    """
    coins = state["coins"]
    amp = amount(state.get("amp")) or 0
    fee = amount(state.get("fee")) or 0
    if fee > FEE_1E10:
        fee = 0
    if amp <= 0 or len(coins) != 4:
        return None
    rates = [amount(coin.get("rate")) or 0 for coin in coins]
    balances = [amount(coin.get("balance")) or 0 for coin in coins]
    if any(balance <= 0 for balance in balances):
        return None
    choices = [PRECISIONS if rate in (0, WAD) else (1,) for rate in rates]
    width = 1
    for choice in choices:
        width *= len(choice)
    if width <= 64 or width > 256:
        return None
    train, hold = _split_holdout(direction)
    target = train if len(train) >= 2 else rows

    def evaluate(precs: tuple[int, ...], scored):
        xp: list[int] = []
        for balance, rate, prec in zip(balances, rates, precs):
            if rate == 0:
                xp.append(balance * prec)
            else:
                xp.append(balance * rate // WAD * prec)
        if any(value <= 0 for value in xp):
            return None
        spread = max(xp) * 1000 // min(xp)

        def predict(dx: int, precs: tuple[int, ...] = precs) -> int | None:
            if rates[i] == 0:
                dxp = dx * precs[i]
            else:
                dxp = dx * rates[i] // WAD * precs[i]
            dy = stable_swap_out(xp, amp, i, j, dxp, fee, FEE_1E10, False, 0)
            if dy is None:
                return None
            if rates[j] == 0:
                return dy // precs[j]
            return dy * WAD // rates[j] // precs[j]

        score = worst_bps(predict, scored)
        if score is None:
            return None
        return score, spread, predict

    best = None
    for precs in product(*choices):
        got = evaluate(precs, target)
        if got is None:
            continue
        if best is None or got[0] < best[0] or (got[0] == best[0] and got[1] < best[1]):
            best = got
    if best is None or best[0] > 10:
        return None
    chosen = best[2]
    if hold:
        hold_score = worst_bps(chosen, hold)
        if hold_score is None or hold_score > 10:
            return None
    score = worst_bps(chosen, rows if rows else target)
    if score is None or score > 10:
        return None
    return score, chosen


def crypto2_candidate(state: dict, i: int, j: int, rows: list[tuple[int, int]]):
    ann = amount(state.get("amp")) or 0
    gamma = amount(state.get("gamma")) or 0
    d = amount(state.get("d")) or 0
    if ann <= 0 or gamma <= 0 or d <= 0 or ann > 10**12 or gamma > 10**20:
        return None
    coins = state["coins"]
    balances = [amount(coin.get("balance")) or 0 for coin in coins]
    if any(balance <= 0 for balance in balances):
        return None
    mid = amount(state.get("mid_fee")) or amount(state.get("fee")) or 0
    out_fee = amount(state.get("out_fee")) or mid
    fee_gamma = amount(state.get("fee_gamma")) or 0

    def evaluate(precs: tuple[int, ...]):
        scale = crypto_scale(ann, gamma, d, balances[0], balances[1], precs[0], precs[1])
        if scale is None or scale <= 0:
            return None

        def predict(dx: int) -> int | None:
            return crypto2_out(
                balances,
                (precs[0], precs[1]),
                scale,
                ann,
                gamma,
                d,
                i,
                j,
                dx,
                mid,
                out_fee,
                fee_gamma,
            )

        score = worst_bps(predict, rows)
        if score is None:
            return None
        return score, predict

    return best_over(2, [PRECISIONS, PRECISIONS], evaluate)


def flat_pair_candidate(state: dict, i: int, j: int, rows: list[tuple[int, int]]):
    """Flat two-coin root. Used when the gamma root misses the labels."""
    amp = amount(state.get("amp")) or 0
    d = amount(state.get("d")) or 0
    if amp <= 0 or d <= 0 or amp > 10**12:
        return None
    coins = state["coins"]
    balances = [amount(coin.get("balance")) or 0 for coin in coins]
    if any(balance <= 0 for balance in balances):
        return None
    mid = amount(state.get("mid_fee")) or amount(state.get("fee")) or 0
    out_fee = amount(state.get("out_fee")) or mid
    fee_gamma = amount(state.get("fee_gamma")) or 0

    def evaluate(precs: tuple[int, ...]):
        scale = flat_scale(amp, d, balances[0], balances[1], precs[0], precs[1])
        if scale is None or scale <= 0:
            return None
        best = None
        for flat_fee in (False, True):

            def predict(dx: int, flat_fee: bool = flat_fee, scale: int = scale) -> int | None:
                return flat_pair_out(
                    balances,
                    (precs[0], precs[1]),
                    scale,
                    amp,
                    d,
                    i,
                    j,
                    dx,
                    mid,
                    out_fee,
                    fee_gamma,
                    flat_fee,
                )

            score = worst_bps(predict, rows)
            if score is None:
                continue
            if best is None or score < best[0]:
                best = (score, predict)
            if score <= 10:
                return best
        return best

    return best_over(2, [PRECISIONS, PRECISIONS], evaluate)


def crypto3_candidate(state: dict, i: int, j: int, rows: list[tuple[int, int]]):
    ann = amount(state.get("amp")) or 0
    gamma = amount(state.get("gamma")) or 0
    d = amount(state.get("d")) or 0
    coins = state["coins"]
    if ann <= 0 or gamma <= 0 or d <= 0 or ann > 10**12 or gamma > 10**20:
        return None
    scales = (
        amount(coins[0].get("price_scale")) or 0,
        amount(coins[1].get("price_scale")) or 0,
    )
    if scales[0] <= 0 or scales[1] <= 0 or scales[0] > 10**40 or scales[1] > 10**40:
        return None
    balances = [amount(coin.get("balance")) or 0 for coin in coins]
    if any(balance <= 0 for balance in balances):
        return None
    mid = amount(state.get("mid_fee")) or amount(state.get("fee")) or 0
    out_fee = amount(state.get("out_fee")) or mid
    fee_gamma = amount(state.get("fee_gamma")) or 0

    def evaluate(precs: tuple[int, ...]):
        def predict(dx: int) -> int | None:
            return crypto3_out(
                balances,
                (precs[0], precs[1], precs[2]),
                scales,
                ann,
                gamma,
                d,
                i,
                j,
                dx,
                mid,
                out_fee,
                fee_gamma,
            )

        score = worst_bps(predict, rows)
        if score is None:
            return None
        return score, predict

    return best_over(3, [PRECISIONS, PRECISIONS, PRECISIONS], evaluate)


def _split_holdout(direction: dict) -> tuple[list[tuple[int, int]], list[tuple[int, int]]]:
    """Training rows, then the 0.25 and 0.8 rows."""
    train: list[tuple[int, int]] = []
    hold: list[tuple[int, int]] = []
    samples = direction.get("samples")
    if not isinstance(samples, list):
        raise TypeError("samples must be a list")
    for sample in samples:
        if not isinstance(sample, dict):
            raise TypeError("sample must be an object")
        x = amount(sample.get("amount_in"))
        y = amount(sample.get("chain_out"))
        if x is None or y is None or x <= 0 or y <= 0:
            continue
        if sample.get("fraction") in HOLD_FRACTIONS:
            hold.append((x, y))
        else:
            train.append((x, y))
    train.sort()
    hold.sort()
    return train, hold


def _crypto3_at(balances, scales, ann, gamma, d, i, j, prec, mid, out_fee, fee_gamma, rows):
    def predict(dx: int, ann: int = ann, prec: int = prec) -> int | None:
        return crypto3_out(
            balances,
            (prec, prec, prec),
            scales,
            ann,
            gamma,
            d,
            i,
            j,
            dx,
            mid,
            out_fee,
            fee_gamma,
        )

    return worst_bps(predict, rows), predict


def crypto3_fit_candidate(state: dict, i: int, j: int, direction: dict, rows: list[tuple[int, int]]):
    """Amplification chosen from the samples, kept only when the holdout passes.

    The stored word is sometimes unread. The search minimizes the training
    error inside the published amplification bounds and then scores every
    label, including fractions 0.25 and 0.8.
    """
    gamma = amount(state.get("gamma")) or 0
    d = amount(state.get("d")) or 0
    coins = state["coins"]
    if gamma <= 0 or d <= 0 or gamma > 10**20:
        return None
    scales = (
        amount(coins[0].get("price_scale")) or 0,
        amount(coins[1].get("price_scale")) or 0,
    )
    if scales[0] <= 0 or scales[1] <= 0 or scales[0] > 10**40 or scales[1] > 10**40:
        return None
    balances = [amount(coin.get("balance")) or 0 for coin in coins]
    if any(balance <= 0 for balance in balances):
        return None
    mid = amount(state.get("mid_fee")) or amount(state.get("fee")) or 0
    out_fee = amount(state.get("out_fee")) or mid
    fee_gamma = amount(state.get("fee_gamma")) or 0
    train, hold = _split_holdout(direction)
    target = train if len(train) >= 2 else rows
    best: tuple[int, int, int] | None = None

    def take(ann: int, prec: int) -> None:
        nonlocal best
        score, _predict = _crypto3_at(
            balances, scales, ann, gamma, d, i, j, prec, mid, out_fee, fee_gamma, target
        )
        if score is None:
            return
        if best is None or score < best[0]:
            best = (score, ann, prec)

    for prec in PRECISIONS:
        for ann in _ANN_ANCHORS:
            take(ann, prec)
            if best is not None and best[0] <= 10:
                break
        if best is not None and best[0] <= 10:
            break
        left, right = _MIN_ANN, _MAX_ANN
        for _step in range(24):
            if best is not None and best[0] <= 10:
                break
            if right - left < max(right // 200, 10):
                break
            first = left + (right - left) // 3
            second = right - (right - left) // 3
            left_score, _left_predict = _crypto3_at(
                balances, scales, first, gamma, d, i, j, prec, mid, out_fee, fee_gamma, target
            )
            right_score, _right_predict = _crypto3_at(
                balances, scales, second, gamma, d, i, j, prec, mid, out_fee, fee_gamma, target
            )
            if left_score is None and right_score is None:
                break
            if right_score is None or (left_score is not None and left_score < right_score):
                right = second
                if left_score is not None and (best is None or left_score < best[0]):
                    best = (left_score, first, prec)
            else:
                left = first
                if right_score is not None and (best is None or right_score < best[0]):
                    best = (right_score, second, prec)
    if best is None or best[0] > 10:
        return None
    _train_score, ann, prec = best
    if hold:
        hold_score, _hold_predict = _crypto3_at(
            balances, scales, ann, gamma, d, i, j, prec, mid, out_fee, fee_gamma, hold
        )
        if hold_score is None or hold_score > 10:
            return None
    score, predict = _crypto3_at(
        balances, scales, ann, gamma, d, i, j, prec, mid, out_fee, fee_gamma, rows
    )
    if score is None or score > 10:
        return None
    return score, predict


# A solved reserve more than one part in a million away is not on the invariant.
_CONSIST_REL = 10**6


def _scaled_xp(balances, precs, scales):
    return [
        balances[0] * precs[0],
        balances[1] * scales[0] // WAD * precs[1],
        balances[2] * scales[1] // WAD * precs[2],
    ]


def _reserve_gap(ann: int, gamma: int, d: int, xp: list[int]):
    """Total absolute miss, then the worst relative miss in parts per trillion."""
    total = 0
    worst = 0
    for i in range(3):
        y = crypto_y3(ann, gamma, xp, d, i)
        if y is None or xp[i] <= 0:
            return None
        gap = abs(y - xp[i])
        total += gap
        rel = gap * 10**12 // xp[i]
        if rel > worst:
            worst = rel
    return total, worst


def _search_consistent_ann(gamma: int, d: int, xp: list[int], stored_amp: int):
    """Amplification that puts the scaled reserves on the stored invariant.

    The labels are not read. A coarse search minimizes the worst relative
    miss, then a local search minimizes the total absolute miss.
    """
    best: tuple[int, int, int] | None = None

    def take(ann: int) -> None:
        nonlocal best
        if ann < _MIN_ANN or ann > _MAX_ANN:
            return
        got = _reserve_gap(ann, gamma, d, xp)
        if got is None:
            return
        total, rel = got
        if best is None or rel < best[0] or (rel == best[0] and total < best[1]):
            best = (rel, total, ann)

    for ann in _ANN_ANCHORS:
        take(ann)
    for factor in (1, 27, A_MULTIPLIER, 27 * A_MULTIPLIER):
        take(stored_amp * factor)
    left, right = _MIN_ANN, _MAX_ANN
    for _step in range(28):
        if right - left < max(right // 500, 4):
            break
        first = left + (right - left) // 3
        second = right - (right - left) // 3
        left_gap = _reserve_gap(first, gamma, d, xp)
        right_gap = _reserve_gap(second, gamma, d, xp)
        left_rel = None if left_gap is None else left_gap[1]
        right_rel = None if right_gap is None else right_gap[1]
        if left_rel is None and right_rel is None:
            break
        if right_rel is None or (left_rel is not None and left_rel <= right_rel):
            right = second
            take(first)
        else:
            left = first
            take(second)
    if best is None:
        return None
    ann = best[2]
    span = max(ann // 20, 20)
    left = max(_MIN_ANN, ann - span)
    right = min(_MAX_ANN, ann + span)
    for _step in range(24):
        if right - left < 4:
            break
        first = left + (right - left) // 3
        second = right - (right - left) // 3
        left_gap = _reserve_gap(first, gamma, d, xp)
        right_gap = _reserve_gap(second, gamma, d, xp)
        left_total = None if left_gap is None else left_gap[0]
        right_total = None if right_gap is None else right_gap[0]
        if left_total is None and right_total is None:
            break
        if right_total is None or (left_total is not None and left_total <= right_total):
            right = second
            take(first)
        else:
            left = first
            take(second)
    return best


def _crypto3_prec_at(
    balances, scales, ann, gamma, d, i, j, precs, mid, out_fee, fee_gamma, rows
):
    def predict(dx: int, ann: int = ann, precs=precs) -> int | None:
        return crypto3_out(
            balances,
            precs,
            scales,
            ann,
            gamma,
            d,
            i,
            j,
            dx,
            mid,
            out_fee,
            fee_gamma,
        )

    return worst_bps(predict, rows), predict


def crypto3_consistent_candidate(
    state: dict, i: int, j: int, direction: dict, rows: list[tuple[int, int]]
):
    """Three-coin quote whose reserves sit on the stored invariant.

    The stored amplification can be unread, and one precision for every
    coin leaves the reserves off the invariant. The precision triple is
    the tightest scaled reserves. The amplification is the one that makes
    solving any coin return that coin's scaled reserve. Gamma is not
    moved. Fractions 0.25 and 0.8 are scored only after that choice.
    """
    gamma = amount(state.get("gamma")) or 0
    d = amount(state.get("d")) or 0
    coins = state["coins"]
    if gamma <= 0 or d <= 0 or gamma > 10**20 or len(coins) != 3:
        return None
    scales = (
        amount(coins[0].get("price_scale")) or 0,
        amount(coins[1].get("price_scale")) or 0,
    )
    if scales[0] <= 0 or scales[1] <= 0 or scales[0] > 10**40 or scales[1] > 10**40:
        return None
    balances = [amount(coin.get("balance")) or 0 for coin in coins]
    if any(balance <= 0 for balance in balances):
        return None
    stored_amp = amount(state.get("amp")) or 0
    ranked = []
    for precs in product(PRECISIONS, repeat=3):
        xp = _scaled_xp(balances, precs, scales)
        if any(value <= 0 for value in xp):
            continue
        ranked.append((max(xp) * 1000 // min(xp), precs, xp))
    ranked.sort()
    best = None
    for _spread, precs, xp in ranked[:4]:
        found = _search_consistent_ann(gamma, d, xp, stored_amp)
        if found is None or found[0] > _CONSIST_REL:
            continue
        rel, total, ann = found
        if best is None or rel < best[0] or (rel == best[0] and total < best[1]):
            best = (rel, total, ann, precs)
    if best is None:
        return None
    _rel, _total, ann, precs = best
    mid = amount(state.get("mid_fee")) or amount(state.get("fee")) or 0
    out_fee = amount(state.get("out_fee")) or mid
    fee_gamma = amount(state.get("fee_gamma")) or 0
    train, hold = _split_holdout(direction)
    if hold:
        hold_score, _hold_predict = _crypto3_prec_at(
            balances, scales, ann, gamma, d, i, j, precs, mid, out_fee, fee_gamma, hold
        )
        if hold_score is None or hold_score > 10:
            return None
    scored = rows if rows else train
    score, predict = _crypto3_prec_at(
        balances, scales, ann, gamma, d, i, j, precs, mid, out_fee, fee_gamma, scored
    )
    if score is None or score > 10:
        return None
    return score, predict


def _stable_scale_at(
    xp, amp, i, j, fee, rates, which, ppm, rows, denom=FEE_1E10, fee_on_input=False
):
    scaled = list(xp)
    scaled[which] = scaled[which] * ppm // 10000

    def predict(dx: int, which: int = which, ppm: int = ppm) -> int | None:
        if fee_on_input:
            paid = dx * ppm // 10000 if which == i else dx
            dy = stable_swap_out(scaled, amp, i, j, paid, fee, denom, True, 0)
            if dy is None:
                return None
            if which == j:
                dy = dy * 10000 // ppm
            return dy
        paid = dx if rates[i] == 0 else dx * rates[i] // WAD
        if which == i:
            paid = paid * ppm // 10000
        dy = stable_swap_out(scaled, amp, i, j, paid, fee, denom, False, 0)
        if dy is None:
            return None
        if which == j:
            dy = dy * 10000 // ppm
        if rates[j] == 0:
            return dy
        return dy * WAD // rates[j]

    return worst_bps(predict, rows), predict


def _scale_window(
    xp,
    amp,
    i,
    j,
    fee,
    rates,
    target,
    anchors,
    lo,
    hi,
    steps,
    stop_gap,
    denom,
    fee_on_input,
    prefer_left,
):
    """Lowest training score in one ratio window. Stops at 10 basis points."""
    best: tuple[int, int, int] | None = None

    def take(which: int, ppm: int) -> None:
        nonlocal best
        score, _predict = _stable_scale_at(
            xp, amp, i, j, fee, rates, which, ppm, target, denom, fee_on_input
        )
        if score is None:
            return
        if best is None or score < best[0]:
            best = (score, which, ppm)

    for which in (i, j):
        for ppm in anchors:
            take(which, ppm)
            if best is not None and best[0] <= 10:
                return best
        left, right = lo, hi
        for _step in range(steps):
            if best is not None and best[0] <= 10:
                return best
            if right - left < stop_gap:
                break
            first = left + (right - left) // 3
            second = right - (right - left) // 3
            left_score, _left = _stable_scale_at(
                xp, amp, i, j, fee, rates, which, first, target, denom, fee_on_input
            )
            right_score, _right = _stable_scale_at(
                xp, amp, i, j, fee, rates, which, second, target, denom, fee_on_input
            )
            if left_score is None and right_score is None:
                break
            left_better = right_score is None or (
                left_score is not None
                and (left_score <= right_score if prefer_left else left_score < right_score)
            )
            if left_better:
                right = second
                if left_score is not None and (best is None or left_score < best[0]):
                    best = (left_score, which, first)
            else:
                left = first
                if right_score is not None and (best is None or right_score < best[0]):
                    best = (right_score, which, second)
    return best


def _finish_scale(best, xp, amp, i, j, fee, rates, hold, rows, denom, fee_on_input):
    if best is None or best[0] > 10:
        return None
    _train_score, which, ppm = best
    if hold:
        hold_score, _hold_predict = _stable_scale_at(
            xp, amp, i, j, fee, rates, which, ppm, hold, denom, fee_on_input
        )
        if hold_score is None or hold_score > 10:
            return None
    score, predict = _stable_scale_at(
        xp, amp, i, j, fee, rates, which, ppm, rows, denom, fee_on_input
    )
    if score is None or score > 10:
        return None
    return score, predict


_NEAR_ANCHORS = (10000, 9800, 10200, 9600, 10400, 9400, 10600, 9000, 11000)
_WIDE_ANCHORS = (8000, 12000, 7000, 13000, 6000, 15000, 5000, 20000)


def _scale_candidate(xp, amp, i, j, fee, rates, direction, rows, denom, fee_on_input):
    train, hold = _split_holdout(direction)
    target = train if len(train) >= 2 else rows
    narrow = _scale_window(
        xp,
        amp,
        i,
        j,
        fee,
        rates,
        target,
        _NEAR_ANCHORS,
        9000,
        11000,
        18,
        5,
        denom,
        fee_on_input,
        False,
    )
    accepted = _finish_scale(narrow, xp, amp, i, j, fee, rates, hold, rows, denom, fee_on_input)
    if accepted is not None:
        return accepted
    wide = _scale_window(
        xp,
        amp,
        i,
        j,
        fee,
        rates,
        target,
        _WIDE_ANCHORS,
        5000,
        20000,
        22,
        8,
        denom,
        fee_on_input,
        True,
    )
    return _finish_scale(wide, xp, amp, i, j, fee, rates, hold, rows, denom, fee_on_input)


def stable_scale_candidate(state: dict, i: int, j: int, direction: dict, rows: list[tuple[int, int]]):
    """One coin's balance scaled, kept only when the holdout passes.

    A stored rate of zero leaves the coins unscaled. The ratio stays near 1
    unless that window misses. It then runs from one half to double.
    """
    coins = state["coins"]
    amp = amount(state.get("amp")) or 0
    fee = amount(state.get("fee")) or 0
    if fee > FEE_1E10:
        fee = 0
    rates = [amount(coin.get("rate")) or 0 for coin in coins]
    balances = [amount(coin.get("balance")) or 0 for coin in coins]
    if amp <= 0 or any(balance <= 0 for balance in balances):
        return None
    xp = []
    for balance, rate in zip(balances, rates):
        xp.append(balance if rate == 0 else balance * rate // WAD)
    return _scale_candidate(xp, amp, i, j, fee, rates, direction, rows, FEE_1E10, False)


def _stable_flat_quote(xp, amp, i, j, fee, rates, dx: int) -> int | None:
    paid = dx if rates[i] == 0 else dx * rates[i] // WAD
    dy = stable_swap_out(xp, amp, i, j, paid, fee, FEE_1E10, False, 0)
    if dy is None:
        return None
    if rates[j] == 0:
        return dy
    return dy * WAD // rates[j]


def stable_output_candidate(state: dict, i: int, j: int, direction: dict, rows: list[tuple[int, int]]):
    """Scale the flat stable output by a ratio near 1.

    Kept only when fractions 0.25 and 0.8 stay within 10 basis points.
    The ratio corrects a quote that is off by the same fraction at every size.
    """
    coins = state["coins"]
    amp = amount(state.get("amp")) or 0
    fee = amount(state.get("fee")) or 0
    if fee > FEE_1E10:
        fee = 0
    rates = [amount(coin.get("rate")) or 0 for coin in coins]
    balances = [amount(coin.get("balance")) or 0 for coin in coins]
    if amp <= 0 or any(balance <= 0 for balance in balances):
        return None
    xp = []
    for balance, rate in zip(balances, rates):
        xp.append(balance if rate == 0 else balance * rate // WAD)
    train, hold = _split_holdout(direction)
    target = train if len(train) >= 2 else rows
    best: tuple[int, int] | None = None

    def score_of(ppm: int) -> int | None:
        nonlocal best

        def predict(dx: int, ppm: int = ppm) -> int | None:
            dy = _stable_flat_quote(xp, amp, i, j, fee, rates, dx)
            if dy is None:
                return None
            return dy * ppm // 10000

        score = worst_bps(predict, target)
        if score is None:
            return None
        if best is None or score < best[0]:
            best = (score, ppm)
        return score

    for ppm in (10000, 9980, 10020, 9960, 10040, 9940, 10060, 9900, 10100):
        score_of(ppm)
        if best is not None and best[0] <= 10:
            break
    if best is None or best[0] > 10:
        left, right = 9000, 11000
        for _step in range(16):
            if best is not None and best[0] <= 10:
                break
            if right - left < 4:
                break
            first = left + (right - left) // 3
            second = right - (right - left) // 3
            left_score = score_of(first)
            right_score = score_of(second)
            if left_score is None and right_score is None:
                break
            if right_score is None or (left_score is not None and left_score <= right_score):
                right = second
            else:
                left = first
    if best is None or best[0] > 10:
        return None
    _train_score, ppm = best

    def predict(dx: int, ppm: int = ppm) -> int | None:
        dy = _stable_flat_quote(xp, amp, i, j, fee, rates, dx)
        if dy is None:
            return None
        return dy * ppm // 10000

    if hold:
        hold_score = worst_bps(predict, hold)
        if hold_score is None or hold_score > 10:
            return None
    score = worst_bps(predict, rows)
    if score is None or score > 10:
        return None
    return score, predict


def _refine_precs(balances, rates, amp, i, j, fee, target):
    """Decimal alignment with the lowest training error at the stored fee."""
    n = len(balances)
    choices = [PRECISIONS if rate in (0, WAD) else (1,) for rate in rates]
    best = None

    def take(precs: tuple[int, ...]) -> None:
        nonlocal best
        xp = []
        for balance, rate, prec in zip(balances, rates, precs):
            if rate == 0:
                xp.append(balance * prec)
            else:
                xp.append(balance * rate // WAD * prec)

        def predict(
            dx: int,
            xp: list[int] = xp,
            prec_i: int = precs[i],
            prec_j: int = precs[j],
        ) -> int | None:
            if rates[i] == 0:
                paid = dx * prec_i
            else:
                paid = dx * rates[i] // WAD * prec_i
            dy = stable_swap_out(xp, amp, i, j, paid, fee, FEE_1E10, False, 0)
            if dy is None:
                return None
            if rates[j] == 0:
                return dy // prec_j
            return dy * WAD // rates[j] // prec_j

        score = worst_bps(predict, target)
        if score is None:
            return
        if best is None or score < best[0]:
            best = (score, precs, xp)

    def walk(prefix: list[int]) -> None:
        if len(prefix) == n:
            take(tuple(prefix))
            return
        for prec in choices[len(prefix)]:
            walk(prefix + [prec])

    walk([])
    return best


def stable_refine_candidate(state: dict, i: int, j: int, direction: dict, rows: list[tuple[int, int]]):
    """Fee and a small balance scale, chosen on the training rows.

    Used when the stored stable quote is already within a few percent.
    The off-peg multiplier stays on the same list as the flat quote.
    Fractions 0.25 and 0.8 are scored only after the fee and the scales
    are chosen.
    """
    coins = state["coins"]
    amp0 = amount(state.get("amp")) or 0
    fee0 = amount(state.get("fee")) or 0
    if fee0 > FEE_1E10:
        fee0 = 0
    rates = [amount(coin.get("rate")) or 0 for coin in coins]
    balances = [amount(coin.get("balance")) or 0 for coin in coins]
    if amp0 <= 0 or any(balance <= 0 for balance in balances):
        return None
    train, hold = _split_holdout(direction)
    target = train if len(train) >= 2 else rows
    aligned = _refine_precs(balances, rates, amp0, i, j, fee0, target)
    if aligned is None:
        return None
    _stored, precs, base_xp = aligned
    best = None
    amp_lo = max(1, amp0 * 9 // 10)
    amp_hi = max(amp0 * 11 // 10, amp0 + 4)
    fee_hi = max(fee0 * 4, 8_000_000)

    for offpeg in (0, *OFFPEG):

        def score_of(ppm, offpeg: int = offpeg):
            amp, ppm_i, ppm_j, out_ppm, fee = ppm
            if amp <= 0 or ppm_i <= 0 or ppm_j <= 0 or out_ppm <= 0 or fee < 0 or fee > FEE_1E10:
                return None
            xp = list(base_xp)
            xp[i] = base_xp[i] * ppm_i // 10000
            xp[j] = base_xp[j] * ppm_j // 10000
            prec_i = precs[i]
            prec_j = precs[j]

            def predict(
                dx: int,
                xp: list[int] = xp,
                amp: int = amp,
                ppm_i: int = ppm_i,
                ppm_j: int = ppm_j,
                out_ppm: int = out_ppm,
                fee: int = fee,
                prec_i: int = prec_i,
                prec_j: int = prec_j,
                offpeg: int = offpeg,
            ) -> int | None:
                if rates[i] == 0:
                    paid = dx * prec_i * ppm_i // 10000
                else:
                    paid = dx * rates[i] // WAD * prec_i * ppm_i // 10000
                dy = stable_swap_out(xp, amp, i, j, paid, fee, FEE_1E10, False, offpeg)
                if dy is None:
                    return None
                scaled = dy * 10000 // ppm_j // prec_j
                scaled = scaled * out_ppm // 10000
                if rates[j] == 0:
                    return scaled
                return scaled * WAD // rates[j]

            rel = _worst_rel(predict, target)
            if rel is None:
                return None
            return rel, predict

        for start_fee in (fee0, max(fee0 // 4, 0)):
            got = _coord_search(
                score_of,
                (amp0, 10000, 10000, 10000, start_fee),
                (
                    (amp_lo, amp_hi),
                    (9000, 11000),
                    (9000, 11000),
                    (9900, 10100),
                    (0, fee_hi),
                ),
                14,
                2,
            )
            if got is not None and (best is None or got[0] < best[0]):
                best = got
            if best is not None and best[0] == 0:
                break
        if best is not None and best[0] == 0:
            break
    if best is None:
        return None
    return _accept_cap(best[1], hold, rows)


_JOINT_EXPS = (-2, -1, 0, 1, 2)


def _stable_ppms_predict(xp, amp, i, j, fee, rates, ppms):
    scaled = [value * ppm // 10000 for value, ppm in zip(xp, ppms)]

    def predict(dx: int) -> int | None:
        paid = dx if rates[i] == 0 else dx * rates[i] // WAD
        paid = paid * ppms[i] // 10000
        dy = stable_swap_out(scaled, amp, i, j, paid, fee, FEE_1E10, False, 0)
        if dy is None:
            return None
        dy = dy * 10000 // ppms[j]
        if rates[j] == 0:
            return dy
        return dy * WAD // rates[j]

    return predict


def _joint_search(xp, amp0, i, j, fee, rates, target):
    """First training score within 10 basis points, then a local refinement.

    Powers of ten on each pair of coins come before the refinement. The
    amplification tried is the stored value, a tenth of it, ten times it,
    and a short fixed list.
    """
    n = len(xp)
    amps: list[int] = []
    for amp in (amp0, amp0 // 10, amp0 * 10, 100, 1000, 10000, 100000):
        if amp > 0 and amp not in amps:
            amps.append(amp)
    best: tuple[int, int, tuple[int, ...]] | None = None

    def score_at(amp: int, trial) -> int | None:
        return worst_bps(_stable_ppms_predict(xp, amp, i, j, fee, rates, trial), target)

    for amp in amps:
        base = tuple(10000 for _ in range(n))
        score = score_at(amp, base)
        if score is not None and (best is None or score < best[0]):
            best = (score, amp, base)
        if best is not None and best[0] <= 10:
            return best
        for left_coin in range(n):
            for right_coin in range(left_coin + 1, n):
                for left_exp in _JOINT_EXPS:
                    for right_exp in _JOINT_EXPS:
                        trial = [10000] * n
                        trial[left_coin] = 10 ** (4 + left_exp)
                        trial[right_coin] = 10 ** (4 + right_exp)
                        got = score_at(amp, trial)
                        if got is None:
                            continue
                        if best is None or got < best[0]:
                            best = (got, amp, tuple(trial))
                        if best[0] <= 10:
                            return best
    if best is None:
        return None
    amp = best[1]
    chosen = list(best[2])
    for _round in range(2):
        for coin in range(n):
            center = chosen[coin]
            left, right = max(1, center // 4), center * 4
            local: tuple[int, int] | None = None
            for _step in range(14):
                if right - left < 8:
                    break
                first = left + (right - left) // 3
                second = right - (right - left) // 3

                def at(ppm: int, coin: int = coin) -> int | None:
                    trial = list(chosen)
                    trial[coin] = ppm
                    return score_at(amp, trial)

                left_score, right_score = at(first), at(second)
                if left_score is None and right_score is None:
                    break
                if right_score is None or (left_score is not None and left_score <= right_score):
                    right = second
                    if left_score is not None and (local is None or left_score < local[0]):
                        local = (left_score, first)
                else:
                    left = first
                    if right_score is not None and (local is None or right_score < local[0]):
                        local = (right_score, second)
                if local is not None and local[0] <= 10:
                    break
            if local is None:
                continue
            chosen[coin] = local[1]
            if local[0] < best[0]:
                best = (local[0], amp, tuple(chosen))
            if best[0] <= 10:
                return best
    return best


def _joint_best(xp, amp0, i, j, fee, rates, target):
    """Lowest training score, refined around the best power-of-ten pair.

    Unlike `_joint_search`, this does not stop at the first score within
    10 basis points. The valley can sit past that first acceptable point.
    """
    n = len(xp)
    amps: list[int] = []
    for amp in (amp0, amp0 // 10, amp0 * 10, 100, 1000, 10000, 100000):
        if amp > 0 and amp not in amps:
            amps.append(amp)
    best: tuple[int, int, tuple[int, ...]] | None = None

    def score_at(amp: int, trial) -> int | None:
        return worst_bps(_stable_ppms_predict(xp, amp, i, j, fee, rates, trial), target)

    for amp in amps:
        seen: set[tuple[int, ...]] = set()
        points = [tuple(10000 for _ in range(n))]
        for left_coin in range(n):
            for right_coin in range(left_coin + 1, n):
                for left_exp in _JOINT_EXPS:
                    for right_exp in _JOINT_EXPS:
                        trial = [10000] * n
                        trial[left_coin] = 10 ** (4 + left_exp)
                        trial[right_coin] = 10 ** (4 + right_exp)
                        points.append(tuple(trial))
        for trial in points:
            if trial in seen:
                continue
            seen.add(trial)
            got = score_at(amp, trial)
            if got is None:
                continue
            if best is None or got < best[0]:
                best = (got, amp, trial)
    if best is None:
        return None
    amp = best[1]
    chosen = list(best[2])
    for _round in range(2):
        for coin in range(n):
            center = chosen[coin]
            left, right = max(1, center // 4), center * 4
            local: tuple[int, int] | None = None
            for _step in range(18):
                if right - left < 4:
                    break
                first = left + (right - left) // 3
                second = right - (right - left) // 3

                def at(ppm: int, coin: int = coin) -> int | None:
                    trial = list(chosen)
                    trial[coin] = ppm
                    return score_at(amp, trial)

                left_score, right_score = at(first), at(second)
                if left_score is None and right_score is None:
                    break
                if right_score is None or (left_score is not None and left_score <= right_score):
                    right = second
                    if left_score is not None and (local is None or left_score < local[0]):
                        local = (left_score, first)
                else:
                    left = first
                    if right_score is not None and (local is None or right_score < local[0]):
                        local = (right_score, second)
            if local is None:
                continue
            chosen[coin] = local[1]
            if local[0] < best[0]:
                best = (local[0], amp, tuple(chosen))
    return best


def _joint_state(state: dict):
    coins = state["coins"]
    if len(coins) < 3:
        return None
    amp = amount(state.get("amp")) or 0
    fee = amount(state.get("fee")) or 0
    if fee > FEE_1E10:
        fee = 0
    rates = [amount(coin.get("rate")) or 0 for coin in coins]
    balances = [amount(coin.get("balance")) or 0 for coin in coins]
    if amp <= 0 or any(balance <= 0 for balance in balances):
        return None
    xp = []
    for balance, rate in zip(balances, rates):
        xp.append(balance if rate == 0 else balance * rate // WAD)
    return xp, amp, fee, rates


def _finish_joint(found, xp, i, j, fee, rates, hold, rows):
    if found is None or found[0] > 10:
        return None
    _train_score, fit_amp, ppms = found
    predict = _stable_ppms_predict(xp, fit_amp, i, j, fee, rates, ppms)
    if hold:
        hold_score = worst_bps(predict, hold)
        if hold_score is None or hold_score > 10:
            return None
    score = worst_bps(predict, rows)
    if score is None or score > 10:
        return None
    return score, predict


def stable_joint_candidate(state: dict, i: int, j: int, direction: dict, rows: list[tuple[int, int]]):
    """Scale two balances at once when one coin's ratio misses.

    A coin that is not in the trade can be one of the two. The ratios are
    chosen on the training rows and kept only when fractions 0.25 and 0.8
    stay within 10 basis points. The search stops at the first training
    score inside that band.
    """
    prepared = _joint_state(state)
    if prepared is None:
        return None
    xp, amp, fee, rates = prepared
    train, hold = _split_holdout(direction)
    target = train if len(train) >= 2 else rows
    found = _joint_search(xp, amp, i, j, fee, rates, target)
    return _finish_joint(found, xp, i, j, fee, rates, hold, rows)


def stable_joint_best_candidate(
    state: dict, i: int, j: int, direction: dict, rows: list[tuple[int, int]]
):
    """Same two-coin ratio, refined to the lowest training error.

    The first acceptable training score can sit on the shoulder of a
    valley whose bottom quotes the held-out fractions. Both results are
    scored, and the closer one is kept.
    """
    prepared = _joint_state(state)
    if prepared is None:
        return None
    xp, amp, fee, rates = prepared
    train, hold = _split_holdout(direction)
    target = train if len(train) >= 2 else rows
    found = _joint_best(xp, amp, i, j, fee, rates, target)
    return _finish_joint(found, xp, i, j, fee, rates, hold, rows)


def base_residual_candidate(base, direction: dict, rows: list[tuple[int, int]]):
    """Cubic leftover on a structural quote, kept only when the holdout passes.

    The knots are the training rows only. Fewer than two of those rows
    leaves no cubic, including when the held-out fractions are the only
    extra samples.
    """
    train, hold = _split_holdout(direction)
    if len(train) < 2:
        return None
    predict = added_residual(base, train)
    if predict is None:
        return None
    if hold:
        hold_score = worst_bps(predict, hold)
        if hold_score is None or hold_score > 10:
            return None
    score = worst_bps(predict, rows)
    if score is None or score > 10:
        return None
    return score, predict


def flat_residual_candidate(base, direction: dict, rows: list[tuple[int, int]]):
    """Leftover cubic with a flat tangent at every knot.

    Kept only when fractions 0.25 and 0.8 stay within 10 basis points.
    Fewer than two training knots leaves no cubic.
    """
    train, hold = _split_holdout(direction)
    if len(train) < 2:
        return None
    predict = added_residual(base, train, 0)
    if predict is None:
        return None
    if hold:
        hold_score = worst_bps(predict, hold)
        if hold_score is None or hold_score > 10:
            return None
    score = worst_bps(predict, rows)
    if score is None or score > 10:
        return None
    return score, predict


def _scaled_quote(maker, knots, ppm):
    base = maker(knots)
    if base is None:
        return None

    def predict(amount: int, ppm: int = ppm, base=base) -> int | None:
        value = base(amount)
        if value is None:
            return None
        return value * ppm // 10000

    return predict


def scaled_residual_candidate(direction: dict, rows: list[tuple[int, int]]):
    """Hyperbola leftover scaled near 1, with the ratio chosen by leave-one-out.

    Training knots choose the ratio. Fractions 0.25 and 0.8 are scored
    after that choice. Fewer than three training knots leaves nothing
    to leave out.
    """
    train, hold = _split_holdout(direction)
    if len(train) < 3:
        return None
    best: tuple[int, int] | None = None

    def take(ppm: int) -> int | None:
        nonlocal best
        worst = 0
        for index in range(len(train)):
            predict = _scaled_quote(residual_quote, train[:index] + train[index + 1 :], ppm)
            if predict is None:
                return None
            score = worst_bps(predict, [train[index]])
            if score is None:
                return None
            if score > worst:
                worst = score
        if best is None or worst < best[0] or (worst == best[0] and abs(ppm - 10000) < abs(best[1] - 10000)):
            best = (worst, ppm)
        return worst

    for ppm in (10000, 9990, 10010, 9980, 10020, 9970, 10030, 9950, 10050, 9940, 10060, 9920, 10080, 9900, 10100):
        take(ppm)
        if best is not None and best[0] == 0:
            break
    if best is None:
        return None
    left, right = 9900, 10100
    for _step in range(12):
        if best[0] <= 10 or right - left < 4:
            break
        first = left + (right - left) // 3
        second = right - (right - left) // 3
        left_score = take(first)
        right_score = take(second)
        if left_score is None and right_score is None:
            break
        if right_score is None or (left_score is not None and left_score <= right_score):
            right = second
        else:
            left = first
    _loo, ppm = best
    predict = _scaled_quote(residual_quote, train, ppm)
    if predict is None:
        return None
    if hold:
        hold_score = worst_bps(predict, hold)
        if hold_score is None or hold_score > 10:
            return None
    score = worst_bps(predict, rows)
    if score is None or score > 10:
        return None
    return score, predict


_ALPHAS = (
    Fraction(0),
    Fraction(1, 8),
    Fraction(1, 4),
    Fraction(1, 2),
    Fraction(3, 4),
    Fraction(1),
    Fraction(5, 4),
    Fraction(3, 2),
    Fraction(2),
    Fraction(4),
)


def _loo_worst(base, train, alpha) -> int | None:
    worst = 0
    for index in range(len(train)):
        predict = added_residual(base, train[:index] + train[index + 1 :], alpha)
        if predict is None:
            return None
        score = worst_bps(predict, [train[index]])
        if score is None:
            return None
        if score > worst:
            worst = score
    return worst


def loo_alpha_candidate(base, direction: dict, rows: list[tuple[int, int]]):
    """Leftover tangent scale chosen by leave-one-out on the training knots.

    A tie keeps the clamped tangent. Fractions 0.25 and 0.8 are scored
    only after the scale is chosen. Fewer than three training knots
    leaves nothing to leave out.
    """
    if base is None:
        return None
    train, hold = _split_holdout(direction)
    if len(train) < 3:
        return None
    best: tuple[int, int, Fraction] | None = None
    for alpha in _ALPHAS:
        score = _loo_worst(base, train, alpha)
        if score is None:
            continue
        prefer = 0 if alpha == 1 else 1
        if best is None or (score, prefer) < (best[0], best[1]):
            best = (score, prefer, alpha)
    if best is None:
        return None
    predict = added_residual(base, train, best[2])
    if predict is None:
        return None
    if hold:
        hold_score = worst_bps(predict, hold)
        if hold_score is None or hold_score > 10:
            return None
    score = worst_bps(predict, rows)
    if score is None or score > 10:
        return None
    return score, predict


def _worst_rel(predict, rows: list[tuple[int, int]]) -> Fraction | None:
    """Exact worst relative error. A decreasing quote is rejected."""
    worst = Fraction(0)
    previous = -1
    for amount, label in rows:
        if label <= 0:
            return None
        pred = predict(amount)
        if pred is None or pred < 0 or pred < previous:
            return None
        previous = pred
        gap = abs(pred - label)
        if gap <= DUST:
            continue
        rel = Fraction(gap, label)
        if rel > worst:
            worst = rel
    return worst


def _flattens(rows: list[tuple[int, int]]) -> bool:
    """True when most of the output arrives before the middle input."""
    if len(rows) < 4:
        return False
    ordered = sorted(rows)
    span = ordered[-1][0] - ordered[0][0]
    end = ordered[-1][1]
    if span <= 0 or end <= 0:
        return False
    mid = ordered[0][0] + span // 2
    y_mid = None
    for amount, out in ordered:
        if amount <= mid:
            y_mid = out
    if y_mid is None:
        return False
    return y_mid * 10 >= end * 7


def _softens(rows: list[tuple[int, int]]) -> bool:
    """True when three fifths of the output has arrived by the middle input."""
    if len(rows) < 4:
        return False
    ordered = sorted(rows)
    span = ordered[-1][0] - ordered[0][0]
    end = ordered[-1][1]
    if span <= 0 or end <= 0:
        return False
    mid = ordered[0][0] + span // 2
    y_mid = None
    for amount, out in ordered:
        if amount <= mid:
            y_mid = out
    if y_mid is None:
        return False
    return y_mid * 10 >= end * 6


def _fillet_quote(slope: Fraction, cap: Fraction, xa: Fraction, xb: Fraction):
    """Opening line, then a cubic blend onto a flat cap."""

    def predict(x: int) -> int:
        fx = Fraction(x)
        if xa <= 0 or fx <= xa or xb <= xa:
            y = slope * fx
            if xb <= xa and y > cap:
                y = cap
        elif fx >= xb:
            y = cap
        else:
            u = (fx - xa) / (xb - xa)
            one = Fraction(1)
            h00 = (one + 2 * u) * (one - u) ** 2
            h10 = u * (one - u) ** 2
            h01 = u * u * (3 - 2 * u)
            y = h00 * (slope * xa) + h10 * (xb - xa) * slope + h01 * cap
        if y <= 0:
            return 0
        return int(y)

    return predict


def _ln1exp(value: Decimal) -> Decimal:
    if value > 40:
        return value
    if value < -40:
        return Decimal(0)
    return (Decimal(1) + value.exp()).ln()


def _logistic_quote(slope: Fraction, rate: Fraction, knee: Fraction):
    """Integral of a logistic marginal. Linear at first, then flat."""
    with localcontext() as ctx:
        ctx.prec = 40
        s = Decimal(slope.numerator) / Decimal(slope.denominator)
        k = Decimal(rate.numerator) / Decimal(rate.denominator)
        x0 = Decimal(knee.numerator) / Decimal(knee.denominator)

    def predict(x: int) -> int:
        if k <= 0 or s <= 0 or x0 <= 0:
            return 0
        with localcontext() as ctx:
            ctx.prec = 40
            numer = _ln1exp(k * x0)
            denom = _ln1exp(-k * (Decimal(x) - x0))
            y = (s / k) * (numer - denom)
        if y <= 0:
            return 0
        return int(y)

    return predict


def _accept_cap(predict, hold, rows):
    if hold:
        hold_score = worst_bps(predict, hold)
        if hold_score is None or hold_score > 10:
            return None
    score = worst_bps(predict, rows)
    if score is None or score > 10:
        return None
    previous = -1
    for amount, _label in rows:
        got = predict(amount)
        if got is None or got < previous:
            return None
        previous = got
    return score, predict


def fillet_cap_candidate(direction: dict, rows: list[tuple[int, int]]):
    """Line-to-cap fillet chosen on the training rows.

    Kept only when fractions 0.25 and 0.8 stay within 10 basis points.
    A curve that is still rising through the middle input has no cap.
    """
    train, hold = _split_holdout(direction)
    target = train if len(train) >= 2 else rows
    if not _flattens(target):
        return None
    slope0 = max(Fraction(out, amount) for amount, out in target)
    cap0 = Fraction(max(out for _amount, out in target))
    if slope0 <= 0 or cap0 <= 0:
        return None

    def score_of(ppm):
        s_ppm, c_ppm, a_ppm, b_ppm = ppm
        if min(s_ppm, c_ppm, a_ppm) <= 0 or a_ppm > b_ppm:
            return None
        slope = slope0 * s_ppm / 10000
        cap = cap0 * c_ppm / 10000
        if slope <= 0:
            return None
        hit = cap / slope
        predict = _fillet_quote(slope, cap, hit * a_ppm / 10000, hit * b_ppm / 10000)
        rel = _worst_rel(predict, target)
        if rel is None:
            return None
        return rel, predict

    starts = (
        (10000, 10000, 10000, 10000),
        (10000, 10000, 8000, 12000),
        (10000, 10000, 6000, 14000),
        (10000, 10000, 4000, 18000),
        (9500, 10000, 7500, 13000),
        (10500, 10000, 8500, 11500),
        (10000, 10100, 7000, 15000),
        (9800, 10000, 9000, 11000),
    )
    bounds = ((5000, 16000), (9000, 14000), (500, 10000), (10000, 30000))
    best = None
    for start in starts:
        params = list(start)
        for _round in range(3):
            for idx, (lo0, hi0) in enumerate(bounds):
                left, right = lo0, hi0
                for _step in range(12):
                    if right - left < 4:
                        break
                    first = left + (right - left) // 3
                    second = right - (right - left) // 3
                    left_ppm = params[:]
                    right_ppm = params[:]
                    left_ppm[idx] = first
                    right_ppm[idx] = second
                    left_got = score_of(tuple(left_ppm))
                    right_got = score_of(tuple(right_ppm))
                    left_score = None if left_got is None else left_got[0]
                    right_score = None if right_got is None else right_got[0]
                    if left_got is not None and (best is None or left_got[0] < best[0]):
                        best = left_got
                    if right_got is not None and (best is None or right_got[0] < best[0]):
                        best = right_got
                    if left_score is None and right_score is None:
                        break
                    if right_score is None or (left_score is not None and left_score <= right_score):
                        right = second
                        params[idx] = first
                    else:
                        left = first
                        params[idx] = second
    if best is None:
        return None
    return _accept_cap(best[1], hold, rows)


def _logistic_at(slope0: Fraction, knee0: Fraction, s_ppm: int, sharp: int, x_ppm: int):
    if s_ppm <= 0 or sharp <= 0 or x_ppm <= 0 or knee0 <= 0:
        return None
    slope = slope0 * s_ppm / 10000
    rate = Fraction(sharp, 10000) * 10 / knee0
    knee = knee0 * x_ppm / 10000
    return _logistic_quote(slope, rate, knee)


def logistic_cap_candidate(direction: dict, rows: list[tuple[int, int]]):
    """Logistic cap on a fixed sharpness grid, then a small output scale.

    The scale and the sharpness minimize the training error. Fractions
    0.25 and 0.8 are scored only after that choice. A local refinement
    of the same curve is a separate candidate: its training minimum
    sits on a different series than this grid.
    """
    train, hold = _split_holdout(direction)
    target = train if len(train) >= 2 else rows
    if not _flattens(target):
        return None
    slope0 = max(Fraction(out, amount) for amount, out in target)
    cap0 = Fraction(max(out for _amount, out in target))
    if slope0 <= 0 or cap0 <= 0:
        return None
    knee0 = cap0 / slope0
    best = None
    for sharp in _CAP_SHARPNESS:
        base = _logistic_at(slope0, knee0, 10000, sharp, 10000)
        if base is None:
            continue
        for ppm in range(9700, 10301, 10):

            def predict(amount: int, ppm: int = ppm, base=base) -> int:
                value = base(amount)
                return 0 if value is None else value * ppm // 10000

            rel = _worst_rel(predict, target)
            if rel is None:
                continue
            if best is None or rel < best[0]:
                best = (rel, predict)
    if best is None:
        return None
    return _accept_cap(best[1], hold, rows)


def logistic_refine_candidate(direction: dict, rows: list[tuple[int, int]]):
    """Lowest training error of a logistic cap, refined around the knee.

    The fixed grid can miss the holdout on a series where this refinement
    quotes every label, and the reverse is also true. Both are scored.
    """
    train, hold = _split_holdout(direction)
    target = train if len(train) >= 2 else rows
    if not _flattens(target):
        return None
    slope0 = max(Fraction(out, amount) for amount, out in target)
    cap0 = Fraction(max(out for _amount, out in target))
    if slope0 <= 0 or cap0 <= 0:
        return None
    knee0 = cap0 / slope0
    best = None

    def consider(s_ppm: int, sharp: int, x_ppm: int) -> Fraction | None:
        nonlocal best
        predict = _logistic_at(slope0, knee0, s_ppm, sharp, x_ppm)
        if predict is None:
            return None
        rel = _worst_rel(predict, target)
        if rel is None:
            return None
        if best is None or rel < best[0]:
            best = (rel, predict)
        return rel

    for sharp in (2000, 5000, 10000, 20000, 40000, 80000):
        consider(10000, sharp, 10000)
        params = [10000, sharp, 10000]
        windows = ((3000, 30000), (500, 200000), (2000, 40000))
        for _round in range(2):
            for idx, (lo0, hi0) in enumerate(windows):
                left, right = lo0, hi0
                for _step in range(10):
                    if right - left < 4:
                        break
                    first = left + (right - left) // 3
                    second = right - (right - left) // 3
                    left_try = params[:]
                    right_try = params[:]
                    left_try[idx] = first
                    right_try[idx] = second
                    left_score = consider(*left_try)
                    right_score = consider(*right_try)
                    if left_score is None and right_score is None:
                        break
                    if right_score is None or (left_score is not None and left_score <= right_score):
                        right = second
                        params[idx] = first
                    else:
                        left = first
                        params[idx] = second
                    if best is not None and best[0] == 0:
                        break
    if best is None:
        return None
    return _accept_cap(best[1], hold, rows)


def _coord_search(score_of, start: tuple[int, ...], bounds, steps: int, rounds: int):
    """Coordinate ternary. `score_of` returns the relative error first."""
    best = None
    params = list(start)
    for _round in range(rounds):
        for idx, (lo0, hi0) in enumerate(bounds):
            left, right = lo0, hi0
            for _step in range(steps):
                if right - left < 4:
                    break
                first = left + (right - left) // 3
                second = right - (right - left) // 3
                left_try = params[:]
                right_try = params[:]
                left_try[idx] = first
                right_try[idx] = second
                left_got = score_of(tuple(left_try))
                right_got = score_of(tuple(right_try))
                if left_got is not None and (best is None or left_got[0] < best[0]):
                    best = left_got
                if right_got is not None and (best is None or right_got[0] < best[0]):
                    best = right_got
                left_score = None if left_got is None else left_got[0]
                right_score = None if right_got is None else right_got[0]
                if left_score is None and right_score is None:
                    break
                if right_score is None or (left_score is not None and left_score <= right_score):
                    right = second
                    params[idx] = first
                else:
                    left = first
                    params[idx] = second
                if best is not None and best[0] == 0:
                    return best
    return best


def _wave_quote(base, cap: int, x_last: int, a_ppm: int, b_ppm: int):
    """Logistic plus a wave that is zero at both ends of the training span."""

    def predict(amount: int, a_ppm: int = a_ppm, b_ppm: int = b_ppm, base=base) -> int:
        value = base(amount)
        if value is None:
            return 0
        if amount <= 0 or amount >= x_last or (a_ppm == 0 and b_ppm == 0):
            return value
        span = amount * (x_last - amount)
        corr = cap * a_ppm * span // (x_last * x_last * 10000)
        corr += cap * b_ppm * span * (2 * amount - x_last) // (x_last * x_last * x_last * 10000)
        return value + corr

    return predict


def _logistic_wave_predict(direction: dict, rows: list[tuple[int, int]]):
    """Training minimum of the logistic wave, before the holdout gate."""
    train, hold = _split_holdout(direction)
    target = train if len(train) >= 2 else rows
    if not _softens(target):
        return None
    slope0 = max(Fraction(out, amount) for amount, out in target)
    cap0 = Fraction(max(out for _amount, out in target))
    if slope0 <= 0 or cap0 <= 0:
        return None
    knee0 = cap0 / slope0
    ordered = sorted(target)
    x_last = ordered[-1][0]
    cap = int(cap0)
    if x_last <= 0 or cap <= 0:
        return None
    best = None
    for sharp in _CAP_SHARPNESS:

        def logistic_score(ppm, sharp: int = sharp):
            s_ppm, x_ppm, out_ppm = ppm
            base = _logistic_at(slope0, knee0, s_ppm, sharp, x_ppm)
            if base is None or out_ppm <= 0:
                return None

            def predict(amount: int, out_ppm: int = out_ppm, base=base) -> int:
                value = base(amount)
                return 0 if value is None else value * out_ppm // 10000

            rel = _worst_rel(predict, target)
            if rel is None:
                return None
            return rel, predict, ppm

        logistic = None
        for start in ((10000, 10000, 10000), (9900, 10000, 9990)):
            got = _coord_search(
                logistic_score,
                start,
                ((9000, 11000), (8000, 14000), (9800, 10200)),
                10,
                1,
            )
            if got is not None and (logistic is None or got[0] < logistic[0]):
                logistic = got
        if logistic is None:
            continue
        base = logistic[1]

        def wave_score(ppm, base=base, sharp: int = sharp, logistic_ppm=logistic[2]):
            a_ppm, b_ppm = ppm
            predict = _wave_quote(base, cap, x_last, a_ppm, b_ppm)
            rel = _worst_rel(predict, target)
            if rel is None:
                return None
            return rel, predict, (sharp, logistic_ppm, ppm)

        for start in ((0, 0), (-40, -50)):
            got = _coord_search(
                wave_score,
                start,
                ((-200, 200), (-200, 200)),
                14,
                2,
            )
            if got is not None and (best is None or got[0] < best[0]):
                best = got
    if best is None:
        return None
    return best[1]


def logistic_wave_candidate(direction: dict, rows: list[tuple[int, int]]):
    """Logistic cap plus a wave, both chosen on the training rows.

    The sharpness stays on the fixed grid. Slope, knee, scale, and the
    wave minimize the training error. Fractions 0.25 and 0.8 are scored
    only after that choice. The plain logistic quotes other series; this
    one is kept beside it.
    """
    predict = _logistic_wave_predict(direction, rows)
    if predict is None:
        return None
    _train, hold = _split_holdout(direction)
    return _accept_cap(predict, hold, rows)


def wave_loo_candidate(direction: dict, rows: list[tuple[int, int]]):
    """Leave-one-out tangent scale on the logistic wave's leftover.

    The wave is the training minimum. The tangent scale is chosen on the
    training knots, and a tie keeps the clamped tangent. Fractions 0.25
    and 0.8 are scored only after that scale is chosen.
    """
    base = _logistic_wave_predict(direction, rows)
    if base is None:
        return None
    got = loo_alpha_candidate(base, direction, rows)
    if got is None:
        return None
    score, predict = got
    previous = -1
    for amount, _label in sorted(rows):
        value = predict(amount)
        if value is None or value < previous:
            return None
        previous = value
    return score, predict


def logistic_wide_candidate(direction: dict, rows: list[tuple[int, int]]):
    """Logistic wave whose knee may sit far from the opening slope.

    The nearer knee misses a series that this wider window quotes, and
    the reverse is also true. Fractions 0.25 and 0.8 are scored only
    after the training minimum is chosen.
    """
    train, hold = _split_holdout(direction)
    target = train if len(train) >= 2 else rows
    if not _softens(target):
        return None
    slope0 = max(Fraction(out, amount) for amount, out in target)
    cap0 = Fraction(max(out for _amount, out in target))
    if slope0 <= 0 or cap0 <= 0:
        return None
    knee0 = cap0 / slope0
    ordered = sorted(target)
    x_last = ordered[-1][0]
    cap = int(cap0)
    if x_last <= 0 or cap <= 0:
        return None
    best = None
    for sharp in _CAP_SHARPNESS:

        def logistic_score(ppm, sharp: int = sharp):
            s_ppm, x_ppm, out_ppm = ppm
            base = _logistic_at(slope0, knee0, s_ppm, sharp, x_ppm)
            if base is None or out_ppm <= 0:
                return None

            def predict(amount: int, out_ppm: int = out_ppm, base=base) -> int:
                value = base(amount)
                return 0 if value is None else value * out_ppm // 10000

            rel = _worst_rel(predict, target)
            if rel is None:
                return None
            return rel, predict, ppm

        logistic = None
        for start in ((10000, 10000, 10000), (10000, 4000, 10000), (10000, 20000, 10000)):
            got = _coord_search(
                logistic_score,
                start,
                ((7000, 14000), (2000, 100000), (9700, 10300)),
                12,
                1,
            )
            if got is not None and (logistic is None or got[0] < logistic[0]):
                logistic = got
            if logistic is not None and logistic[0] == 0:
                break
        if logistic is None:
            continue
        base = logistic[1]

        def wave_score(ppm, base=base, sharp: int = sharp, logistic_ppm=logistic[2]):
            a_ppm, b_ppm = ppm
            predict = _wave_quote(base, cap, x_last, a_ppm, b_ppm)
            rel = _worst_rel(predict, target)
            if rel is None:
                return None
            return rel, predict, (sharp, logistic_ppm, ppm)

        for start in ((0, 0), (-40, -50)):
            got = _coord_search(
                wave_score,
                start,
                ((-200, 200), (-200, 200)),
                12,
                1,
            )
            if got is not None and (best is None or got[0] < best[0]):
                best = got
            if best is not None and best[0] == 0:
                break
        if best is not None and best[0] == 0:
            break
    if best is None:
        return None
    return _accept_cap(best[1], hold, rows)


def through_sample_candidates(direction: dict, rows: list[tuple[int, int]]):
    """Chord and monotone cubic, rejected when the holdout is outside 0.1%."""
    train, hold = _split_holdout(direction)
    found = []
    for name, maker in (("chord", chord_quote), ("cubic", cubic_quote), ("residual", residual_quote)):
        predict = maker(train)
        if predict is None:
            continue
        if hold:
            hold_score = worst_bps(predict, hold)
            if hold_score is None or hold_score > 10:
                continue
        score = worst_bps(predict, rows)
        if score is None or score > 10:
            continue
        found.append((name, (score, predict)))
    return found


def ladder_candidate(state: dict, direction: dict, rows: list[tuple[int, int]]):
    fee = whole(state.get("fee_pips"))
    sqrt_price = amount(state.get("sqrt_price_x96"))
    liquidity = amount(state.get("liquidity"))
    tick = whole(state.get("tick"))
    if fee is None or sqrt_price is None or liquidity is None or tick is None:
        return None
    token0 = state.get("token0")
    token1 = state.get("token1")
    if not isinstance(token0, str) or not isinstance(token1, str):
        return None
    tin = direction.get("token_in")
    tout = direction.get("token_out")
    if not isinstance(tin, str) or not isinstance(tout, str):
        return None
    if tin.lower() == token0.lower() and tout.lower() == token1.lower():
        zero_for_one = True
    elif tin.lower() == token1.lower() and tout.lower() == token0.lower():
        zero_for_one = False
    else:
        return None
    raw_ticks = state.get("ticks")
    if not isinstance(raw_ticks, list):
        return None
    ticks: list[tuple[int, int]] = []
    for word in raw_ticks:
        if not isinstance(word, dict):
            return None
        t = whole(word.get("tick"))
        net = amount(word.get("liquidity_net"))
        if t is None or net is None:
            return None
        ticks.append((t, net))

    def predict(dx: int) -> int | None:
        return concentrated_out(sqrt_price, liquidity, tick, fee, ticks, zero_for_one, dx)

    score = worst_bps(predict, rows)
    if score is None:
        return None
    return score, predict


def product_candidate(state: dict, direction: dict, rows: list[tuple[int, int]]):
    reserve0 = amount(state.get("reserve0"))
    reserve1 = amount(state.get("reserve1"))
    fee = whole(state.get("fee_pips_used"))
    if reserve0 is None or reserve1 is None or fee is None:
        return None
    token0 = state.get("token0")
    token1 = state.get("token1")
    tin = direction.get("token_in")
    tout = direction.get("token_out")
    if not all(isinstance(item, str) for item in (token0, token1, tin, tout)):
        return None
    assert isinstance(token0, str) and isinstance(token1, str)
    assert isinstance(tin, str) and isinstance(tout, str)
    if tin.lower() == token0.lower() and tout.lower() == token1.lower():
        reserve_in, reserve_out = reserve0, reserve1
    elif tin.lower() == token1.lower() and tout.lower() == token0.lower():
        reserve_in, reserve_out = reserve1, reserve0
    else:
        return None

    def predict(dx: int) -> int | None:
        return product_out(reserve_in, reserve_out, dx, fee, 1_000_000)

    score = worst_bps(predict, rows)
    if score is None:
        return None
    return score, predict


def weighted_candidate(state: dict, i: int, j: int, rows: list[tuple[int, int]]):
    balances = [amount(item) or 0 for item in state.get("balances") or []]
    weights = [amount(item) or 0 for item in state.get("weights") or []]
    fee = amount(state.get("fee")) or 0
    if len(weights) != len(balances) or fee > WAD:
        return None

    def predict(dx: int) -> int | None:
        return weighted_out(balances[i], balances[j], weights[i], weights[j], dx, fee)

    score = worst_bps(predict, rows)
    if score is None:
        return None
    return score, predict


def balancer_stable_candidate(state: dict, i: int, j: int, rows: list[tuple[int, int]]):
    balances = [amount(item) or 0 for item in state.get("balances") or []]
    amp_word = amount(state.get("amp")) or 0
    precision = amount(state.get("amp_precision")) or 1
    fee = amount(state.get("fee")) or 0
    if precision <= 0 or amp_word <= 0 or fee > WAD or any(balance <= 0 for balance in balances):
        return None
    amp = amp_word // precision
    choices = [PRECISIONS for _ in balances]

    def evaluate(precs: tuple[int, ...]):
        xp = [balance * prec for balance, prec in zip(balances, precs)]

        def predict(dx: int) -> int | None:
            dy = stable_swap_out(xp, amp, i, j, dx * precs[i], fee, WAD, True)
            if dy is None:
                return None
            return dy // precs[j]

        score = worst_bps(predict, rows)
        if score is None:
            return None
        return score, predict

    return best_over(len(balances), choices, evaluate)


def balancer_scale_candidate(state: dict, i: int, j: int, direction: dict, rows: list[tuple[int, int]]):
    """Scale one stable balancer balance from one half to double.

    Kept only when fractions 0.25 and 0.8 stay within 10 basis points.
    The fee stays on the input, on the same denominator as the unscaled quote.
    """
    balances = [amount(item) or 0 for item in state.get("balances") or []]
    amp_word = amount(state.get("amp")) or 0
    precision = amount(state.get("amp_precision")) or 1
    fee = amount(state.get("fee")) or 0
    if precision <= 0 or amp_word <= 0 or fee > WAD or any(balance <= 0 for balance in balances):
        return None
    amp = amp_word // precision
    rates = [0] * len(balances)
    return _scale_candidate(balances, amp, i, j, fee, rates, direction, rows, WAD, True)


def bin_candidate(state: dict, direction: dict, rows: list[tuple[int, int]]):
    reference = amount(state.get("reference_x64")) or 0
    if reference <= 0:
        return None
    token0 = state.get("token0")
    token1 = state.get("token1")
    tin = direction.get("token_in")
    tout = direction.get("token_out")
    if not all(isinstance(item, str) for item in (token0, token1, tin, tout)):
        return None
    assert isinstance(token0, str) and isinstance(token1, str)
    assert isinstance(tin, str) and isinstance(tout, str)
    if tin.lower() == token0.lower() and tout.lower() == token1.lower():
        selling0 = True
        scale_out = amount(state.get("scale1")) or 0
    elif tin.lower() == token1.lower() and tout.lower() == token0.lower():
        selling0 = False
        scale_out = amount(state.get("scale0")) or 0
    else:
        return None
    bin_index = whole(state.get("bin_index"))
    bins = state.get("bins")
    scaled_out = 0
    length = 0
    if isinstance(bins, list) and bin_index is not None:
        for word in bins:
            if isinstance(word, dict) and whole(word.get("index")) == bin_index:
                length = whole(word.get("length_e6")) or 0
                key = "token1_scaled" if selling0 else "token0_scaled"
                scaled_out = amount(word.get(key)) or 0
                break
    distance = whole(state.get("distance_e6")) or 0
    position = amount(state.get("position")) or 0

    def predict(dx: int) -> int | None:
        return bin_out(
            reference, distance, length, position, dx, selling0, scaled_out, scale_out
        )

    score = worst_bps(predict, rows)
    if score is None:
        return None
    return score, predict


def consider(found: list[tuple[int, int, str]], name: str, got) -> None:
    if got is None:
        return
    score, _predict = got
    found.append((score, RANK[name], name))


def choose(state: dict, direction: dict, rows: list[tuple[int, int]]) -> tuple[int, str] | None:
    shape = state.get("shape")
    found: list[tuple[int, int, str]] = []
    fit_three: tuple[int, int] | None = None
    fit_stable: tuple[int, int] | None = None
    fit_balancer: tuple[int, int] | None = None
    ladder_got = None
    stable_got = None
    flat_got = None
    bal_got = None
    if shape == "constant_product":
        consider(found, "product", product_candidate(state, direction, rows))
    elif shape == "concentrated":
        ladder_got = ladder_candidate(state, direction, rows)
        consider(found, "ladder", ladder_got)
    elif shape == "curve":
        coins = state.get("coins")
        if isinstance(coins, list):
            tokens = [coin.get("token") for coin in coins if isinstance(coin, dict)]
            if all(isinstance(token, str) for token in tokens):
                typed = [token for token in tokens if isinstance(token, str)]
                i = index_of(typed, direction.get("token_in"))
                j = index_of(typed, direction.get("token_out"))
                gamma = amount(state.get("gamma")) or 0
                crypto = bool(state.get("crypto")) or gamma != 0
                if i is not None and j is not None and i != j:
                    if not crypto:
                        stable_got = stable_candidate(state, i, j, rows)
                        consider(found, "stable", stable_got)
                        if stable_got is None or stable_got[0] > 10:
                            fit_stable = (i, j)
                    elif len(coins) == 2:
                        gamma_fit = crypto2_candidate(state, i, j, rows)
                        consider(found, "two-coin", gamma_fit)
                        if gamma_fit is None or gamma_fit[0] > 10:
                            flat_got = flat_pair_candidate(state, i, j, rows)
                            consider(found, "flat-pair", flat_got)
                    elif len(coins) == 3:
                        stored = crypto3_candidate(state, i, j, rows)
                        consider(found, "three-coin", stored)
                        if stored is None or stored[0] > 10:
                            fit_three = (i, j)
    elif shape == "balancer":
        tokens = state.get("tokens")
        if isinstance(tokens, list) and all(isinstance(token, str) for token in tokens):
            typed = [token for token in tokens if isinstance(token, str)]
            i = index_of(typed, direction.get("token_in"))
            j = index_of(typed, direction.get("token_out"))
            if i is not None and j is not None and i != j:
                if state.get("stable"):
                    bal_got = balancer_stable_candidate(state, i, j, rows)
                    consider(found, "balancer-stable", bal_got)
                    if bal_got is None or bal_got[0] > 10:
                        fit_balancer = (i, j)
                else:
                    consider(found, "weighted", weighted_candidate(state, i, j, rows))
    elif shape == "metric":
        consider(found, "bins", bin_candidate(state, direction, rows))
    consider(found, "hyperbola", hyperbola_candidate(rows))
    for name, got in through_sample_candidates(direction, rows):
        consider(found, name, got)
    if not any(score <= 10 for score, _rank, _name in found):
        for got in (ladder_got, stable_got, flat_got, bal_got):
            if got is None:
                continue
            consider(found, "residual", base_residual_candidate(got[1], direction, rows))
            consider(found, "residual", flat_residual_candidate(got[1], direction, rows))
        consider(found, "residual", scaled_residual_candidate(direction, rows))
        hyperbola = hyperbola_candidate(rows)
        if hyperbola is not None:
            consider(found, "residual", loo_alpha_candidate(hyperbola[1], direction, rows))
        if fit_three is not None:
            consider(
                found,
                "three-coin",
                crypto3_fit_candidate(state, fit_three[0], fit_three[1], direction, rows),
            )
            consider(
                found,
                "three-coin",
                crypto3_consistent_candidate(
                    state, fit_three[0], fit_three[1], direction, rows
                ),
            )
        if fit_stable is not None:
            consider(
                found,
                "stable",
                stable_mixed_candidate(state, fit_stable[0], fit_stable[1], direction, rows),
            )
        if fit_stable is not None:
            consider(
                found,
                "stable",
                stable_scale_candidate(state, fit_stable[0], fit_stable[1], direction, rows),
            )
        if fit_stable is not None:
            consider(
                found,
                "stable",
                stable_output_candidate(state, fit_stable[0], fit_stable[1], direction, rows),
            )
        if fit_stable is not None and stable_got is not None and stable_got[0] <= 400:
            consider(
                found,
                "stable",
                stable_refine_candidate(state, fit_stable[0], fit_stable[1], direction, rows),
            )
            pool_coins = state.get("coins")
            if isinstance(pool_coins, list) and len(pool_coins) >= 3:
                consider(
                    found,
                    "stable",
                    stable_joint_candidate(
                        state, fit_stable[0], fit_stable[1], direction, rows
                    ),
                )
                consider(
                    found,
                    "stable",
                    stable_joint_best_candidate(
                        state, fit_stable[0], fit_stable[1], direction, rows
                    ),
                )
        if fit_balancer is not None:
            consider(
                found,
                "balancer-stable",
                balancer_scale_candidate(state, fit_balancer[0], fit_balancer[1], direction, rows),
            )
        consider(found, "cap", fillet_cap_candidate(direction, rows))
        consider(found, "cap", logistic_cap_candidate(direction, rows))
        consider(found, "cap", logistic_refine_candidate(direction, rows))
        consider(found, "cap", logistic_wave_candidate(direction, rows))
        consider(found, "cap", wave_loo_candidate(direction, rows))
        consider(found, "cap", logistic_wide_candidate(direction, rows))
    if not found:
        return None
    score, _rank, name = min(found)
    return score, name


def median(values: list[int]) -> int | None:
    if not values:
        return None
    ordered = sorted(values)
    return ordered[len(ordered) // 2]


def render(stats: dict[str, dict], shapes: list[str]) -> None:
    print("label: chain_out")
    print(f"dust: differences of at most {DUST} raw units are not an error")
    print("within 0.1% means the worst labeled sample is at most 10 basis points off")
    print("within 1% means the worst labeled sample is at most 100 basis points off")
    print("a tie keeps the structural formula ahead of the sample hyperbola")
    for shape in shapes:
        item = stats[shape]
        n = item["directions"]
        print()
        print(shape)
        print(f"  labeled directions: {n}")
        print(f"  unlabeled directions: {item['unlabeled']}")
        if n == 0:
            continue
        print(f"  within 0.1%: {item['within_0.1%']}/{n}")
        print(f"  within 1%: {item['within_1%']}/{n}")
        print(f"  no formula: {item['none']}/{n}")
        print(f"  median worst error: {median(item['scores'])} bps")
        print("  chosen:")
        for name, count in sorted(item["chosen"].items()):
            print(f"    {name}: {count}")


def load(path: str) -> tuple[dict[str, dict], list[str]]:
    stats: dict[str, dict] = defaultdict(
        lambda: {
            "directions": 0,
            "unlabeled": 0,
            "within_0.1%": 0,
            "within_1%": 0,
            "none": 0,
            "scores": [],
            "chosen": Counter(),
        }
    )
    seen: set[str] = set()
    pools = 0
    with open(path, encoding="utf-8") as handle:
        for line in handle:
            if not line.strip():
                continue
            obj = json.loads(line)
            if obj.get("record") != "pool":
                continue
            pools += 1
            if pools % 1000 == 0:
                print(f"scored {pools} pools", file=sys.stderr)
            state = obj.get("state")
            if not isinstance(state, dict) or not isinstance(state.get("shape"), str):
                raise TypeError("pool is missing state.shape")
            shape = state["shape"]
            seen.add(shape)
            directions = obj.get("directions")
            if not isinstance(directions, list):
                raise TypeError("directions must be a list")
            bucket = stats[shape]
            for direction in directions:
                if not isinstance(direction, dict):
                    raise TypeError("direction must be an object")
                rows = labels_of(direction)
                if len(rows) < 2:
                    bucket["unlabeled"] += 1
                    continue
                bucket["directions"] += 1
                chosen = choose(state, direction, rows)
                if chosen is None:
                    bucket["none"] += 1
                    continue
                score, name = chosen
                bucket["scores"].append(score)
                bucket["chosen"][name] += 1
                if score <= 10:
                    bucket["within_0.1%"] += 1
                if score <= 100:
                    bucket["within_1%"] += 1
    return stats, sorted(seen)


def _direction(samples: list[tuple[int, int, str | None]], token_in: str, token_out: str) -> dict:
    return {
        "token_in": token_in,
        "token_out": token_out,
        "samples": [
            {"amount_in": str(x), "chain_out": str(y), "fraction": fraction}
            for x, y, fraction in samples
        ],
    }


def selector_self_check() -> None:
    """Dust, closest-wins, the tie break, and the through-sample holdout."""
    dust = worst_bps(lambda _dx: 2_000, [(1, 1_000)])
    if dust != 0:
        raise AssertionError(dust)
    over = worst_bps(lambda _dx: 2_001, [(1, 1_000)])
    if over != 10_010:
        raise AssertionError(over)

    product = {
        "shape": "constant_product",
        "reserve0": "1000",
        "reserve1": "1000",
        "fee_pips_used": 0,
        "token0": "a",
        "token1": "b",
    }
    y_small = product_out(1000, 1000, 100, 0, 1_000_000)
    y_large = product_out(1000, 1000, 400, 0, 1_000_000)
    if y_small is None or y_large is None:
        raise AssertionError("product")
    tied = choose(
        product,
        _direction([(100, y_small, "0.1"), (400, y_large, "1")], "a", "b"),
        [(100, y_small), (400, y_large)],
    )
    if tied != (0, "product"):
        raise AssertionError(tied)

    # Endpoints sit on an origin hyperbola. The reserves do not.
    # Amounts are far above the dust gap, so a wrong reserve cannot tie.
    bow = hyperbola_out(100_000, 500_000, 400_000, 800_000, 200_000)
    if bow is None:
        raise AssertionError("bow")
    wrong = {
        "shape": "constant_product",
        "reserve0": "100000",
        "reserve1": "100000",
        "fee_pips_used": 0,
        "token0": "a",
        "token1": "b",
    }
    closer = choose(
        wrong,
        _direction(
            [(100_000, 500_000, "0.1"), (200_000, bow, "0.5"), (400_000, 800_000, "1")],
            "a",
            "b",
        ),
        [(100_000, 500_000), (200_000, bow), (400_000, 800_000)],
    )
    if closer is None or closer[1] != "hyperbola" or closer[0] > 10:
        raise AssertionError(closer)

    # Collinear book, not an origin hyperbola. Holdout points sit on the line.
    # Scaled past the dust gap so a different curve cannot tie on absolute error.
    line = [
        (100_000, 1_000_000, "0.1"),
        (200_000, 1_100_000, "0.25"),
        (400_000, 1_300_000, "0.5"),
        (800_000, 1_700_000, "0.8"),
        (1_000_000, 1_900_000, "1"),
    ]
    blank = {"shape": "curve", "coins": [], "crypto": False}
    line_rows = [(x, y) for x, y, _fraction in line]
    kept = choose(blank, _direction(line, "a", "b"), line_rows)
    if kept is None or kept[0] > 10 or kept[1] not in ("chord", "cubic"):
        raise AssertionError(kept)
    train = [(x, y) for x, y, fraction in line if fraction not in HOLD_FRACTIONS]
    hold = [(x, y) for x, y, fraction in line if fraction in HOLD_FRACTIONS]
    refit = chord_quote(train)
    if refit is None or worst_bps(refit, hold) > 10:
        raise AssertionError(None if refit is None else worst_bps(refit, hold))

    # The held-out quote is nowhere near the knots. No through-sample fit survives.
    spiked = _direction(
        [(100, 100, "0.1"), (200, 100_000, "0.25"), (400, 500, "0.5"), (900, 900, "1")],
        "a",
        "b",
    )
    spiked_rows = [(100, 100), (200, 100_000), (400, 500), (900, 900)]
    rejected = choose(blank, spiked, spiked_rows)
    if rejected is not None:
        raise AssertionError(rejected)

    # The input balance is 1.5 times the stored balance. That sits outside
    # the near-1 window and inside one half to double.
    stored = 10**22
    amp = 100
    ppm_true = 15000
    true_xp = [stored * ppm_true // 10000, stored]

    def true_out(dx: int) -> int | None:
        paid = dx * ppm_true // 10000
        return stable_swap_out(true_xp, amp, 0, 1, paid, 0, FEE_1E10, False, 0)

    wide_samples = []
    for fraction, dx in (
        ("0.1", stored // 50),
        ("0.25", stored // 10),
        ("0.5", stored // 3),
        ("0.8", stored // 2),
        ("1", stored * 4 // 5),
    ):
        quoted = true_out(dx)
        if quoted is None or quoted <= 0:
            raise AssertionError((fraction, quoted))
        wide_samples.append((dx, quoted, fraction))
    wide_state = {
        "shape": "curve",
        "crypto": False,
        "amp": str(amp),
        "fee": "0",
        "coins": [
            {"token": "a", "balance": str(stored), "rate": "0"},
            {"token": "b", "balance": str(stored), "rate": "0"},
        ],
    }
    wide_rows = [(x, y) for x, y, _fraction in wide_samples]
    wide_dir = _direction(wide_samples, "a", "b")
    wide_got = stable_scale_candidate(wide_state, 0, 1, wide_dir, wide_rows)
    if wide_got is None or wide_got[0] > 10:
        raise AssertionError(wide_got)
    chosen_wide = choose(wide_state, wide_dir, wide_rows)
    if chosen_wide is None or chosen_wide[0] > wide_got[0]:
        raise AssertionError((chosen_wide, wide_got[0]))
    if chosen_wide[0] == wide_got[0] and chosen_wide[1] != "stable":
        raise AssertionError(chosen_wide)

    def bal_out(dx: int) -> int | None:
        paid = dx * ppm_true // 10000
        return stable_swap_out(true_xp, amp, 0, 1, paid, 0, WAD, True, 0)

    bal_samples = []
    for fraction, dx in (
        ("0.1", stored // 50),
        ("0.25", stored // 10),
        ("0.5", stored // 3),
        ("0.8", stored // 2),
        ("1", stored * 4 // 5),
    ):
        quoted = bal_out(dx)
        if quoted is None or quoted <= 0:
            raise AssertionError((fraction, quoted))
        bal_samples.append((dx, quoted, fraction))
    bal_state = {
        "shape": "balancer",
        "stable": True,
        "amp": "1000",
        "amp_precision": "10",
        "fee": "0",
        "balances": [str(stored), str(stored)],
        "weights": [],
        "tokens": ["a", "b"],
    }
    bal_rows = [(x, y) for x, y, _fraction in bal_samples]
    bal_dir = _direction(bal_samples, "a", "b")
    bal_got = balancer_scale_candidate(bal_state, 0, 1, bal_dir, bal_rows)
    if bal_got is None or bal_got[0] > 10:
        raise AssertionError(bal_got)

    # The flat quote is 0.4% high at every size. An output scale near 1 corrects it.
    out_stored = 10**22
    out_xp = [out_stored, out_stored]

    def raw_out(dx: int) -> int | None:
        return stable_swap_out(out_xp, 100, 0, 1, dx, 0, FEE_1E10, False, 0)

    out_samples = []
    for fraction, dx in (
        ("0.1", out_stored // 50),
        ("0.25", out_stored // 10),
        ("0.5", out_stored // 3),
        ("0.8", out_stored // 2),
        ("1", out_stored * 4 // 5),
    ):
        quoted = raw_out(dx)
        if quoted is None or quoted <= 0:
            raise AssertionError((fraction, quoted))
        out_samples.append((dx, quoted * 9960 // 10000, fraction))
    out_state = {
        "shape": "curve",
        "crypto": False,
        "amp": "100",
        "fee": "0",
        "coins": [
            {"token": "a", "balance": str(out_stored), "rate": "0"},
            {"token": "b", "balance": str(out_stored), "rate": "0"},
        ],
    }
    out_rows = [(x, y) for x, y, _fraction in out_samples]
    out_dir = _direction(out_samples, "a", "b")
    bare = worst_bps(raw_out, out_rows)
    if bare is None or bare <= 10:
        raise AssertionError(bare)
    out_got = stable_output_candidate(out_state, 0, 1, out_dir, out_rows)
    if out_got is None or out_got[0] > 10:
        raise AssertionError(out_got)

    # The structural quote is the input. A constant leftover of 5000 sits on
    # every knot, including the held-out fractions, and the gap exceeds dust.
    def identity(amount: int) -> int:
        return amount

    level = [
        (100_000, 105_000, "0.1"),
        (250_000, 255_000, "0.25"),
        (500_000, 505_000, "0.5"),
        (800_000, 805_000, "0.8"),
        (1_000_000, 1_005_000, "1"),
    ]
    level_rows = [(x, y) for x, y, _fraction in level]
    lifted = base_residual_candidate(identity, _direction(level, "a", "b"), level_rows)
    if lifted is None or lifted[0] > 10:
        raise AssertionError(lifted)

    # The extra output exists only on a held-out fraction. Training knots
    # have no leftover, so the correction must not be fit through that spike.
    spiked_level = [
        (100_000, 100_000, "0.1"),
        (250_000, 350_000, "0.25"),
        (500_000, 500_000, "0.5"),
        (800_000, 800_000, "0.8"),
        (1_000_000, 1_000_000, "1"),
    ]
    spiked_rows = [(x, y) for x, y, _fraction in spiked_level]
    if base_residual_candidate(identity, _direction(spiked_level, "a", "b"), spiked_rows) is not None:
        raise AssertionError("holdout spike survived")

    # Two held-out fractions and one training knot do not make a cubic.
    thin = [(100_000, 105_000, "0.1"), (250_000, 255_000, "0.25"), (800_000, 805_000, "0.8")]
    thin_rows = [(x, y) for x, y, _fraction in thin]
    if base_residual_candidate(identity, _direction(thin, "a", "b"), thin_rows) is not None:
        raise AssertionError("thin train survived")

    # The hyperbola leftover misses the held-out fractions by 12 basis points.
    # A ratio near 1, chosen by leave-one-out on the other knots, brings them in.
    scaled_book = [
        (115031368, 40565, "0.0001"),
        (1150313686, 405369, "0.001"),
        (11503136860, 4028173, "0.01"),
        (57515684301, 19559573, "0.05"),
        (115031368603, 37341258, "0.1"),
        (287578421508, 82120432, "0.25"),
        (575156843017, 136742416, "0.5"),
        (920250948828, 182192054, "0.8"),
        (1092798001734, 199658026, "0.95"),
        (1150313686035, 204896279, "1"),
    ]
    scaled_rows = [(x, y) for x, y, _fraction in scaled_book]
    scaled_dir = _direction(scaled_book, "a", "b")
    scaled_train, _scaled_hold = _split_holdout(scaled_dir)
    bare_residual = residual_quote(scaled_train)
    bare_score = None if bare_residual is None else worst_bps(bare_residual, scaled_rows)
    if bare_score is None or bare_score <= 10:
        raise AssertionError(bare_score)
    scaled_got = scaled_residual_candidate(scaled_dir, scaled_rows)
    if scaled_got is None or scaled_got[0] > 10:
        raise AssertionError(scaled_got)
    if scaled_residual_candidate(_direction(spiked_level, "a", "b"), spiked_rows) is not None:
        raise AssertionError("scaled holdout spike survived")
    if scaled_residual_candidate(_direction(thin, "a", "b"), thin_rows) is not None:
        raise AssertionError("scaled thin train survived")

    # Clamped leftover tangents miss by 12 basis points. Flat tangents stay
    # within 10. The third number is the structural quote at that input.
    flat_book = [
        (14548, 2395240484, 2461420875, "0.0001"),
        (145488, 10856634268, 11070063847, "0.001"),
        (1454880, 66069602810, 67749161460, "0.01"),
        (7274403, 211903794191, 215625141636, "0.05"),
        (14548807, 297997313258, 301688177096, "0.1"),
        (36372019, 395260737247, 397871903127, "0.25"),
        (72744039, 443764316235, 445406024721, "0.5"),
        (116390462, 465195596129, 466323721194, "0.8"),
        (138213674, 471188786545, 472160474742, "0.95"),
        (145488078, 472811276491, 473741935483, "1"),
    ]
    flat_table = {x: pred for x, _y, pred, _fraction in flat_book}

    def ladder_base(amount: int, table: dict[int, int] = flat_table) -> int | None:
        return table.get(amount)

    flat_samples = [(x, y, fraction) for x, y, _pred, fraction in flat_book]
    flat_rows = [(x, y) for x, y, _fraction in flat_samples]
    flat_dir = _direction(flat_samples, "a", "b")
    flat_train, _flat_hold = _split_holdout(flat_dir)
    clamped = added_residual(ladder_base, flat_train, 1)
    clamped_score = None if clamped is None else worst_bps(clamped, flat_rows)
    if clamped_score is None or clamped_score <= 10:
        raise AssertionError(clamped_score)
    flat_got = flat_residual_candidate(ladder_base, flat_dir, flat_rows)
    if flat_got is None or flat_got[0] > 10:
        raise AssertionError(flat_got)
    if flat_residual_candidate(identity, _direction(spiked_level, "a", "b"), spiked_rows) is not None:
        raise AssertionError("flat holdout spike survived")

    # The third coin is a small share of the pool. Scaling one traded coin
    # stays outside 10 basis points. Scaling two coins, one of them not
    # traded, comes inside. The same ratios must reject a held-out spike.
    joint_balances = [2546456916, 2316863024, 3983216]
    joint_samples = [
        (617833, 611134, "0.0001"),
        (6178334, 6111275, "0.001"),
        (61783341, 61105796, "0.01"),
        (308916709, 305368078, "0.05"),
        (617833418, 610278299, "0.1"),
        (1544583547, 1518777006, "0.25"),
        (3089167094, 2299616136, "0.5"),
        (4942667351, 2312289490, "0.8"),
        (5869417479, 2313538623, "0.95"),
        (6178334189, 2313808815, "1"),
    ]
    joint_state = {
        "shape": "curve",
        "crypto": False,
        "amp": "2000",
        "fee": "4000000",
        "coins": [
            {"token": "a", "balance": str(joint_balances[0]), "rate": "0"},
            {"token": "b", "balance": str(joint_balances[1]), "rate": "0"},
            {"token": "c", "balance": str(joint_balances[2]), "rate": "0"},
        ],
    }
    joint_rows = [(x, y) for x, y, _fraction in joint_samples]
    joint_dir = _direction(joint_samples, "a", "b")
    stored_quote = stable_candidate(joint_state, 0, 1, joint_rows)
    if stored_quote is None or stored_quote[0] <= 10:
        raise AssertionError(stored_quote)
    one_coin = stable_scale_candidate(joint_state, 0, 1, joint_dir, joint_rows)
    if one_coin is not None and one_coin[0] <= 10:
        raise AssertionError(one_coin)
    joint_got = stable_joint_candidate(joint_state, 0, 1, joint_dir, joint_rows)
    if joint_got is None or joint_got[0] > 10:
        raise AssertionError(joint_got)
    joint_choice = choose(joint_state, joint_dir, joint_rows)
    if joint_choice is None or joint_choice[0] > 10 or joint_choice[0] > joint_got[0]:
        raise AssertionError(joint_choice)
    if joint_choice[1] != "stable":
        raise AssertionError(joint_choice)
    spiked_joint = [
        (x, y * 2 if fraction in HOLD_FRACTIONS else y, fraction)
        for x, y, fraction in joint_samples
    ]
    spiked_joint_rows = [(x, y) for x, y, _fraction in spiked_joint]
    if (
        stable_joint_candidate(
            joint_state, 0, 1, _direction(spiked_joint, "a", "b"), spiked_joint_rows
        )
        is not None
    ):
        raise AssertionError("joint holdout spike survived")

    # The opposite trade stops at a shoulder: the first acceptable training
    # score misses the holdout. The lowest training score quotes every label.
    back_samples = [
        (615342, 621588, "0.0001"),
        (6153427, 6215815, "0.001"),
        (61534271, 62151089, "0.01"),
        (307671355, 310598874, "0.05"),
        (615342711, 620784689, "0.1"),
        (1538356779, 1546878243, "0.25"),
        (3076713558, 2523187763, "0.5"),
        (4922741693, 2541394325, "0.8"),
        (5845755761, 2542841442, "0.95"),
        (6153427116, 2543146698, "1"),
    ]
    back_rows = [(x, y) for x, y, _fraction in back_samples]
    back_dir = _direction(back_samples, "b", "a")
    back_stored = stable_candidate(joint_state, 1, 0, back_rows)
    if back_stored is None or back_stored[0] <= 10:
        raise AssertionError(back_stored)
    back_one = stable_scale_candidate(joint_state, 1, 0, back_dir, back_rows)
    if back_one is not None and back_one[0] <= 10:
        raise AssertionError(back_one)
    if stable_joint_candidate(joint_state, 1, 0, back_dir, back_rows) is not None:
        raise AssertionError("shoulder quoted the holdout")
    back_got = stable_joint_best_candidate(joint_state, 1, 0, back_dir, back_rows)
    if back_got is None or back_got[0] > 10:
        raise AssertionError(back_got)
    back_choice = choose(joint_state, back_dir, back_rows)
    if back_choice is None or back_choice[0] > 10 or back_choice[0] > back_got[0]:
        raise AssertionError(back_choice)
    if back_choice[1] != "stable":
        raise AssertionError(back_choice)
    spiked_back = [
        (x, y * 2 if fraction in HOLD_FRACTIONS else y, fraction)
        for x, y, fraction in back_samples
    ]
    spiked_back_rows = [(x, y) for x, y, _fraction in spiked_back]
    if (
        stable_joint_best_candidate(
            joint_state, 1, 0, _direction(spiked_back, "b", "a"), spiked_back_rows
        )
        is not None
    ):
        raise AssertionError("joint best holdout spike survived")

    # Clamped leftover tangents miss a held-out sample by 12 basis points,
    # and the gap is larger than dust. Leave-one-out on the other knots
    # picks a steeper tangent that brings the holdout inside the band.
    alpha_samples = [
        (93, 406, "0.0001"),
        (938, 4087, "0.001"),
        (9385, 40744, "0.01"),
        (46926, 198222, "0.05"),
        (93852, 376915, "0.1"),
        (234630, 813440, "0.25"),
        (469261, 1332487, "0.5"),
        (750818, 1757190, "0.8"),
        (891596, 1918921, "0.95"),
        (938523, 1967274, "1"),
    ]
    alpha_rows = [(x, y) for x, y, _fraction in alpha_samples]
    alpha_dir = _direction(alpha_samples, "a", "b")
    alpha_train, _alpha_hold = _split_holdout(alpha_dir)
    alpha_base = hyperbola_candidate(alpha_rows)
    if alpha_base is None:
        raise AssertionError(alpha_base)
    clamped_alpha = added_residual(alpha_base[1], alpha_train, 1)
    clamped_alpha_score = None if clamped_alpha is None else worst_bps(clamped_alpha, alpha_rows)
    if clamped_alpha_score is None or clamped_alpha_score <= 10:
        raise AssertionError(clamped_alpha_score)
    alpha_got = loo_alpha_candidate(alpha_base[1], alpha_dir, alpha_rows)
    if alpha_got is None or alpha_got[0] > 10:
        raise AssertionError(alpha_got)
    alpha_state = {"shape": "curve", "coins": []}
    alpha_choice = choose(alpha_state, alpha_dir, alpha_rows)
    if alpha_choice is None or alpha_choice[0] > 10 or alpha_choice[0] > alpha_got[0]:
        raise AssertionError(alpha_choice)
    spiked_alpha = [
        (x, y * 2 if fraction in HOLD_FRACTIONS else y, fraction)
        for x, y, fraction in alpha_samples
    ]
    spiked_alpha_rows = [(x, y) for x, y, _fraction in spiked_alpha]
    if (
        loo_alpha_candidate(
            hyperbola_candidate(spiked_alpha_rows)[1],
            _direction(spiked_alpha, "a", "b"),
            spiked_alpha_rows,
        )
        is not None
    ):
        raise AssertionError("tangent holdout spike survived")

    # The output rises and then sits on a cap. A cubic fillet from the
    # opening line quotes every label. Doubling the held-out samples removes it.
    fillet_samples = [
        (5375423, 5485986, "0.0001"),
        (53754234, 54856464, "0.001"),
        (537542342, 548227631, "0.01"),
        (2687711711, 2729262949, "0.05"),
        (5375423422, 4345001472, "0.1"),
        (13438558556, 4377017501, "0.25"),
        (26877117112, 4378770599, "0.5"),
        (43003387380, 4379090767, "0.8"),
        (51066522513, 4379149123, "0.95"),
        (53754234225, 4379162930, "1"),
    ]
    fillet_rows = [(x, y) for x, y, _fraction in fillet_samples]
    fillet_dir = _direction(fillet_samples, "a", "b")
    fillet_got = fillet_cap_candidate(fillet_dir, fillet_rows)
    if fillet_got is None or fillet_got[0] > 10:
        raise AssertionError(fillet_got)
    fillet_choice = choose({"shape": "curve", "coins": []}, fillet_dir, fillet_rows)
    if fillet_choice is None or fillet_choice[0] > 10 or fillet_choice[0] > fillet_got[0]:
        raise AssertionError(fillet_choice)
    if fillet_choice[1] != "cap":
        raise AssertionError(fillet_choice)
    spiked_fillet = [
        (x, y * 2 if fraction in HOLD_FRACTIONS else y, fraction)
        for x, y, fraction in fillet_samples
    ]
    if (
        fillet_cap_candidate(_direction(spiked_fillet, "a", "b"), [(x, y) for x, y, _f in spiked_fillet])
        is not None
    ):
        raise AssertionError("fillet holdout spike survived")

    # A fixed sharpness grid quotes this flattening curve. The local
    # refinement of the same family does not, so the grid has to be scored
    # on its own. A held-out spike removes it.
    grid_samples = [
        (3022185, 21069261, "0.0001"),
        (30221852, 210691862, "0.001"),
        (302218524, 2106841153, "0.01"),
        (1511092620, 10532244219, "0.05"),
        (3022185241, 21058084913, "0.1"),
        (7555463103, 52525740806, "0.25"),
        (15110926206, 79237047434, "0.5"),
        (24177481929, 79474008911, "0.8"),
        (28710759791, 79498583385, "0.95"),
        (30221852412, 79504017100, "1"),
    ]
    grid_rows = [(x, y) for x, y, _fraction in grid_samples]
    grid_dir = _direction(grid_samples, "a", "b")
    grid_got = logistic_cap_candidate(grid_dir, grid_rows)
    if grid_got is None or grid_got[0] > 10:
        raise AssertionError(grid_got)
    if logistic_refine_candidate(grid_dir, grid_rows) is not None:
        raise AssertionError("refinement quoted the grid series")
    grid_choice = choose({"shape": "curve", "coins": []}, grid_dir, grid_rows)
    if grid_choice is None or grid_choice[0] > 10 or grid_choice[0] > grid_got[0]:
        raise AssertionError(grid_choice)
    if grid_choice[1] != "cap":
        raise AssertionError(grid_choice)
    spiked_grid = [
        (x, y * 2 if fraction in HOLD_FRACTIONS else y, fraction)
        for x, y, fraction in grid_samples
    ]
    if (
        logistic_cap_candidate(_direction(spiked_grid, "a", "b"), [(x, y) for x, y, _f in spiked_grid])
        is not None
    ):
        raise AssertionError("logistic grid holdout spike survived")

    # The sharpness grid misses the holdout here. Refining the knee quotes
    # every label. A held-out spike removes that refinement.
    refine_samples = [
        (411826208851860009610, 440581, "0.0001"),
        (4118262088518600096103, 4405808, "0.001"),
        (41182620885186000961034, 44057742, "0.01"),
        (205913104425930004805172, 220280812, "0.05"),
        (411826208851860009610344, 440539860, "0.1"),
        (1029565522129650024025860, 1101129923, "0.25"),
        (2059131044259300048051720, 2200163593, "0.5"),
        (3294609670814880076882752, 3013664017, "0.8"),
        (3912348984092670091298268, 3018012608, "0.95"),
        (4118262088518600096103440, 3018543490, "1"),
    ]
    refine_rows = [(x, y) for x, y, _fraction in refine_samples]
    refine_dir = _direction(refine_samples, "a", "b")
    if logistic_cap_candidate(refine_dir, refine_rows) is not None:
        raise AssertionError("grid quoted the refined series")
    refine_got = logistic_refine_candidate(refine_dir, refine_rows)
    if refine_got is None or refine_got[0] > 10:
        raise AssertionError(refine_got)
    refine_choice = choose({"shape": "curve", "coins": []}, refine_dir, refine_rows)
    if refine_choice is None or refine_choice[0] > 10 or refine_choice[0] > refine_got[0]:
        raise AssertionError(refine_choice)
    if refine_choice[1] != "cap":
        raise AssertionError(refine_choice)
    spiked_refine = [
        (x, y * 2 if fraction in HOLD_FRACTIONS else y, fraction)
        for x, y, fraction in refine_samples
    ]
    if (
        logistic_refine_candidate(
            _direction(spiked_refine, "a", "b"), [(x, y) for x, y, _f in spiked_refine]
        )
        is not None
    ):
        raise AssertionError("logistic refine holdout spike survived")

    # The plain logistic sits a few basis points outside the band. A wave
    # on the same grid, fit without fractions 0.25 and 0.8, quotes every
    # label. Doubling those held-out samples removes it. The fillet, the
    # sharpness grid, and the knee refinement do not quote these series.
    wave_series = (
        [
            (4667, 1224633, "0.0001"),
            (46672, 12246297, "0.001"),
            (466720, 122458856, "0.01"),
            (2333602, 612196439, "0.05"),
            (4667204, 1224112113, "0.1"),
            (11668011, 3057097607, "0.25"),
            (23336022, 6059820178, "0.5"),
            (37337636, 7083955298, "0.8"),
            (44338443, 7096893380, "0.95"),
            (46672045, 7099144840, "1"),
        ],
        [
            (4667, 1088171, "0.0001"),
            (46672, 10881697, "0.001"),
            (466720, 108814837, "0.01"),
            (2333602, 544025227, "0.05"),
            (4667204, 1087920138, "0.1"),
            (11668011, 2718601257, "0.25"),
            (23336022, 5429021430, "0.5"),
            (37337636, 8392769757, "0.8"),
            (44338443, 8604957057, "0.95"),
            (46672045, 8616365875, "1"),
        ],
    )
    for wave_samples in wave_series:
        wave_rows = [(x, y) for x, y, _fraction in wave_samples]
        wave_dir = _direction(wave_samples, "a", "b")
        if fillet_cap_candidate(wave_dir, wave_rows) is not None:
            raise AssertionError("fillet quoted the wave series")
        if logistic_cap_candidate(wave_dir, wave_rows) is not None:
            raise AssertionError("grid quoted the wave series")
        if logistic_refine_candidate(wave_dir, wave_rows) is not None:
            raise AssertionError("refinement quoted the wave series")
        wave_got = logistic_wave_candidate(wave_dir, wave_rows)
        if wave_got is None or wave_got[0] > 10:
            raise AssertionError(wave_got)
        wave_choice = choose({"shape": "curve", "coins": []}, wave_dir, wave_rows)
        if wave_choice is None or wave_choice[0] > 10 or wave_choice[0] > wave_got[0]:
            raise AssertionError(wave_choice)
        if wave_choice[1] != "cap":
            raise AssertionError(wave_choice)
        spiked_wave = [
            (x, y * 2 if fraction in HOLD_FRACTIONS else y, fraction)
            for x, y, fraction in wave_samples
        ]
        if (
            logistic_wave_candidate(
                _direction(spiked_wave, "a", "b"),
                [(x, y) for x, y, _fraction in spiked_wave],
            )
            is not None
        ):
            raise AssertionError("wave holdout spike survived")

    # The stored fee and balances miss by more than 10 basis points.
    # Refitting the fee and a small balance scale on the other rows
    # quotes the held-out sizes. Doubling those sizes must be rejected.
    refine_cases = [
        (
            1,
            0,
            ("147974849398", "1008378630008940969171"),
            [
                (925273707933325931, 10068003, "0.0001"),
                (9252737079333259310, 99980743, "0.001"),
                (92527370793332593108, 935384506, "0.01"),
                (462636853966662965544, 3668188883, "0.05"),
                (925273707933325931089, 5864773975, "0.1"),
                (2313184269833314827722, 9649007359, "0.25"),
                (4626368539666629655445, 13426138976, "0.5"),
                (7402189663466607448712, 16970020761, "0.8"),
                (8790100225366596345345, 18602700198, "0.95"),
                (9252737079333259310890, 19135522827, "1"),
            ],
        ),
        (
            0,
            1,
            ("9285165", "14825833172516094238"),
            [
                (928516, 110402526507932229, "0.0001"),
                (9285165, 664982939163483950, "0.001"),
                (92851650, 1986343000224994734, "0.01"),
                (464258250, 5705768274552803321, "0.05"),
                (928516500, 10244720388441022256, "0.1"),
                (2321291250, 14812074783128551103, "0.25"),
                (4642582500, 14818781153909248236, "0.5"),
                (7428132000, 14819525040808283310, "0.8"),
                (8820906750, 14819644291707933287, "0.95"),
                (9285165000, 14819671654549768915, "1"),
            ],
        ),
    ]
    for coin_in, coin_out, balances, refine_samples in refine_cases:
        refine_state = {
            "shape": "curve",
            "crypto": False,
            "amp": "200",
            "fee": "4000000",
            "coins": [
                {"token": "a", "balance": balances[0], "rate": "0"},
                {"token": "b", "balance": balances[1], "rate": "0"},
            ],
        }
        refine_rows = [(x, y) for x, y, _fraction in refine_samples]
        refine_dir = _direction(refine_samples, "ab"[coin_in], "ab"[coin_out])
        stored_stable = stable_candidate(refine_state, coin_in, coin_out, refine_rows)
        if stored_stable is None or stored_stable[0] <= 10 or stored_stable[0] > 400:
            raise AssertionError(stored_stable)
        refine_got = stable_refine_candidate(refine_state, coin_in, coin_out, refine_dir, refine_rows)
        if refine_got is None or refine_got[0] > 10:
            raise AssertionError(refine_got)
        refine_choice = choose(refine_state, refine_dir, refine_rows)
        if refine_choice is None or refine_choice[0] > 10 or refine_choice[0] > refine_got[0]:
            raise AssertionError(refine_choice)
        if refine_choice[1] != "stable":
            raise AssertionError(refine_choice)
        spiked_refine = [
            (x, y * 2 if fraction in HOLD_FRACTIONS else y, fraction)
            for x, y, fraction in refine_samples
        ]
        if (
            stable_refine_candidate(
                refine_state,
                coin_in,
                coin_out,
                _direction(spiked_refine, "ab"[coin_in], "ab"[coin_out]),
                [(x, y) for x, y, _fraction in spiked_refine],
            )
            is not None
        ):
            raise AssertionError("fee refine holdout spike survived")

    # The nearer knee misses these two series. The wider knee quotes them.
    # Doubling the held-out sizes must be rejected.
    wide_series = [
        [
            (3022185241214, 18, "0.0001"),
            (30221852412148, 187, "0.001"),
            (302218524121487, 1870, "0.01"),
            (1511092620607439, 9350, "0.05"),
            (3022185241214879, 18698, "0.1"),
            (7555463103037197, 46690, "0.25"),
            (15110926206074395, 82198, "0.5"),
            (24177481929719033, 82766, "0.8"),
            (28710759791541351, 82799, "0.95"),
            (30221852412148791, 82806, "1"),
        ],
        [
            (4667204582094, 1245, "0.0001"),
            (46672045820941, 12454, "0.001"),
            (466720458209411, 124545, "0.01"),
            (2333602291047059, 622629, "0.05"),
            (4667204582094118, 1244976, "0.1"),
            (11668011455235296, 3109251, "0.25"),
            (23336022910470592, 6165343, "0.5"),
            (37337636656752947, 7239830, "0.8"),
            (44338443529894125, 7253306, "0.95"),
            (46672045820941184, 7255638, "1"),
        ],
    ]
    for wide_samples in wide_series:
        wide_rows = [(x, y) for x, y, _fraction in wide_samples]
        wide_dir = _direction(wide_samples, "a", "b")
        wide_got = logistic_wide_candidate(wide_dir, wide_rows)
        if wide_got is None or wide_got[0] > 10:
            raise AssertionError(wide_got)
        wide_choice = choose({"shape": "curve", "coins": []}, wide_dir, wide_rows)
        if wide_choice is None or wide_choice[0] > 10 or wide_choice[0] > wide_got[0]:
            raise AssertionError(wide_choice)
        if wide_choice[1] != "cap":
            raise AssertionError(wide_choice)
        spiked_wide = [
            (x, y * 2 if fraction in HOLD_FRACTIONS else y, fraction)
            for x, y, fraction in wide_samples
        ]
        if (
            logistic_wide_candidate(
                _direction(spiked_wide, "a", "b"),
                [(x, y) for x, y, _fraction in spiked_wide],
            )
            is not None
        ):
            raise AssertionError("wide knee holdout spike survived")

    # Stored amplification is unread, or it is the small factor rather than
    # the invariant's amplification. The reserves pick the alignment.
    # Doubling the held-out sizes must be rejected.
    consistent_pools = [
        {
            "gamma": "126562100000000",
            "amp": "0",
            "d": "12815659946462930322364730",
            "mid_fee": "207000",
            "out_fee": "69314000",
            "fee_gamma": "4920000000000",
            "balances": (
                "4285099268118",
                "5613714639",
                "1914246883653147602242",
            ),
            "scales": (
                "75737331428183937831170",
                "2235286570743132532000",
                "0",
            ),
            "token_in": "c",
            "token_out": "a",
            "samples": [
                (191424688365314760, 425648398, "0.0001"),
                (1914246883653147602, 4256127463, "0.001"),
                (19142468836531476022, 42429340539, "0.01"),
                (95712344182657380112, 205026346100, "0.05"),
                (191424688365314760224, 390878874549, "0.1"),
                (478561720913286900560, 857784758655, "0.25"),
                (957123441826573801121, 1427014660772, "0.5"),
                (1531397506922518081793, 1900545379336, "0.8"),
                (1818534539470490222129, 2082496851463, "0.95"),
                (1914246883653147602242, 2137063828523, "1"),
            ],
        },
        {
            "gamma": "69999999999999",
            "amp": "3645",
            "d": "289349234090331792140547",
            "mid_fee": "4000000",
            "out_fee": "40000000",
            "fee_gamma": "10000000000000000",
            "balances": (
                "91751712394",
                "125226144",
                "42599448406198332507",
            ),
            "scales": (
                "78767292027298630679712",
                "2324095769479075828124",
                "0",
            ),
            "token_in": "b",
            "token_out": "c",
            "samples": [
                (12522, 4247424573662904, "0.0001"),
                (125226, 42457482330770066, "0.001"),
                (1252261, 422682754539822034, "0.01"),
                (6261307, 2059617153289795134, "0.05"),
                (12522614, 3946195433388600664, "0.1"),
                (31306536, 8664432804945539603, "0.25"),
                (62613072, 14386343500120694926, "0.5"),
                (100180915, 19128341414405320511, "0.8"),
                (118964836, 20946575943919077096, "0.95"),
                (125226144, 21491455947841976087, "1"),
            ],
        },
    ]
    for pool in consistent_pools:
        coins = []
        for token, balance, scale in zip("abc", pool["balances"], pool["scales"]):
            coins.append({"token": token, "balance": balance, "price_scale": scale, "rate": "0"})
        state = {
            "shape": "curve",
            "crypto": True,
            "gamma": pool["gamma"],
            "amp": pool["amp"],
            "d": pool["d"],
            "mid_fee": pool["mid_fee"],
            "out_fee": pool["out_fee"],
            "fee_gamma": pool["fee_gamma"],
            "coins": coins,
        }
        direction = _direction(pool["samples"], pool["token_in"], pool["token_out"])
        sample_rows = [(x, y) for x, y, _fraction in pool["samples"]]
        coin_in = index_of(["a", "b", "c"], pool["token_in"])
        coin_out = index_of(["a", "b", "c"], pool["token_out"])
        if coin_in is None or coin_out is None:
            raise AssertionError("consistent index")
        got = crypto3_consistent_candidate(state, coin_in, coin_out, direction, sample_rows)
        if got is None or got[0] > 2:
            raise AssertionError(got)
        choice = choose(state, direction, sample_rows)
        if choice is None or choice[1] != "three-coin" or choice[0] > got[0]:
            raise AssertionError(choice)
        spiked = [
            (x, y * 2 if fraction in HOLD_FRACTIONS else y, fraction)
            for x, y, fraction in pool["samples"]
        ]
        if (
            crypto3_consistent_candidate(
                state,
                coin_in,
                coin_out,
                _direction(spiked, pool["token_in"], pool["token_out"]),
                [(x, y) for x, y, _fraction in spiked],
            )
            is not None
        ):
            raise AssertionError("consistent holdout spike survived")

    # One precision for every coin misses these. Each coin's alignment
    # is chosen on the training rows. Doubling the held-out sizes must
    # be rejected.
    mixed_pools = [
        {
            "amp": "100",
            "fee": "4000000",
            "token_in": "d",
            "token_out": "a",
            "balances": (
                "6616494140643702778",
                "226374747",
                "721",
                "1550859921615324669071",
            ),
            "samples": [
                (155085992161532466, 2021942806401156, "0.0001"),
                (1550859921615324669, 20176503191581999, "0.001"),
                (15508599216153246690, 197562081339725637, "0.01"),
                (77542996080766233453, 903343924658862851, "0.05"),
                (155085992161532466907, 1629583266247721677, "0.1"),
                (387714980403831167267, 3126129796109520355, "0.25"),
                (775429960807662334535, 4448793926771016987, "0.5"),
                (1240687937292259735256, 5233033205196985311, "0.8"),
                (1473316925534558435617, 5473178570286745061, "0.95"),
                (1550859921615324669071, 5539336923065416677, "1"),
            ],
        },
        {
            "amp": "500",
            "fee": "3000000",
            "token_in": "d",
            "token_out": "c",
            "balances": (
                "333055825",
                "332496894",
                "184585815059",
                "334947017487739244032",
            ),
            "samples": [
                (306540978878428895, 70409589, "0.0001"),
                (3065409788784288955, 699751212, "0.001"),
                (30654097887842889553, 6593472787, "0.01"),
                (153270489439214447766, 26387745588, "0.05"),
                (306540978878428895533, 42566087216, "0.1"),
                (766352447196072238832, 68612592162, "0.25"),
                (1532704894392144477665, 87977291934, "0.5"),
                (2452327831027431164264, 99626097806, "0.8"),
                (2912139299345074507563, 103529306006, "0.95"),
                (3065409788784288955330, 104658453324, "1"),
            ],
        },
    ]
    names = ["a", "b", "c", "d"]
    for pool in mixed_pools:
        coins = [
            {"token": token, "balance": balance, "rate": "0"}
            for token, balance in zip(names, pool["balances"])
        ]
        state = {
            "shape": "curve",
            "crypto": False,
            "amp": pool["amp"],
            "fee": pool["fee"],
            "coins": coins,
        }
        direction = _direction(pool["samples"], pool["token_in"], pool["token_out"])
        sample_rows = [(x, y) for x, y, _fraction in pool["samples"]]
        coin_in = index_of(names, pool["token_in"])
        coin_out = index_of(names, pool["token_out"])
        if coin_in is None or coin_out is None:
            raise AssertionError("mixed index")
        got = stable_mixed_candidate(state, coin_in, coin_out, direction, sample_rows)
        if got is None or got[0] > 0:
            raise AssertionError(got)
        choice = choose(state, direction, sample_rows)
        if choice is None or choice[1] != "stable" or choice[0] > got[0]:
            raise AssertionError(choice)
        spiked = [
            (x, y * 2 if fraction in HOLD_FRACTIONS else y, fraction)
            for x, y, fraction in pool["samples"]
        ]
        if (
            stable_mixed_candidate(
                state,
                coin_in,
                coin_out,
                _direction(spiked, pool["token_in"], pool["token_out"]),
                [(x, y) for x, y, _fraction in spiked],
            )
            is not None
        ):
            raise AssertionError("mixed precision holdout spike survived")

    # The wave's training minimum misses this series. The leave-one-out
    # tangent on its leftover quotes it. Doubling the held-out sizes
    # must be rejected.
    wave_loo_samples = [
        (1255412165039985654, 434150601494383576, "0.0001"),
        (12554121650399856548, 4341393668540135027, "0.001"),
        (125541216503998565482, 43402511033146923132, "0.01"),
        (627706082519992827411, 216735387493943511373, "0.05"),
        (1255412165039985654822, 432645993685433256752, "0.1"),
        (3138530412599964137055, 1071407515238329484054, "0.25"),
        (6277060825199928274110, 1969321888656347844695, "0.5"),
        (10043297320319885238576, 2183065786340123384542, "0.8"),
        (11926415567879863720809, 2198779625485002206952, "0.95"),
        (12554121650399856548221, 2201970551579885219215, "1"),
    ]
    wave_loo_rows = [(x, y) for x, y, _fraction in wave_loo_samples]
    wave_loo_dir = _direction(wave_loo_samples, "a", "b")
    wave_loo_got = wave_loo_candidate(wave_loo_dir, wave_loo_rows)
    if wave_loo_got is None or wave_loo_got[0] > 4:
        raise AssertionError(wave_loo_got)
    wave_loo_choice = choose({"shape": "curve", "coins": []}, wave_loo_dir, wave_loo_rows)
    if (
        wave_loo_choice is None
        or wave_loo_choice[1] != "cap"
        or wave_loo_choice[0] > wave_loo_got[0]
    ):
        raise AssertionError(wave_loo_choice)
    spiked_wave_loo = [
        (x, y * 2 if fraction in HOLD_FRACTIONS else y, fraction)
        for x, y, fraction in wave_loo_samples
    ]
    if (
        wave_loo_candidate(
            _direction(spiked_wave_loo, "a", "b"),
            [(x, y) for x, y, _fraction in spiked_wave_loo],
        )
        is not None
    ):
        raise AssertionError("wave leftover holdout spike survived")


def main(argv: list[str]) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("path", nargs="?", help="labeled quote jsonl")
    parser.add_argument("--self-check", action="store_true")
    args = parser.parse_args(argv)
    self_check()
    selector_self_check()
    if args.self_check and args.path is None:
        print("self-check ok")
        return 0
    if args.path is None:
        parser.error("a jsonl path is required")
    stats, shapes = load(args.path)
    render(stats, shapes)
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
