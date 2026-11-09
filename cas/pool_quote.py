#!/usr/bin/env python3
"""Integer quotes for one pool direction.

Amounts stay integers. A quote is the output of one exact input. The
formulas are the pool curves: constant product, the stable invariant
with a flat or off-peg fee, the two-coin gamma invariant, the two-coin
flat invariant, the three-coin gamma invariant, a concentrated tick
walk, a weighted power, and the current bin of a binned book.

Decimal scaling is a small search. Some snapshots store raw token
amounts, and the invariant is written in a shared unit. The search
tries the usual 18-decimal alignments and keeps the one whose outputs
sit closest to the labeled samples.
"""

from __future__ import annotations

import bisect
from decimal import Decimal, ROUND_FLOOR, localcontext
from fractions import Fraction

WAD = 10**18
FEE_1E10 = 10**10
A_MULTIPLIER = 10000
Q96 = 1 << 96
MIN_SQRT = 4295128739
MAX_SQRT = 1461446703485210103287273052203988822378723970342
MAX_TICK = 887272
PRECISIONS = (1, 10**10, 10**12, 10**16)
DUST = 1000

# 1.0001^(2^bit), scaled by 2^128. Bit 0 is the odd-tick seed.
_TICK_HEX = (
    "fffcb933bd6fad37aa2d162d1a594001",
    "fff97272373d413259a46990580e213a",
    "fff2e50f5f656932ef12357cf3c7fdcc",
    "ffe5caca7e10e4e61c3624eaa0941cd0",
    "ffcb9843d60f6159c9db58835c926644",
    "ff973b41fa98c081472e6896dfb254c0",
    "ff2ea16466c96a3843ec78b326b52861",
    "fe5dee046a99a2a811c461f1969c3053",
    "fcbe86c7900a88aedcffc83b479aa3a4",
    "f987a7253ac413176f2b074cf7815e54",
    "f3392b0822b70005940c7a398e4b70f3",
    "e7159475a2c29b7443b29c7fa6e889d9",
    "d097f3bdfd2022b8845ad8f792aa5825",
    "a9f746462d870fdf8a65dc1f90e061e5",
    "70d869a156d2a1b890bb3df62baf32f7",
    "31be135f97d08fd981231505542fcfa6",
    "9aa508b5b7a84e1c677de54f3e99bc9",
    "5d6af8dedb81196699c329225ee604",
    "2216e584f5fa1ea926041bedfe98",
    "48a170391f7dc42444e8fa2",
)
TICK_BITS = tuple(int(text, 16) for text in _TICK_HEX)


def mul_div_up(numer_a: int, numer_b: int, denom: int) -> int | None:
    if denom <= 0:
        return None
    quotient, remainder = divmod(numer_a * numer_b, denom)
    if remainder:
        quotient += 1
    return quotient


def div_up(value: int, denom: int) -> int | None:
    if denom <= 0:
        return None
    quotient, remainder = divmod(value, denom)
    return quotient + 1 if remainder else quotient


def product_out(
    reserve_in: int,
    reserve_out: int,
    amount: int,
    fee: int,
    fee_denom: int,
) -> int | None:
    """Output of a constant-product swap. Fee is withheld from the input."""
    if (
        reserve_in <= 0
        or reserve_out <= 0
        or amount < 0
        or fee < 0
        or fee_denom <= 0
        or fee > fee_denom
    ):
        return None
    after = amount * (fee_denom - fee) // fee_denom
    return reserve_out * after // (reserve_in + after)


def hyperbola_out(x1: int, y1: int, x2: int, y2: int, amount: int) -> int | None:
    """The origin hyperbola through two positive samples, at `amount`."""
    if x1 <= 0 or x2 <= x1 or y1 <= 0 or y2 < y1 or amount < 0:
        return None
    gap = x2 * y1 - x1 * y2
    if gap <= 0:
        return None
    height = y1 * y2 * (x2 - x1)
    width = x1 * x2 * (y2 - y1)
    den = width + gap * amount
    if den <= 0:
        return None
    return amount * height // den


def _knot_pairs(knots: list[tuple[int, int]]) -> list[tuple[int, int]]:
    """Increasing inputs. A repeated input keeps the later output."""
    pairs: dict[int, int] = {}
    for amount, out in knots:
        if amount > 0 and out >= 0:
            pairs[amount] = out
    return sorted(pairs.items())


def chord_quote(knots: list[tuple[int, int]]):
    """Straight segments through the knots. Flat past the last one.

    Below the first knot the segment is the ray from the origin through
    that knot. The quote is an integer.
    """
    pairs = _knot_pairs(knots)
    if len(pairs) < 2:
        return None
    xs = [amount for amount, _out in pairs]
    ys = [out for _amount, out in pairs]

    def predict(amount: int) -> int | None:
        if amount < 0:
            return None
        if amount <= xs[0]:
            return ys[0] * amount // xs[0] if xs[0] else 0
        if amount >= xs[-1]:
            return ys[-1]
        lo = 0
        hi = len(xs) - 1
        while hi - lo > 1:
            mid = (lo + hi) // 2
            if xs[mid] <= amount:
                lo = mid
            else:
                hi = mid
        span = xs[hi] - xs[lo]
        if span <= 0:
            return ys[lo]
        return ys[lo] + (ys[hi] - ys[lo]) * (amount - xs[lo]) // span

    return predict


def cubic_quote(knots: list[tuple[int, int]]):
    """Monotone cubic through the knots.

    Tangents are the weighted harmonic mean of the neighboring secants.
    A tangent steeper than three secants is clamped, which keeps the
    cubic monotone on that interval. The quote is the floored value.
    """
    pairs = _knot_pairs(knots)
    if len(pairs) < 2:
        return None
    xs = [amount for amount, _out in pairs]
    ys = [out for _amount, out in pairs]
    secants: list[Fraction] = []
    for i in range(len(xs) - 1):
        span = xs[i + 1] - xs[i]
        secants.append(Fraction(0) if span == 0 else Fraction(ys[i + 1] - ys[i], span))
    tangents = [Fraction(0)] * len(xs)
    tangents[0] = secants[0]
    tangents[-1] = secants[-1]
    for i in range(1, len(xs) - 1):
        if secants[i - 1] * secants[i] <= 0:
            tangents[i] = Fraction(0)
            continue
        left = Fraction(xs[i + 1] - xs[i])
        right = Fraction(xs[i] - xs[i - 1])
        tangents[i] = (left + right) / (left / secants[i - 1] + right / secants[i])
    three = Fraction(3)
    for i, delta in enumerate(secants):
        if delta == 0:
            tangents[i] = Fraction(0)
            tangents[i + 1] = Fraction(0)
            continue
        if tangents[i] / delta > three:
            tangents[i] = three * delta
        if tangents[i + 1] / delta > three:
            tangents[i + 1] = three * delta

    def predict(amount: int) -> int | None:
        if amount < 0:
            return None
        if amount <= xs[0]:
            return ys[0] * amount // xs[0] if xs[0] else 0
        if amount >= xs[-1]:
            return ys[-1]
        lo = 0
        hi = len(xs) - 1
        while hi - lo > 1:
            mid = (lo + hi) // 2
            if xs[mid] <= amount:
                lo = mid
            else:
                hi = mid
        if amount == xs[lo]:
            return ys[lo]
        span = xs[hi] - xs[lo]
        t = Fraction(amount - xs[lo], span)
        one = Fraction(1)
        h00 = (one + 2 * t) * (one - t) ** 2
        h10 = t * (one - t) ** 2
        h01 = t * t * (3 - 2 * t)
        h11 = t * t * (t - one)
        value = h00 * ys[lo] + h10 * span * tangents[lo] + h01 * ys[hi] + h11 * span * tangents[hi]
        if value <= 0:
            return 0
        return int(value)

    return predict


def _hermite(knots: list[tuple[int, int]], alpha: int | Fraction = 1):
    """Cubic Hermite through knots whose outputs may be negative.

    `alpha` scales the tangents. One keeps the clamped slopes. Zero
    uses a flat tangent at every knot.
    """
    xs = [amount for amount, _out in knots]
    ys = [out for _amount, out in knots]
    count = len(xs)
    if count < 2 or any(xs[i + 1] <= xs[i] for i in range(count - 1)):
        return None
    secants: list[Fraction] = []
    for i in range(count - 1):
        span = xs[i + 1] - xs[i]
        secants.append(Fraction(ys[i + 1] - ys[i], span))
    tangents = [Fraction(0)] * count
    tangents[0] = secants[0]
    tangents[-1] = secants[-1]
    for i in range(1, count - 1):
        if secants[i - 1] * secants[i] <= 0:
            tangents[i] = Fraction(0)
            continue
        left = Fraction(xs[i + 1] - xs[i])
        right = Fraction(xs[i] - xs[i - 1])
        tangents[i] = (left + right) / (left / secants[i - 1] + right / secants[i])
    three = Fraction(3)
    for i, delta in enumerate(secants):
        if delta == 0:
            tangents[i] = Fraction(0)
            tangents[i + 1] = Fraction(0)
            continue
        if tangents[i] / delta > three:
            tangents[i] = three * delta
        if tangents[i + 1] / delta > three:
            tangents[i + 1] = three * delta
    scale = Fraction(alpha)
    tangents = [value * scale for value in tangents]

    def at(amount: int) -> Fraction:
        if amount <= xs[0]:
            return Fraction(ys[0])
        if amount >= xs[-1]:
            return Fraction(ys[-1])
        lo = 0
        hi = count - 1
        while hi - lo > 1:
            mid = (lo + hi) // 2
            if xs[mid] <= amount:
                lo = mid
            else:
                hi = mid
        if amount == xs[lo]:
            return Fraction(ys[lo])
        span = xs[hi] - xs[lo]
        t = Fraction(amount - xs[lo], span)
        one = Fraction(1)
        h00 = (one + 2 * t) * (one - t) ** 2
        h10 = t * (one - t) ** 2
        h01 = t * t * (3 - 2 * t)
        h11 = t * t * (t - one)
        return h00 * ys[lo] + h10 * span * tangents[lo] + h01 * ys[hi] + h11 * span * tangents[hi]

    return at


def residual_quote(knots: list[tuple[int, int]]):
    """Endpoint hyperbola plus a cubic through the leftover at each knot.

    The hyperbola matches the first and last knots. The cubic matches the
    difference between the other knots and that hyperbola, so every knot
    is hit. Outputs of the correction may be negative.
    """
    pairs = _knot_pairs(knots)
    if len(pairs) < 2:
        return None
    x1, y1 = pairs[0]
    x2, y2 = pairs[-1]
    residual: list[tuple[int, int]] = []
    for amount, out in pairs:
        base = hyperbola_out(x1, y1, x2, y2, amount)
        if base is None:
            return None
        residual.append((amount, out - base))
    correction = _hermite(residual)
    if correction is None:
        return None

    def predict(amount: int) -> int | None:
        if amount < 0:
            return None
        base = hyperbola_out(x1, y1, x2, y2, amount)
        if base is None:
            return None
        value = Fraction(base) + correction(amount)
        if value <= 0:
            return 0
        return int(value)

    return predict


def added_residual(base, knots: list[tuple[int, int]], alpha: int | Fraction = 1):
    """`base` plus a cubic through the leftover at each knot.

    The leftover may be negative. Every knot is hit. Fewer than two
    strictly increasing inputs has no cubic. `alpha` scales the
    leftover tangents.
    """
    ordered: list[tuple[int, int]] = []
    for amount, out in sorted(knots):
        if amount <= 0:
            continue
        if ordered and ordered[-1][0] == amount:
            ordered[-1] = (amount, out)
        else:
            ordered.append((amount, out))
    if len(ordered) < 2:
        return None
    residual: list[tuple[int, int]] = []
    for amount, out in ordered:
        pred = base(amount)
        if pred is None:
            return None
        residual.append((amount, out - pred))
    correction = _hermite(residual, alpha)
    if correction is None:
        return None

    def predict(amount: int) -> int | None:
        if amount < 0:
            return None
        pred = base(amount)
        if pred is None:
            return None
        value = Fraction(pred) + correction(amount)
        if value <= 0:
            return 0
        return int(value)

    return predict


def stable_d(xp: list[int], amp: int) -> int | None:
    """Stable invariant. `amp` is the amplification, not the precise stored word."""
    n = len(xp)
    total = sum(xp)
    if n < 2 or amp <= 0 or total <= 0 or any(value <= 0 for value in xp):
        return None
    ann = amp * n
    d = total
    for _ in range(255):
        d_p = d
        for value in xp:
            d_p = d_p * d // (value * n)
        previous = d
        numerator = (ann * total + d_p * n) * d
        denominator = (ann - 1) * d + (n + 1) * d_p
        if denominator <= 0:
            return None
        d = numerator // denominator
        if abs(d - previous) <= 1:
            return d
    return None


def stable_y(i: int, j: int, x: int, xp: list[int], amp: int, d: int) -> int | None:
    """Reserve of coin `j` after coin `i` becomes `x`, at the same invariant."""
    n = len(xp)
    if i == j or i < 0 or j < 0 or i >= n or j >= n or amp <= 0 or d <= 0 or x <= 0:
        return None
    ann = amp * n
    c = d
    s = 0
    for k, balance in enumerate(xp):
        if k == j:
            continue
        x_k = x if k == i else balance
        if x_k <= 0:
            return None
        s += x_k
        c = c * d // (x_k * n)
    c = c * d // (ann * n)
    b = s + d // ann
    y = d
    for _ in range(255):
        previous = y
        den = 2 * y + b - d
        if den <= 0:
            return None
        y = (y * y + c) // den
        if abs(y - previous) <= 1:
            return y
    return None


def dynamic_fee(xpi: int, xpj: int, fee: int, multiplier: int, fee_denom: int) -> int:
    """Fee that rises toward `multiplier / fee_denom` times `fee` as the pool depegs.

    At balance the result is `fee`. `multiplier` is in the same units as
    `fee_denom`. A multiplier at or below `fee_denom` leaves the fee flat.
    """
    if multiplier <= fee_denom or fee <= 0 or xpi < 0 or xpj < 0:
        return fee
    total = xpi + xpj
    if total <= 0:
        return fee
    squared = total * total
    product = (multiplier - fee_denom) * 4 * xpi * xpj
    denom = product // squared + fee_denom
    if denom <= 0:
        return fee
    return multiplier * fee // denom


def stable_swap_out(
    xp: list[int],
    amp: int,
    i: int,
    j: int,
    dx: int,
    fee: int,
    fee_denom: int,
    fee_on_input: bool,
    offpeg: int = 0,
) -> int | None:
    """Stable output in the same units as `xp`.

    The fee is either withheld from the input before the invariant, or
    taken from the output after it. `offpeg` above `fee_denom` raises the
    output fee when the reserves are apart. It has no effect on an input fee.
    """
    if dx < 0 or fee < 0 or fee_denom <= 0 or fee > fee_denom:
        return None
    d = stable_d(xp, amp)
    if d is None:
        return None
    paid = dx
    if fee_on_input and fee:
        paid = dx * (fee_denom - fee) // fee_denom
    y = stable_y(i, j, xp[i] + paid, xp, amp, d)
    if y is None or xp[j] <= y + 1:
        return None
    dy = xp[j] - y - 1
    if not fee_on_input and fee:
        used = fee
        if offpeg > fee_denom:
            used = dynamic_fee(
                (xp[i] + xp[i] + paid) // 2,
                (xp[j] + y) // 2,
                fee,
                offpeg,
                fee_denom,
            )
        taken = dy * used // fee_denom
        if taken >= dy:
            return 0
        dy -= taken
    return dy


def _g1(gamma: int, k0: int) -> int:
    base = gamma + WAD
    if base > k0:
        return base - k0 + 1
    return k0 - base + 1


def crypto_y2(ann: int, gamma: int, x: list[int], d: int, i: int) -> int | None:
    """Two-coin gamma invariant. Solves for coin `i`. The other coin is known."""
    if ann <= 0 or gamma <= 0 or d <= 0 or i not in (0, 1):
        return None
    x_j = x[1 - i]
    if x_j <= 0:
        return None
    y = d * d // (x_j * 4)
    k0_i = WAD * 2 * x_j // d
    limit = max(x_j // 10**14, d // 10**14, 100)
    for _ in range(255):
        if y <= 0:
            return None
        previous = y
        k0 = k0_i * y * 2 // d
        if k0 <= 0:
            return None
        g1 = _g1(gamma, k0)
        if g1 <= 0:
            return None
        mul1 = WAD * d // gamma * g1 // gamma * g1 * A_MULTIPLIER // ann
        mul2 = WAD + (2 * WAD) * k0 // g1
        yfprime = WAD * y + (x_j + y) * mul2 + mul1
        dyfprime = d * mul2
        if yfprime < dyfprime:
            y = previous // 2
            continue
        yfprime -= dyfprime
        fprime = yfprime // y
        if fprime <= 0:
            return None
        y_minus = mul1 // fprime + WAD * (x_j + y) // fprime
        y_plus = (yfprime + WAD * d) // fprime + (mul1 // fprime) * WAD // k0
        y = previous // 2 if y_plus < y_minus else y_plus - y_minus
        if abs(y - previous) < max(limit, y // 10**14):
            return y
    return None


def crypto_scale(
    ann: int, gamma: int, d: int, balance0: int, balance1: int, prec0: int, prec1: int
) -> int | None:
    """Price scale that puts the current balances on the stored invariant.

    Coin 0 is unscaled apart from its decimal alignment. Coin 1 is
    multiplied by the scale. The scale is the one that makes the solved
    coin-1 reserve equal the scaled balance, before any trade.
    """
    y = crypto_y2(ann, gamma, [balance0 * prec0, 0], d, 1)
    den = balance1 * prec1
    if y is None or den <= 0:
        return None
    return y * WAD // den


def flat_y(amp: int, xp: list[int], d: int, i: int) -> int | None:
    """Two-coin flat root. Solves for coin `i`. The other coin is known.

    The amplification is the stored `amp`. The root carries a factor of
    10_000, which the gamma root does not.
    """
    if amp <= 0 or d <= 0 or i not in (0, 1) or len(xp) != 2:
        return None
    other = xp[1 - i]
    if other <= 0:
        return None
    n = 2
    ann = amp * n
    c = d * d // (other * n)
    c = c * d * A_MULTIPLIER // (ann * n)
    b = other + d * A_MULTIPLIER // ann
    y = d
    for _ in range(255):
        previous = y
        den = 2 * y + b - d
        if den <= 0:
            return None
        y = (y * y + c) // den
        if abs(y - previous) <= 1:
            return y
    return None


def flat_scale(
    amp: int, d: int, balance0: int, balance1: int, prec0: int, prec1: int
) -> int | None:
    """Price scale that puts the balances on the flat two-coin invariant."""
    y = flat_y(amp, [balance0 * prec0, 0], d, 1)
    den = balance1 * prec1
    if y is None or den <= 0:
        return None
    return y * WAD // den


def _flat_fee(xp: list[int], mid_fee: int, out_fee: int, fee_gamma: int) -> int:
    total = xp[0] + xp[1]
    if total <= 0 or fee_gamma <= 0:
        return mid_fee
    k = WAD * 4 * xp[0] // total * xp[1] // total
    den = fee_gamma * k // WAD + WAD - k
    if den <= 0:
        return mid_fee
    reduction = fee_gamma * k // den
    return (mid_fee * reduction + out_fee * (WAD - reduction)) // WAD


def flat_pair_out(
    balances: list[int],
    precs: tuple[int, int],
    scale: int,
    amp: int,
    d: int,
    i: int,
    j: int,
    dx: int,
    mid_fee: int,
    out_fee: int,
    fee_gamma: int,
    flat_fee: bool,
) -> int | None:
    """Two-coin swap on the flat root, with the same price scale as the gamma swap."""
    if scale <= 0 or dx < 0 or i not in (0, 1) or j not in (0, 1) or i == j:
        return None
    grown = [balances[0] + (dx if i == 0 else 0), balances[1] + (dx if i == 1 else 0)]
    xp = [grown[0] * precs[0], grown[1] * scale // WAD * precs[1]]
    if xp[0] <= 0 or xp[1] <= 0:
        return None
    y = flat_y(amp, xp, d, j)
    if y is None or xp[j] <= y + 1:
        return None
    dy = xp[j] - y - 1
    xp[j] = y
    if j > 0:
        dy = dy * WAD // scale
    dy //= precs[j]
    fee = _flat_fee(xp, mid_fee, out_fee, fee_gamma) if flat_fee else _crypto_fee2(
        xp, mid_fee, out_fee, fee_gamma
    )
    return dy - fee * dy // FEE_1E10


def _crypto_fee2(xp: list[int], mid_fee: int, out_fee: int, fee_gamma: int) -> int:
    total = xp[0] + xp[1]
    if total <= 0 or fee_gamma <= 0:
        return mid_fee
    k = WAD * 4 * xp[0] // total * xp[1] // total
    den = fee_gamma + WAD - k
    if den <= 0:
        return mid_fee
    reduction = fee_gamma * WAD // den
    return (mid_fee * reduction + out_fee * (WAD - reduction)) // WAD


def crypto2_out(
    balances: list[int],
    precs: tuple[int, int],
    scale: int,
    ann: int,
    gamma: int,
    d: int,
    i: int,
    j: int,
    dx: int,
    mid_fee: int,
    out_fee: int,
    fee_gamma: int,
) -> int | None:
    if scale <= 0 or dx < 0 or i not in (0, 1) or j not in (0, 1) or i == j:
        return None
    grown = [balances[0] + (dx if i == 0 else 0), balances[1] + (dx if i == 1 else 0)]
    xp = [grown[0] * precs[0], grown[1] * scale // WAD * precs[1]]
    if xp[0] <= 0 or xp[1] <= 0:
        return None
    y = crypto_y2(ann, gamma, xp, d, j)
    if y is None or xp[j] <= y + 1:
        return None
    dy = xp[j] - y - 1
    xp[j] = y
    if j > 0:
        dy = dy * WAD // scale
    dy //= precs[j]
    fee = _crypto_fee2(xp, mid_fee, out_fee, fee_gamma)
    return dy - fee * dy // FEE_1E10


def crypto_y3(ann: int, gamma: int, x: list[int], d: int, i: int) -> int | None:
    """Three-coin gamma invariant. Solves for coin `i`."""
    if ann <= 0 or gamma <= 0 or d <= 0 or i not in (0, 1, 2) or len(x) != 3:
        return None
    y = d // 3
    k0_i = WAD
    s_i = 0
    ordered = list(x)
    ordered[i] = 0
    if ordered[0] < ordered[1]:
        ordered[0], ordered[1] = ordered[1], ordered[0]
    if ordered[0] < ordered[2]:
        ordered[0], ordered[2] = ordered[2], ordered[0]
    if ordered[1] < ordered[2]:
        ordered[1], ordered[2] = ordered[2], ordered[1]
    limit = max(ordered[0] // 10**14, d // 10**14, 100)
    for step in range(2, 4):
        known = ordered[3 - step]
        if known <= 0:
            return None
        y = y * d // (known * 3)
        s_i += known
    for val in ordered[:2]:
        k0_i = k0_i * val * 3 // d
    for _ in range(255):
        if y <= 0 or k0_i <= 0:
            return None
        previous = y
        k0 = k0_i * y * 3 // d
        if k0 <= 0:
            return None
        g1 = _g1(gamma, k0)
        if g1 <= 0:
            return None
        mul1 = WAD * d // gamma * g1 // gamma * g1 * A_MULTIPLIER // ann
        mul2 = WAD + (2 * WAD) * k0 // g1
        yfprime = WAD * y + (s_i + y) * mul2 + mul1
        dyfprime = d * mul2
        if yfprime < dyfprime:
            y = previous // 2
            continue
        yfprime -= dyfprime
        fprime = yfprime // y
        if fprime <= 0:
            return None
        y_minus = mul1 // fprime
        y_plus = (yfprime + WAD * d) // fprime + y_minus * WAD // k0
        y_minus += WAD * (s_i + y) // fprime
        y = previous // 2 if y_plus < y_minus else y_plus - y_minus
        if abs(y - previous) < max(limit, y // 10**14):
            return y
    return None


def _crypto_fee3(xp: list[int], mid_fee: int, out_fee: int, fee_gamma: int) -> int:
    total = xp[0] + xp[1] + xp[2]
    if total <= 0:
        return 0
    k = WAD * 3 * xp[0] // total
    k = k * 3 * xp[1] // total
    k = k * 3 * xp[2] // total
    if fee_gamma > 0:
        den = fee_gamma + WAD - k
        if den <= 0:
            return mid_fee
        k = fee_gamma * WAD // den
    return (mid_fee * k + out_fee * (WAD - k)) // WAD


def crypto3_out(
    balances: list[int],
    precs: tuple[int, int, int],
    scales: tuple[int, int],
    ann: int,
    gamma: int,
    d: int,
    i: int,
    j: int,
    dx: int,
    mid_fee: int,
    out_fee: int,
    fee_gamma: int,
) -> int | None:
    """Three-coin gamma swap.

    `scales` multiply coins 1 and 2. Coin 0 is aligned only by `precs[0]`.
    """
    if (
        dx < 0
        or i not in (0, 1, 2)
        or j not in (0, 1, 2)
        or i == j
        or scales[0] <= 0
        or scales[1] <= 0
    ):
        return None
    grown = [balances[k] + (dx if k == i else 0) for k in range(3)]
    xp = [
        grown[0] * precs[0],
        grown[1] * scales[0] // WAD * precs[1],
        grown[2] * scales[1] // WAD * precs[2],
    ]
    if any(value <= 0 for value in xp):
        return None
    y = crypto_y3(ann, gamma, xp, d, j)
    if y is None or xp[j] <= y + 1:
        return None
    dy = xp[j] - y - 1
    xp[j] = y
    if j > 0:
        dy = dy * WAD // scales[j - 1]
    dy //= precs[j]
    fee = _crypto_fee3(xp, mid_fee, out_fee, fee_gamma)
    return dy - fee * dy // FEE_1E10


def weighted_out(
    balance_in: int,
    balance_out: int,
    weight_in: int,
    weight_out: int,
    amount: int,
    fee: int,
) -> int | None:
    """Weighted-pool output. Fee is withheld from the input.

    Equal weights are constant product. Unequal weights use an 80-digit
    power and the result is floored back to an integer.
    """
    if weight_in <= 0 or weight_out <= 0 or fee < 0 or fee > WAD:
        return None
    if weight_in == weight_out:
        return product_out(balance_in, balance_out, amount, fee, WAD)
    if balance_in <= 0 or balance_out <= 0 or amount < 0:
        return None
    after = amount * (WAD - fee) // WAD
    with localcontext() as ctx:
        ctx.prec = 80
        ctx.rounding = ROUND_FLOOR
        base = Decimal(balance_in) / Decimal(balance_in + after)
        kept = base ** (Decimal(weight_in) / Decimal(weight_out))
        out = Decimal(balance_out) * (Decimal(1) - kept)
        if out < 0:
            return None
        return int(out.to_integral_value(rounding=ROUND_FLOOR))


def sqrt_at_tick(tick: int) -> int | None:
    """Square root of the 1.0001^tick price, scaled by 2^96."""
    abs_tick = abs(tick)
    if abs_tick > MAX_TICK:
        return None
    ratio = (1 << 128) if abs_tick & 1 == 0 else TICK_BITS[0]
    for bit in range(1, 20):
        if abs_tick & (1 << bit):
            ratio = (ratio * TICK_BITS[bit]) >> 128
    if tick > 0:
        ratio = ((1 << 256) - 1) // ratio
    rounded = ratio >> 32
    if ratio & ((1 << 32) - 1):
        rounded += 1
    return rounded


def _ordered(left: int, right: int) -> tuple[int, int]:
    if left < right:
        return left, right
    return right, left


def _amount0_delta(sqrt_a: int, sqrt_b: int, liquidity: int, round_up: bool) -> int | None:
    lo, hi = _ordered(sqrt_a, sqrt_b)
    if lo <= 0:
        return None
    numerator1 = liquidity << 96
    numerator2 = hi - lo
    if round_up:
        inner = mul_div_up(numerator1, numerator2, hi)
        if inner is None:
            return None
        return div_up(inner, lo)
    return (numerator1 * numerator2 // hi) // lo


def _amount1_delta(sqrt_a: int, sqrt_b: int, liquidity: int, round_up: bool) -> int | None:
    _lo, hi = _ordered(sqrt_a, sqrt_b)
    diff = hi - _lo
    if round_up:
        return mul_div_up(liquidity, diff, Q96)
    return liquidity * diff // Q96


def _next_sqrt_from_amount0(sqrt: int, liquidity: int, amount: int) -> int | None:
    if amount == 0:
        return sqrt
    numerator1 = liquidity << 96
    denom = numerator1 + amount * sqrt
    return mul_div_up(numerator1, sqrt, denom)


def _next_sqrt_from_amount1(sqrt: int, liquidity: int, amount: int) -> int | None:
    if amount == 0:
        return sqrt
    if liquidity <= 0:
        return None
    return sqrt + amount * Q96 // liquidity


def _apply_liquidity(liquidity: int, delta: int) -> int | None:
    if delta < 0:
        if liquidity < -delta:
            return None
        return liquidity + delta
    return liquidity + delta


def concentrated_out(
    sqrt_price: int,
    liquidity: int,
    tick: int,
    fee_pips: int,
    ticks: list[tuple[int, int]],
    zero_for_one: bool,
    amount: int,
) -> int | None:
    """Walk initialized ticks. `ticks` are (tick, liquidity_net).

    Liquidity net is applied when the price crosses that tick. Selling
    token 0 moves the price down and negates the net.
    """
    if sqrt_price <= 0 or fee_pips < 0 or fee_pips > 1_000_000 or amount < 0:
        return None
    ordered = sorted(ticks)
    keys = [item[0] for item in ordered]
    nets = {item[0]: item[1] for item in ordered}

    def next_tick(current: int, include: bool) -> int | None:
        if zero_for_one:
            index = bisect.bisect_right(keys, current if include else current - 1) - 1
            if index < 0:
                return None
            return keys[index]
        index = bisect.bisect_right(keys, current)
        if index >= len(keys):
            return None
        return keys[index]

    sqrt = sqrt_price
    liq = liquidity
    include = zero_for_one
    remaining = amount
    amount_out = 0
    for _ in range(len(ordered) + 2):
        if remaining <= 0:
            break
        boundary = next_tick(tick, include)
        include = False
        if boundary is None:
            target = MIN_SQRT if zero_for_one else MAX_SQRT
        else:
            target = sqrt_at_tick(boundary)
            if target is None:
                return None
        on_tick = boundary is not None and target == sqrt
        if not on_tick and (
            (zero_for_one and target >= sqrt) or (not zero_for_one and target <= sqrt)
        ):
            break
        if on_tick:
            assert boundary is not None
            net = -nets[boundary] if zero_for_one else nets[boundary]
            updated = _apply_liquidity(liq, net)
            if updated is None:
                return None
            liq = updated
            tick = boundary
            continue
        if liq == 0:
            if boundary is None:
                break
            net = -nets[boundary] if zero_for_one else nets[boundary]
            updated = _apply_liquidity(liq, net)
            if updated is None:
                return None
            liq = updated
            sqrt = target
            tick = boundary
            continue
        if zero_for_one:
            in_to = _amount0_delta(target, sqrt, liq, True)
            out_to = _amount1_delta(target, sqrt, liq, False)
        else:
            in_to = _amount1_delta(sqrt, target, liq, True)
            out_to = _amount0_delta(sqrt, target, liq, False)
        if in_to is None or out_to is None:
            return None
        less_fee = remaining * (1_000_000 - fee_pips) // 1_000_000
        reached = False
        if less_fee >= in_to:
            step_fee = 0 if fee_pips == 0 else mul_div_up(in_to, fee_pips, 1_000_000 - fee_pips)
            if step_fee is not None and in_to + step_fee <= remaining:
                step_in, step_fee_paid, step_out, sqrt_next, reached = (
                    in_to,
                    step_fee,
                    out_to,
                    target,
                    True,
                )
            else:
                reached = False
                step_in = less_fee
                step_fee_paid = remaining - less_fee
                sqrt_next = (
                    _next_sqrt_from_amount0(sqrt, liq, less_fee)
                    if zero_for_one
                    else _next_sqrt_from_amount1(sqrt, liq, less_fee)
                )
                if sqrt_next is None:
                    return None
                step_out = (
                    _amount1_delta(sqrt_next, sqrt, liq, False)
                    if zero_for_one
                    else _amount0_delta(sqrt, sqrt_next, liq, False)
                )
        else:
            step_in = less_fee
            step_fee_paid = remaining - less_fee
            sqrt_next = (
                _next_sqrt_from_amount0(sqrt, liq, less_fee)
                if zero_for_one
                else _next_sqrt_from_amount1(sqrt, liq, less_fee)
            )
            if sqrt_next is None:
                return None
            step_out = (
                _amount1_delta(sqrt_next, sqrt, liq, False)
                if zero_for_one
                else _amount0_delta(sqrt, sqrt_next, liq, False)
            )
        if step_out is None or step_in + step_fee_paid > remaining:
            return None
        remaining -= step_in + step_fee_paid
        amount_out += step_out
        sqrt = sqrt_next
        if boundary is None or not reached:
            break
        net = -nets[boundary] if zero_for_one else nets[boundary]
        updated = _apply_liquidity(liq, net)
        if updated is None:
            return None
        liq = updated
        tick = boundary
    return amount_out


def bin_out(
    reference_x64: int,
    distance_e6: int,
    length_e6: int,
    position: int,
    amount: int,
    selling_token0: bool,
    scaled_out: int,
    scale_out: int,
) -> int | None:
    """Output at the current bin's marginal price, capped by that bin."""
    if reference_x64 <= 0 or amount < 0:
        return None
    million = 1_000_000
    if distance_e6 >= 0:
        lower = reference_x64 * (million + distance_e6) // million
    else:
        distance = -distance_e6
        if distance >= million:
            return None
        lower = reference_x64 * (million - distance) // million
    upper_distance = distance_e6 + length_e6
    if upper_distance >= 0:
        upper = reference_x64 * (million + upper_distance) // million
    else:
        distance = -upper_distance
        if distance >= million:
            return None
        upper = reference_x64 * (million - distance) // million
    if upper < lower:
        return None
    span = upper - lower
    max_pos = (1 << 104) - 1
    if span == 0 or position <= 0:
        price = lower
    else:
        price = lower + span * position // max_pos
    if selling_token0:
        out = amount * price // (1 << 64)
    elif price <= 0:
        return None
    else:
        out = amount * (1 << 64) // price
    if scale_out > 0 and scaled_out > 0:
        available = scaled_out // scale_out
        if out > available:
            return available
    return out


def worst_bps(predict, rows: list[tuple[int, int]]) -> int | None:
    """Largest relative error in basis points, ignoring dust disagreements.

    A difference of at most `DUST` raw units is not an error. That keeps a
    one-unit Newton remainder from failing a tiny trade.
    """
    scores: list[int] = []
    for amount, label in rows:
        if label <= 0:
            return None
        pred = predict(amount)
        if pred is None or pred < 0:
            return None
        gap = abs(pred - label)
        if gap <= DUST:
            continue
        scores.append(gap * 10_000 // label)
    if not scores:
        return 0
    return max(scores)


def self_check() -> None:
    out = product_out(1_000, 1_000, 1_000, 3_000, 1_000_000)
    if out != 499:
        raise AssertionError(out)
    if sqrt_at_tick(0) != Q96:
        raise AssertionError(sqrt_at_tick(0))
    tick_one = sqrt_at_tick(1)
    if tick_one is None:
        raise AssertionError("tick 1")
    with localcontext() as ctx:
        ctx.prec = 80
        target = int((Decimal(10001) / Decimal(10000)).sqrt() * Decimal(Q96))
    if abs(tick_one - target) > 1:
        raise AssertionError((tick_one, target))
    balanced = [10**18, 10**18]
    d = stable_d(balanced, 100)
    if d is None or abs(d - 2 * 10**18) > 2:
        raise AssertionError(d)
    # Two samples on y = 12 x / (6 + x): (2, 3) and (6, 6). At x = 3, y = 4.
    if hyperbola_out(2, 3, 6, 6, 3) != 4:
        raise AssertionError(hyperbola_out(2, 3, 6, 6, 3))
    line = chord_quote([(100, 1100), (400, 1400)])
    if line is None or line(200) != 1200 or line(100) != 1100 or line(400) != 1400:
        raise AssertionError(None if line is None else (line(200), line(100), line(400)))
    curve = cubic_quote([(100, 1100), (400, 1400), (800, 1500)])
    if curve is None or curve(100) != 1100 or curve(400) != 1400 or curve(800) != 1500:
        raise AssertionError(None if curve is None else (curve(100), curve(400), curve(800)))
    # Hyperbola through (2, 3) and (6, 6) is 4 at x = 3. The residual puts it back on 5.
    repaired = residual_quote([(2, 3), (3, 5), (6, 6)])
    if repaired is None or repaired(2) != 3 or repaired(3) != 5 or repaired(6) != 6:
        raise AssertionError(None if repaired is None else (repaired(2), repaired(3), repaired(6)))
    lifted = added_residual(lambda amount: amount, [(100, 600), (400, 900)])
    if lifted is None or lifted(100) != 600 or lifted(200) != 700 or lifted(400) != 900:
        raise AssertionError(None if lifted is None else (lifted(100), lifted(200), lifted(400)))
    ann = 400000
    gamma = 145000000000000
    d_crypto = 863257940499748221795
    balances = [535404253762953867722, 17320665696279630959]
    scale = crypto_scale(ann, gamma, d_crypto, balances[0], balances[1], 1, 1)
    if scale is None:
        raise AssertionError("scale")
    pred = crypto2_out(
        balances,
        (1, 1),
        scale,
        ann,
        gamma,
        d_crypto,
        0,
        1,
        53540425376295386,
        26000000,
        45000000,
        230000000000000,
    )
    label = 1738837333048969
    if pred is None or abs(pred - label) > 100:
        raise AssertionError(pred)
    flat_root = flat_y(
        600000,
        [412253191892625532828380, 471799111780361957599989],
        884018281329555456735930,
        1,
    )
    if flat_root != 471798109549896825012548:
        raise AssertionError(flat_root)
    if dynamic_fee(1, 1, 10, 500, 100) != 10:
        raise AssertionError(dynamic_fee(1, 1, 10, 500, 100))
    if dynamic_fee(1, 100, 10, 500, 100) != 43:
        raise AssertionError(dynamic_fee(1, 100, 10, 500, 100))


if __name__ == "__main__":
    self_check()
    print("self-check ok")
