#!/usr/bin/env python3
"""Score increasing concave fits against labeled quote samples.

The file is JSONL. The first line is a header. Each later line is one
pool. Amounts are decimal strings and stay integers. The label is
chain_out. local_out is a residual, not a target. Rows are grouped by
state.shape.

A direction needs two positive labels. The endpoint hyperbola is safe
when every interior label is at least the prediction and the relative
gap is at most 1/1000. The knot interpolant passes through every label
it is given, so its in-sample error is zero. The holdout drops the
fraction labels 0.25 and 0.8 and measures the chord between the kept
knots.
"""

from __future__ import annotations

import argparse
import json
import sys
from collections import defaultdict
from dataclasses import dataclass
from fractions import Fraction
from typing import Iterable, TextIO

TOL_DEN = 1000
DUST_DY = 1000
HOLDOUT = frozenset({"0.25", "0.8"})


def parse_int(value: object) -> int | None:
    if value is None:
        return None
    if isinstance(value, bool) or isinstance(value, float) or isinstance(value, int):
        raise TypeError("amount must be a decimal string")
    if isinstance(value, str):
        return int(value)
    raise TypeError("amount must be a decimal string")


def bps(numer: int, denom: int) -> int:
    return (numer * 10_000) // denom


def bps_of(value: Fraction) -> int:
    return (value.numerator * 10_000) // value.denominator


def ppm_of(value: Fraction) -> int:
    return (value.numerator * 1_000_000) // value.denominator


def median(values: list[Fraction]) -> Fraction | None:
    if not values:
        return None
    ordered = sorted(values)
    mid = len(ordered) // 2
    if len(ordered) % 2 == 1:
        return ordered[mid]
    return (ordered[mid - 1] + ordered[mid]) / 2


def fmt_rate(numer: int, denom: int) -> str:
    if denom == 0:
        return "0/0"
    return f"{numer}/{denom} ({bps(numer, denom)} bps)"


def percentile(values: list[Fraction], numer: int, denom: int) -> Fraction | None:
    if not values:
        return None
    ordered = sorted(values)
    index = (numer * len(ordered) + denom - 1) // denom - 1
    if index < 0:
        index = 0
    if index >= len(ordered):
        index = len(ordered) - 1
    return ordered[index]


def fmt_frac(value: Fraction | None) -> str:
    if value is None:
        return "n/a"
    return f"{bps_of(value)} bps ({ppm_of(value)} ppm)"


@dataclass(frozen=True)
class Knot:
    x: int
    y: int
    fraction: str | None
    local: int | None = None


@dataclass(frozen=True)
class HypScore:
    defined: bool
    close: bool
    safe: bool
    over: bool
    max_rel: Fraction | None


def fraction_rank(label: str | None) -> Fraction | None:
    if label is None:
        return None
    return Fraction(label)


def prefer(new: Knot, old: Knot) -> bool:
    new_rank = fraction_rank(new.fraction)
    old_rank = fraction_rank(old.fraction)
    if new_rank is None and old_rank is not None:
        return False
    if old_rank is None and new_rank is not None:
        return True
    if new_rank is not None and old_rank is not None and new_rank != old_rank:
        return new_rank > old_rank
    return new.y >= old.y


def dedup(knots: Iterable[Knot]) -> tuple[list[Knot], int]:
    chosen: dict[int, Knot] = {}
    conflicts = 0
    for knot in knots:
        previous = chosen.get(knot.x)
        if previous is None:
            chosen[knot.x] = knot
            continue
        if previous.y != knot.y:
            conflicts += 1
        if prefer(knot, previous):
            chosen[knot.x] = knot
    ordered = [chosen[x] for x in sorted(chosen)]
    return ordered, conflicts


def slopes_fall(knots: list[Knot], dust: int | None) -> bool:
    for i in range(len(knots) - 2):
        dy0 = knots[i + 1].y - knots[i].y
        dy1 = knots[i + 2].y - knots[i + 1].y
        dx0 = knots[i + 1].x - knots[i].x
        dx1 = knots[i + 2].x - knots[i + 1].x
        if dy1 * dx0 <= dy0 * dx1:
            continue
        if dust is not None and (dy0 < dust or dy1 < dust):
            continue
        return False
    return True


def hyperbola(knots: list[Knot]) -> HypScore:
    left = knots[0]
    right = knots[-1]
    span = right.x - left.x
    param_a = left.y * right.y * span
    param_d = right.x * left.y - left.x * right.y
    param_n = left.x * right.x * (right.y - left.y)
    if param_d <= 0:
        return HypScore(False, False, False, False, None)
    if len(knots) < 3:
        return HypScore(True, True, True, False, Fraction(0))
    max_rel = Fraction(0)
    close = True
    safe = True
    over = False
    for knot in knots[1:-1]:
        den = param_n + param_d * knot.x
        if den <= 0:
            return HypScore(False, False, False, False, None)
        num = knot.x * param_a
        actual = knot.y * den
        diff = abs(num - actual)
        rel = Fraction(diff, actual)
        if rel > max_rel:
            max_rel = rel
        if diff * TOL_DEN > actual:
            close = False
            safe = False
        if num > actual:
            over = True
            safe = False
    return HypScore(True, close, safe, over, max_rel)


def greedy_outputs(knots: list[Knot]) -> list[int]:
    xs = [0] + [knot.x for knot in knots]
    ys = [0] + [knot.y for knot in knots]
    outputs = [0, ys[1]]
    for i in range(2, len(xs)):
        dx0 = xs[i - 1] - xs[i - 2]
        dx1 = xs[i] - xs[i - 1]
        prev = outputs[i - 2]
        last = outputs[i - 1]
        limit = last * dx0 + (last - prev) * dx1
        outputs.append(min(ys[i], limit // dx0))
    return outputs[1:]


def binding_average(knots: list[Knot]) -> tuple[int, int]:
    best_x = knots[0].x
    best_y = knots[0].y
    for knot in knots[1:]:
        if knot.y * best_x < best_y * knot.x:
            best_x = knot.x
            best_y = knot.y
    return best_x, best_y


def chord_gap(left: Knot, right: Knot, held: Knot) -> Fraction:
    width = right.x - left.x
    numer = left.y * (right.x - held.x) + right.y * (held.x - left.x)
    chord = Fraction(numer, width)
    return (Fraction(held.y) - chord) / Fraction(held.y)


def holdout_gaps(knots: list[Knot]) -> list[Fraction]:
    kept = [knot for knot in knots if knot.fraction not in HOLDOUT]
    held = [knot for knot in knots if knot.fraction in HOLDOUT]
    gaps: list[Fraction] = []
    for knot in held:
        left = None
        right = None
        for candidate in kept:
            if candidate.x < knot.x:
                left = candidate
            elif candidate.x > knot.x and right is None:
                right = candidate
                break
        if left is None or right is None:
            continue
        gaps.append(chord_gap(left, right, knot))
    return gaps


@dataclass
class ShapeStats:
    directions: int = 0
    strict: int = 0
    dust: int = 0
    hyp_defined: int = 0
    hyp_close: int = 0
    hyp_safe: int = 0
    hyp_over: int = 0
    hyp_over_past_tol: int = 0
    greedy_lowers: int = 0
    hyp_rel: list[Fraction] | None = None
    greedy_ratio: list[Fraction] | None = None
    ray_ratio: list[Fraction] | None = None
    ray_first: list[Fraction] | None = None
    residual: list[Fraction] | None = None
    holdout: list[Fraction] | None = None
    holdout_over: int = 0

    def __post_init__(self) -> None:
        self.hyp_rel = []
        self.greedy_ratio = []
        self.ray_ratio = []
        self.ray_first = []
        self.residual = []
        self.holdout = []


def score_direction(stats: ShapeStats, knots: list[Knot]) -> None:
    stats.directions += 1
    if slopes_fall(knots, None):
        stats.strict += 1
    if slopes_fall(knots, DUST_DY):
        stats.dust += 1
    hyp = hyperbola(knots)
    if hyp.defined:
        stats.hyp_defined += 1
        if hyp.close:
            stats.hyp_close += 1
        if hyp.safe:
            stats.hyp_safe += 1
        if hyp.over:
            stats.hyp_over += 1
            if not hyp.close:
                stats.hyp_over_past_tol += 1
        if hyp.max_rel is not None:
            assert stats.hyp_rel is not None
            stats.hyp_rel.append(hyp.max_rel)
    outputs = greedy_outputs(knots)
    if any(outputs[i] < knots[i].y for i in range(len(knots))):
        stats.greedy_lowers += 1
    assert stats.greedy_ratio is not None
    stats.greedy_ratio.append(Fraction(outputs[-1], knots[-1].y))
    bind_x, bind_y = binding_average(knots)
    assert stats.ray_ratio is not None and stats.ray_first is not None
    stats.ray_ratio.append(
        Fraction(bind_y * knots[-1].x, bind_x * knots[-1].y)
    )
    stats.ray_first.append(Fraction(bind_y * knots[0].x, bind_x * knots[0].y))
    gaps = holdout_gaps(knots)
    assert stats.holdout is not None
    stats.holdout.extend(gaps)
    stats.holdout_over += sum(1 for gap in gaps if gap < 0)


def add_residual(stats: ShapeStats, chain: int, local: int | None) -> None:
    if local is None or chain <= 0:
        return
    assert stats.residual is not None
    stats.residual.append(Fraction(abs(local - chain), chain))


def direction_knots(samples: list[object]) -> tuple[list[Knot], int]:
    raw: list[Knot] = []
    for sample in samples:
        if not isinstance(sample, dict):
            raise TypeError("sample must be an object")
        amount = parse_int(sample.get("amount_in"))
        chain = parse_int(sample.get("chain_out"))
        if amount is None or chain is None or amount <= 0 or chain <= 0:
            continue
        fraction = sample.get("fraction")
        if fraction is not None and not isinstance(fraction, str):
            raise TypeError("fraction must be a string")
        local = parse_int(sample.get("local_out"))
        raw.append(Knot(amount, chain, fraction, local))
    return dedup(raw)


def load(path: str) -> tuple[dict[str, ShapeStats], int, list[str]]:
    stats: dict[str, ShapeStats] = defaultdict(ShapeStats)
    seen: set[str] = set()
    conflicts = 0
    with open(path, encoding="utf-8") as handle:
        for line in handle:
            if not line.strip():
                continue
            obj = json.loads(line)
            if obj.get("record") != "pool":
                continue
            state = obj.get("state")
            if not isinstance(state, dict) or not isinstance(state.get("shape"), str):
                raise TypeError("pool is missing state.shape")
            shape = state["shape"]
            seen.add(shape)
            directions = obj.get("directions")
            if not isinstance(directions, list):
                raise TypeError("pool directions must be a list")
            for direction in directions:
                if not isinstance(direction, dict):
                    raise TypeError("direction must be an object")
                samples = direction.get("samples")
                if not isinstance(samples, list):
                    raise TypeError("samples must be a list")
                knots, extra = direction_knots(samples)
                conflicts += extra
                if len(knots) < 2:
                    continue
                score_direction(stats[shape], knots)
                for knot in knots:
                    add_residual(stats[shape], knot.y, knot.local)
    return stats, conflicts, sorted(seen)


def render_shape(shape: str, stats: ShapeStats, out: TextIO) -> None:
    n = stats.directions
    assert stats.hyp_rel is not None
    assert stats.greedy_ratio is not None
    assert stats.ray_ratio is not None
    assert stats.ray_first is not None
    assert stats.residual is not None
    assert stats.holdout is not None
    print(shape, file=out)
    print(f"  directions: {n}", file=out)
    print(f"  strict concave: {fmt_rate(stats.strict, n)}", file=out)
    print(f"  dust-tolerant concave: {fmt_rate(stats.dust, n)}", file=out)
    print(f"  hyperbola defined: {fmt_rate(stats.hyp_defined, n)}", file=out)
    print(f"  hyperbola within 1/1000: {fmt_rate(stats.hyp_close, n)}", file=out)
    print(f"  hyperbola safe: {fmt_rate(stats.hyp_safe, n)}", file=out)
    print(f"  hyperbola over-quote: {fmt_rate(stats.hyp_over, n)}", file=out)
    print(
        f"  hyperbola over by more than 1/1000: {fmt_rate(stats.hyp_over_past_tol, n)}",
        file=out,
    )
    print(f"  median max relative error: {fmt_frac(median(stats.hyp_rel))}", file=out)
    print(
        f"  p90 max relative error: {fmt_frac(percentile(stats.hyp_rel, 9, 10))}",
        file=out,
    )
    print(f"  greedy lowers a knot: {fmt_rate(stats.greedy_lowers, n)}", file=out)
    print(f"  median greedy terminal / label: {fmt_frac(median(stats.greedy_ratio))}", file=out)
    print(f"  median ray terminal / label: {fmt_frac(median(stats.ray_ratio))}", file=out)
    print(f"  median ray first / label: {fmt_frac(median(stats.ray_first))}", file=out)
    print(
        f"  local residual samples: {len(stats.residual)}"
        f" median |local-chain|/chain: {fmt_frac(median(stats.residual))}",
        file=out,
    )
    print(f"  holdout points: {len(stats.holdout)}", file=out)
    print(f"  median (label-chord)/label: {fmt_frac(median(stats.holdout))}", file=out)
    print(
        f"  p10 (label-chord)/label: {fmt_frac(percentile(stats.holdout, 1, 10))}",
        file=out,
    )
    print(
        f"  p90 (label-chord)/label: {fmt_frac(percentile(stats.holdout, 9, 10))}",
        file=out,
    )
    print(
        f"  chord above label: {fmt_rate(stats.holdout_over, len(stats.holdout))}",
        file=out,
    )


def render(
    stats: dict[str, ShapeStats], conflicts: int, shapes: list[str], out: TextIO
) -> None:
    print("label: chain_out", file=out)
    print("relative tolerance: 1/1000", file=out)
    print(f"dust output move: {DUST_DY}", file=out)
    print("holdout fractions: 0.25 0.8", file=out)
    print("a basis point is 1/10000; a ppm is 1/1000000", file=out)
    print(f"same-amount label conflicts: {conflicts}", file=out)
    for shape in shapes:
        print(file=out)
        render_shape(shape, stats.get(shape, ShapeStats()), out)


def self_check() -> None:
    witness = [
        Knot(1, 15, "1"),
        Knot(2, 18, "0.5"),
        Knot(3, 21, "0.25"),
        Knot(4, 60, "0.8"),
    ]
    if slopes_fall(witness, None):
        raise AssertionError("witness slopes rise")
    if not slopes_fall(witness, DUST_DY):
        raise AssertionError("dust rule ignores the tiny rise")
    outputs = greedy_outputs(witness)
    if outputs != [15, 18, 21, 24]:
        raise AssertionError(outputs)
    bind_x, bind_y = binding_average(witness)
    if (bind_x, bind_y) != (3, 21):
        raise AssertionError((bind_x, bind_y))
    if Fraction(bind_y * 4, bind_x * 60) != Fraction(7, 15):
        raise AssertionError("ray terminal ratio")
    if Fraction(bind_y * 1, bind_x * 15) != Fraction(7, 15):
        raise AssertionError("ray first ratio")
    curve = [Knot(2, 3, "0.1"), Knot(3, 4, "0.5"), Knot(6, 6, "1")]
    exact = hyperbola(curve)
    if not (exact.defined and exact.safe and exact.max_rel == 0):
        raise AssertionError(exact)
    off = [Knot(2, 3, None), Knot(3, 5, None), Knot(6, 6, None)]
    missed = hyperbola(off)
    if missed.safe or missed.over or not missed.defined:
        raise AssertionError(missed)
    over = [Knot(2, 3, None), Knot(3, 3, None), Knot(6, 6, None)]
    high = hyperbola(over)
    if not high.over or high.safe:
        raise AssertionError(high)
    # Left (1, 0), right (6, 16), held input 2. Chord 16/5, gap 17/25.
    gaps = holdout_gaps(
        [Knot(1, 0, "0.1"), Knot(2, 10, "0.25"), Knot(6, 16, "1")]
    )
    if gaps != [Fraction(17, 25)]:
        raise AssertionError(gaps)
    two = hyperbola([Knot(2, 3, None), Knot(6, 6, None)])
    if not (two.defined and two.safe and two.max_rel == 0):
        raise AssertionError(two)


def main(argv: list[str]) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("path", nargs="?", help="labeled quote jsonl")
    parser.add_argument("--self-check", action="store_true")
    args = parser.parse_args(argv)
    self_check()
    if args.self_check and args.path is None:
        print("self-check ok")
        return 0
    if args.path is None:
        parser.error("a jsonl path is required")
    stats, conflicts, shapes = load(args.path)
    render(stats, conflicts, shapes, sys.stdout)
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
