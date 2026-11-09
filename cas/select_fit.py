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
"""

from __future__ import annotations

import argparse
import json
import sys
from collections import Counter, defaultdict
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

from pool_quote import (
    DUST,
    FEE_1E10,
    PRECISIONS,
    WAD,
    bin_out,
    concentrated_out,
    crypto2_out,
    crypto3_out,
    crypto_scale,
    flat_pair_out,
    flat_scale,
    hyperbola_out,
    product_out,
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
}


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
    if shape == "constant_product":
        consider(found, "product", product_candidate(state, direction, rows))
    elif shape == "concentrated":
        consider(found, "ladder", ladder_candidate(state, direction, rows))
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
                        consider(found, "stable", stable_candidate(state, i, j, rows))
                    elif len(coins) == 2:
                        gamma_fit = crypto2_candidate(state, i, j, rows)
                        consider(found, "two-coin", gamma_fit)
                        if gamma_fit is None or gamma_fit[0] > 10:
                            consider(found, "flat-pair", flat_pair_candidate(state, i, j, rows))
                    elif len(coins) == 3:
                        consider(found, "three-coin", crypto3_candidate(state, i, j, rows))
    elif shape == "balancer":
        tokens = state.get("tokens")
        if isinstance(tokens, list) and all(isinstance(token, str) for token in tokens):
            typed = [token for token in tokens if isinstance(token, str)]
            i = index_of(typed, direction.get("token_in"))
            j = index_of(typed, direction.get("token_out"))
            if i is not None and j is not None and i != j:
                if state.get("stable"):
                    consider(found, "balancer-stable", balancer_stable_candidate(state, i, j, rows))
                else:
                    consider(found, "weighted", weighted_candidate(state, i, j, rows))
    elif shape == "metric":
        consider(found, "bins", bin_candidate(state, direction, rows))
    consider(found, "hyperbola", hyperbola_candidate(rows))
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
    stats, shapes = load(args.path)
    render(stats, shapes)
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
