# Fitting a labeled pool direction

A direction is fit when every positive `chain_out` is within 10 basis points of the quote, after a gap of at most 1000 raw units. `choose` in `cas/select_fit.py` tries every formula that applies to the pool, and a few curves built from the labels, and keeps the closest. On a tie the lower rank wins, which puts the pool's own formula ahead of a curve drawn through the labels.

Quotes are the functions in `cas/pool_quote.py`. The identities they rest on are proved in `rocq/` and witnessed in `cas/`. The claim index is [`crosswalk.md`](crosswalk.md). `cas/eval_fits.py` scores the origin hyperbola and the knot chain. `choose` is the selector.

Amounts are integers parsed from decimal strings. Scores are `int` and `fractions.Fraction`. The logistic cap uses `decimal.Decimal` at precision 40.

## Corpus

The file is JSONL. Line 1 is a header (`record` = `header`). Each later line is one pool (`record` = `pool`). Group by `state.shape`: `constant_product`, `concentrated`, `curve`, `balancer`, `metric`.

A sample stores `amount_in`, `chain_out`, and `fraction` as decimal strings. The label is `chain_out`. `local_out` is the snapshot quote stored beside it.

`labels_of` keeps samples with positive input and positive `chain_out`, sorted by input. Fewer than two positive labels leaves the direction unlabeled. Knot builders dedup by input and keep the later output (`_knot_pairs`). `labels_of` keeps every positive sample.

The census below is `cas/select_fit.py` on the dump dated 2026-11-08 18:10:54, 76,445,335 bytes. The script takes that path as an argument. `main` runs `pool_quote.self_check` and `selector_self_check` before scoring. `python3 cas/select_fit.py --self-check` prints `self-check ok`.

## Score

`worst_bps` in `cas/pool_quote.py`:

- A gap of at most `DUST` (1000) is skipped. A gap of 1000 on a label of 1000 scores 0. A gap of 1001 on that label scores 10010.
- Any larger gap contributes `gap * 10000 // label`. The score is the maximum. An empty gap list scores 0.
- A `None` or negative prediction is no quote.

`worst_bps` of 10 is a relative error in `[0.0010, 0.0011)`. `worst_bps` of 11 is `[0.0011, 0.0012)` and is outside the bar. The bar is `worst_bps <= 10` on every labeled sample. `worst_bps` scores a quote whether or not it falls as the input grows, so a structural quote can be the kept name on labels that fall. Those directions stay outside the bar. The cap searches and the fee refinement use `_worst_rel`, the exact worst `Fraction(gap, label)` on the same dust rule, and that quantity is `None` when a prediction is missing, negative, or smaller than the prediction at the previous sample. Equal floored scores can sit on a plateau while the exact error still moves, so those searches minimize the exact value.

`rocq/fit/` proves properties of an increasing concave quote. `Minorant.v` shows that once a secant rises, no single increasing concave curve sits under every label and above the others. `choose` keeps the smallest basis-point score, including a quote that bows above the chord between two labels.

## Selection

`consider` records `(score, RANK[name], name)`. `choose` returns the minimum. Lower score wins, then lower rank. Every cap is named `cap`, so two caps with the same score compare equal and the one considered first is kept.

| Name | Rank | When |
|---|---|---|
| `product` | 0 | `constant_product` |
| `ladder` | 1 | `concentrated` |
| `stable` | 2 | `curve`, gamma unset |
| `two-coin` | 3 | `curve`, gamma, two coins |
| `flat-pair` | 4 | same pool, when `two-coin` is missing or above 10 |
| `three-coin` | 5 | `curve`, gamma, three coins |
| `weighted` | 6 | `balancer` with weights |
| `balancer-stable` | 7 | `balancer`, stable |
| `bins` | 8 | `metric` |
| `hyperbola` | 9 | every shape |
| `chord` | 10 | every shape, after the holdout gate |
| `cubic` | 11 | every shape, after the holdout gate |
| `residual` | 12 | every shape, after the holdout gate, and again in the miss block |
| `cap` | 13 | miss block |

Gamma means `state.crypto` is true or `state.gamma` parses as a positive integer.

The structural quote, the endpoint hyperbola, and the three through-sample curves are scored on every labeled direction. The miss block runs when every one of those scores is above 10. A candidate that returns `None` is skipped. `_accept_cap` returns `None` above 10 basis points, so a cap whose training minimum is 17 basis points stays out of the comparison. The kept score is the best candidate that returned.

`best_over` searches decimal alignments. `PRECISIONS` is `(1, 10**10, 10**12, 10**16)`. It tries each uniform precision. It walks the full product of per-coin choices when that product is at most 64. Three coins is 64 and is fully searched. Four coins is 256, so the uniform walk is the whole of `best_over`, and `stable_mixed_candidate` covers products in `(64, 256]`. Five coins stay on the uniform precisions.

## Holdout

`HOLD_FRACTIONS` is `{"0.25", "0.8"}`. `_split_holdout` puts those samples aside and trains on the other positive samples.

A curve through its knots is exact there. It is kept when the refit on the training knots scores at most 10 on the held-out samples, and at most 10 on every positive label. The score that enters `choose` is the all-label score. A parameter is chosen on the training rows, by leave-one-out on the training knots, or by a label-free reserve identity. The holdout is the gate after that choice.

A leftover cubic needs two training knots. Leave-one-out needs three.

## Quotes

| Quote | Function | Proof |
|---|---|---|
| Constant product | `product_out` | `rocq/curve/ConstantProduct.v` |
| Weighted power | `weighted_out` | `rocq/curve/WeightedPool.v` |
| Stable invariant, flat or off-peg fee | `stable_d`, `stable_y`, `dynamic_fee`, `stable_swap_out` | `rocq/curve/StableSwap.v` |
| Cubic pool invariant `a^3 b + a b^3` | `cubic_inv` in the proof | `rocq/curve/CubicStable.v` |
| Concentrated tick and price walk | `sqrt_at_tick`, `concentrated_out` | `rocq/curve/Concentrated.v`, `rocq/curve/MultiTick.v` |
| Origin hyperbola | `hyperbola_out` | `rocq/fit/Hyperbola.v` |
| Chord through knots | `chord_quote` | `rocq/fit/Piecewise.v` |
| Monotone cubic through samples | `cubic_quote` | the Hermite construction in `cas/pool_quote.py` |
| Two pieces joined on a falling slope | `rocq/fit/Join.v` | `cas/17_join.gp` |
| Steeper slope consumed first | `rocq/fit/Merge.v` | `cas/19_merge.gp` |

`cubic_inv` is the pool invariant. `cubic_quote` is the monotone cubic through quote samples. Route and search proofs describe how quotes compose. The selector is `choose`.

## Constant product

`product_candidate` reads `reserve0`, `reserve1`, and `fee_pips_used`. The fee denominator is `1_000_000`. Input and output follow `token_in` / `token_out` against `token0` / `token1`, case-insensitively.

```
after = amount * (fee_denom - fee) // fee_denom
output = reserve_out * after // (reserve_in + after)
```

Every labeled constant-product direction on this corpus is within 10 basis points. Most keep the product. The rest keep the endpoint hyperbola, which wins when it is strictly closer.

## Concentrated ladder

`ladder_candidate` reads `fee_pips`, `sqrt_price_x96`, `liquidity`, `tick`, and `ticks` as `(tick, liquidity_net)` pairs. `fee_pips` is on a denominator of `1_000_000`. Selling token 0 walks the price down and negates the liquidity net. The walk is `concentrated_out`.

`sqrt_at_tick` builds `1.0001^(tick/2) * 2^96` from `TICK_BITS`. Ticks lie in `[-887272, 887272]`. Square-root prices lie in `[MIN_SQRT, MAX_SQRT]`.

When the stored ladder is outside 10 basis points, the miss block tries a cubic leftover on that ladder (`base_residual_candidate`, `flat_residual_candidate`). The through-sample chord, cubic, and residual are already in the main list.

## Weighted pool and bins

`weighted_candidate` quotes with `weighted_out`. The fee is on a denominator of `WAD` (`10**18`) and is withheld from the input. Equal weights call `product_out`. Unequal weights take an 80-digit floor of the power.

`bin_candidate` quotes the current bin with `bin_out`, from `reference_x64`, `distance_e6`, `position`, the bin `length_e6`, and the scaled reserve of the output token. This dump has 38 unlabeled metric directions.

## Stable quote

A `curve` pool with gamma unset uses the stable invariant. Inside `stable_d` and `stable_y`, `ann = amp * n_coins`. Newton runs 255 steps and accepts a step of at most 1. The fee denominator is `FEE_1E10` (`10**10`). A stored fee above that denominator is read as 0. The fee is taken from the output. A `balancer` stable quote uses the same invariant with the fee withheld from the input and a denominator of `WAD`.

`stable_candidate` builds scaled balances `xp`. A stored `rate` of 0 or `WAD` means the coin's precision is searched. Any other rate is applied as `balance * rate // WAD` and the precision stays 1. Off-peg stays 0 while the flat fee is within 10 basis points. When the flat fee misses, the multiplier runs through `OFFPEG`: `FEE_1E10` times `(2, 5, 10, 20, 50, 100, 200, 500, 1000)`. `dynamic_fee` stays at `fee` while the multiplier is at most the denominator, and rises toward `multiplier / fee_denom * fee` as the two reserves separate. The snapshot stores the fee. The multiplier is this list.

The miss block runs these when the stored stable quote is missing or above 10. Each fitted parameter uses the holdout gate.

### One coin's balance

`stable_scale_candidate` multiplies one traded coin by `ppm / 10000`, and divides the output back by the same factor when that coin is the output. The near window uses `_NEAR_ANCHORS` and `[9000, 11000]`, 18 ternary steps, stop gap 5. The wide window runs when the near window misses the holdout. Its anchors are `_WIDE_ANCHORS` and its interval is `[5000, 20000]`, 22 steps, stop gap 8. An equal wide-window score keeps the left ternary point. Both windows stop at the first training score of at most 10.

`balancer_scale_candidate` is the same window with the balancer fee convention.

### Output scale

`stable_output_candidate` multiplies the flat stable output by `ppm / 10000`. Anchors are `(10000, 9980, 10020, 9960, 10040, 9940, 10060, 9900, 10100)`, then a ternary on `[9000, 11000]` for 16 steps.

### Fee and a small balance scale

`stable_refine_candidate` runs when the stored stable score is at most 400. That gate is in `choose`. `_refine_precs` picks the decimal alignment with the lowest training error at the stored fee, mixed alignments included. Around that alignment, `_coord_search` moves amplification in `[0.9 amp, 1.1 amp]`, each traded balance in `[9000, 11000]` ppm, the output scale in `[9900, 10100]`, and the fee from 0 up to `max(4 * fee, 8_000_000)`. The two fee starts are the stored fee and a quarter of it. Off-peg runs through `(0, *OFFPEG)`. The objective is `_worst_rel`.

The output conversion undoes the output-coin scale and the output precision, then applies the output scale:

```
scaled = dy * 10000 // ppm_j // prec_j
scaled = scaled * out_ppm // 10000
```

A rate on the output coin is applied after that.

### Two balances together

When the pool has at least three coins and the stored score is at most 400, two searches run. Both scale every coin by a ppm, including a coin outside the trade, and try amplifications `amp`, `amp/10`, `10*amp`, and `100, 1000, 10000, 100000` when positive. Pair exponents are `_JOINT_EXPS = (-2, -1, 0, 1, 2)`, so a pair scale is `10**(4+exp)` ppm. A local ternary then refines each coin inside `[center/4, 4*center]`.

`stable_joint_candidate` stops at the first training score of at most 10, then does two refinement rounds of 14 steps. `stable_joint_best_candidate` keeps the lowest training score and refines for 18 steps. Both are scored. The closer holdout-passing quote wins. The first score inside the band and the lowest training score land on different directions, and the ternary comparison is path-dependent.

### Four coins, one alignment each

`stable_mixed_candidate` runs for exactly four coins when the precision-choice product is in `(64, 256]`. It minimizes training `worst_bps`. A tie keeps the tighter scaled reserves (`max(xp) * 1000 // min(xp)`). The search runs to the end, so a training score of 0 is the alignment that is kept. Fee, amplification, and off-peg stay at the stored values, with off-peg 0. Rates match `stable_candidate`. The candidate returns when the training score, the holdout, and the all-label score are all at most 10.

Two pools clear at score 0. One keeps `(1, 10**12, 10**16, 1)` on both directions. The other has stored amplification 500, three labeled directions, and keeps `(10**12, 10**12, 10**12, 1)`. The tiny raw coin is the precision `10**16`. A different amplification-500 pool, four labeled directions and balance ratio `1189870120547`, stays outside the bar. Its training floors are in [`fit-error.md`](fit-error.md).

## Two-coin gamma and the flat root

`crypto2_candidate` requires stored `amp`, `gamma`, and `d`, with `amp <= 10**12` and `gamma <= 10**20`. For each precision pair, `crypto_scale` solves for the scale that puts the balances on the stored `d`. `crypto2_out` quotes. `crypto_y2` is 255 Newton steps.

When that score is missing or above 10, `flat_pair_candidate` solves the flat root (`flat_y`, `flat_scale`, `flat_pair_out`). The flat root carries `A_MULTIPLIER` (10000). At each precision pair the candidate tries `_crypto_fee2` and `_flat_fee` and keeps the closer one.

## Three-coin gamma

`crypto3_candidate` uses the stored amplification when it is at most `10**12`, the stored gamma, the stored `d`, and the stored price scales of coins 0 and 1. `crypto3_out` applies `precs[0]` to coin 0 and `scales[k] // WAD * precs[k+1]` to coins 1 and 2. Coin 2's stored scale is 0. `crypto_y3` solves one coin. The fee is `_crypto_fee3` on the `FEE_1E10` denominator. `best_over` tries one shared precision, so the triple is `(prec, prec, prec)`.

When that quote is missing or above 10, two further candidates run, both named `three-coin`.

`crypto3_fit_candidate` minimizes training error over `_ANN_ANCHORS` and a 24-step ternary inside `[2700, 270_000_000]`, at one shared precision. Gamma and `d` stay stored. The holdout gate follows.

`crypto3_consistent_candidate` chooses the amplification from the reserves. It ranks all 64 precision triples by `max(xp)*1000//min(xp)` and keeps the tightest four. `_search_consistent_ann` minimizes the worst relative miss of `crypto_y3` against each scaled reserve, in parts per trillion, using the anchors plus `stored_amp` times `(1, 27, A_MULTIPLIER, 27*A_MULTIPLIER)` when that value lies inside the bounds. A 28-step ternary follows, then a local polish of `ann/20` on the total absolute gap. A worst relative miss above `1/10**6` is dropped. Gamma stays at the stored value. The holdout gate runs after the amplification is chosen.

On the two pools this clears, the precision is `(10**12, 10**10, 1)` and both directions score 0. One pool's stored amplification word is longer than `10**12`, and the label-free amplification quotes at 0. The other has stored amp 3645. The anchor `3645 * 10000` quotes at 0. The ternary alone stops nearby and quotes at 2. `selector_self_check` locks both pools in `consistent_pools`, with coins `a`, `b`, and `c`.

## Endpoint hyperbola

`hyperbola_candidate` fits `hyperbola_out` through the smallest and largest positive labels:

```
gap = x2 * y1 - x1 * y2
height = y1 * y2 * (x2 - x1)
width = x1 * x2 * (y2 - y1)
output = amount * height // (width + gap * amount)
```

`rocq/fit/Hyperbola.v` names these `hyp_D`, `hyp_N`, `hyp_A`. Under a falling average price and a positive gap the quote is monotone and concave, lies under its asymptote, has falling secants, and inverts as `x = B q / (A - q)`. A third sample lies on it when `hyperbola_third_point` is zero. `choose` keeps the hyperbola when its basis-point score is the best.

## Chord, monotone cubic, and hyperbola leftover

`through_sample_candidates` builds three predictors on the training knots and keeps each one whose holdout and all-label scores are at most 10.

`chord_quote` is the straight segment between neighboring knots. Below the first knot the ray runs from the origin through that knot. At and past the last knot the output is the last knot's output. `rocq/fit/Piecewise.v` proves a concave curve lies on or above its chords, that falling secants make the backward map convex, and that the flat tail is a finite capacity. The chord is the kept quote when the labels are close to collinear.

`cubic_quote` is a cubic Hermite interpolant. Interior tangents are the weighted harmonic mean of the neighboring secants. A sign change of the secants sets the tangent to 0. A tangent steeper than three times the secant is clamped to three times the secant. The value is floored. Below the first knot the origin ray is used. Past the last knot the output is flat.

`residual_quote` adds a Hermite cubic through `label - hyperbola` at every knot, so every knot is hit. The leftover may be negative. `_hermite` is that cubic. Its `alpha` scales the tangents. `cubic_quote` is alpha 1 on nonnegative knots.

## Leftover on a structural quote

These run in the miss block and are named `residual`. Each uses the holdout gate.

`base_residual_candidate` adds `_hermite` at alpha 1 through the leftover of the ladder, the stored stable quote, the flat root, or the balancer stable quote.

`flat_residual_candidate` is the same cubic at alpha 0. Both constructions are scored. The holdout gate decides.

`scaled_residual_candidate` scales the hyperbola leftover by `ppm / 10000`. The ppm minimizes the worst leave-one-out `worst_bps` on the training knots. A tie keeps the ppm closer to 10000. The grid is `10000` and the pairs out to `9900` and `10100` written in the function, then a 12-step ternary on `[9900, 10100]` that stops once the leave-one-out score is at most 10.

`loo_alpha_candidate` scales the leftover tangents of the endpoint hyperbola by one of `_ALPHAS`: `0, 1/8, 1/4, 1/2, 3/4, 1, 5/4, 3/2, 2, 4`. The alpha minimizes the worst left-out training knot. A tie keeps alpha 1.

## Flattening caps

These are named `cap` and run in the miss block. `_accept_cap` keeps a quote whose holdout and all-label scores are at most 10 and whose outputs are nondecreasing on the labeled inputs. The search minimizes `_worst_rel`.

`_flattens` requires at least four training points and at least 70 percent of the final output by the mid-span input (`y_mid * 10 >= end * 7`). The fillet, the fixed logistic grid, and the logistic refinement require it.

`_softens` is the same test at 60 percent (`y_mid * 10 >= end * 6`). Both waves require it.

`slope0` is the maximum of `output / input` on the training rows. `cap0` is the maximum training output. `knee0` is `cap0 / slope0`.

### Fillet

`fillet_cap_candidate` draws the opening line up to `xa`, a cubic blend from `xa` to `xb`, and a flat cap after `xb`. With `hit = cap / slope`, the bounds in ppm are slope `[5000, 16000]`, cap `[9000, 14000]`, `xa` as a fraction of `hit` in `[500, 10000]`, and `xb` in `[10000, 30000]`. The eight starts are the tuples in the function, beginning at `(10000, 10000, 10000, 10000)`. Three rounds of 12 ternary steps. The blend uses the Hermite basis, incoming tangent equal to the opening slope, outgoing tangent 0.

### Logistic grid and refinement

`_logistic_quote` is the integral of a logistic marginal, at precision 40:

```
y = (slope / rate) * (ln(1 + exp(rate * knee)) - ln(1 + exp(-rate * (x - knee))))
```

`_ln1exp` returns the argument itself above 40 and 0 below -40. The result is floored. `_logistic_at` sets `rate = (sharp/10000) * 10 / knee0` and `knee = knee0 * x_ppm / 10000`.

`logistic_cap_candidate` tries sharpness `(8000, 12000, 16000, 24000)` at slope ppm 10000 and knee ppm 10000, then an output scale from 9700 to 10300 in steps of 10.

`logistic_refine_candidate` starts at sharpness `(2000, 5000, 10000, 20000, 40000, 80000)` and refines slope ppm, sharpness, and knee ppm in `((3000, 30000), (500, 200000), (2000, 40000))`, two rounds of 10 steps. Its minimum and the fixed grid's minimum land on different series. Both are scored.

### Waves

`_wave_quote` adds a correction that is zero at both ends of the training span:

```
span = x * (x_last - x)
corr = cap * a_ppm * span // (x_last^2 * 10000)
corr += cap * b_ppm * span * (2x - x_last) // (x_last^3 * 10000)
```

`logistic_wave_candidate` refits slope, knee, and output scale on the sharpness grid, starts `(10000, 10000, 10000)` and `(9900, 10000, 9990)`, bounds `((9000, 11000), (8000, 14000), (9800, 10200))`, 10 steps, one round. It then fits `(a_ppm, b_ppm)` from `(0, 0)` and `(-40, -50)` inside `[-200, 200]`, 14 steps, two rounds.

`logistic_wide_candidate` uses the same sharpness grid and the same wave, with logistic starts `(10000, 10000, 10000)`, `(10000, 4000, 10000)`, and `(10000, 20000, 10000)`, bounds `((7000, 14000), (2000, 100000), (9700, 10300))`, 12 steps, one round, and a wave search of 12 steps and one round. The wider knee and the near knee each quote a series the other misses. One direction that both quote scores 5 on the near knee and 7 on the wide knee, so the minimum keeps the near knee.

The fixed grid, the refinement, the near-knee wave, and the wide-knee wave are four minima. Each quotes a curve the others miss.

## Census

On the 18:10 dump, with dust applied, every shape that has a labeled direction has a formula for each of them. The within-1% count equals the within-0.1% count. The median worst error is 0 basis points.

| Shape | Within 0.1% | Chosen |
|---|---|---|
| `constant_product` | 9623/9623 | product 8593, hyperbola 1030 |
| `concentrated` | 4238/4241 | ladder 3967, hyperbola 227, chord 26, cubic 14, residual 7 |
| `balancer` | 599/602 | weighted 495, chord 63, hyperbola 31, balancer-stable 12, residual 1 |
| `curve` | 2804/2822 | stable 1764, two-coin 261, residual 233, chord 224, hyperbola 174, cubic 76, three-coin 46, flat-pair 37, cap 7 |
| `metric` | 0 labeled | 38 unlabeled |

24 labeled directions remain outside 10 basis points. They are listed in [`fit-error.md`](fit-error.md).
