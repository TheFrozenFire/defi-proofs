# Fitting a labeled pool direction

A direction is fit when every positive `chain_out` label is within 10 basis points of the quote, after ignoring a gap of at most 1000 raw units. The fitter tries every formula that applies to the pool's shape, plus a small set of curves built from the labels, and keeps the closest quote. A tie keeps the formula that is defined by the pool, ahead of a curve drawn through the labels.

The integer quotes live in `cas/pool_quote.py`. The choice among them lives in `cas/select_fit.py` (`choose`). The idealized identities those quotes rest on are proved in `rocq/` and witnessed in `cas/NN_*.gp`. `cas/eval_fits.py` scores only the origin hyperbola and the knot chain. It is not the selector. Reproduce a fit by calling `choose`, or by following the procedure below and then calling the same quote function the selector calls.

Amounts stay integers parsed from decimal strings. Scoring uses `int` and `fractions.Fraction`. The logistic cap is the one place that uses `decimal.Decimal`, at precision 40. A float64 residual is not a score.

## Corpus

The file is JSONL. Line 1 is a header (`record` = `header`). Each later line is one pool (`record` = `pool`). Group only by `state.shape`. The shapes are `constant_product`, `concentrated`, `curve`, `balancer`, and `metric`.

A sample stores `amount_in`, `chain_out`, and `fraction` as decimal strings. `chain_out` is the label. `local_out` is this repository's own quote of the stored snapshot. It is a baseline. It is not the label, and a selector quote that is closer to `chain_out` is the one that is kept.

`labels_of` keeps samples whose input and `chain_out` are both positive, and sorts them by input. A direction with fewer than two positive labels is unlabeled and is not fitted. The same-amount dedup used by the knot builders is not applied to this list. A knot builder that does dedup keeps the later output for a repeated input (`_knot_pairs`).

The census in this file was produced by `cas/select_fit.py` on the dump dated 2026-11-08 18:10:54, 76,445,335 bytes. Pass that path as the argument. The script does not bake a path in. `main` runs `pool_quote.self_check` and `selector_self_check` before it scores. `python3 cas/select_fit.py --self-check` prints `self-check ok` and stops.

## Acceptance

`worst_bps` (`cas/pool_quote.py`) is the score, in basis points:

- Skip a sample whose absolute gap is at most `DUST` (1000). A gap of 1000 on a label of 1000 scores 0. A gap of 1001 on that label scores 10010.
- Otherwise append `gap * 10000 // label`. The score is the maximum. An empty list of gaps scores 0.
- A `None` or negative prediction scores as no quote.

`worst_bps` of 10 means the relative error sits in `[0.0010, 0.0011)`. `worst_bps` of 11 means `[0.0011, 0.0012)` and fails the bar. The bar is `worst_bps <= 10` on every labeled sample. `worst_bps` does not look at whether the quote decreases.

`_worst_rel` is the exact worst `Fraction(gap, label)` on the same dust rule. It returns `None` when a prediction is missing, negative, or smaller than the prediction at the previous sample. The cap searches and the fee refinement minimize this exact value. Two quotes with the same floored basis-point score are not a tie there. Equal floored scores can sit on a plateau of the integer score while the exact error still moves.

`_accept_cap` rejects a decreasing quote, and the cap searches and the fee refinement go through it. `worst_bps` does not, so the structural quote, the endpoint hyperbola, and a through-sample chord can be the kept name on labels that fall. Those directions stay outside the bar. Putting the same decreasing-quote test inside `worst_bps` changes that census: the directions with no increasing quote lose the name they currently keep.

The bar is that closeness. `rocq/fit/` proves properties of an increasing concave quote, and `rocq/fit/Minorant.v` proves there is no greatest increasing concave curve under a label set once a secant rises. The selector does not search for that curve. A quote that bows above the chord between two labels is kept when its basis-point score is the best. Concavity is not a second gate.

## How `choose` picks

`consider` records `(score, RANK[name], name)`. `choose` returns the minimum. Lower score wins. On a tie, lower rank wins. Every cap shares the name `cap`, so two caps with the same score compare equal and the one considered first is kept. Reordering those calls changes a tie.

| Name | Rank | When it is tried |
|---|---|---|
| `product` | 0 | `constant_product` |
| `ladder` | 1 | `concentrated` |
| `stable` | 2 | `curve`, and the pool is not a gamma pool |
| `two-coin` | 3 | `curve`, gamma, two coins |
| `flat-pair` | 4 | same, when `two-coin` is missing or above 10 |
| `three-coin` | 5 | `curve`, gamma, three coins |
| `weighted` | 6 | `balancer`, not stable |
| `balancer-stable` | 7 | `balancer`, stable |
| `bins` | 8 | `metric` |
| `hyperbola` | 9 | every shape |
| `chord` | 10 | every shape, after the holdout gate |
| `cubic` | 11 | every shape, after the holdout gate |
| `residual` | 12 | every shape, after the holdout gate, and again in the miss block |
| `cap` | 13 | miss block only |

Gamma means `state.crypto` is true or `state.gamma` parses as a positive integer.

The structural quote, the endpoint hyperbola, and the three through-sample curves are scored on every labeled direction. The miss block runs only when none of those scores is at most 10. Inside it, a candidate that returns `None` is skipped. A cap whose training minimum is 17 basis points returns `None` from `_accept_cap`, so it never becomes the kept score. The kept score stays the best candidate that actually returned.

`best_over` searches decimal alignments. `PRECISIONS` is `(1, 10**10, 10**12, 10**16)`. It always tries each uniform precision. It walks the full product of per-coin choices only when that product is at most 64. Three coins is 64 and is fully searched. Four coins is 256, so the uniform walk is the whole search there, and the mixed walk is a separate candidate (`stable_mixed_candidate`) used only when the product sits in `(64, 256]`. Five coins stay on the uniform precisions.

## Holdout

`HOLD_FRACTIONS` is `{"0.25", "0.8"}`. `_split_holdout` puts those samples in the holdout list and every other positive sample in the training list.

A curve that passes through its knots is exact on those knots. It is kept only when both of these hold:

- Refit on the training knots alone, `worst_bps` on the held-out samples is at most 10.
- `worst_bps` on every positive label is at most 10.

The score that enters `choose` is the all-label score. A zero on the knots does not outrank a worse holdout. A parameter is chosen on the training rows, or by leave-one-out on the training knots, or by a label-free reserve identity. It is not chosen by looking at the holdout. After the choice, the holdout is a gate.

When the training list has fewer than two knots, a leftover cubic is not built. Leave-one-out needs three training knots.

## Integer quotes and the proved identities

The proofs are exact rational identities, cleared to polynomials over `Z`. They do not model production rounding. The quotes floor the way `cas/pool_quote.py` writes it. A fit is accepted by the basis-point bar above, not by a proof that the floored quote equals the rational quote.

| Quote | Function | Proved identity | Witness |
|---|---|---|---|
| Constant product, fee withheld from the input | `product_out` | `rocq/curve/ConstantProduct.v` (`cp_num`, `cp_den`, monotonicity, concavity, inverse, fee shortfall) | `cas/01_constant_product.gp` |
| Weighted power. Equal weights collapse to the product | `weighted_out` | `rocq/curve/WeightedPool.v` | `cas/02_weighted_pool.gp` |
| Stable invariant `D`, output reserve, flat fee or off-peg fee | `stable_d`, `stable_y`, `dynamic_fee`, `stable_swap_out` | `rocq/curve/StableSwap.v` (peg, zero amplification collapses to a product). `stable_dominates_cp_open_named` is unused | `cas/03_stableswap.gp` |
| Cubic pool invariant `a^3 b + a b^3` | not a sample interpolant | `rocq/curve/CubicStable.v` (`cubic_inv`) | `cas/06_cubic_stable.gp` |
| One concentrated tick, and the price walk | `sqrt_at_tick`, `concentrated_out` | `rocq/curve/Concentrated.v`, `rocq/curve/MultiTick.v` | `cas/04_concentrated.gp`, `cas/11_multitick.gp` |
| Origin hyperbola through two samples | `hyperbola_out` | `rocq/fit/Hyperbola.v` | `cas/15_hyperbola.gp` |
| Chord through knots, flat past the last knot | `chord_quote` | `rocq/fit/Piecewise.v` | `cas/16_piecewise.gp` |
| Two pieces joined with a falling slope | used by the theory, not as its own selector name | `rocq/fit/Join.v` | `cas/17_join.gp` |
| No greatest increasing concave minorant | the selector does not search for one | `rocq/fit/Minorant.v` | `cas/18_minorant.gp` |
| Steeper slope consumed first | the conduit merge, not a per-pool quote | `rocq/fit/Merge.v` | `cas/19_merge.gp` |

`rocq/curve/CubicStable.v` and `cubic_quote` are different objects. The first is the pool invariant. The second is a monotone cubic drawn through quote samples.

The route and search proofs (`rocq/route/`, `rocq/search/`, `cas/05_split.gp`, `cas/07_depletion.gp` through `cas/14_ranking.gp`) constrain how a fitted quote may be composed and searched. They do not choose the fit.

## Constant product

`product_candidate` reads `reserve0`, `reserve1`, and `fee_pips_used`. The fee denominator is `1_000_000`. The input reserve and the output reserve follow `token_in` / `token_out` against `token0` / `token1`, compared case-insensitively.

```
after = amount * (fee_denom - fee) // fee_denom
output = reserve_out * after // (reserve_in + after)
```

That is `product_out`. On this corpus every labeled constant-product direction lands at most 10 basis points from `chain_out`. Most of them keep the product. The rest keep the endpoint hyperbola, which wins only when it is strictly closer.

## Concentrated ladder

`ladder_candidate` reads `fee_pips`, `sqrt_price_x96`, `liquidity`, `tick`, and `ticks` as `(tick, liquidity_net)` pairs. `fee_pips` is on a denominator of `1_000_000`. Selling token 0 walks the price down and negates the liquidity net. The walk is `concentrated_out`.

`sqrt_at_tick` builds `1.0001^(tick/2) * 2^96` from the bit constants in `TICK_BITS`. The tick domain is `[-887272, 887272]`. The price domain is `[MIN_SQRT, MAX_SQRT]`.

When the stored ladder is outside 10 basis points, the miss block tries a cubic leftover on that ladder (`base_residual_candidate` and `flat_residual_candidate`). The through-sample chord, cubic, and residual are already in the main list.

## Weighted pool and bins

`weighted_candidate` quotes with `weighted_out`. The fee is on a denominator of `WAD` (`10**18`) and is withheld from the input. Equal weights call `product_out`. Unequal weights take an 80-digit floor of the power.

`bin_candidate` quotes the current bin with `bin_out`, from `reference_x64`, `distance_e6`, `position`, the bin `length_e6`, and the scaled reserve of the output token. The metric shape has no labeled direction on this dump, so the bin quote is never scored against a label here.

## Stable quote

A `curve` pool with gamma unset uses the stable invariant. `amp` is the amplification. Inside `stable_d` and `stable_y`, `ann = amp * n_coins`. Newton runs at most 255 steps and accepts a step of at most 1. The fee denominator is `FEE_1E10` (`10**10`). A stored fee above that denominator is treated as 0. The fee is taken from the output. A `balancer` stable quote uses the same invariant with the fee withheld from the input and a denominator of `WAD`.

`stable_candidate` builds scaled balances `xp`. A stored `rate` of 0 or `WAD` means the coin still needs a decimal alignment, so its precision is searched. Any other rate is applied as `balance * rate // WAD` and the precision stays 1. Off-peg stays 0 while the flat fee is within 10 basis points. When the flat fee misses, the multiplier runs through `OFFPEG`, which is `FEE_1E10` times `(2, 5, 10, 20, 50, 100, 200, 500, 1000)`. `dynamic_fee` leaves the fee flat when the multiplier is at most the denominator, and raises it toward `multiplier / fee_denom * fee` as the two reserves separate. The snapshot does not store a multiplier. This list is the search.

The miss block, and only when the stored stable quote is missing or above 10, then tries the following. Each one that fits a parameter uses the holdout gate.

### One coin's balance

`stable_scale_candidate` calls `_scale_candidate`. One traded coin is multiplied by `ppm / 10000`, and if that coin is the output the result is divided back by the same factor. The near window uses anchors `_NEAR_ANCHORS` and the interval `[9000, 11000]`, 18 ternary steps, stop gap 5. The wide window runs only when the near window fails the holdout gate. Its anchors are `_WIDE_ANCHORS` and its interval is `[5000, 20000]`, 22 steps, stop gap 8. The wide window prefers the left ternary point on an equal score. Both windows stop at the first training score of at most 10.

`balancer_scale_candidate` is the same window with the balancer fee convention (`fee_on_input`, denominator `WAD`).

### Output scale

`stable_output_candidate` multiplies the flat stable output by `ppm / 10000`. Anchors are `(10000, 9980, 10020, 9960, 10040, 9940, 10060, 9900, 10100)`, then a ternary on `[9000, 11000]` for 16 steps. This corrects a quote that is off by about the same fraction at every size.

### Fee and a small balance scale

`stable_refine_candidate` runs only when the stored stable score is at most 400. The 400 gate is in `choose`, not inside the candidate. `_refine_precs` picks the decimal alignment with the lowest training error at the stored fee, including mixed alignments (this walk is not capped at 64). Around that alignment, `_coord_search` moves five coordinates: amplification in `[0.9 amp, 1.1 amp]`, each traded balance in `[9000, 11000]` ppm, the output scale in `[9900, 10100]`, and the fee from 0 up to `max(4 * fee, 8_000_000)`. Two fee starts are used: the stored fee, and a quarter of it. Off-peg runs through `(0, *OFFPEG)`. The objective is `_worst_rel`.

The output conversion undoes the output-coin scale and the output precision before applying the output scale:

```
scaled = dy * 10000 // ppm_j // prec_j
scaled = scaled * out_ppm // 10000
```

A rate on the output coin is applied after that.

### Two balances together

When the pool has at least three coins and the stored score is at most 400, two further searches run. Both scale every coin by a ppm, allow a coin that is not in the trade to be one of the scaled coins, and try amplifications `amp`, `amp/10`, `10*amp`, and `100, 1000, 10000, 100000` when positive. Pair exponents are `_JOINT_EXPS = (-2, -1, 0, 1, 2)`, so a pair scale is `10**(4+exp)` ppm. A local ternary then refines each coin inside `[center/4, 4*center]`.

`stable_joint_candidate` (`_joint_search`) stops at the first training score of at most 10, then does two refinement rounds of 14 steps. `stable_joint_best_candidate` (`_joint_best`) does not stop. It keeps the lowest training score and refines for 18 steps. Both results are scored. The closer holdout-passing quote wins.

Keep both searches. On one pool the first acceptable training score sits on the shoulder of the valley and misses the holdout, while the bottom of the valley quotes every label. On the other direction of that pool the shoulder is the point inside the band, and replacing the first-hit search with the minimum loses it. The ternary comparison is path-dependent. Leave it as written.

### Four coins, a separate alignment each

`stable_mixed_candidate` runs when there are exactly four coins and the precision-choice product is in `(64, 256]`. It minimizes training `worst_bps`. A tie keeps the tighter scaled reserves (`max(xp) * 1000 // min(xp)`). It does not stop early, so a training score of 0 is the alignment that is kept. Fee, amplification, and off-peg stay at the stored values (off-peg 0). Rates are applied the same way as in `stable_candidate`. The candidate returns `None` unless the training score, the holdout, and the all-label score are all at most 10.

The two pools this clears score 0. One has a raw balance many orders smaller than the others, and the kept alignment is `(1, 10**12, 10**16, 1)` on both of its directions. The other has stored amplification 500, three labeled directions, and kept alignment `(10**12, 10**12, 10**12, 1)`. The tiny raw coin is handled by the precision `10**16`. Adding Newton steps past 255 does not address it. A different amplification-500 pool, the one with four labeled directions and balance ratio `1189870120547`, stays outside the bar. Its mixed-precision training floors are in `docs/fit-error.md`.

## Two-coin gamma and the flat root

`crypto2_candidate` requires stored `amp`, `gamma`, and `d`, with `amp <= 10**12` and `gamma <= 10**20`. For each precision pair, `crypto_scale` solves the invariant for the scale that puts the current balances on the stored `d`. `crypto2_out` then quotes. `crypto_y2` is the two-coin solve, 255 Newton steps.

When that score is missing or above 10, `flat_pair_candidate` solves the flat root instead (`flat_y`, `flat_scale`, `flat_pair_out`). The flat root carries the factor `A_MULTIPLIER` (10000) that the gamma root does not. At each precision pair the candidate tries the gamma fee schedule and the flat fee schedule (`_crypto_fee2` and `_flat_fee`) and keeps the closer one.

## Three-coin gamma

`crypto3_candidate` uses the stored amplification when it is at most `10**12`, the stored gamma, the stored `d`, and the stored price scales of coins 0 and 1. `crypto3_out` applies `precs[0]` to coin 0, and `scales[k] // WAD * precs[k+1]` to coins 1 and 2. The third coin's own stored scale is 0 and is not read. `crypto_y3` solves one coin. The fee is `_crypto_fee3`, taken from the output on the `FEE_1E10` denominator. One shared precision is what `best_over` tries here, because the three stored scales are not part of that search. The precision triple is `(prec, prec, prec)`.

When that quote is missing or above 10, two further candidates run, both named `three-coin`.

`crypto3_fit_candidate` minimizes training error over `_ANN_ANCHORS` and a 24-step ternary inside `[_MIN_ANN, _MAX_ANN]` = `[2700, 270_000_000]`, at one shared precision. Gamma and `d` stay stored. The holdout gate follows.

`crypto3_consistent_candidate` does not read the labels while it chooses the amplification. It ranks all 64 precision triples by reserve spread `max(xp)*1000//min(xp)` and keeps the tightest four. For each, `_search_consistent_ann` minimizes the worst relative miss of `crypto_y3` against each scaled reserve, in parts per trillion, using the anchors, plus `stored_amp` times `(1, 27, A_MULTIPLIER, 27*A_MULTIPLIER)` when that value lies inside the ann bounds. A 28-step ternary follows, then a local polish of about 5 percent of the ann (`ann/20`) that minimizes the total absolute gap. A worst relative miss above `1/10**6` (`_CONSIST_REL`) is rejected. Gamma stays stored. Searching gamma tightens the reserve identity and worsens the quote. The holdout gate runs after the ann is chosen.

On the two pools this clears, the winning precision is `(10**12, 10**10, 1)` and both directions score 0. One pool's stored amplification word is longer than the `10**12` bound, so the stored candidate never runs, and the label-free ann quotes at 0. The other has stored amp 3645. The anchor `3645 * 10000` quotes at 0. The ternary alone stops at a nearby ann and quotes at 2 basis points, so the anchor has to be in the search. The fixtures in `selector_self_check` (`consistent_pools`) lock both pools with coins named `a`, `b`, and `c`.

## Endpoint hyperbola

`hyperbola_candidate` fits `hyperbola_out` through the smallest and largest positive labels:

```
gap = x2 * y1 - x1 * y2
height = y1 * y2 * (x2 - x1)
width = x1 * x2 * (y2 - y1)
output = amount * height // (width + gap * amount)
```

`rocq/fit/Hyperbola.v` names these `hyp_D`, `hyp_N`, `hyp_A` and proves the quote is monotone and concave, lies under its asymptote, has falling secants, and has the closed-form inverse `x = B q / (A - q)`, when the two samples have a falling average price and a positive gap. A third sample lies on that hyperbola exactly when one polynomial residual is zero (`hyperbola_third_point`). The selector does not require that residual. It keeps the hyperbola when its basis-point score is the best.

## Chord, monotone cubic, and hyperbola leftover

`through_sample_candidates` builds three predictors on the training knots and drops each one whose holdout or all-label score is above 10.

`chord_quote` is the straight segment between neighboring knots. Below the first knot the ray runs from the origin through that knot. At and past the last knot the output is the last knot's output. `rocq/fit/Piecewise.v` proves that a concave curve lies on or above its chords (`concave_above_chord`, `interpolant_under_concave`), that falling secants make the backward map convex, and that the flat tail is a finite capacity. A bellied stable book therefore sits above this chord. The chord still wins on a direction whose labels are close to collinear, because the bar is accuracy.

`cubic_quote` is a cubic Hermite interpolant. Interior tangents are the weighted harmonic mean of the neighboring secants. A sign change of the secants sets the tangent to 0. A tangent steeper than three times the secant is clamped to three times the secant, which keeps that piece monotone. The value is floored. Below the first knot the origin ray is used. Past the last knot the output is flat.

`residual_quote` evaluates the endpoint hyperbola and adds a Hermite cubic through the leftover `label - hyperbola` at every knot, so every knot is hit. The leftover may be negative. `_hermite` is that cubic. Its `alpha` scales the tangents. `cubic_quote` corresponds to alpha 1 with nonnegative knots.

`rocq/fit/Join.v` proves that two linear or hyperbolic pieces joined with a falling slope stay concave. `rocq/fit/Minorant.v` proves there is no pointwise-greatest increasing concave curve under a label set once a secant rises (`no_pointwise_greatest_minorant`, on the samples `(0,0), (1,15), (2,18), (3,21), (4,60)`). The origin ray at the smallest average price and the left-to-right cap are both concave and under the samples, and neither dominates the other. The selector does not pick between them. It picks the quote with the smallest basis-point error.

## Leftover on a structural quote

These run in the miss block and are named `residual`. Each uses the holdout gate.

`base_residual_candidate` adds `_hermite` at alpha 1 through the leftover of a structural quote (the ladder, the stored stable quote, the flat root, or the balancer stable quote) on the training knots.

`flat_residual_candidate` is the same cubic with alpha 0, a flat tangent at every knot. Leave-one-out does not choose between these two fixed constructions. The holdout gate does. Both stay.

`scaled_residual_candidate` scales the hyperbola leftover by `ppm / 10000`. The ppm minimizes the worst leave-one-out `worst_bps` on the training knots. A tie keeps the ppm closer to 10000. The grid is `10000` and then pairs out to `9900` and `10100` as written in the function, followed by a 12-step ternary on `[9900, 10100]` that stops once the leave-one-out score is at most 10. The held-out fractions are scored after the ppm is chosen.

`loo_alpha_candidate` scales the leftover tangents of a structural base (here the endpoint hyperbola) by one of `_ALPHAS`: `0, 1/8, 1/4, 1/2, 3/4, 1, 5/4, 3/2, 2, 4`. The alpha minimizes the worst leave-one-out score. A tie keeps alpha 1. The objective is the worst left-out knot, not the sum of the left-out errors. A wider alpha grid chosen by that same worst error does not clear the remaining misses, and an alpha that an oracle would pick from the holdout is not shipped.

## Flattening caps

All of these are named `cap`. They run in the miss block. Each returns `None` unless `_accept_cap` sees a holdout score of at most 10, an all-label score of at most 10, and a non-decreasing quote. The objective inside the search is `_worst_rel`.

`_flattens` is true when the training rows have at least four points and the last sample at or before the mid-span input already carries at least 70 percent of the final output (`y_mid * 10 >= end * 7`). The fillet, the fixed logistic grid, and the logistic refinement require it.

`_softens` is the same test at 60 percent (`y_mid * 10 >= end * 6`). Both waves require it.

The opening slope `slope0` is the maximum of `output / input` on the training rows. The cap level `cap0` is the maximum training output. The knee `knee0` is `cap0 / slope0`.

### Fillet

`fillet_cap_candidate` draws the opening line up to `xa`, a cubic blend from `xa` to `xb`, and a flat cap after `xb`. With `hit = cap / slope`, the searched bounds in ppm are slope `[5000, 16000]`, cap `[9000, 14000]`, `xa` as a fraction of `hit` in `[500, 10000]`, and `xb` in `[10000, 30000]`. The eight starts are the tuples in the function, beginning at `(10000, 10000, 10000, 10000)`. Three rounds of 12 ternary steps each. The blend uses the same Hermite basis as the cubic interpolant, with the incoming tangent equal to the opening slope and the outgoing tangent equal to 0.

### Logistic grid and refinement

`_logistic_quote` is the integral of a logistic marginal. At precision 40,

```
y = (slope / rate) * (ln(1 + exp(rate * knee)) - ln(1 + exp(-rate * (x - knee))))
```

`_ln1exp` returns the argument itself above 40 and 0 below -40, so the tails do not overflow. The result is floored. `_logistic_at` sets `rate = (sharp/10000) * 10 / knee0` and `knee = knee0 * x_ppm / 10000`.

`logistic_cap_candidate` tries sharpness `_CAP_SHARPNESS = (8000, 12000, 16000, 24000)` at slope ppm 10000 and knee ppm 10000, then an output scale from 9700 to 10300 in steps of 10. Sharpness 18000 and 22000 are not on this list. Adding them from the holdout is an oracle and is not a fit.

`logistic_refine_candidate` starts at sharpness `(2000, 5000, 10000, 20000, 40000, 80000)` and refines slope ppm, sharpness, and knee ppm in windows `((3000, 30000), (500, 200000), (2000, 40000))`, two rounds of 10 steps. Its training minimum sits on a different series than the fixed grid. Both are scored. Replacing either one with the other loses a direction the replaced one quotes.

### Waves

`_wave_quote` adds a correction that is zero at both ends of the training span (`x = 0` and `x = x_last`):

```
span = x * (x_last - x)
corr = cap * a_ppm * span // (x_last^2 * 10000)
corr += cap * b_ppm * span * (2x - x_last) // (x_last^3 * 10000)
```

`logistic_wave_candidate` refits slope, knee, and output scale on the sharpness grid, with starts `(10000, 10000, 10000)` and `(9900, 10000, 9990)` and bounds `((9000, 11000), (8000, 14000), (9800, 10200))`, 10 steps, one round. It then fits `(a_ppm, b_ppm)` from `(0, 0)` and `(-40, -50)` inside `[-200, 200]`, 14 steps, two rounds.

`logistic_wide_candidate` uses the same sharpness grid and the same wave, with logistic starts `(10000, 10000, 10000)`, `(10000, 4000, 10000)`, and `(10000, 20000, 10000)`, bounds `((7000, 14000), (2000, 100000), (9700, 10300))`, 12 steps, one round, and a wave search of 12 steps and one round. The wider knee quotes a series the near knee misses, and the reverse is also true. One direction that both quote scores 5 on the near knee and 7 on the wide knee, so the minimum keeps the near knee. Keep both candidates.

The fixed grid, the refinement, the near-knee wave, and the wide-knee wave are four different minima. Each one quotes a curve another one misses.

## What this census keeps

On the 18:10 dump, with dust applied, every shape that has a labeled direction has `no formula` 0, and the within-1% count equals the within-0.1% count. The median worst error is 0 basis points on each of those shapes.

| Shape | Within 0.1% | Chosen |
|---|---|---|
| `constant_product` | 9623/9623 | product 8593, hyperbola 1030 |
| `concentrated` | 4238/4241 | ladder 3967, hyperbola 227, chord 26, cubic 14, residual 7 |
| `balancer` | 599/602 | weighted 495, chord 63, hyperbola 31, balancer-stable 12, residual 1 |
| `curve` | 2804/2822 | stable 1764, two-coin 261, residual 233, chord 224, hyperbola 174, cubic 76, three-coin 46, flat-pair 37, cap 7 |
| `metric` | no labeled direction | 38 unlabeled |

24 labeled directions remain outside 10 basis points. They are listed in `docs/fit-error.md`.

## Checks that change the census if they are dropped

- Score `chain_out`, with amounts kept as integers.
- Ignore a gap of at most 1000, and score the rest with `gap * 10000 // label`.
- Keep the minimum of `(score, rank)`.
- Run the miss block only when every main-list score is above 10.
- Gate every fitted parameter on fractions `0.25` and `0.8` after the parameter is chosen.
- Keep both joint searches, both logistic minima, and both waves.
- Leave the first-hit ternary path-dependent. Leave the leave-one-out objective as the worst knot.
- Let `best_over` refuse a precision product above 64, and let `stable_mixed_candidate` cover the four-coin mixed alignments.
- On the three-coin consistency search, leave gamma stored, include the `amp * 10000` anchor, and quote with `crypto3_out`.
- Reject a decreasing cap through `_accept_cap`. Leave `worst_bps` without that test.
- A cap above 10 basis points returns `None` and does not replace the structural score.
- The cubic interpolant and the cubic pool invariant stay different objects.
