# Directions still outside 0.1%

Twenty-four labeled directions, on twelve pools, stay outside 10 basis points after `choose` in `cas/select_fit.py`. Every one of those kept quotes is also outside 1%. The within-0.1% census and the formula names are in `docs/fit.md`. This file is how to find the twenty-four again and what has already been measured on them.

The selector that produced the census is the tree whose commit message is "Fit a separate decimal alignment for each coin of a four-coin stable pool." Score that file. A later edit that adds another cap is not part of the census until a full pass of that same command replaces the table below.

## Reproduce the score

The dump is the JSONL at 2026-11-08 18:10:54, 76,445,335 bytes. Confirm the size and the timestamp before treating a new pass as the same corpus. The scorer takes the path as an argument:

```sh
python3 cas/select_fit.py /home/jmart/git/TheFrozenFire/ratatoskr/data/curve-fit.jsonl
```

Run it from a checkout of the commit above, so `cas/pool_quote.py` and `cas/select_fit.py` are that pair. `main` runs both self-checks first. The report groups by `state.shape` only. A direction is labeled when `labels_of` finds at least two samples with positive `amount_in` and positive `chain_out`.

To isolate the twenty-four without a full pass, walk pools whose `record` is `pool` and match a direction on the endpoint pair in the tables below. The match key is `(amount_in, chain_out)` of the first and last positive labels. Samples are decimal strings. Parse them with `int`. Ignore `local_out`.

`labels_of` drops a non-positive `chain_out`. Two concentrated directions have a leading sample whose `chain_out` is `"0"`. That sample is not a label. Match the positive endpoints.

Call `choose(state, direction, labels_of(direction))`. The returned `(score, name)` is the kept result. The numbers below were measured that way on the full pool state, not on a record that has been stripped of its balances, scales, and tick list. A bare record with empty `coins` does not run the stable or gamma quotes.

## How to read a number

`worst_bps` of `N` means the worst relative error on a non-dust sample sits in `[N, N+1)` basis points. `N / 100` is the percent at the bottom of that bin. A score of 107136 is a gap about 10.7 times the label.

The kept score is the minimum among candidates that returned. A logistic wave, a fillet, or a refinement whose training error is above 10 basis points returns `None` from `_accept_cap`. Its closeness is not the selector's error. Where a rejected candidate is close, the table says so in its own column.

`worst_bps` accepts a quote that falls as the input grows, so a falling direction still receives a kept name. `_worst_rel` and `_accept_cap` reject a fall. A quote that passes the bar has to be non-decreasing. For these labels the test is: for every earlier sample `i` and later sample `j`, `label_i - tol_i <= label_j + tol_j`, with `tol = max(1000, label * 10 // 10000)`. When that fails, no non-decreasing quote can sit inside the band on every label.

`price_drop` is `(y_first / x_first) / (y_last / x_last)` on the positive labels. A value below 1 means the average price rises. `early` is the output at the last positive sample whose input is at most the mid-span, divided by the final output. A value near 1 means the output has arrived by mid-size.

`balance_ratio` is `max // min` over the positive raw balances. For a balancer pool the amplification the quote uses is the stored `amp` word divided by `amp_precision`.

## Shape `concentrated`, three pools

Each pool stores two initialized ticks and `fee_pips` 3000. Inputs are a handful of raw units and outputs are huge. The kept ladder is `concentrated_out` on the stored sqrt price, liquidity, tick, and liquidity nets.

| Score | Name | Monotone | Drop | Early | Positive endpoints `(amount, chain_out)` | Tick | Liquidity |
|---|---|---|---|---|---|---|---|
| 799 | ladder | yes | 0.60 | — | `(2, 1158680615283)` … `(26, 25028473338221)` | -277830 | 326573842 |
| 805 | hyperbola | yes | 1.11 | — | `(3, 5506594068374397)` … `(7, 11602516301498584)` | -356392 | 1222137532 |
| 969 | ladder | yes | 1.14 | 0.60 | `(3, 1105673414458971)` … `(67, 21712732319658992)` | -339686 | 2265164208 |

The 799 series has positive amounts `2, 6, 13, 20, 24, 26`. Average price rises, then flattens. A falling-secant chord cannot follow a rise (`rocq/fit/Piecewise.v`, `rocq/fit/Minorant.v`). The 805 series has positive amounts `3, 5, 6, 7`. The output at amounts 5 and 6 is the same value `9473406672875180`, then it jumps at 7. The 969 series is a mild drop on amounts `3, 6, 16, 33, 53, 63, 67`.

The stored ladder is already the kept quote on 799 and 969. The hyperbola beats it on 805 and is still at 8.05%. A cubic leftover on the ladder does not pass the holdout gate here.

## Shape `balancer`, two pools

Both are two-token stable balancer pools. The quote is `stable_swap_out` with the fee withheld from the input, denominator `WAD`, amplification `amp // amp_precision`.

| Score | Name | Monotone | Drop | Early | Endpoints | Quote amp | Raw balances |
|---|---|---|---|---|---|---|---|
| 7896 | balancer-stable | yes | 153.71 | 1.00 | `(21072000062336, 4609313837689779)` … `(210720000623367000, 299879388679735284)` | 90 (`90000/1000`) | `210720000623367`, `299900000012986840` |
| 9997 | hyperbola | no | 5586.49 | 2684.91 | `(39468502653373200, 39239991993356227)` … `(394685026533732000792, 70240870033530967)` | 500 (`500000/1000`) | `136411153842734074143`, `381978760275420446920` |
| 107136 | balancer-stable | no | 14474.65 | 0.62 | `(17987269426219950, 182665733058735389774)` … `(179872694262199504804, 126197009944514153226)` | 500, same pool | same balances |

The 7896 direction is monotone. Essentially all of the output is in by mid-size, and the average price falls about 154 times. The stored stable quote and a quote of the stored snapshot sit in the same place. The half-to-double balance window does not bring it inside 10 basis points.

The 9997 and 107136 directions are the two ways through one pool. On 9997 the output rises and then collapses (the mid-span output is thousands of times the final output). On 107136 the final output is below the opening output. The monotone test fails on both. No increasing quote can pass the bar. A hyperbola or a balancer quote that happens to score a finite `worst_bps` is still a decreasing function of these labels.

## Shape `curve`, stable invariant, amplification 200, four coins, one pool

`balance_ratio` `1238996085354`. Raw balances `3875908442750072205455`, `3535960989`, `100457666829789295`, `4381041823336177479312`. One raw balance is about `10**12` smaller than the largest. Fee and amplification stay at the stored values in the mixed-precision search. All four directions are monotone. Fractions run `0.0001, 0.001, 0.01, 0.05, 0.1, 0.25, 0.5, 0.8, 0.95, 1`.

| Score | Name | Drop | Early | Endpoints | Mixed-precision training | Wave, before the gate |
|---|---|---|---|---|---|---|
| 764 | hyperbola | 1.13 | 0.56 | `(438104182333617747, 428928223260582025)` … `(4381041823336177479312, 3794908705597457305170)` | 3725 | does not soften |
| 1267 | hyperbola | 1.26 | 0.62 | `(10045766682978, 481184780984485410)` … `(100457666829789295, 3833409388406225494510)` | 4250 | 20 |
| 4012 | stable | 11.19 | 1.00 | `(5500339737560207350, 112380706489252)` … `(55003397375602073506272, 100414278011334502)` | 4290 | 24 |
| 4450 | hyperbola | 10.72 | 1.00 | `(5162593294260048327, 107693305278900)` … `(51625932942600483277974, 100414301774032654)` | 4121 | 17 |

The two high scores are exhausted by mid-size. The two low scores are close to a straight price. `stable_mixed_candidate` returns `None` because every mixed alignment it tries has a training score far above 10. The kept name on the 4012 direction is the stored stable quote, which beats the hyperbola on that direction only.

A cubic leftover on the wave's training minimum, at tangent scale 1, moves 4450 from 17 to 13 and 1267 from 20 to 17. Both stay above 10, so `_accept_cap` still returns `None`.

## Shape `curve`, stable invariant, amplification 500, four coins, one pool

`balance_ratio` `1189870120547`. Raw balances `7115830369027343515819`, `7272787883`, `46672045820941184388`, `8653672995058211518851`. Same shape of decimal gap as the amplification-200 pool. All four directions are monotone. Two of them are almost straight (drop 1.04, early 0.52).

| Score | Name | Drop | Early | Endpoints | Mixed-precision training | Wave, before the gate |
|---|---|---|---|---|---|---|
| 215 | hyperbola | 1.04 | 0.52 | `(711583036902734351, 723418)` … `(7115830369027343515819, 6989102824)` | 1353 | does not soften |
| 251 | hyperbola | 1.04 | 0.52 | `(727278, 714806886749813982)` … `(7272787883, 6871442678249100813795)` | 1227 | does not soften |
| 1519 | hyperbola | 1.37 | 0.68 | `(865367299505821151, 990086)` … `(8653672995058211518851, 7242133142)` | 1789 | 117 |
| 1542 | hyperbola | 1.37 | 0.68 | `(865367299505821151, 973498704499267275)` … `(8653672995058211518851, 7086189245257558159597)` | 1686 | 108 |

The best mixed alignment is still hundreds of basis points on the training rows. The stored stable quote loses to the hyperbola on every direction. The 400-basis-point gate never opens, so the fee refinement and the joint ratio do not run.

## Shape `curve`, stable invariant, amplification 2048, four coins, one pool

`balance_ratio` `496804079686380486655029332`. Raw balances `79583118604364041785`, `82895094`, `30221852412148791310`, `41182620885186000961034402059443014`. One raw balance is about `10**26` smaller than the largest. Three labeled directions, all monotone.

| Score | Name | Drop | Early | Endpoints | Mixed-precision training | Wave, before the gate |
|---|---|---|---|---|---|---|
| 1138 | hyperbola | 1.18 | 0.59 | `(8289, 9333073066556092)` … `(82895094, 79119316391687931734)` | 5088 | does not soften |
| 3606 | hyperbola | 3.29 | 1.00 | `(4118262088518600096103440205944, 27280)` … `(41182620885186000961034402059443014, 82831736)` | 4710 | 271 |
| 4024 | hyperbola | 3.86 | 1.00 | `(4118262088518600096103440205944, 30727544056741611)` … `(41182620885186000961034402059443014, 79524044345633878817)` | 5496 | 56 |

The dust-coin direction (score 1138) trades a few thousand raw units of that coin into a large output. Precision `10**16` is already inside the mixed search. The training floor stays above 5000 basis points.

## Shape `curve`, stable invariant, amplification 6000, three coins, one pool

`balance_ratio` 125. Raw balances `516882658366826`, `23725186421390`, `2970314033177734`. The coins are within two orders of magnitude. This is not a decimal-alignment miss. Three directions, all monotone. The stored stable quote is far outside 400 basis points, so the fee refinement and both joint searches stay closed. Older joint and fee probes on this pool bottomed around 84 to 804 basis points.

| Score | Name | Drop | Early | Endpoints |
|---|---|---|---|---|
| 1186 | hyperbola | 14.75 | 0.97 | `(48251390362, 34259132662)` … `(482513903621333, 23218897726130)` |
| 1250 | stable | 2.59 | 0.94 | `(115446134148, 131722225712)` … `(1154461341487055, 508224785507308)` |
| 4608 | hyperbola | 2.11 | 0.52 | `(54146404039, 76019252877)` … `(541464040397904, 360755130669661)` |

## Shape `curve`, stable invariant, amplification 100, two coins, one pool

`balance_ratio` 6. Raw balances `2226822135160121814574`, `14918880668780804670363`. The reserves match in scale. The hyperbola beats the stable formula on both directions. Both are monotone.

| Score | Name | Drop | Early | Endpoints | Wave, before the gate |
|---|---|---|---|---|---|
| 2581 | hyperbola | 1.97 | 0.89 | `(1255412165039985654, 434150601494383576)` … `(12554121650399856548221, 2201970551579885219215)` | 63 |
| 3493 | hyperbola | 3.27 | 1.00 | `(1685343898079944378, 4869460796153672252)` … `(16853438980799443786379, 14906315125325388630021)` | 159 |

A cubic leftover on the near-knee wave, at tangent scale 1, moves the 2581 series from 63 basis points to 11. That is still above 10, so the cap returns `None` and the kept score stays 2581.

The same leftover with the tangent scale chosen by `loo_alpha_candidate` (`_ALPHAS`, worst left-out training knot, a tie keeping alpha 1) picks alpha 4 on that series and then quotes every label at 4 basis points. The wide-knee wave's leftover, under the same leave-one-out rule, stays around 14 on that series. The 3493 direction stays around 159 on the wave, and the leftover does not bring it inside 10. This construction is not in the selector that produced the census, and it has not been scored on the rest of the dump. The kept error on the 2581 direction remains 2581, name `hyperbola`. Alpha 4 is a training leave-one-out choice on that one series. It is not a value read off the holdout.

## Shape `curve`, gamma invariant, amplification 50000, two coins, two pools

The stored gamma root misses. The kept quote is the flat root (`flat-pair`). Both directions are monotone, with a small bow.

| Score | Name | Drop | Early | Balance ratio | Raw balances | Endpoints |
|---|---|---|---|---|---|---|
| 106 | flat-pair | 1.18 | 0.55 | 1720 | `20769477680844833546`, `12071049787014995` | `(2076947768084483, 896104580239)` … `(20769477680844833546, 7624032966411606)` |
| 107 | flat-pair | 1.26 | 0.58 | 2445 | `1166248777895637928`, `476944353829599` | `(47694435382, 106913525596842)` … `(476944353829599, 849207559463280580)` |

A fee-scale probe on these two reaches a holdout of 53 and 63 basis points and fails the gate. A power-of-two grid on the amplification and gamma, and a flat fee-ppm grid, do not pass. The price scale is the one `flat_scale` solves from the stored `d`. Moving `d` by a small relative amount does not clear them.

## Measurements that already failed on this remainder

These were scored on the series above, or on the same selector, and did not produce a kept quote inside 10 basis points. A new fitter that repeats one of them will meet the same gate.

- Mixed decimal alignments on the four-coin pools still outside the bar. The training floors are the column above (1227 through 5496). `stable_mixed_candidate` returns `None` there. The two four-coin pools it does clear are already inside the census in `docs/fit.md`.
- Two hyperbolas in series, coordinates searched against the saturating directions. The best training error stays in the thousands of basis points.
- A Hill quote `C / (1 + (K / x)^n)`.
- A wider four-parameter logistic, an asymmetric two-rate logistic, a parabolic bump on the logistic, a straight opening plus an exponential tail, an unrestricted sharpness sweep, and a third wave term `[u(1-u)]^2`.
- Sharpness 18000 or 22000 chosen because the holdout liked them. The shipped grid is `(8000, 12000, 16000, 24000)`.
- Leave-one-out over the sharpness of the logistic wave.
- A triangular lift of the endpoint hyperbola.
- Replacing the worst leave-one-out knot with the sum of the left-out errors.
- A fee grid on the stored balances alone, with no balance scale.
- A three-parameter fractional linear, and a two-parameter hyperbola minimax.
- A one-coin balance scale outside `[5000, 20000]` ppm.
- Joint exponents outside `-2 .. 2` on four coins. Four-coin joint ratios stayed in the thousands of basis points when they were still being scored.
- Running the fee-refinement coordinate search again at a finer step.
- A stable quote whose reserves and amplification are both free.
- Searching gamma on top of a three-coin reserve identity. A tighter identity at `gamma * 2` or `gamma * 8` quotes worse (about 40 to 48 basis points on the pools that the stored-gamma search already fits). Those pools are inside the census. The search does not belong on the remainder either.
- More than 255 Newton steps on `stable_d`. The four-coin pool that mixed precision fits is fit by precision `10**16` on the tiny coin.

The monotone failures on the amplification-500 balancer pool are a property of the labels. Another increasing family will fail the same interval test.
