# Directions outside 0.1%

Twenty-four labeled directions, on twelve pools, stay outside 10 basis points after `choose` in `cas/select_fit.py`. Each kept quote is also outside 1%. The census and the formula names are in [`fit.md`](fit.md).

The census is that selector on the JSONL dated 2026-11-08 18:10:54, 76,445,335 bytes:

```sh
python3 cas/select_fit.py /home/jmart/git/TheFrozenFire/ratatoskr/data/curve-fit.jsonl
```

`main` runs both self-checks first. The report groups by `state.shape`. A direction is labeled when `labels_of` finds at least two samples with positive `amount_in` and positive `chain_out`.

To isolate the twenty-four, match a direction on the endpoint pair below. The key is `(amount_in, chain_out)` of the first and last positive labels. Samples are decimal strings. The label is `chain_out`.

`labels_of` keeps positive `chain_out`. Two concentrated directions have a leading sample whose `chain_out` is `"0"`. Match the positive endpoints.

`choose(state, direction, labels_of(direction))` returns `(score, name)`. The numbers below were measured on the full pool state, including balances, scales, and the tick list.

## Reading a score

`worst_bps` of `N` means the worst relative error on a non-dust sample sits in `[N, N+1)` basis points. `N / 100` is the percent at the bottom of that bin. A score of 107136 is a gap about 10.7 times the label.

The score column is the quote `choose` kept. The wave column is the training error of the logistic wave before `_accept_cap`. A wave, fillet, or refinement above 10 basis points returns `None` from that gate, so its closeness stays out of the comparison.

`worst_bps` scores a quote that falls as the input grows, so a falling direction still receives a kept name. `_worst_rel` and `_accept_cap` require a nondecreasing quote. A quote inside the bar is nondecreasing on the labels. The test is: for every earlier sample `i` and later sample `j`, `label_i - tol_i <= label_j + tol_j`, with `tol = max(1000, label * 10 // 10000)`. When that fails, every nondecreasing quote misses at least one label.

`price_drop` is `(y_first / x_first) / (y_last / x_last)` on the positive labels. Below 1, the average price rises. `early` is the output at the last positive sample whose input is at most the mid-span, divided by the final output. Near 1, the output has arrived by mid-size.

`balance_ratio` is `max // min` over the positive raw balances. For a balancer pool the quote amplification is the stored `amp` word divided by `amp_precision`.

## Shape `concentrated`, three pools

Each pool stores two initialized ticks and `fee_pips` 3000. Inputs are a handful of raw units and outputs are huge. The kept ladder is `concentrated_out` on the stored sqrt price, liquidity, tick, and liquidity nets.

| Score | Name | Monotone | Drop | Early | Positive endpoints `(amount, chain_out)` | Tick | Liquidity |
|---|---|---|---|---|---|---|---|
| 799 | ladder | yes | 0.60 | — | `(2, 1158680615283)` … `(26, 25028473338221)` | -277830 | 326573842 |
| 805 | hyperbola | yes | 1.11 | — | `(3, 5506594068374397)` … `(7, 11602516301498584)` | -356392 | 1222137532 |
| 969 | ladder | yes | 1.14 | 0.60 | `(3, 1105673414458971)` … `(67, 21712732319658992)` | -339686 | 2265164208 |

The 799 series has positive amounts `2, 6, 13, 20, 24, 26`. Average price rises, then flattens. A falling-secant chord follows a falling price (`rocq/fit/Piecewise.v`, `rocq/fit/Minorant.v`). The 805 series has positive amounts `3, 5, 6, 7`. The output at amounts 5 and 6 is `9473406672875180`, then it jumps at 7. The 969 series is a mild drop on amounts `3, 6, 16, 33, 53, 63, 67`.

The stored ladder is the kept quote on 799 and 969. The hyperbola is closer on 805, at 8.05%. A cubic leftover on the ladder misses the holdout gate on these three.

## Shape `balancer`, two pools

Both are two-token stable balancer pools. The quote is `stable_swap_out` with the fee withheld from the input, denominator `WAD`, amplification `amp // amp_precision`.

| Score | Name | Monotone | Drop | Early | Endpoints | Quote amp | Raw balances |
|---|---|---|---|---|---|---|---|
| 7896 | balancer-stable | yes | 153.71 | 1.00 | `(21072000062336, 4609313837689779)` … `(210720000623367000, 299879388679735284)` | 90 (`90000/1000`) | `210720000623367`, `299900000012986840` |
| 9997 | hyperbola | no | 5586.49 | 2684.91 | `(39468502653373200, 39239991993356227)` … `(394685026533732000792, 70240870033530967)` | 500 (`500000/1000`) | `136411153842734074143`, `381978760275420446920` |
| 107136 | balancer-stable | no | 14474.65 | 0.62 | `(17987269426219950, 182665733058735389774)` … `(179872694262199504804, 126197009944514153226)` | 500, same pool | same balances |

The 7896 direction is monotone. The output is in by mid-size, and the average price falls about 154 times. The stored stable quote and the stored snapshot quote sit in the same place. The half-to-double balance window stays outside 10 basis points.

The 9997 and 107136 directions are the two ways through one pool. On 9997 the output rises and then collapses: the mid-span output is thousands of times the final output. On 107136 the final output is below the opening output. The monotone test fails on both, so every increasing quote misses the band. The kept hyperbola and balancer quote still fall along these labels.

## Shape `curve`, stable invariant, amplification 200, four coins, one pool

`balance_ratio` `1238996085354`. Raw balances `3875908442750072205455`, `3535960989`, `100457666829789295`, `4381041823336177479312`. One raw balance is about `10**12` smaller than the largest. Fee and amplification stay at the stored values in the mixed-precision search. All four directions are monotone. Fractions run `0.0001, 0.001, 0.01, 0.05, 0.1, 0.25, 0.5, 0.8, 0.95, 1`.

| Score | Name | Drop | Early | Endpoints | Mixed-precision training | Wave, before the gate |
|---|---|---|---|---|---|---|
| 764 | hyperbola | 1.13 | 0.56 | `(438104182333617747, 428928223260582025)` … `(4381041823336177479312, 3794908705597457305170)` | 3725 | still rising at mid-input |
| 1267 | hyperbola | 1.26 | 0.62 | `(10045766682978, 481184780984485410)` … `(100457666829789295, 3833409388406225494510)` | 4250 | 20 |
| 4012 | stable | 11.19 | 1.00 | `(5500339737560207350, 112380706489252)` … `(55003397375602073506272, 100414278011334502)` | 4290 | 24 |
| 4450 | hyperbola | 10.72 | 1.00 | `(5162593294260048327, 107693305278900)` … `(51625932942600483277974, 100414301774032654)` | 4121 | 17 |

The two high scores are exhausted by mid-size. The two low scores are close to a straight price. Every mixed alignment has a training score far above 10, so `stable_mixed_candidate` returns nothing. On the 4012 direction the stored stable quote is closer than the hyperbola.

A cubic leftover on the wave's training minimum, at tangent scale 1, moves 4450 from 17 to 13 and 1267 from 20 to 17. Both stay above 10, so `_accept_cap` returns nothing.

## Shape `curve`, stable invariant, amplification 500, four coins, one pool

`balance_ratio` `1189870120547`. Raw balances `7115830369027343515819`, `7272787883`, `46672045820941184388`, `8653672995058211518851`. The decimal gap matches the amplification-200 pool. All four directions are monotone. Two are almost straight (drop 1.04, early 0.52).

| Score | Name | Drop | Early | Endpoints | Mixed-precision training | Wave, before the gate |
|---|---|---|---|---|---|---|
| 215 | hyperbola | 1.04 | 0.52 | `(711583036902734351, 723418)` … `(7115830369027343515819, 6989102824)` | 1353 | still rising at mid-input |
| 251 | hyperbola | 1.04 | 0.52 | `(727278, 714806886749813982)` … `(7272787883, 6871442678249100813795)` | 1227 | still rising at mid-input |
| 1519 | hyperbola | 1.37 | 0.68 | `(865367299505821151, 990086)` … `(8653672995058211518851, 7242133142)` | 1789 | 117 |
| 1542 | hyperbola | 1.37 | 0.68 | `(865367299505821151, 973498704499267275)` … `(8653672995058211518851, 7086189245257558159597)` | 1686 | 108 |

The best mixed alignment is still hundreds of basis points on the training rows. The hyperbola is closer than the stored stable quote on every direction. The stored score is above 400, so the fee refinement and the joint ratio stay closed.

## Shape `curve`, stable invariant, amplification 2048, four coins, one pool

`balance_ratio` `496804079686380486655029332`. Raw balances `79583118604364041785`, `82895094`, `30221852412148791310`, `41182620885186000961034402059443014`. One raw balance is about `10**26` smaller than the largest. Three labeled directions, all monotone.

| Score | Name | Drop | Early | Endpoints | Mixed-precision training | Wave, before the gate |
|---|---|---|---|---|---|---|
| 1138 | hyperbola | 1.18 | 0.59 | `(8289, 9333073066556092)` … `(82895094, 79119316391687931734)` | 5088 | still rising at mid-input |
| 3606 | hyperbola | 3.29 | 1.00 | `(4118262088518600096103440205944, 27280)` … `(41182620885186000961034402059443014, 82831736)` | 4710 | 271 |
| 4024 | hyperbola | 3.86 | 1.00 | `(4118262088518600096103440205944, 30727544056741611)` … `(41182620885186000961034402059443014, 79524044345633878817)` | 5496 | 56 |

The direction at 1138 trades a few thousand raw units of the small coin into a large output. Precision `10**16` is inside the mixed search. The training floor stays above 5000 basis points.

## Shape `curve`, stable invariant, amplification 6000, three coins, one pool

`balance_ratio` 125. Raw balances `516882658366826`, `23725186421390`, `2970314033177734`. The three balances sit within a factor of 125. Three directions, all monotone. The stored stable quote is well above 400 basis points, so the fee refinement and both joint searches stay closed. Joint and fee probes on this pool bottomed around 84 to 804 basis points.

| Score | Name | Drop | Early | Endpoints |
|---|---|---|---|---|
| 1186 | hyperbola | 14.75 | 0.97 | `(48251390362, 34259132662)` … `(482513903621333, 23218897726130)` |
| 1250 | stable | 2.59 | 0.94 | `(115446134148, 131722225712)` … `(1154461341487055, 508224785507308)` |
| 4608 | hyperbola | 2.11 | 0.52 | `(54146404039, 76019252877)` … `(541464040397904, 360755130669661)` |

## Shape `curve`, stable invariant, amplification 100, two coins, one pool

`balance_ratio` 6. Raw balances `2226822135160121814574`, `14918880668780804670363`. The reserves match in scale. The hyperbola is closer than the stable formula on both directions. Both are monotone.

| Score | Name | Drop | Early | Endpoints | Wave, before the gate |
|---|---|---|---|---|---|
| 2581 | hyperbola | 1.97 | 0.89 | `(1255412165039985654, 434150601494383576)` … `(12554121650399856548221, 2201970551579885219215)` | 63 |
| 3493 | hyperbola | 3.27 | 1.00 | `(1685343898079944378, 4869460796153672252)` … `(16853438980799443786379, 14906315125325388630021)` | 159 |

A cubic leftover on the near-knee wave, at tangent scale 1, moves the 2581 series from 63 basis points to 11. The cap returns nothing, and the kept score stays 2581.

The same leftover with the tangent scale chosen by `loo_alpha_candidate` (`_ALPHAS`, worst left-out training knot, a tie keeping alpha 1) picks alpha 4 on that series and quotes every label at 4 basis points. The wide-knee leftover, under the same rule, stays around 14. The 3493 direction stays around 159. The published selector keeps the hyperbola at 2581. Alpha 4 is the training leave-one-out choice on this series. The measurement covers this series alone.

## Shape `curve`, gamma invariant, amplification 50000, two coins, two pools

The kept quote is the flat root (`flat-pair`). Both directions are monotone, with a small bow.

| Score | Name | Drop | Early | Balance ratio | Raw balances | Endpoints |
|---|---|---|---|---|---|---|
| 106 | flat-pair | 1.18 | 0.55 | 1720 | `20769477680844833546`, `12071049787014995` | `(2076947768084483, 896104580239)` … `(20769477680844833546, 7624032966411606)` |
| 107 | flat-pair | 1.26 | 0.58 | 2445 | `1166248777895637928`, `476944353829599` | `(47694435382, 106913525596842)` … `(476944353829599, 849207559463280580)` |

A fee-scale probe reaches a holdout of 53 and 63 basis points. A power-of-two grid on the amplification and gamma, and a flat fee-ppm grid, stay outside the gate. The price scale is the one `flat_scale` solves from the stored `d`. A small relative move of `d` stays outside the bar.

## Other measurements on this remainder

Scored on the series above, and still outside 10 basis points:

- Mixed decimal alignments on the four-coin pools in the tables. Training floors run from 1227 to 5496. The two four-coin pools that mixed precision does clear are inside the census in [`fit.md`](fit.md).
- Two hyperbolas in series, coordinates searched on the saturating directions. Training error stays in the thousands of basis points.
- A Hill quote `C / (1 + (K / x)^n)`.
- A wider four-parameter logistic, an asymmetric two-rate logistic, a parabolic bump on the logistic, a straight opening plus an exponential tail, an unrestricted sharpness sweep, and a third wave term `[u(1-u)]^2`.
- Sharpness 18000 or 22000. The grid in the selector is `(8000, 12000, 16000, 24000)`.
- Leave-one-out over the sharpness of the logistic wave.
- A triangular lift of the endpoint hyperbola.
- The sum of leave-one-out errors in place of the worst left-out knot.
- A fee grid on the stored balances alone.
- A three-parameter fractional linear, and a two-parameter hyperbola minimax.
- A one-coin balance scale outside `[5000, 20000]` ppm.
- Joint exponents outside `-2 .. 2` on four coins. Those ratios stayed in the thousands of basis points.
- A second, finer pass of the fee-refinement coordinate search.
- A stable quote with free reserves and a free amplification.
- A gamma search on top of the three-coin reserve identity. `gamma * 2` and `gamma * 8` tighten the identity and quote about 40 to 48 basis points on the pools the stored gamma already fits.
- More than 255 Newton steps on `stable_d`. The four-coin pool that mixed precision fits is fit by precision `10**16` on the tiny coin.

The falling labels on the amplification-500 balancer pool fail the monotone interval test for every increasing family.
