# Coverage table of contents

Generated from `(** * *)` section comments and named results
in the Rocq tree.  Do not edit by hand.

## `curve/Concentrated.v`

- L9: Concentrated Liquidity
  - L16: One tick
  - L35: Scaled virtual reserves

| Kind | Name | Line |
|---|---|---:|
| Theorem | `tick_is_constant_product` | 18 |
| Theorem | `tick_subadditive` | 25 |
| Theorem | `scaled_reserves_upper` | 43 |
| Theorem | `scaled_reserves_lower` | 59 |

## `curve/ConstantProduct.v`

- L8: Constant Product
  - L25: Shape
  - L81: Invariant and inverse
  - L110: Concavity
  - L160: Marginal price
  - L243: Accrued fee

| Kind | Name | Line |
|---|---|---:|
| Theorem | `cp_zero_input` | 28 |
| Theorem | `cp_den_pos` | 33 |
| Theorem | `cp_bounded` | 42 |
| Theorem | `cp_monotone` | 54 |
| Theorem | `cp_strict_monotone` | 68 |
| Theorem | `cp_invariant` | 85 |
| Theorem | `cp_inverse_round_trip` | 95 |
| Theorem | `cp_forward_of_inverse` | 105 |
| Theorem | `cp_subadditive` | 115 |
| Theorem | `cp_midpoint_concave` | 136 |
| Theorem | `cp_spot_upper` | 164 |
| Theorem | `cp_gap_exact` | 178 |
| Theorem | `cp_gap_quadratic` | 188 |
| Theorem | `cp_average_rate_decreasing` | 203 |
| Theorem | `cp_marginal_decreasing` | 220 |
| Theorem | `fee_product_growth` | 254 |
| Theorem | `fee_round_trip_shortfall` | 266 |
| Theorem | `fee_shortfall_factors` | 273 |
| Theorem | `fee_round_trip_exact` | 280 |

## `curve/CubicStable.v`

- L8: Cubic Stable Invariant

| Kind | Name | Line |
|---|---|---:|
| Theorem | `cubic_inv_factored` | 21 |
| Lemma | `cubic_quad_nonneg` | 27 |
| Theorem | `cubic_inv_increasing_a` | 47 |
| Theorem | `cubic_preserving_shrinks` | 71 |

## `curve/MultiTick.v`

- L10: Across a Tick Boundary

| Kind | Name | Line |
|---|---|---:|
| Theorem | `kink_second_tick_under_tangent` | 22 |
| Theorem | `kink_bound_fails_when_slope_rises` | 70 |

## `curve/StableSwap.v`

- L8: Stable Swap
  - L30: Peg and the product limit
  - L98: Open comparison

| Kind | Name | Line |
|---|---|---:|
| Theorem | `stable_peg` | 36 |
| Theorem | `stable_zero_A_equation` | 43 |
| Theorem | `stable_zero_A_same_product` | 57 |
| Theorem | `product_output_is_constant_product` | 88 |

## `curve/WeightedPool.v`

- L8: Weighted Pool
  - L18: Equal exponents
  - L44: Trades along the invariant
  - L87: Marginal price

| Kind | Name | Line |
|---|---|---:|
| Theorem | `equal_exponents_collapse` | 20 |
| Theorem | `unit_weights_are_product` | 37 |
| Theorem | `preserving_output_unique` | 47 |
| Theorem | `preserving_output_shrinks` | 64 |
| Theorem | `weight_marginal_falls` | 97 |

## `fit/Hyperbola.v`

- L8: One Hyperbola
  - L37: Shape
  - L169: Two samples determine the curve
  - L342: Backward input

| Kind | Name | Line |
|---|---|---:|
| Lemma | `le_cancel_pos_r` | 20 |
| Lemma | `eq_cancel_pos_r` | 30 |
| Theorem | `hyp_below_asymptote` | 39 |
| Theorem | `hyp_monotone` | 62 |
| Theorem | `hyp_strict_mono` | 77 |
| Theorem | `hyp_secant_identity` | 95 |
| Theorem | `hyp_secants_fall` | 112 |
| Theorem | `hyp_secant_ge_right_derivative` | 133 |
| Theorem | `hyp_left_derivative_ge_secant` | 151 |
| Lemma | `hyp_endpoint_clear` | 183 |
| Lemma | `hyp_gap_is_cross` | 191 |
| Lemma | `hyp_N_from_curve` | 200 |
| Lemma | `hyp_cross_from_curve` | 220 |
| Theorem | `hyperbola_third_point` | 255 |
| Theorem | `hyperbola_off_curve` | 274 |
| Theorem | `hyperbola_output_unique` | 287 |
| Theorem | `two_point_positive` | 299 |
| Theorem | `two_point_monotone` | 318 |
| Theorem | `hyp_backward` | 344 |
| Theorem | `hyp_backward_monotone` | 352 |
| Theorem | `hyp_backward_strict` | 367 |
| Theorem | `two_point_backward` | 385 |
| Theorem | `hyp_three_concave` | 409 |

## `fit/Join.v`

- L9: Joining Two Concave Pieces
  - L36: Two linear pieces
  - L147: Two hyperbolic pieces

| Kind | Name | Line |
|---|---|---:|
| Lemma | `ratio_ge_trans` | 17 |
| Lemma | `left_chord_gap` | 38 |
| Lemma | `right_chord_gap` | 55 |
| Theorem | `linear_kink_cross` | 75 |
| Theorem | `hyp_values_meet` | 149 |
| Theorem | `hyp_join_slopes` | 174 |
| Theorem | `hyp_join_concave` | 230 |

## `fit/Merge.v`

- L10: Slope Merge
  - L216: The pointwise maximum can kink upward

| Kind | Name | Line |
|---|---|---:|
| Lemma | `min_window_grows` | 28 |
| Theorem | `cap_increment_bounded` | 39 |
| Lemma | `exchange_gain` | 57 |
| Theorem | `greedy_dominates_split` | 67 |
| Theorem | `greedy_knots_concave` | 172 |
| Theorem | `separate_curves_are_concave` | 221 |
| Theorem | `pointwise_max_values` | 228 |
| Theorem | `pointwise_max_kinks_up` | 234 |

## `fit/Minorant.v`

- L10: Concave Minorants
  - L20: Averages fall along a concave chain from the origin
  - L165: The extension cap
  - L189: A witness with no greatest minorant

| Kind | Name | Line |
|---|---|---:|
| Lemma | `origin_drop_first` | 22 |
| Lemma | `avgs_fall` | 71 |
| Theorem | `terminal_under_knot` | 132 |
| Theorem | `minorant_terminal_le_sample` | 150 |
| Theorem | `slope_iff_under_extension` | 170 |
| Theorem | `sample_slopes_rise` | 196 |
| Theorem | `ray_is_concave` | 207 |
| Theorem | `greedy_is_concave` | 213 |
| Theorem | `ray_under_samples` | 219 |
| Theorem | `greedy_under_samples` | 225 |
| Theorem | `ray_and_greedy_incomparable` | 231 |
| Lemma | `rises_to_nine` | 237 |
| Theorem | `efficiency_prefix_caps_terminal` | 250 |
| Theorem | `no_pointwise_greatest_minorant` | 283 |
| Theorem | `binding_average_is_seven` | 309 |
| Theorem | `ray_meets_capacity` | 327 |
| Theorem | `greedy_below_capacity` | 333 |
| Theorem | `ray_piece_concave` | 343 |

## `fit/Piecewise.v`

- L9: Piecewise-Linear Fit
  - L31: Chains
  - L195: Three knots
  - L231: The chord under-quotes a concave curve
  - L277: Backward cost
  - L337: Flat tail

| Kind | Name | Line |
|---|---|---:|
| Lemma | `le_cancel_pos_r` | 21 |
| Lemma | `last_one` | 51 |
| Lemma | `last_cons` | 55 |
| Lemma | `chain_cons3_tail` | 60 |
| Lemma | `chain_ok_suffix` | 70 |
| Lemma | `last_x_ge` | 83 |
| Lemma | `chord_le_head` | 108 |
| Lemma | `chain_end_y` | 174 |
| Theorem | `span_left_ge_long` | 197 |
| Theorem | `span_long_ge_right` | 210 |
| Theorem | `three_increasing` | 223 |
| Theorem | `concave_above_chord` | 236 |
| Theorem | `chord_point_balances` | 249 |
| Theorem | `interpolant_under_concave` | 265 |
| Theorem | `ratio_ge_trans` | 279 |
| Theorem | `swap_slopes_rise` | 302 |
| Theorem | `inverse_on_piece` | 312 |
| Theorem | `inverse_unique_on_piece` | 325 |
| Theorem | `flat_tail_slope` | 339 |
| Theorem | `flat_tail_constant` | 350 |
| Theorem | `flat_tail_capacity` | 361 |
| Theorem | `flat_tail_constant_ends` | 372 |
| Theorem | `flat_above_capacity` | 384 |
| Theorem | `origin_extension` | 399 |

## `route/Depletion.v`

- L8: Depletion

| Kind | Name | Line |
|---|---|---:|
| Theorem | `depletion_input_reserve` | 15 |
| Theorem | `depletion_output_reserve` | 33 |
| Theorem | `depletion_combined` | 48 |

## `route/Impact.v`

- L9: Impact Ceiling

| Kind | Name | Line |
|---|---|---:|
| Theorem | `impact_ceiling_iff` | 25 |
| Theorem | `impact_ceiling_input` | 32 |
| Theorem | `impact_ceiling_output` | 44 |
| Theorem | `impact_output_under_ceiling` | 58 |

## `route/Leontief.v`

- L11: Leontief Mint
  - L95: Several input caps
  - L161: One budget, any number of legs

| Kind | Name | Line |
|---|---|---:|
| Lemma | `exists_component_le` | 37 |
| Lemma | `Forall_nth` | 67 |
| Lemma | `Forall2_nth` | 80 |
| Lemma | `list_min_in` | 97 |
| Lemma | `list_min_le_in` | 112 |
| Theorem | `le_every_cap` | 126 |
| Theorem | `past_the_min_breaks_a_cap` | 136 |
| Theorem | `need_downward_closed` | 149 |
| Theorem | `nleg_balance_maximizes` | 174 |

## `route/MultiHop.v`

- L9: Multi-Hop

| Kind | Name | Line |
|---|---|---:|
| Theorem | `compose_subadditive` | 15 |
| Theorem | `two_hop_subadditive` | 41 |

## `route/Split.v`

- L9: Budget Split
  - L27: Output ratio
  - L96: Leontief mint

| Kind | Name | Line |
|---|---|---:|
| Lemma | `le_cancel_pos_r` | 17 |
| Theorem | `cp_split_ratio_monotone` | 29 |
| Theorem | `cp_split_ratio_strict` | 60 |
| Theorem | `leontief_leg_monotone` | 100 |
| Theorem | `leontief_below_balance` | 133 |
| Theorem | `leontief_above_balance` | 148 |

## `search/Bisect.v`

- L9: Bisect on the Basket
  - L19: One budget
  - L150: Backward from the output
  - L193: Two budgets

| Kind | Name | Line |
|---|---|---:|
| Lemma | `strict_mono_le` | 21 |
| Theorem | `threshold_exists` | 37 |
| Theorem | `threshold_unique` | 70 |
| Theorem | `bisection_terminal` | 95 |
| Lemma | `mid_strict_between` | 112 |
| Theorem | `bisection_shrinks_the_bracket` | 133 |
| Theorem | `cp_backward_monotone` | 157 |
| Theorem | `basket_backward_monotone` | 176 |
| Theorem | `joint_threshold_is_min` | 197 |

## `search/Conduit.v`

- L10: Pair Conduit
  - L19: Pick the best action
  - L60: Split across two copies

| Kind | Name | Line |
|---|---|---:|
| Lemma | `best_quote_in` | 31 |
| Theorem | `best_quote_dominates` | 46 |
| Theorem | `corner_split_is_first_leg` | 65 |
| Theorem | `parallel_copies_dominate` | 78 |
| Theorem | `parallel_split_beats_corner` | 91 |

## `search/Ranking.v`

- L10: Ranking Candidates
  - L50: The candidate set

| Kind | Name | Line |
|---|---|---:|
| Theorem | `capacity_efficiency_diverge` | 21 |
| Theorem | `multileg_beats_direct` | 38 |
| Theorem | `candidate_order_irrelevant` | 52 |
| Theorem | `dropping_a_better_candidate_loses` | 58 |

_160 theorems/lemmas/corollaries/examples across 19 files._
