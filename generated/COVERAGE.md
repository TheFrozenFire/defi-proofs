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
  - L110: Backward quote
  - L183: Concavity
  - L233: Marginal price
  - L316: Accrued fee
  - L359: Second submission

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
| Theorem | `depletion_input_reserve` | 117 |
| Theorem | `depletion_output_reserve` | 135 |
| Theorem | `depletion_combined` | 150 |
| Theorem | `cp_backward_monotone` | 164 |
| Theorem | `cp_subadditive` | 188 |
| Theorem | `cp_midpoint_concave` | 209 |
| Theorem | `cp_spot_upper` | 237 |
| Theorem | `cp_gap_exact` | 251 |
| Theorem | `cp_gap_quadratic` | 261 |
| Theorem | `cp_average_rate_decreasing` | 276 |
| Theorem | `cp_marginal_decreasing` | 293 |
| Theorem | `fee_product_growth` | 327 |
| Theorem | `fee_round_trip_shortfall` | 339 |
| Theorem | `fee_shortfall_factors` | 346 |
| Theorem | `fee_round_trip_exact` | 353 |
| Theorem | `fee_den_drops_input` | 369 |
| Theorem | `fee_residual_output` | 374 |
| Theorem | `fee_den_pos` | 379 |
| Theorem | `retained_den2_pos` | 390 |
| Theorem | `retained_split_gap` | 407 |
| Theorem | `retained_split_gap_pos` | 418 |
| Theorem | `retained_split_pays_less` | 429 |
| Theorem | `retained_split_no_gap_without_fee` | 444 |
| Theorem | `retained_split_no_gap_on_zero_piece` | 455 |
| Theorem | `retained_order_denominators_differ` | 470 |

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

- L9: Stable Swap
  - L31: Peg and the product limit
  - L101: Open comparison

| Kind | Name | Line |
|---|---|---:|
| Theorem | `stable_peg` | 37 |
| Theorem | `stable_zero_A_equation` | 44 |
| Theorem | `stable_zero_A_same_product` | 58 |
| Theorem | `product_output_is_constant_product` | 89 |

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

- L9: One Hyperbola
  - L21: Shape
  - L153: Two samples determine the curve
  - L326: Backward input

| Kind | Name | Line |
|---|---|---:|
| Theorem | `hyp_below_asymptote` | 23 |
| Theorem | `hyp_monotone` | 46 |
| Theorem | `hyp_strict_mono` | 61 |
| Theorem | `hyp_secant_identity` | 79 |
| Theorem | `hyp_secants_fall` | 96 |
| Theorem | `hyp_secant_ge_right_derivative` | 117 |
| Theorem | `hyp_left_derivative_ge_secant` | 135 |
| Lemma | `hyp_endpoint_clear` | 167 |
| Lemma | `hyp_gap_is_cross` | 175 |
| Lemma | `hyp_N_from_curve` | 184 |
| Lemma | `hyp_cross_from_curve` | 204 |
| Theorem | `hyperbola_third_point` | 239 |
| Theorem | `hyperbola_off_curve` | 258 |
| Theorem | `hyperbola_output_unique` | 271 |
| Theorem | `two_point_positive` | 283 |
| Theorem | `two_point_monotone` | 302 |
| Theorem | `hyp_backward` | 328 |
| Theorem | `hyp_backward_monotone` | 336 |
| Theorem | `hyp_backward_strict` | 351 |
| Theorem | `two_point_backward` | 369 |
| Theorem | `hyp_three_concave` | 393 |

## `fit/Join.v`

- L10: Joining Two Concave Pieces
  - L18: Two linear pieces
  - L129: Two hyperbolic pieces

| Kind | Name | Line |
|---|---|---:|
| Lemma | `left_chord_gap` | 20 |
| Lemma | `right_chord_gap` | 37 |
| Theorem | `linear_kink_cross` | 57 |
| Theorem | `hyp_values_meet` | 131 |
| Theorem | `hyp_join_slopes` | 156 |
| Theorem | `hyp_join_concave` | 212 |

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

- L11: Concave Minorants
  - L21: Averages fall along a concave chain from the origin
  - L166: The extension cap
  - L190: A witness with no greatest minorant

| Kind | Name | Line |
|---|---|---:|
| Lemma | `origin_drop_first` | 23 |
| Lemma | `avgs_fall` | 72 |
| Theorem | `terminal_under_knot` | 133 |
| Theorem | `minorant_terminal_le_sample` | 151 |
| Theorem | `slope_iff_under_extension` | 171 |
| Theorem | `sample_slopes_rise` | 197 |
| Theorem | `ray_is_concave` | 208 |
| Theorem | `greedy_is_concave` | 214 |
| Theorem | `ray_under_samples` | 220 |
| Theorem | `greedy_under_samples` | 226 |
| Theorem | `ray_and_greedy_incomparable` | 232 |
| Lemma | `rises_to_nine` | 238 |
| Theorem | `efficiency_prefix_caps_terminal` | 251 |
| Theorem | `no_pointwise_greatest_minorant` | 284 |
| Theorem | `binding_average_is_seven` | 310 |
| Theorem | `ray_meets_capacity` | 328 |
| Theorem | `greedy_below_capacity` | 334 |
| Theorem | `ray_piece_concave` | 344 |

## `fit/Piecewise.v`

- L10: Piecewise-Linear Fit
  - L22: Chains
  - L186: Three knots
  - L222: The chord under-quotes a concave curve
  - L268: Backward cost
  - L309: Flat tail

| Kind | Name | Line |
|---|---|---:|
| Lemma | `last_one` | 42 |
| Lemma | `last_cons` | 46 |
| Lemma | `chain_cons3_tail` | 51 |
| Lemma | `chain_ok_suffix` | 61 |
| Lemma | `last_x_ge` | 74 |
| Lemma | `chord_le_head` | 99 |
| Lemma | `chain_end_y` | 165 |
| Theorem | `span_left_ge_long` | 188 |
| Theorem | `span_long_ge_right` | 201 |
| Theorem | `three_increasing` | 214 |
| Theorem | `concave_above_chord` | 227 |
| Theorem | `chord_point_balances` | 240 |
| Theorem | `interpolant_under_concave` | 256 |
| Theorem | `swap_slopes_rise` | 274 |
| Theorem | `inverse_on_piece` | 284 |
| Theorem | `inverse_unique_on_piece` | 297 |
| Theorem | `flat_tail_slope` | 311 |
| Theorem | `flat_tail_constant` | 322 |
| Theorem | `flat_tail_capacity` | 333 |
| Theorem | `flat_tail_constant_ends` | 344 |
| Theorem | `flat_above_capacity` | 356 |
| Theorem | `origin_extension` | 371 |

## `route/Basket.v`

- L9: Basket Count

| Kind | Name | Line |
|---|---|---:|
| Theorem | `support_monotone` | 30 |
| Theorem | `zero_count_supported` | 35 |
| Theorem | `negative_holding_supports_no_nonnegative` | 39 |
| Theorem | `past_last_fails` | 51 |
| Theorem | `nonnegative_count_needs_holding` | 64 |
| Theorem | `negative_count_means_negative_holding` | 73 |
| Theorem | `last_count_is_div` | 87 |
| Theorem | `div_negative_iff_holding` | 102 |
| Theorem | `last_count_monotone` | 122 |
| Theorem | `count_is_min` | 143 |
| Theorem | `slack_leg` | 175 |
| Theorem | `binding_leg` | 188 |
| Theorem | `basket_count_monotone` | 202 |
| Theorem | `fixed_cost_comparison` | 224 |
| Theorem | `uneven_split_lowers_the_count` | 231 |

## `route/Hub.v`

- L10: Hub Labels
  - L35: The nested quote
  - L119: Indexed choice
  - L175: Witnesses

| Kind | Name | Line |
|---|---|---:|
| Theorem | `two_hub_zero` | 37 |
| Theorem | `two_hub_den_pos` | 45 |
| Theorem | `two_hub_monotone` | 63 |
| Theorem | `two_hub_strict_monotone` | 91 |
| Theorem | `label_choice_admits_both` | 128 |
| Theorem | `label_choice_order` | 136 |
| Theorem | `added_label_cannot_lower` | 140 |
| Theorem | `label_choice_is_one_candidate` | 146 |
| Theorem | `larger_cross_wins` | 167 |
| Theorem | `direction_quotes_differ` | 180 |
| Theorem | `hub_winner_depends_on_size` | 188 |
| Theorem | `hub_order_differs` | 198 |
| Theorem | `hub_index_misses_outside_bridge` | 209 |

## `route/Impact.v`

- L9: Impact Ceiling

| Kind | Name | Line |
|---|---|---:|
| Theorem | `impact_ceiling_iff` | 25 |
| Theorem | `impact_ceiling_input` | 32 |
| Theorem | `impact_ceiling_output` | 45 |
| Theorem | `impact_output_under_ceiling` | 60 |

## `route/Ledger.v`

- L9: Trading-Set Ledger
  - L73: Round trip
  - L130: Separate quotes
  - L163: Three coins

| Kind | Name | Line |
|---|---|---:|
| Theorem | `trading_input_step` | 28 |
| Theorem | `trading_set_combines` | 36 |
| Theorem | `trading_set_either_order` | 43 |
| Theorem | `trading_set_sum_commutes` | 55 |
| Theorem | `trading_set_on_level` | 64 |
| Theorem | `trading_set_round_trip` | 85 |
| Theorem | `trading_set_round_trip_exact` | 91 |
| Theorem | `trading_set_round_trip_den_pos` | 99 |
| Theorem | `trading_set_round_trip_pos` | 113 |
| Lemma | `fee_num_as_cp` | 136 |
| Lemma | `fee_den_as_cp` | 140 |
| Theorem | `separate_quotes_exceed_net` | 145 |
| Theorem | `three_coin_orders_differ` | 171 |

## `route/Leontief.v`

- L11: Leontief Mint
  - L95: Several input caps
  - L161: Two legs
  - L253: One budget, any number of legs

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
| Theorem | `leontief_leg_monotone` | 168 |
| Theorem | `leontief_below_balance` | 199 |
| Theorem | `leontief_above_balance` | 211 |
| Lemma | `nleg_tight_leg` | 265 |
| Theorem | `nleg_balance_maximizes` | 336 |

## `route/MultiHop.v`

- L9: Multi-Hop
  - L88: Monotone quote

| Kind | Name | Line |
|---|---|---:|
| Theorem | `compose_subadditive` | 17 |
| Theorem | `two_hop_subadditive` | 43 |
| Theorem | `hop_zero_input` | 90 |
| Theorem | `hop_den_pos` | 96 |
| Theorem | `hop_monotone` | 119 |
| Theorem | `hop_strict_monotone` | 140 |

## `route/Routing.v`

- L8: Latency On Two Roads
  - L104: A cross link

| Kind | Name | Line |
|---|---|---:|
| Theorem | `linear_social_gap` | 37 |
| Theorem | `pigou_cost_poly` | 43 |
| Theorem | `pigou_cost_gap` | 47 |
| Theorem | `pigou_cost_at_least_three` | 51 |
| Theorem | `pigou_unique_minimum` | 60 |
| Theorem | `pigou_costs` | 73 |
| Theorem | `pigou_ratio` | 77 |
| Theorem | `pigou_linear_corner_ties` | 81 |
| Theorem | `pigou_constant_corner_loses` | 85 |
| Theorem | `pigou_split_latencies_differ` | 89 |
| Theorem | `pigou_optimum_equalizes_marginals` | 95 |
| Theorem | `pigou_equilibrium_marginals_differ` | 99 |
| Theorem | `braess_split` | 110 |
| Theorem | `braess_cross` | 115 |
| Theorem | `braess_cross_raises_the_latency` | 121 |

## `route/Split.v`

- L9: Budget Split
  - L16: Output ratio

| Kind | Name | Line |
|---|---|---:|
| Theorem | `cp_split_ratio_monotone` | 18 |
| Theorem | `cp_split_ratio_strict` | 49 |

## `search/Bisect.v`

- L9: Bisect on the Basket
  - L19: One budget
  - L150: Backward from the output
  - L173: Two budgets

| Kind | Name | Line |
|---|---|---:|
| Lemma | `strict_mono_le` | 21 |
| Theorem | `threshold_exists` | 37 |
| Theorem | `threshold_unique` | 70 |
| Theorem | `bisection_terminal` | 95 |
| Lemma | `mid_strict_between` | 112 |
| Theorem | `bisection_shrinks_the_bracket` | 133 |
| Theorem | `basket_backward_monotone` | 156 |
| Theorem | `joint_threshold_is_min` | 177 |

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

_225 theorems/lemmas/corollaries/examples across 22 files._
