# Print Assumptions snapshot — DeFiProofs

**Headline:** all 225 named results are **Closed under the global context** — **0 load-bearing axioms** across the whole corpus.

Captured for 225 results across 22 files.

Counts:

- **axioms_total** — every entry under `Axioms:` for the result.
- **axioms_load_bearing** — total minus kernel primitives (KERNEL_AXIOM_PREFIXES). For a pure-stdlib tree the prefix set is empty and load-bearing == total.

## Basket.v

| Theorem | Line | total | load-bearing | status |
|---|---:|---:|---:|---|
| `support_monotone` | 30 | 0 | 0 | OK |
| `zero_count_supported` | 35 | 0 | 0 | OK |
| `negative_holding_supports_no_nonnegative` | 39 | 0 | 0 | OK |
| `past_last_fails` | 51 | 0 | 0 | OK |
| `nonnegative_count_needs_holding` | 64 | 0 | 0 | OK |
| `negative_count_means_negative_holding` | 73 | 0 | 0 | OK |
| `last_count_is_div` | 87 | 0 | 0 | OK |
| `div_negative_iff_holding` | 102 | 0 | 0 | OK |
| `last_count_monotone` | 122 | 0 | 0 | OK |
| `count_is_min` | 143 | 0 | 0 | OK |
| `slack_leg` | 175 | 0 | 0 | OK |
| `binding_leg` | 188 | 0 | 0 | OK |
| `basket_count_monotone` | 202 | 0 | 0 | OK |
| `fixed_cost_comparison` | 224 | 0 | 0 | OK |
| `uneven_split_lowers_the_count` | 231 | 0 | 0 | OK |

## Bisect.v

| Theorem | Line | total | load-bearing | status |
|---|---:|---:|---:|---|
| `strict_mono_le` | 21 | 0 | 0 | OK |
| `threshold_exists` | 37 | 0 | 0 | OK |
| `threshold_unique` | 70 | 0 | 0 | OK |
| `bisection_terminal` | 95 | 0 | 0 | OK |
| `mid_strict_between` | 112 | 0 | 0 | OK |
| `bisection_shrinks_the_bracket` | 133 | 0 | 0 | OK |
| `basket_backward_monotone` | 156 | 0 | 0 | OK |
| `joint_threshold_is_min` | 177 | 0 | 0 | OK |

## Concentrated.v

| Theorem | Line | total | load-bearing | status |
|---|---:|---:|---:|---|
| `tick_is_constant_product` | 18 | 0 | 0 | OK |
| `tick_subadditive` | 25 | 0 | 0 | OK |
| `scaled_reserves_upper` | 43 | 0 | 0 | OK |
| `scaled_reserves_lower` | 59 | 0 | 0 | OK |

## Conduit.v

| Theorem | Line | total | load-bearing | status |
|---|---:|---:|---:|---|
| `best_quote_in` | 31 | 0 | 0 | OK |
| `best_quote_dominates` | 46 | 0 | 0 | OK |
| `corner_split_is_first_leg` | 65 | 0 | 0 | OK |
| `parallel_copies_dominate` | 78 | 0 | 0 | OK |
| `parallel_split_beats_corner` | 91 | 0 | 0 | OK |

## ConstantProduct.v

| Theorem | Line | total | load-bearing | status |
|---|---:|---:|---:|---|
| `cp_zero_input` | 28 | 0 | 0 | OK |
| `cp_den_pos` | 33 | 0 | 0 | OK |
| `cp_bounded` | 42 | 0 | 0 | OK |
| `cp_monotone` | 54 | 0 | 0 | OK |
| `cp_strict_monotone` | 68 | 0 | 0 | OK |
| `cp_invariant` | 85 | 0 | 0 | OK |
| `cp_inverse_round_trip` | 95 | 0 | 0 | OK |
| `cp_forward_of_inverse` | 105 | 0 | 0 | OK |
| `depletion_input_reserve` | 117 | 0 | 0 | OK |
| `depletion_output_reserve` | 135 | 0 | 0 | OK |
| `depletion_combined` | 150 | 0 | 0 | OK |
| `cp_backward_monotone` | 164 | 0 | 0 | OK |
| `cp_subadditive` | 188 | 0 | 0 | OK |
| `cp_midpoint_concave` | 209 | 0 | 0 | OK |
| `cp_spot_upper` | 237 | 0 | 0 | OK |
| `cp_gap_exact` | 251 | 0 | 0 | OK |
| `cp_gap_quadratic` | 261 | 0 | 0 | OK |
| `cp_average_rate_decreasing` | 276 | 0 | 0 | OK |
| `cp_marginal_decreasing` | 293 | 0 | 0 | OK |
| `fee_product_growth` | 327 | 0 | 0 | OK |
| `fee_round_trip_shortfall` | 339 | 0 | 0 | OK |
| `fee_shortfall_factors` | 346 | 0 | 0 | OK |
| `fee_round_trip_exact` | 353 | 0 | 0 | OK |
| `fee_den_drops_input` | 369 | 0 | 0 | OK |
| `fee_residual_output` | 374 | 0 | 0 | OK |
| `fee_den_pos` | 379 | 0 | 0 | OK |
| `retained_den2_pos` | 390 | 0 | 0 | OK |
| `retained_split_gap` | 407 | 0 | 0 | OK |
| `retained_split_gap_pos` | 418 | 0 | 0 | OK |
| `retained_split_pays_less` | 429 | 0 | 0 | OK |
| `retained_split_no_gap_without_fee` | 444 | 0 | 0 | OK |
| `retained_split_no_gap_on_zero_piece` | 455 | 0 | 0 | OK |
| `retained_order_denominators_differ` | 470 | 0 | 0 | OK |

## CubicStable.v

| Theorem | Line | total | load-bearing | status |
|---|---:|---:|---:|---|
| `cubic_inv_factored` | 21 | 0 | 0 | OK |
| `cubic_quad_nonneg` | 27 | 0 | 0 | OK |
| `cubic_inv_increasing_a` | 47 | 0 | 0 | OK |
| `cubic_preserving_shrinks` | 71 | 0 | 0 | OK |

## Hub.v

| Theorem | Line | total | load-bearing | status |
|---|---:|---:|---:|---|
| `two_hub_zero` | 37 | 0 | 0 | OK |
| `two_hub_den_pos` | 45 | 0 | 0 | OK |
| `two_hub_monotone` | 63 | 0 | 0 | OK |
| `two_hub_strict_monotone` | 91 | 0 | 0 | OK |
| `label_choice_admits_both` | 128 | 0 | 0 | OK |
| `label_choice_order` | 136 | 0 | 0 | OK |
| `added_label_cannot_lower` | 140 | 0 | 0 | OK |
| `label_choice_is_one_candidate` | 146 | 0 | 0 | OK |
| `larger_cross_wins` | 167 | 0 | 0 | OK |
| `direction_quotes_differ` | 180 | 0 | 0 | OK |
| `hub_winner_depends_on_size` | 188 | 0 | 0 | OK |
| `hub_order_differs` | 198 | 0 | 0 | OK |
| `hub_index_misses_outside_bridge` | 209 | 0 | 0 | OK |

## Hyperbola.v

| Theorem | Line | total | load-bearing | status |
|---|---:|---:|---:|---|
| `hyp_below_asymptote` | 23 | 0 | 0 | OK |
| `hyp_monotone` | 46 | 0 | 0 | OK |
| `hyp_strict_mono` | 61 | 0 | 0 | OK |
| `hyp_secant_identity` | 79 | 0 | 0 | OK |
| `hyp_secants_fall` | 96 | 0 | 0 | OK |
| `hyp_secant_ge_right_derivative` | 117 | 0 | 0 | OK |
| `hyp_left_derivative_ge_secant` | 135 | 0 | 0 | OK |
| `hyp_endpoint_clear` | 167 | 0 | 0 | OK |
| `hyp_gap_is_cross` | 175 | 0 | 0 | OK |
| `hyp_N_from_curve` | 184 | 0 | 0 | OK |
| `hyp_cross_from_curve` | 204 | 0 | 0 | OK |
| `hyperbola_third_point` | 239 | 0 | 0 | OK |
| `hyperbola_off_curve` | 258 | 0 | 0 | OK |
| `hyperbola_output_unique` | 271 | 0 | 0 | OK |
| `two_point_positive` | 283 | 0 | 0 | OK |
| `two_point_monotone` | 302 | 0 | 0 | OK |
| `hyp_backward` | 328 | 0 | 0 | OK |
| `hyp_backward_monotone` | 336 | 0 | 0 | OK |
| `hyp_backward_strict` | 351 | 0 | 0 | OK |
| `two_point_backward` | 369 | 0 | 0 | OK |
| `hyp_three_concave` | 393 | 0 | 0 | OK |

## Impact.v

| Theorem | Line | total | load-bearing | status |
|---|---:|---:|---:|---|
| `impact_ceiling_iff` | 25 | 0 | 0 | OK |
| `impact_ceiling_input` | 32 | 0 | 0 | OK |
| `impact_ceiling_output` | 45 | 0 | 0 | OK |
| `impact_output_under_ceiling` | 60 | 0 | 0 | OK |

## Join.v

| Theorem | Line | total | load-bearing | status |
|---|---:|---:|---:|---|
| `left_chord_gap` | 20 | 0 | 0 | OK |
| `right_chord_gap` | 37 | 0 | 0 | OK |
| `linear_kink_cross` | 57 | 0 | 0 | OK |
| `hyp_values_meet` | 131 | 0 | 0 | OK |
| `hyp_join_slopes` | 156 | 0 | 0 | OK |
| `hyp_join_concave` | 212 | 0 | 0 | OK |

## Ledger.v

| Theorem | Line | total | load-bearing | status |
|---|---:|---:|---:|---|
| `trading_input_step` | 28 | 0 | 0 | OK |
| `trading_set_combines` | 36 | 0 | 0 | OK |
| `trading_set_either_order` | 43 | 0 | 0 | OK |
| `trading_set_sum_commutes` | 55 | 0 | 0 | OK |
| `trading_set_on_level` | 64 | 0 | 0 | OK |
| `trading_set_round_trip` | 85 | 0 | 0 | OK |
| `trading_set_round_trip_exact` | 91 | 0 | 0 | OK |
| `trading_set_round_trip_den_pos` | 99 | 0 | 0 | OK |
| `trading_set_round_trip_pos` | 113 | 0 | 0 | OK |
| `fee_num_as_cp` | 136 | 0 | 0 | OK |
| `fee_den_as_cp` | 140 | 0 | 0 | OK |
| `separate_quotes_exceed_net` | 145 | 0 | 0 | OK |
| `three_coin_orders_differ` | 171 | 0 | 0 | OK |

## Leontief.v

| Theorem | Line | total | load-bearing | status |
|---|---:|---:|---:|---|
| `exists_component_le` | 37 | 0 | 0 | OK |
| `Forall_nth` | 67 | 0 | 0 | OK |
| `Forall2_nth` | 80 | 0 | 0 | OK |
| `list_min_in` | 97 | 0 | 0 | OK |
| `list_min_le_in` | 112 | 0 | 0 | OK |
| `le_every_cap` | 126 | 0 | 0 | OK |
| `past_the_min_breaks_a_cap` | 136 | 0 | 0 | OK |
| `need_downward_closed` | 149 | 0 | 0 | OK |
| `leontief_leg_monotone` | 168 | 0 | 0 | OK |
| `leontief_below_balance` | 199 | 0 | 0 | OK |
| `leontief_above_balance` | 211 | 0 | 0 | OK |
| `nleg_tight_leg` | 265 | 0 | 0 | OK |
| `nleg_balance_maximizes` | 336 | 0 | 0 | OK |

## Merge.v

| Theorem | Line | total | load-bearing | status |
|---|---:|---:|---:|---|
| `min_window_grows` | 28 | 0 | 0 | OK |
| `cap_increment_bounded` | 39 | 0 | 0 | OK |
| `exchange_gain` | 57 | 0 | 0 | OK |
| `greedy_dominates_split` | 67 | 0 | 0 | OK |
| `greedy_knots_concave` | 172 | 0 | 0 | OK |
| `separate_curves_are_concave` | 221 | 0 | 0 | OK |
| `pointwise_max_values` | 228 | 0 | 0 | OK |
| `pointwise_max_kinks_up` | 234 | 0 | 0 | OK |

## Minorant.v

| Theorem | Line | total | load-bearing | status |
|---|---:|---:|---:|---|
| `origin_drop_first` | 23 | 0 | 0 | OK |
| `avgs_fall` | 72 | 0 | 0 | OK |
| `terminal_under_knot` | 133 | 0 | 0 | OK |
| `minorant_terminal_le_sample` | 151 | 0 | 0 | OK |
| `slope_iff_under_extension` | 171 | 0 | 0 | OK |
| `sample_slopes_rise` | 197 | 0 | 0 | OK |
| `ray_is_concave` | 208 | 0 | 0 | OK |
| `greedy_is_concave` | 214 | 0 | 0 | OK |
| `ray_under_samples` | 220 | 0 | 0 | OK |
| `greedy_under_samples` | 226 | 0 | 0 | OK |
| `ray_and_greedy_incomparable` | 232 | 0 | 0 | OK |
| `rises_to_nine` | 238 | 0 | 0 | OK |
| `efficiency_prefix_caps_terminal` | 251 | 0 | 0 | OK |
| `no_pointwise_greatest_minorant` | 284 | 0 | 0 | OK |
| `binding_average_is_seven` | 310 | 0 | 0 | OK |
| `ray_meets_capacity` | 328 | 0 | 0 | OK |
| `greedy_below_capacity` | 334 | 0 | 0 | OK |
| `ray_piece_concave` | 344 | 0 | 0 | OK |

## MultiHop.v

| Theorem | Line | total | load-bearing | status |
|---|---:|---:|---:|---|
| `compose_subadditive` | 17 | 0 | 0 | OK |
| `two_hop_subadditive` | 43 | 0 | 0 | OK |
| `hop_zero_input` | 90 | 0 | 0 | OK |
| `hop_den_pos` | 96 | 0 | 0 | OK |
| `hop_monotone` | 119 | 0 | 0 | OK |
| `hop_strict_monotone` | 140 | 0 | 0 | OK |

## MultiTick.v

| Theorem | Line | total | load-bearing | status |
|---|---:|---:|---:|---|
| `kink_second_tick_under_tangent` | 22 | 0 | 0 | OK |
| `kink_bound_fails_when_slope_rises` | 70 | 0 | 0 | OK |

## Piecewise.v

| Theorem | Line | total | load-bearing | status |
|---|---:|---:|---:|---|
| `last_one` | 42 | 0 | 0 | OK |
| `last_cons` | 46 | 0 | 0 | OK |
| `chain_cons3_tail` | 51 | 0 | 0 | OK |
| `chain_ok_suffix` | 61 | 0 | 0 | OK |
| `last_x_ge` | 74 | 0 | 0 | OK |
| `chord_le_head` | 99 | 0 | 0 | OK |
| `chain_end_y` | 165 | 0 | 0 | OK |
| `span_left_ge_long` | 188 | 0 | 0 | OK |
| `span_long_ge_right` | 201 | 0 | 0 | OK |
| `three_increasing` | 214 | 0 | 0 | OK |
| `concave_above_chord` | 227 | 0 | 0 | OK |
| `chord_point_balances` | 240 | 0 | 0 | OK |
| `interpolant_under_concave` | 256 | 0 | 0 | OK |
| `swap_slopes_rise` | 274 | 0 | 0 | OK |
| `inverse_on_piece` | 284 | 0 | 0 | OK |
| `inverse_unique_on_piece` | 297 | 0 | 0 | OK |
| `flat_tail_slope` | 311 | 0 | 0 | OK |
| `flat_tail_constant` | 322 | 0 | 0 | OK |
| `flat_tail_capacity` | 333 | 0 | 0 | OK |
| `flat_tail_constant_ends` | 344 | 0 | 0 | OK |
| `flat_above_capacity` | 356 | 0 | 0 | OK |
| `origin_extension` | 371 | 0 | 0 | OK |

## Ranking.v

| Theorem | Line | total | load-bearing | status |
|---|---:|---:|---:|---|
| `capacity_efficiency_diverge` | 21 | 0 | 0 | OK |
| `multileg_beats_direct` | 38 | 0 | 0 | OK |
| `candidate_order_irrelevant` | 52 | 0 | 0 | OK |
| `dropping_a_better_candidate_loses` | 58 | 0 | 0 | OK |

## Routing.v

| Theorem | Line | total | load-bearing | status |
|---|---:|---:|---:|---|
| `linear_social_gap` | 37 | 0 | 0 | OK |
| `pigou_cost_poly` | 43 | 0 | 0 | OK |
| `pigou_cost_gap` | 47 | 0 | 0 | OK |
| `pigou_cost_at_least_three` | 51 | 0 | 0 | OK |
| `pigou_unique_minimum` | 60 | 0 | 0 | OK |
| `pigou_costs` | 73 | 0 | 0 | OK |
| `pigou_ratio` | 77 | 0 | 0 | OK |
| `pigou_linear_corner_ties` | 81 | 0 | 0 | OK |
| `pigou_constant_corner_loses` | 85 | 0 | 0 | OK |
| `pigou_split_latencies_differ` | 89 | 0 | 0 | OK |
| `pigou_optimum_equalizes_marginals` | 95 | 0 | 0 | OK |
| `pigou_equilibrium_marginals_differ` | 99 | 0 | 0 | OK |
| `braess_split` | 110 | 0 | 0 | OK |
| `braess_cross` | 115 | 0 | 0 | OK |
| `braess_cross_raises_the_latency` | 121 | 0 | 0 | OK |

## Split.v

| Theorem | Line | total | load-bearing | status |
|---|---:|---:|---:|---|
| `cp_split_ratio_monotone` | 18 | 0 | 0 | OK |
| `cp_split_ratio_strict` | 49 | 0 | 0 | OK |

## StableSwap.v

| Theorem | Line | total | load-bearing | status |
|---|---:|---:|---:|---|
| `stable_peg` | 37 | 0 | 0 | OK |
| `stable_zero_A_equation` | 44 | 0 | 0 | OK |
| `stable_zero_A_same_product` | 58 | 0 | 0 | OK |
| `product_output_is_constant_product` | 89 | 0 | 0 | OK |

## WeightedPool.v

| Theorem | Line | total | load-bearing | status |
|---|---:|---:|---:|---|
| `equal_exponents_collapse` | 20 | 0 | 0 | OK |
| `unit_weights_are_product` | 37 | 0 | 0 | OK |
| `preserving_output_unique` | 47 | 0 | 0 | OK |
| `preserving_output_shrinks` | 64 | 0 | 0 | OK |
| `weight_marginal_falls` | 97 | 0 | 0 | OK |
