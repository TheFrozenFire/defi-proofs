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

_80 theorems/lemmas/corollaries/examples across 14 files._
