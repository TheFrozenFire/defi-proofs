# Print Assumptions snapshot — DeFiProofs

**Headline:** all 80 named results are **Closed under the global context** — **0 load-bearing axioms** across the whole corpus.

Captured for 80 results across 14 files.

Counts:

- **axioms_total** — every entry under `Axioms:` for the result.
- **axioms_load_bearing** — total minus kernel primitives (KERNEL_AXIOM_PREFIXES). For a pure-stdlib tree the prefix set is empty and load-bearing == total.

## Bisect.v

| Theorem | Line | total | load-bearing | status |
|---|---:|---:|---:|---|
| `strict_mono_le` | 21 | 0 | 0 | OK |
| `threshold_exists` | 37 | 0 | 0 | OK |
| `threshold_unique` | 70 | 0 | 0 | OK |
| `bisection_terminal` | 95 | 0 | 0 | OK |
| `mid_strict_between` | 112 | 0 | 0 | OK |
| `bisection_shrinks_the_bracket` | 133 | 0 | 0 | OK |
| `cp_backward_monotone` | 157 | 0 | 0 | OK |
| `basket_backward_monotone` | 176 | 0 | 0 | OK |
| `joint_threshold_is_min` | 197 | 0 | 0 | OK |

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
| `cp_subadditive` | 115 | 0 | 0 | OK |
| `cp_midpoint_concave` | 136 | 0 | 0 | OK |
| `cp_spot_upper` | 164 | 0 | 0 | OK |
| `cp_gap_exact` | 178 | 0 | 0 | OK |
| `cp_gap_quadratic` | 188 | 0 | 0 | OK |
| `cp_average_rate_decreasing` | 203 | 0 | 0 | OK |
| `cp_marginal_decreasing` | 220 | 0 | 0 | OK |
| `fee_product_growth` | 254 | 0 | 0 | OK |
| `fee_round_trip_shortfall` | 266 | 0 | 0 | OK |
| `fee_shortfall_factors` | 273 | 0 | 0 | OK |
| `fee_round_trip_exact` | 280 | 0 | 0 | OK |

## CubicStable.v

| Theorem | Line | total | load-bearing | status |
|---|---:|---:|---:|---|
| `cubic_inv_factored` | 21 | 0 | 0 | OK |
| `cubic_quad_nonneg` | 27 | 0 | 0 | OK |
| `cubic_inv_increasing_a` | 47 | 0 | 0 | OK |
| `cubic_preserving_shrinks` | 71 | 0 | 0 | OK |

## Depletion.v

| Theorem | Line | total | load-bearing | status |
|---|---:|---:|---:|---|
| `depletion_input_reserve` | 15 | 0 | 0 | OK |
| `depletion_output_reserve` | 33 | 0 | 0 | OK |
| `depletion_combined` | 48 | 0 | 0 | OK |

## Impact.v

| Theorem | Line | total | load-bearing | status |
|---|---:|---:|---:|---|
| `impact_ceiling_iff` | 25 | 0 | 0 | OK |
| `impact_ceiling_input` | 32 | 0 | 0 | OK |
| `impact_ceiling_output` | 44 | 0 | 0 | OK |
| `impact_output_under_ceiling` | 58 | 0 | 0 | OK |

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
| `nleg_balance_maximizes` | 174 | 0 | 0 | OK |

## MultiHop.v

| Theorem | Line | total | load-bearing | status |
|---|---:|---:|---:|---|
| `compose_subadditive` | 15 | 0 | 0 | OK |
| `two_hop_subadditive` | 41 | 0 | 0 | OK |

## MultiTick.v

| Theorem | Line | total | load-bearing | status |
|---|---:|---:|---:|---|
| `kink_second_tick_under_tangent` | 22 | 0 | 0 | OK |
| `kink_bound_fails_when_slope_rises` | 70 | 0 | 0 | OK |

## Ranking.v

| Theorem | Line | total | load-bearing | status |
|---|---:|---:|---:|---|
| `capacity_efficiency_diverge` | 21 | 0 | 0 | OK |
| `multileg_beats_direct` | 38 | 0 | 0 | OK |
| `candidate_order_irrelevant` | 52 | 0 | 0 | OK |
| `dropping_a_better_candidate_loses` | 58 | 0 | 0 | OK |

## Split.v

| Theorem | Line | total | load-bearing | status |
|---|---:|---:|---:|---|
| `le_cancel_pos_r` | 17 | 0 | 0 | OK |
| `cp_split_ratio_monotone` | 29 | 0 | 0 | OK |
| `cp_split_ratio_strict` | 60 | 0 | 0 | OK |
| `leontief_leg_monotone` | 100 | 0 | 0 | OK |
| `leontief_below_balance` | 133 | 0 | 0 | OK |
| `leontief_above_balance` | 148 | 0 | 0 | OK |

## StableSwap.v

| Theorem | Line | total | load-bearing | status |
|---|---:|---:|---:|---|
| `stable_peg` | 36 | 0 | 0 | OK |
| `stable_zero_A_equation` | 43 | 0 | 0 | OK |
| `stable_zero_A_same_product` | 57 | 0 | 0 | OK |
| `product_output_is_constant_product` | 88 | 0 | 0 | OK |

## WeightedPool.v

| Theorem | Line | total | load-bearing | status |
|---|---:|---:|---:|---|
| `equal_exponents_collapse` | 20 | 0 | 0 | OK |
| `unit_weights_are_product` | 37 | 0 | 0 | OK |
| `preserving_output_unique` | 47 | 0 | 0 | OK |
| `preserving_output_shrinks` | 64 | 0 | 0 | OK |
| `weight_marginal_falls` | 97 | 0 | 0 | OK |
