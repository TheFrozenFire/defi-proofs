# Coverage table of contents

Generated from `(** * *)` section comments and named results
in the Rocq tree.  Do not edit by hand.

## `Concentrated.v`

- L9: Concentrated Liquidity
  - L16: One tick
  - L35: Scaled virtual reserves

| Kind | Name | Line |
|---|---|---:|
| Theorem | `tick_is_constant_product` | 18 |
| Theorem | `tick_subadditive` | 25 |
| Theorem | `scaled_reserves_upper` | 43 |
| Theorem | `scaled_reserves_lower` | 59 |

## `ConstantProduct.v`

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

## `Split.v`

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

## `StableSwap.v`

- L8: Stable Swap
  - L30: Peg and the product limit
  - L98: Open comparison

| Kind | Name | Line |
|---|---|---:|
| Theorem | `stable_peg` | 36 |
| Theorem | `stable_zero_A_equation` | 43 |
| Theorem | `stable_zero_A_same_product` | 57 |
| Theorem | `product_output_is_constant_product` | 88 |

## `WeightedPool.v`

- L8: Weighted Pool
  - L18: Equal exponents
  - L44: Trades along the invariant

| Kind | Name | Line |
|---|---|---:|
| Theorem | `equal_exponents_collapse` | 20 |
| Theorem | `unit_weights_are_product` | 37 |
| Theorem | `preserving_output_unique` | 47 |
| Theorem | `preserving_output_shrinks` | 64 |

_37 theorems/lemmas/corollaries/examples across 5 files._
