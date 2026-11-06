# Print Assumptions snapshot — DeFiProofs

**Headline:** all 37 named results are **Closed under the global context** — **0 load-bearing axioms** across the whole corpus.

Captured for 37 results across 5 files.

Counts:

- **axioms_total** — every entry under `Axioms:` for the result.
- **axioms_load_bearing** — total minus kernel primitives (KERNEL_AXIOM_PREFIXES). For a pure-stdlib tree the prefix set is empty and load-bearing == total.

## Concentrated.v

| Theorem | Line | total | load-bearing | status |
|---|---:|---:|---:|---|
| `tick_is_constant_product` | 18 | 0 | 0 | OK |
| `tick_subadditive` | 25 | 0 | 0 | OK |
| `scaled_reserves_upper` | 43 | 0 | 0 | OK |
| `scaled_reserves_lower` | 59 | 0 | 0 | OK |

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
