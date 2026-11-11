# Depletion

Depletion is the reserve state a pool is quoted against. The basket in [routing.md](routing.md) counts baskets from the receipts that state produces. Two settlements share the receipt polynomial `y * dx * kept / (x * den + dx * kept)` and update the input reserve differently.

## Trading set

`kept / den` is the share of the tender that enters a constant-product reserve. The rest stays outside. The scaled input reserve after the tender is `fee_den` (`trading_input` in `rocq/route/Ledger.v`). The next tender adds `kept` times its size to that scale (`trading_input_step`).

The receipt of the two tenders, cleared by the first denominator, is the first receipt plus the second (`trading_set_combines`). Either order reaches the receipt of the sum (`trading_set_either_order`). The one-shot receipt and its denominator do not depend on the order (`trading_set_sum_commutes`). The output reserve left behind, cleared by the denominator, is `y * x * den` (`fee_residual_output` in `rocq/curve/ConstantProduct.v`). The new scaled input times that numerator equals the old scaled product times the new scaled input (`trading_set_on_level`).

Selling that receipt back returns `round_trip_num / round_trip_den` of the original tender. The shortfall is

```
dx * (den - kept) * (x * den * (den + kept) + kept * kept * dx)
```

cleared by `round_trip_den` (`trading_set_round_trip`). It is zero when `kept = den` (`trading_set_round_trip_exact`) and positive when the reserve and the tender are positive and `kept < den` (`trading_set_round_trip_pos`). The denominator stays positive on that domain (`trading_set_round_trip_den_pos`).

Two quotes taken from the original scaled reserve add up to at least the quote of the combined tender (`separate_quotes_exceed_net`). One submission is the net tender.

## Accrued fee

The accrued fee deposits the whole tender. The input reserve becomes `x + dx`, and the reserve product grows by the fee (`fee_product_growth`). A second submission sees the denominator `retained_den2`, built at input reserve `x + dx1`, rather than `fee_den` of the original reserve.

One submission of `dx1 + dx2`, cleared by the one-shot denominator and by both sequential denominators, exceeds `dx1` followed by `dx2` by

```
y * kept * x * dx1 * dx2 * den * (den - kept)
```

(`retained_split_gap`). The difference is positive when the reserves, both pieces, `den`, and `kept` are positive and `kept < den` (`retained_split_pays_less`). It is zero when `kept = den` (`retained_split_no_gap_without_fee`) and when either piece is zero (`retained_split_no_gap_on_zero_piece`). At reserves 1000, with `kept = 997`, submitting 100 and then 50 does not use the same denominator product as submitting 50 and then 100 (`retained_order_denominators_differ`).

A round trip through the accrued-fee update returns less input when the fee is positive. The cleared shortfall is `dx * y * x * (den * den - kept * kept)` (`fee_round_trip_shortfall`). A zero fee returns the input (`fee_round_trip_exact`). The difference of squares is the fee times `den + kept` (`fee_shortfall_factors`).

## One pool, one trade

The trading-set ledger stores one tender and one receipt per pool, taken from the original reserves. Same-direction tenders collapse to the one-shot receipt above. The accrued-fee reserve update does not.

A fee-free three-coin product pool starts at reserves 12. Spending 6 of the input for one output returns 4 and leaves that output at 8, and the input reserve at 18. Spending 6 more for the other output returns 3 and leaves it at 9. Each leg stays on the product, `4 * 18 = 12 * 6` and `3 * 24 = 12 * 6`. The other order swaps 8 and 9 (`three_coin_orders_differ`).

Buying a fixed constant-product output takes more input after the input reserve has grown or the output reserve has shrunk (`depletion_input_reserve`, `depletion_output_reserve`, `depletion_combined`).

Pool-disjoint constant-product legs on one budget are credited by the split that makes every leg tight (`nleg_balance_maximizes`). The count of two receipts is the minimum in [routing.md](routing.md).

## A fixed cost

The count with a pool open, minus the cost of opening it, beats the count with that pool closed exactly when it is still larger after the subtraction (`fixed_cost_comparison` in `rocq/route/Basket.v`).
