# Routing

A basket spends holdings and asks for other tokens in fixed weights. The count is the largest number of baskets every demanded output still supports. One source token, one target token, and actions that do not share a pool are a pair conduit ([conduit.md](conduit.md)). The reserve a quote is computed against is the ledger in [depletion.md](depletion.md).

## Count

Holding `h` supports count `q` at weight `r` when `q * r <= h`. The last count is supported, and the next integer is not. For `r > 0` that count is the floor quotient `h / r` (`last_count_is_div` in `rocq/route/Basket.v`). The quotient is negative exactly when the holding is negative (`div_negative_iff_holding`). A negative holding supports no nonnegative count (`negative_holding_supports_no_nonnegative`), and a negative last count is a negative holding (`negative_count_means_negative_holding`).

Two outputs support the minimum of their last counts, and the next count fails on at least one of them (`count_is_min`). The output that sets the minimum has no room for one more basket. The other, when its own last count is strictly larger, still has room (`binding_leg`, `slack_leg`). Once a count fails, every larger count fails (`past_last_fails`).

Raising a holding keeps every count it already supported (`support_monotone`), cannot lower its last count (`last_count_monotone`), and cannot lower the minimum (`basket_count_monotone`). A holding of zero supports count zero (`zero_count_supported`).

Pool-disjoint constant-product legs that share one budget attain the maximum at the split that makes every leg tight (`nleg_balance_maximizes` in `rocq/route/Leontief.v`). Two budgets that fund separate monotone costs bind at the smaller threshold (`joint_threshold_is_min` in `rocq/search/Bisect.v`). The counts a leg can support are downward closed (`need_downward_closed`). When the input a count requires is strictly increasing, the last feasible count is unique (`threshold_unique`).

Opening a pool is worth the baskets it adds, minus its cost. The closed count wins when the open count, net of that cost, is still smaller (`fixed_cost_comparison`).

Two identical constant-product legs, reserves 6 and 6, and one budget of 6: the even split supports count 2, and the split into 4 and 2 supports count 1 (`uneven_split_lowers_the_count`). On each leg the weight is the quote's denominator and the holding is its numerator.

## Fill

On a pair, the next input goes to the steeper remaining piece. Moving input onto a steeper integer slope gains `exchange_gain` (`rocq/fit/Merge.v`). Every other split of two slopes pays at most the greedy fill (`greedy_dominates_split`). The best single quote is a lower bound on the merge (`best_quote_dominates` in `rocq/search/Conduit.v`). Two copies of one constant-product curve pay strictly more when the input is split than when either copy takes all of it (`parallel_split_beats_corner`).

The tangent of a constant-product quote at zero sits above the curve (`cp_spot_upper`), and the average output per unit input falls as the trade grows (`cp_average_rate_decreasing`). A flat tail quotes the same output at both ends (`flat_tail_constant_ends`).

The backward quote on one piece is the unique input that meets the target (`inverse_unique_on_piece`). Swapping the axes turns falling output slopes into rising input slopes (`swap_slopes_rise`).

A two-hop path can pay more than the direct pool at the same input (`multileg_beats_direct` in `rocq/search/Ranking.v`). A hub label stores the directed quote from a token to one hub. The choice among the direct quote, a shared hub, and a hub-to-hub shortcut is the maximum of the cleared cross keys (`rocq/route/Hub.v`, [hub.md](hub.md)).

Two tenders quoted separately from the original reserves of one constant-product pool pay at least the quote of their sum (`separate_quotes_exceed_net` in `rocq/route/Ledger.v`). The pool's trade is that sum.

## Two roads

Demand is 2. One road's latency equals its flow. The other road's latency is the constant 2. Flow `f` on the linear road, and the rest on the constant road, costs `(2 - f) * 2 + f * f` (`pigou_cost` in `rocq/route/Routing.v`). The polynomial is `4 - 2f + f * f` (`pigou_cost_poly`). The cost exceeds 3 by the square `(f - 1) * (f - 1)` (`pigou_cost_gap`), so it is at least 3 (`pigou_cost_at_least_three`) and equals 3 only at `f = 1` (`pigou_unique_minimum`). Both corners cost 4 (`pigou_costs`). That corner and the minimum are in the ratio 4/3 (`pigou_ratio`).

Sending the whole demand down the linear road leaves both roads at latency 2 (`pigou_linear_corner_ties`). Sending it down the constant road leaves the linear road at latency 0 (`pigou_constant_corner_loses`). No split that uses both roads equalizes the two latencies (`pigou_split_latencies_differ`).

The social cost of the linear road is the square of its flow. Across a step `df` the square grows by `2 * f * df + df * df` (`linear_social_gap`). At flow 1 that linear marginal equals the constant latency (`pigou_optimum_equalizes_marginals`). At flow 2 the latencies match and those marginals do not (`pigou_equilibrium_marginals_differ`).

## A cross link

The same two latencies, and a third link of latency 0. An even split costs 3 on each path (`braess_split`). Sending both units across the cross link costs 4, and each path that avoids the link also costs 4 (`braess_cross`). The cross assignment costs more than the split (`braess_cross_raises_the_latency`).
