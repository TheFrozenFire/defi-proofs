# Routing

A basket spends a holding of some tokens and asks for other tokens in a fixed ratio. Routing assigns that holding to pool trades so the number of baskets is maximized. One source token, one target token, and actions that do not share a pool are a pair conduit ([conduit.md](conduit.md)).

## Basket

Holdings `h` are nonnegative. The tokens the basket may spend and the tokens it demands are disjoint. Output `j` has weight `r_j > 0`. A network trade `Ψ` leaves holdings `h + Ψ`. A trade with `h + Ψ` below zero is refused. On every other trade the basket count is

```
Q(Ψ) = min over outputs j of (h_j + Ψ_j) / r_j
```

which is concave in `Ψ`. Routing maximizes the count over trades the pools can settle together:

```
maximize Q
subject to h_j + Ψ_j >= Q * r_j    for every output j
           h + Ψ >= 0
           Ψ = sum over pools i of A_i (Λ_i − Δ_i)
           (Δ_i, Λ_i) accepted by pool i
```

`A_i` places pool `i`'s tokens into the global token index. `(Δ_i, Λ_i)` is the tender and the receipt in the trading set of [depletion.md](depletion.md). Raising any coordinate of `Ψ` leaves the count at least as large.

Pool-disjoint constant-product legs that share one budget attain the maximum at the split that makes every leg tight for the same count (`nleg_balance_maximizes` in `rocq/route/Leontief.v`). Two budgets that fund separate monotone costs bind at the smaller of their two thresholds (`joint_threshold_is_min` in `rocq/search/Bisect.v`). When a budget can buy either output, the count is the value of the program above.

The feasible counts are downward closed (`need_downward_closed`). When the input a count requires is strictly increasing, the last feasible count is unique (`threshold_unique`).

## Marginal fill

On a pair conduit the program is the conduit value. A used action's marginal output equals the common marginal, and an unused action's marginal is no higher. Filling the steepest remaining piece attains the maximum. For two integer slopes, the gain from moving input onto the steeper slope is `exchange_gain`, every other split pays at most the greedy fill (`greedy_dominates_split`), and a sorted list is that exchange at every inversion.

The backward cost `c`, the least input whose forward quote meets a target, is convex and increasing (`swap_slopes_rise`, `inverse_unique_on_piece`). Where the forward marginal `f'` is positive, the backward marginal is `c' = 1/f'`. Equating forward marginals equates backward marginals.

On parallel actions with a fixed input, this fill is the system optimum. One controller minimizes total cost, and the actions that carry flow have equal marginal cost. Wardrop's second principle is that minimum for a fixed travel demand, and the cost it minimizes is total latency. The basket program maximizes the count. What it shares with that principle is one controller and the marginal test.

Across a basket the same condition is weighted by the marginal utilities `ν` of the tokens. A marginal utility of the count satisfies `sum over outputs j of ν_j r_j = 1`. Where the count is not differentiable, `ν` is a supergradient. An output already above its ratio has marginal utility zero. For each pool, an optimum satisfies

```
γ λ ∇φ(R + γΔ − Λ) <= A^T ν <= λ ∇φ(R + γΔ − Λ)
```

for some `λ >= 0`, where `φ` is the pool's trading function and `γ` is its fee factor (Angeris, Chitra, Evans, and Boyd, 2022). On a two-token quote this says the basket-valued marginal output and the basket value of the input match, up to the fee factor. The slope a shared pool compares is `ν` at the target times the marginal output. The price offered to a pool is the vector of marginal utilities of the tokens it trades.

## Path price

The derivative of a composition of quotes is the product of the derivatives. The successive-shortest-paths step gives the next input to a path whose product of marginals, weighted by the terminal token's marginal utility, is the greatest. While a piece's slope is constant, that path keeps the next input, up to the width of its shallowest active piece. A dearer piece of an action carries flow only when every cheaper piece of that action is already full. Built from zero, each augmentation stays on forward pieces. At the next kink the marginals are computed again.

On a two-node graph the paths are the conduit's segments, and this order is the slope sort.

A pool that lies on several paths has one flow, the sum of those paths, and its marginal is the marginal at that sum. Quoting each path against the original reserves draws the full reserves for every path. A set of pool-disjoint paths has an exact slope merge, because each pool's flow is the flow of one path.

Frank–Wolfe freezes those marginal costs, loads the whole basket onto one steepest path, and line-searches the step from the current flow toward that path. The line search maximizes a concave function of one variable. Freezing experienced latency instead, and line-searching the Beckmann integral, is the user-equilibrium form of the same iteration. On one pair the segment sort already takes the exact step.

## Three assignments

The social product of an action is its quote `f`. The marginal social product is `f'`. The trader who receives the next unit of a quote receives `f'`, the same derivative.

The average rate `f(x)/x` of a quote through the origin sits at or above that marginal. For constant product the tangent at zero sits above the curve (`cp_spot_upper`) and the average rate falls as the trade grows (`cp_average_rate_decreasing`).

Marginal fill gives the next unit to the highest basket-valued marginal. It attains the basket program on pool-disjoint actions, and it attains the conduit value on a pair.

Posted spot gives the whole input to the action whose average rate is greatest. The result is the best single quote, a lower bound on the merge (`best_quote_dominates`). Two copies of one constant-product curve pay strictly more under an even split than under either corner (`parallel_split_beats_corner`).

Latency equilibrium puts flow on routes whose experienced latency `t` is equal and minimal. It minimizes the Beckmann integral

```
sum over links e of ∫ from 0 to x_e of t_e(s) ds
```

(Beckmann, McGuire, and Winsten, 1956). The integral is the potential of that assignment. The total latency is `sum_e x_e t_e(x_e)`. Where the social cost of a link is `x t(x)`, the marginal of that cost is `t(x) + x t'(x)`.

Pigou's two links are a two-action conduit with total flow one. One link has latency `1`. The other has latency `x`. Latency equilibrium sends the whole flow down the second link, and the total latency is `1`. Marginal cost on that link is `2x`, so the system optimum splits the flow in half and the total latency is `3/4`.

The price of anarchy of a latency class is the worst ratio of latency-equilibrium cost to system-optimum cost, for nonnegative latencies that depend on an edge's own flow and have no hard capacity. For linear latencies the worst network is Pigou's two links and the ratio is `4/3` (Roughgarden). For latency `x^p` the ratio grows without a bound as `p` grows. The average input per unit of constant-product output is proportional to `1/(y − output)`, and a latency of the shape `(u − x)^{-1}` has an unbounded ratio. A quote that is flat past a finite capacity lies outside that hypothesis. The basket program prices at the marginal social product. The ratio is the distance of a latency equilibrium from that program, on latencies the hypothesis covers.

## Link flow

When each action's marginal cost is a strictly increasing function of its own flow, the optimal flow on each action is unique. Several path flows can add up to the same action flows. Equal slopes are that fact inside a conduit: the merged quote is fixed, and the action identity chooses which action is paid a tied segment. The quote is the same in either order.

A flat piece quotes the same output at both ends (`flat_tail_constant_ends`). The count is unique. Any placement of the residual input along that piece is an optimal flow.

## A shared pool

An action quote that depends only on its own flow is a separable cost. A pair conduit is built under that hypothesis. Each member is quoted as if it had the pool alone, and the action name keeps the pool to one use.

A pool used by two paths is one flow variable, and its cost is the convex cost of the summed flow. A multi-coin pool has one trading function of the whole reserve vector. The ordered pairs drawn from it are one trade vector in the depletion ledger.

## A new action

An added action leaves the previous flow feasible, so the optimal count stays at least as large. A two-hop path can raise it (`multileg_beats_direct`). Under latency equilibrium a new edge can raise the cost. In the four-node network with a zero-latency bridge, equilibrium latency moves from `3/2` to `2` and the minimum stays `3/2`.
