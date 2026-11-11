# Depletion

Depletion is the state a pool's quote is computed against. The routing program in [routing.md](routing.md) maximizes the basket count over that state. A route is a path read off after the state is known.

## Trading set

Pool `i` has reserves `R_i`, a fee factor `γ_i` with `0 < γ_i <= 1`, and a trading function `φ_i`. A tender `Δ` and a receipt `Λ` are accepted when

```
φ_i(R_i + γ_i Δ − Λ) = φ_i(R_i),    Δ >= 0, Λ >= 0
```

`γ` scales the tender that enters the reserves. The fee is the rest of the tender, and it stays outside the reserves. The inequality `φ_i(R_i + γ_i Δ − Λ) >= φ_i(R_i)` is a convex constraint when the set of accepted trades is convex. A utility that rises when any receipt rises attains a point on the equality. The basket count is nondecreasing. Adding a vanishing positive weight on the sum of all receipts makes the objective increasing, and the inequality then binds (Angeris, Chitra, Evans, and Boyd, 2022).

The ledger is one pair `(Δ_i, Λ_i)` per pool, measured from the original reserves.

## Network

```
Ψ = sum_i A_i (Λ_i − Δ_i)
```

`Ψ_k >= 0` means the pools returned at least as much of token `k` as they were paid. The count pays for demanded tokens. A leftover hub adds nothing to the count, and a hub the holdings cannot cover is refused by `h + Ψ >= 0`. A token the basket holds may be spent down to that holding.

## One direction

Take a two-token pool and a trade that tenders only the source and receives only the target. The reserve becomes `R + γΔ − Λ`. When the level set of `φ` determines the output reserve from the input reserve, the receipt is a function of the tender alone.

Constant product with that update pays, on a tender `dx`,

```
y * (γ dx) / (x + γ dx)
```

and leaves reserves `(x + γ dx, y * x / (x + γ dx))`. A second tender continues on the same level set. The receipts sum to the receipt of the combined tender, and the ending reserves match. Any order of those tenders ends at that point.

The sequential record stores an order. The ledger stores the sum. The pool's total receipt is the same. A ratio basket still has to credit each output with a share of that receipt. Applying the first route against the original reserves credits that route with the steep prefix. The prefix is a feasible credit. The credit that maximizes the count equalizes basket-valued marginals. On pool-disjoint constant-product legs the credit is the tight split (`nleg_balance_maximizes`). On one shared pool the credit is the marginal fill of [routing.md](routing.md). The executed trade remains the one net tender.

## Retained fee

The constant-product fee in `rocq/curve/ConstantProduct.v` deposits the whole tender. It keeps `kept = den − fee` of the tender inside the product and leaves the rest in the input reserve. The receipt is

```
out(dx) = y * dx * kept / (x * den + dx * kept)
```

and the input reserve becomes `x + dx`. The product grows by the fee (`fee_product_growth`).

One submission of `dx1 + dx2` and two submissions, `dx1` followed by `dx2`, differ when the fee is positive. The second submission sees reserves `(x + dx1, y − out(dx1))`. Write

```
D1   = x * den + dx1 * kept
Dsum = x * den + (dx1 + dx2) * kept
D2   = (x + dx1) * den + dx2 * kept
```

Let `out2(dx2)` be the receipt of the second submission on those reserves. The gap is

```
out(dx1 + dx2) − out(dx1) − out2(dx2)
  = y * kept * x * dx1 * dx2 * den * (den − kept)
    / (Dsum * D1 * D2)
```

The numerator is zero when the fee is zero, and the two settlements then pay the same receipt. It is zero when either piece is zero. With `x`, `y`, `dx1`, `dx2`, `den`, and `kept` positive and `kept < den`, the one submission pays strictly more. The gap depends on which piece is submitted first, because `D1` and `D2` do.

A plan that settles the pool in one submission quotes `out` at the net tender. A plan that submits the same tender as several transactions quotes the residual composition, which depends on the order and on the sizes. The trading-set ledger is the one-submission settlement.

## Both directions

A positive retained fee returns less input from a round trip than the trip started with. The cleared shortfall is `dx * y * x * (den² − kept²)` (`fee_round_trip_shortfall`). A zero fee returns the input (`fee_round_trip_exact`).

Under the trading-set update a tender that is later sold back enters the reserves only after multiplication by `γ`, and the reverse trade multiplies by `γ` again. On a product pool the input returned from selling the receipt back is

```
γ * γ * dx * (x + γ dx) / (x + γ * γ * dx)
```

The shortfall against `dx` is

```
dx * (1 − γ) * (x * (1 + γ) + γ * γ * dx) / (x + γ * γ * dx)
```

At `γ = 1` the shortfall is zero. With `x > 0`, `dx > 0`, and `γ < 1` the shortfall is positive.

One accepted trade `(Δ, Λ)` nets opposing flow on a pool before the trading function is evaluated. A sequence of one-direction submissions pays each direction.

## Claims

The trading set fixes a pool's net tender and receipt. Which basket leg is credited with that receipt is a separate assignment. Legs that share the pool are claims on the one trade. The claims follow the marginal fill: the next unit of the pool goes to the leg whose basket-valued marginal is greatest. Settlement executes one `(Δ, Λ)`.

## Several coins

A pool with more than two tokens has one reserve vector and one trade vector. The level set leaves the split among receipts free once a single tender is fixed. Two pairwise submissions that spend the same input token for two different output tokens, each of a fixed size, can end at different reserves when their order is swapped. Each order is a point of the trading set. The routing program selects a point of that set.

A counter kept per ordered pair is a different state. The cost of one pair then depends on the other pair's flow. A scalar potential whose gradient is that cost exists when the Jacobian of the costs is symmetric. An asymmetric Jacobian has its equilibrium as a variational inequality (Dafermos, 1980). The joint trading set of a constant-function pool is convex, and the basket count over that set is a potential for the joint trade.

## Fixed cost

Let `q_i` be a cost paid whenever `(Δ_i, Λ_i)` is nonzero, in the same units as the count, and let `η_i` be `1` when pool `i` is used and `0` otherwise. The program

```
maximize Q − q^T η
subject to the basket constraints
           η_i = 0 when (Δ_i, Λ_i) = 0
           η_i in {0, 1}
```

chooses a discrete support. At a fixed `η` the remaining program is the convex trading-set program (Angeris, Chitra, Evans, and Boyd, 2022).

## Foreign tender

A trade `(Δ⁰, Λ⁰)` that the basket does not choose replaces the reserves by `R + γΔ⁰ − Λ⁰` before the program runs. The program is then the basket program on what remains. Quoting the basket's own routes behind that foreign tender gives the foreign tender the steep prefix of each pool it touched. Buying a fixed output costs more input after the input reserve has grown or the output reserve has shrunk (`depletion_input_reserve`, `depletion_output_reserve`, `depletion_combined`).

## Precedence

Submit each two-token pool once, at the net tender of a known flow. Each pool's receipt is then a function of its own reserves. The wallet still has an order: a hub the basket does not hold is received before it is spent. Any order that respects that precedence submits every pool against the same reserves and receives the same receipts. A cycle in the precedence has no such order. Netting the cycle into the trade vectors, or paying the round trip of [Both directions](#both-directions), settles the cycle.

A flow decomposes into paths and cycles. A cycle whose tenders and receipts cancel in the trade vectors contributes nothing further to `Ψ`.

## Repricing

The master holds the trade vectors, or a convex combination of path flows that induce them. Pricing finds a path of greatest basket-valued marginal at the current reserves and the current token marginals `ν`. A path with positive reduced surplus is added, the master is solved again, and the marginals move. On a convex trading set a limit point is an optimum of the basket program. The order of the paths changes the intermediate ledgers, and it can change which optimum is returned when several trades share the same count. When the count is strictly concave, the trade vectors at that optimum are unique.

The path step is a shortest route at the current marginals. Reoptimizing over the convex hull of the paths found, with one combination kept for each ordered pair of tokens, is disaggregate simplicial decomposition (Larsson and Patriksson, 1992). Splitting the network balance from each pool's trading set makes each pool its own subproblem, including a pool whose trading set is a joint reserve vector (Diamandis, Resnick, Chitra, and Angeris, 2023). Frank–Wolfe, as in [routing.md](routing.md), takes the path step all-or-nothing at frozen marginals and line-searches the combination. On one pair conduit the segment sort is the exact master.

## One clearing price

A batch venue pays every filled unit one price and fills pro rata. The receipt is that price times the filled size. A venue whose acceptance test is the trading function pays the receipt `Λ` of the accepted trade, the movement along the level set. The two receipts meet when the price equals the average rate of that trade.
