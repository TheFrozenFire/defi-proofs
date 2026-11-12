# Claim index

Each row is a claim, the Rocq file that proves it, and the PARI/GP witness.
`stable_dominates_cp_open_named` is stated and left open.

Fitting a labeled direction is [`fit.md`](fit.md).
Directions outside that bar are [`fit-error.md`](fit-error.md).
A pair conduit is [`conduit.md`](conduit.md).
The basket program is [`routing.md`](routing.md).
The shared ledger is [`depletion.md`](depletion.md).
Hub labels are [`hub.md`](hub.md).
Theorem names and line numbers are [`../generated/COVERAGE.md`](../generated/COVERAGE.md).

| Claim | Rocq | CAS |
|---|---|---|
| Constant-product shape, monotonicity, concavity, bound, spot gap, accrued fee, and the gap between one accrued-fee submission and two | `curve/ConstantProduct.v` | `cas/01_constant_product.gp` |
| Weighted monomial, equal-exponent collapse, preserving trades shrink the output reserve, marginal price falls as the input reserve grows | `curve/WeightedPool.v` | `cas/02_weighted_pool.gp` |
| Stable peg, zero-amplification collapse to a product, product-preserving trade | `curve/StableSwap.v` | `cas/03_stableswap.gp` |
| Positive amplification beats constant product on a balanced pool | `stable_dominates_cp_open_named` (unproved) | `cas/03_stableswap.gp` samples the quadratic root |
| Cubic invariant `a^3 b + a b^3` factors, grows in each reserve, and a preserving trade shrinks the other | `curve/CubicStable.v` | `cas/06_cubic_stable.gp` |
| One tick is constant product; a fractional reserve scale is bounded by the deep quote | `curve/Concentrated.v` | `cas/04_concentrated.gp` |
| Across a tick boundary, input on the next tick pays no more than the previous tick's ending tangent when the opening spot is no steeper | `curve/MultiTick.v` | `cas/11_multitick.gp` |
| Buying a fixed output takes more input as the input reserve grows or the output reserve shrinks, and a larger target costs more | `curve/ConstantProduct.v` | `cas/07_depletion.gp` |
| An impact ceiling `n/m` is the cleared input bound, and the output fraction stays under that ceiling | `route/Impact.v` | `cas/08_impact.gp` |
| A monotone subadditive outer quote preserves subadditivity; two constant-product hops do, zero input quotes zero, and a larger input does not lower the quote | `route/MultiHop.v` | `cas/09_multihop.gp` |
| Split ratio is monotone, so a ratio match is unique | `route/Split.v` | `cas/05_split.gp` |
| The ratio-matching split caps the two-leg mint; with any number of legs the tight split maximizes the mint; with several input caps the mint is their minimum | `route/Leontief.v` | `cas/05_split.gp`, `cas/10_leontief.gp` |
| Trading-set tenders in one direction add to one submission; selling the receipt back loses input when `kept < den`; two quotes from the original reserves sum to at least the net; swapping two legs of a three-coin pool swaps the ending reserves | `route/Ledger.v` | `cas/20_ledger.gp` |
| The basket count of two holdings is the minimum of their last counts, a larger holding cannot lower it, and an even split of two identical legs supports a higher count than an uneven split | `route/Basket.v` | `cas/21_basket.gp` |
| On two roads with demand 2, the latency corner costs 4 and the marginal split costs 3; a zero-latency cross link raises the equal-latency paths from 3 to 4 | `route/Routing.v` | `cas/22_routing.gp` |
| A hub label is a directed quote; two hubs nest a third hop; the choice is the maximum of the cleared cross keys; a bridge outside the hubs can beat both indexed candidates | `route/Hub.v` | `cas/23_hub.gp` |
| Backward required input rises with the basket count; bisection keeps the feasible bracket and two budgets bind at the smaller threshold | `search/Bisect.v` | `cas/12_bisect.gp` |
| A pair conduit's best quote dominates every candidate, and splitting across two copies of one curve beats either copy alone | `search/Conduit.v` | `cas/13_conduit.gp` |
| Capacity and efficiency rank pools differently; a two-hop path can beat the direct market; the best candidate depends on the set, not the order | `search/Ranking.v` | `cas/14_ranking.gp` |
| One hyperbola through the origin is fixed by two samples; a nonzero residual rejects it | `fit/Hyperbola.v` | `cas/15_hyperbola.gp` |
| Falling secants give an increasing concave interpolant whose backward cost is convex; a flat tail caps it | `fit/Piecewise.v` | `cas/16_piecewise.gp` |
| Two linear or hyperbolic pieces joined with a falling slope stay concave | `fit/Join.v` | `cas/17_join.gp` |
| No increasing concave minorant dominates the others once a slope rises | `fit/Minorant.v` | `cas/18_minorant.gp` |
| The slope merge consumes the steeper slope first; the pointwise maximum can kink upward | `fit/Merge.v` | `cas/19_merge.gp` |
