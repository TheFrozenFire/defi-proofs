# Claim index

Each row is one proved claim and the witness that checks it.
Rocq is the proof. PARI/GP carries no soundness claim.
`stable_dominates_cp_open_named` is the one open claim.

The labeled-direction fitter is [`fit.md`](fit.md).
Directions still outside its bar are [`fit-error.md`](fit-error.md).
Theorem names and line numbers are [`../generated/COVERAGE.md`](../generated/COVERAGE.md).

| Claim | Rocq | CAS |
|---|---|---|
| Constant-product shape, monotonicity, concavity, bound, spot gap, accrued fee | `curve/ConstantProduct.v` | `cas/01_constant_product.gp` |
| Weighted monomial, equal-exponent collapse, preserving trades shrink the output reserve, marginal price falls as the input reserve grows | `curve/WeightedPool.v` | `cas/02_weighted_pool.gp` |
| Stable peg, zero-amplification collapse to a product, product-preserving trade | `curve/StableSwap.v` | `cas/03_stableswap.gp` |
| Positive amplification beats constant product on a balanced pool | `stable_dominates_cp_open_named` (unproved) | `cas/03_stableswap.gp` samples the quadratic root |
| Cubic invariant `a^3 b + a b^3` factors, grows in each reserve, and a preserving trade shrinks the other | `curve/CubicStable.v` | `cas/06_cubic_stable.gp` |
| One tick is constant product; a fractional reserve scale is bounded by the deep quote | `curve/Concentrated.v` | `cas/04_concentrated.gp` |
| Across a tick boundary, input on the next tick pays no more than the previous tick's ending tangent when the opening spot is no steeper | `curve/MultiTick.v` | `cas/11_multitick.gp` |
| Buying a fixed output takes more input as the input reserve grows or the output reserve shrinks | `route/Depletion.v` | `cas/07_depletion.gp` |
| An impact ceiling `n/m` is the cleared input bound, and the output fraction stays under that ceiling | `route/Impact.v` | `cas/08_impact.gp` |
| A monotone subadditive outer quote preserves subadditivity; two constant-product hops do | `route/MultiHop.v` | `cas/09_multihop.gp` |
| Split ratio is monotone, so a ratio match is unique; that match caps the Leontief mint | `route/Split.v` | `cas/05_split.gp` |
| With any number of legs, the tight split of one budget maximizes the mint; with several input caps the mint is their minimum | `route/Leontief.v` | `cas/10_leontief.gp` |
| Backward required input rises with the basket count; bisection keeps the feasible bracket and two budgets bind at the smaller threshold | `search/Bisect.v` | `cas/12_bisect.gp` |
| A pair conduit's best quote dominates every candidate, and splitting across two copies of one curve beats either copy alone | `search/Conduit.v` | `cas/13_conduit.gp` |
| Capacity and efficiency rank pools differently; a two-hop path can beat the direct market; the best candidate depends on the set, not the order | `search/Ranking.v` | `cas/14_ranking.gp` |
| One hyperbola through the origin is fixed by two samples; a nonzero residual rejects it | `fit/Hyperbola.v` | `cas/15_hyperbola.gp` |
| Falling secants give an increasing concave interpolant whose backward cost is convex; a flat tail caps it | `fit/Piecewise.v` | `cas/16_piecewise.gp` |
| Two linear or hyperbolic pieces joined with a falling slope stay concave | `fit/Join.v` | `cas/17_join.gp` |
| No increasing concave minorant dominates the others once a slope rises | `fit/Minorant.v` | `cas/18_minorant.gp` |
| The conduit of two curves consumes the steeper slope first; the pointwise maximum can kink upward | `fit/Merge.v` | `cas/19_merge.gp` |
