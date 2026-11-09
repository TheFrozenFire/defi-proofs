# defi-proofs

Dedicated theory repository for DeFi pool and routing mathematics.
The proofs live at this root (`rocq/`, `cas/`). This is not a
contract-verification tree and it does not nest a
`formal-verification/` subtree.

## Neighbors

| Repo | Role |
|---|---|
| [`formal-verification`](https://github.com/TheFrozenFire/formal-verification) | Harness: skills, rules, runners, public exemplars. Not a place for these proofs. |
| [`rocq-proofs`](https://github.com/TheFrozenFire/rocq-proofs) | Shared algebra (`RocqProofs`). A lemma moves there the second time it is needed. |

The harness exemplar for this mathematics is `corpus/defi-pool-math`. Proofs in this repo are written against the formulas, in idealized exact arithmetic: every statement is the denominator-cleared polynomial form over `Z`.

## Tracks

A headline is audit-grade only when Rocq and PARI/GP both support it.
Rocq is the symbolic proof. PARI/GP is a concrete witness and carries
no soundness claim. Certora, Halmos, and Rocq-of-Solidity are not
selected: this repo has no bytecode. A claim about a compiled contract
belongs in that product's `formal-verification/` tree.

```sh
bash run-check.sh
```

Rocq is 9.1 on the `rocq-lsp` opam switch (`rocq compile`,
`-native-compiler no`).

```sh
bash rocq/gen-coverage.sh          # refresh generated/{COVERAGE,NAMED_SKIPS,LINT}.md
bash rocq/print-assumptions.sh     # diff Print Assumptions against the baseline
```

`run-check.sh` regenerates nothing: coverage runs with `CHECK=1` and fails if the committed map drifted. The section comments in `rocq/` are the table of contents. [`generated/COVERAGE.md`](generated/COVERAGE.md) is that map. [`generated/NAMED_SKIPS.md`](generated/NAMED_SKIPS.md) lists the one open claim.

## Domains

Proofs are grouped under `rocq/` by the object they talk about. The logical path is `DeFiProofs.<domain>`.

| Domain | Object |
|---|---|
| `curve/` | One pool: its invariant, its quote, and a tick of a concentrated pool |
| `route/` | Composition and cost: depletion, impact, hops, and the mint across legs |
| `search/` | Backward basket search: bisection on the count, conduits, and candidate ranking |
| `fit/` | One labeled direction: an increasing concave quote, and the slope-merge of two such quotes |

`curve/MultiTick.v` is compiled after `route/Split.v` because the tangent bound uses that file's cancellation lemma.

## Crosswalk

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

`cas/eval_fits.py <jsonl>` scores those fits on labeled directions. Amounts stay integers. The label is `chain_out`. Rows are grouped by `state.shape`.

`cas/select_fit.py <jsonl>` quotes each labeled direction with the pool formulas that apply to its shape, and with the origin hyperbola, and keeps the closer output. A tie keeps the pool formula. A chord, a monotone cubic, or a hyperbola with a cubic leftover is kept only when fractions 0.25 and 0.8, left out of the fit, stay within 0.1%. A stable quote may scale one balance, from a ratio near one out to half or double when the nearer ratio misses, under that same holdout. When a third coin is present and that one ratio still misses, two balances are scaled together, one of them possibly not in the trade, and kept on that same holdout. The search is kept both at the first training score inside the band and at the lowest training score, and the closer holdout-passing output wins. A flat output scale near one, and a cubic leftover on the pool quote, are scored on that same holdout and the closer output is kept. A hyperbola leftover may be scaled by a ratio near 1, chosen by leave-one-out on the training knots, and kept on that same holdout. A leftover cubic with flat tangents uses that same holdout. The tangent scale may instead be chosen by leave-one-out on the training knots, a tie keeping the clamped tangent, and that choice uses the same holdout. When the samples rise and then flatten, a cubic fillet onto a flat cap and the integral of a logistic marginal are scored on that same holdout. The logistic fit is kept both on a fixed sharpness grid and at the lowest training score of a local refinement, because each minimum quotes a curve the other misses. When three fifths of the output has arrived by the middle input, that grid is refit in slope, knee, and scale, and a two-term wave chosen on the training rows is added. When a stable quote is already within a few percent, the fee, a small balance scale, and the off-peg multiplier are refit on the training rows. A second wave lets the knee move farther from the opening slope, and that minimum is kept beside the nearer knee. When the stored three-coin amplification misses, the decimal alignment and the amplification are chosen so that each scaled reserve lies on the stored invariant, and gamma stays at its stored value. A stable pool with a fourth coin keeps a separate decimal alignment for each coin, chosen on the training rows, with a tie keeping the tighter reserves.
