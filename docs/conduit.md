# Pair conduit

A pair conduit is the quote of every direct action that spends one token and pays another. At input `x` its value is the most those actions can pay together:

```
F(x) = max { sum f_i(x_i) | x_i >= 0, sum x_i <= x }
```

Each `f_i` is that action's quote: increasing, concave, zero at zero, and flat past a finite capacity. The actions in one conduit do not share a pool. `F` is increasing and concave, zero at zero, and flat past the sum of the capacities.

## Slope merge

On a concave action the marginal output falls as its input grows. The maximum is the fill that always gives the next input to the action whose marginal is currently highest.

When every action is a chain of linear pieces, the fill is a sort. A piece is a positive input width and a nonnegative output. Piece A is at least as steep as piece B when

```
output_A * width_B >= output_B * width_A
```

Take every piece of every action and fill them steepest first. Along one action the slopes already fall, so this order consumes that action as a prefix of its own chain. The share `x_i` is one input, `f_i(x_i)` is that action's ordinary quote, and the action is one trade.

Moving input off a shallower piece onto a steeper piece that still has width gains `(steeper - shallower)` times the amount moved. `exchange_gain` in `rocq/fit/Merge.v` is that difference for two integer slopes. With the steeper slope consumed first, every other division of the same input pays at most the greedy fill (`greedy_dominates_split`), and the filled knots stay an increasing concave chain (`greedy_knots_concave`). A sorted list is that exchange applied to every inversion. The two-piece proof is the one in `Merge.v`.

The best single action is a lower bound on `F`. Its quote is one of the candidates and at least each of them (`best_quote_dominates` in `rocq/search/Conduit.v`). An even split of two copies of one constant-product curve pays strictly more than giving either copy the whole input (`parallel_split_beats_corner`).

The pointwise maximum of the action quotes is that same lower bound at every input. It need not be concave. A curve that has gone flat, set against a line that is still rising, kinks upward (`pointwise_max_kinks_up`). The merged fill stays concave because its slopes fall.

## Segment quote

Input `t` on a segment, `0 <= t <= width`, pays the chord

```
pay * width = output * t
```

In integers the pay is `(output * t) // width`. At `t = width` this equals `output`, so the segment ends on its knot. An integer slope `output // width`, paid once per unit of width, ends on or under the knot and can miss it by almost the whole width.

The conduit walks the sorted segments and adds the chord pays. Past the last positive output the quote is constant. A flat piece quotes the same output at both ends (`flat_tail_constant_ends`), so a zero-output segment adds no capacity and is left out. Capacity is the sum of the remaining widths. Output at capacity is the sum of the segment outputs.

The backward quote is the least input whose forward quote meets a target. On one piece that input is unique (`inverse_unique_on_piece`). Swapping the axes turns falling output-slopes into rising input-slopes (`swap_slopes_rise`). A target above the tail is not a quote of that piece (`flat_above_capacity`).

Equal slopes of one action may be joined. The prefix, the quote, and the trade stay the same. Equal slopes of two actions quote the same amount when joined, and the joined piece no longer says which action receives the input. Segments of different actions stay separate. Among equal slopes the action identity fixes the order, so the members determine the row. The quote is the same in either order.

## Members

A member that is already an increasing concave chain contributes those pieces. Consecutive knots are the segments.

A smooth concave quote contributes the chords through a finite grid that includes the origin and the capacity. A concave curve lies on or above the chord of any two of its points (`concave_above_chord`), and the interpolant through the knots lies under the curve (`interpolant_under_concave`). A finer grid raises the chain pointwise and stays under the curve. The fractions at which a fit was accepted are such a grid. How many there are is not part of the conduit.

When a later secant rises, the samples are not a concave chain. No increasing concave curve under all of the samples dominates the others. On the samples `(0,0), (1,15), (2,18), (3,21), (4,60)` the ray of slope 7 and the left-greedy cap are both minorants, and each exceeds the other somewhere (`no_pointwise_greatest_minorant`). The member that enters the merge is the left-greedy cap: keep each prefix whose slopes already fall, and lower a later knot until its slope no longer rises. It stays under the samples. The opening marginals remain, and the tail it drops is capacity no concave curve can keep together with those opening marginals (`efficiency_prefix_caps_terminal`).

## Settlement

If every member chain lies under that action's quote, every split of the chains pays at most the same split of the quotes, and the merged chain pays at most the merged quotes. Executing that split on the actions pays at least the chain, because each action pays at least its own chain. The stored quote is a lower bound on the output of the trades it names. It sits strictly under the merge of the raw quotes wherever a chord sits strictly under its curve. A basket whose backward cost fits the budget is feasible for those trades.

A chord between two points above the labeled samples can itself stay above the samples. The merge does not pull an over-quoting member back under the labels.

## One use

Every segment names its action. A plan uses an action in at most one conduit, and only in the direction that segment states. The two directions of one pool are members of opposite conduits, and both name that pool. Several ordered pairs drawn from one multi-coin pool name that pool too. Each conduit is built as though it had the pool alone. The action name is what keeps the pool to a single use.

A concave quote through the origin is subadditive, so two separate uses of one conduit pay at most one use of it. The action names already forbid the second use.

A path through a third token is a composition of conduits. The pair conduit has one input token and one output token. A hub label is the directed quote from a token to one hub. Two labels that name one hub compose as the two-hop, and two labels that name different hubs insert the quote between the hubs. The direct quote stays among the candidates ([hub.md](hub.md)). The basket over a network of pools is [routing.md](routing.md). Pools that appear in more than one conduit share the ledger in [depletion.md](depletion.md).
