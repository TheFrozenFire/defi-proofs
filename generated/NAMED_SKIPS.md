# Named skips

A `Definition foo_named` is first-class Rocq.  **Unused** means
refuse (nothing depends on it).  **Used** means a consumer is
weaker by exactly that hypothesis.  `Definition foo_open_named`
is a live algebraic target: unused means *unproved*, not banned.
`NamedRefuse` constructors are out of model (ROM, PPT, NFS) —
not a ban on proving a nearby Gallina reduction.

Generated.  Do not edit by hand.

## `*_named` propositions

| Name | File | Line | Status | Used at |
|---|---|---:|---|---|
| `stable_dominates_cp_open_named` | `curve/StableSwap.v` | 108 | open | — |

## `NamedRefuse` constructors

_None in this tree._

## Does not discharge

A `(** **` subsection whose comment says `Not [foo_open_named]`
(or `Not a proof of` / `Neither is a proof of`) applies to every
Theorem/Lemma/Corollary until the next section comment. Those
results do not inhabit the live target. Generated from `.v`
comments; do not maintain this table by hand.

### `stable_dominates_cp_open_named`

| Closed result | File | Line |
|---|---|---:|
| `stable_peg` | `curve/StableSwap.v` | 37 |
| `stable_zero_A_equation` | `curve/StableSwap.v` | 44 |
| `stable_zero_A_same_product` | `curve/StableSwap.v` | 58 |
| `product_output_is_constant_product` | `curve/StableSwap.v` | 89 |

_0 refuses, 1 open targets, 0 used-as-hypothesis weaknesses, 4 does-not-discharge rows._
