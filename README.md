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

The harness exemplar for this mathematics is `corpus/defi-pool-math`: constant-product monotonicity, a strict output bound, subadditive concavity, and the product invariant over the integers, with PARI/GP witnesses for constant-product, StableSwap, and weighted pools. Proofs in this repo are written against the formulas, in idealized exact arithmetic.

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
`-native-compiler no`). There are no proofs in the tree yet.
