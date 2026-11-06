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

## Crosswalk

| Claim | Rocq | CAS |
|---|---|---|
| Constant-product shape, monotonicity, concavity, bound, spot gap, accrued fee | `ConstantProduct.v` | `cas/01_constant_product.gp` |
| Weighted monomial, equal-exponent collapse, preserving trades shrink the output reserve | `WeightedPool.v` | `cas/02_weighted_pool.gp` |
| Stable peg, zero-amplification collapse to a product, product-preserving trade | `StableSwap.v` | `cas/03_stableswap.gp` |
| Positive amplification beats constant product on a balanced pool | `stable_dominates_cp_open_named` (unproved) | `cas/03_stableswap.gp` samples the quadratic root |
| One tick is constant product; a fractional reserve scale is bounded by the deep quote | `Concentrated.v` | `cas/04_concentrated.gp` |
| Split ratio is monotone, so a ratio match is unique; that match caps the Leontief mint | `Split.v` | `cas/05_split.gp` |
