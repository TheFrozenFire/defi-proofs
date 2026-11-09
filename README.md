# defi-proofs

Theory repository for DeFi pool and routing mathematics.
Proofs live at this root (`rocq/`, `cas/`). This is not a
contract-verification tree and it does not nest a
`formal-verification/` subtree.

Proofs are idealized exact arithmetic: each statement is the
denominator-cleared polynomial over `Z`. The floored quote of a
labeled direction is `cas/pool_quote.py`. How a direction is fitted
is [`docs/fit.md`](docs/fit.md). Directions still outside the bar
are [`docs/fit-error.md`](docs/fit-error.md).

## Neighbors

| Repo | Role |
|---|---|
| [`formal-verification`](https://github.com/TheFrozenFire/formal-verification) | Harness: skills, rules, runners, public exemplars. Not a place for these proofs. |
| [`rocq-proofs`](https://github.com/TheFrozenFire/rocq-proofs) | Shared algebra (`RocqProofs`). A lemma moves there the second time it is needed. |

The harness exemplar is `corpus/defi-pool-math`.

## Check

A headline is audit-grade only when Rocq and PARI/GP both support it.
Rocq is the proof. PARI/GP is a witness and carries no soundness claim.
This repo has no bytecode, so Certora, Halmos, and Rocq-of-Solidity
are not used.

```sh
bash run-check.sh
```

Rocq is 9.1 on the `rocq-lsp` opam switch (`rocq compile`,
`-native-compiler no`). `run-check.sh` does not regenerate coverage.
Coverage runs with `CHECK=1` and fails if the committed map drifted.

```sh
bash rocq/gen-coverage.sh       # refresh generated/{COVERAGE,NAMED_SKIPS,LINT}.md
bash rocq/print-assumptions.sh  # diff Print Assumptions against the baseline
```

Section comments in `rocq/` are the table of contents.
[`generated/COVERAGE.md`](generated/COVERAGE.md) is that map.
[`generated/NAMED_SKIPS.md`](generated/NAMED_SKIPS.md) lists the one open claim.

## Layout

Logical path `DeFiProofs.<domain>`.

| Domain | Object |
|---|---|
| `curve/` | One pool: its invariant, its quote, and a tick of a concentrated pool |
| `route/` | Composition and cost: depletion, impact, hops, and the mint across legs |
| `search/` | Backward basket search: bisection, conduits, and candidate ranking |
| `fit/` | One labeled direction: an increasing concave quote, and the slope-merge of two such quotes |

`curve/MultiTick.v` is compiled after `route/Split.v` because the tangent bound uses that file's cancellation lemma.

The claim index is [`docs/crosswalk.md`](docs/crosswalk.md).

`cas/eval_fits.py <jsonl>` scores the hyperbola and the knot chain.
`cas/select_fit.py <jsonl>` keeps the closest quote. Both take the
jsonl path as an argument. The label is `chain_out`. Rows are grouped
by `state.shape`.
