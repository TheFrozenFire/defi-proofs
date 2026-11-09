# defi-proofs

Pool and routing mathematics, proved as exact identities over `Z`.

Proofs are in `rocq/`. Witnesses are in `cas/`. A labeled direction is quoted by `cas/pool_quote.py` and chosen by `cas/select_fit.py`.

| | |
|---|---|
| Claims | [`docs/crosswalk.md`](docs/crosswalk.md) |
| Fitting a labeled direction | [`docs/fit.md`](docs/fit.md) |
| Directions outside the bar | [`docs/fit-error.md`](docs/fit-error.md) |
| Theorem index | [`generated/COVERAGE.md`](generated/COVERAGE.md) |

## Neighbors

| Repo | Role |
|---|---|
| [`formal-verification`](https://github.com/TheFrozenFire/formal-verification) | Harness: skills, rules, runners, and the public exemplar `corpus/defi-pool-math`. |
| [`rocq-proofs`](https://github.com/TheFrozenFire/rocq-proofs) | Shared algebra (`RocqProofs`). A lemma moves there the second time it is needed. |

## Check

Rocq and PARI/GP both support a headline. Rocq is 9.1 on the `rocq-lsp` switch (`rocq compile`, `-native-compiler no`).

```sh
bash run-check.sh
```

Coverage is checked against the committed map (`CHECK=1`). Refresh the map, or diff `Print Assumptions`, with:

```sh
bash rocq/gen-coverage.sh       # generated/{COVERAGE,NAMED_SKIPS,LINT}.md
bash rocq/print-assumptions.sh
```

Section comments in `rocq/` are the table of contents. [`generated/NAMED_SKIPS.md`](generated/NAMED_SKIPS.md) lists the open claim.

## Layout

Logical path `DeFiProofs.<domain>`.

| Domain | Object |
|---|---|
| `curve/` | One pool: its invariant, its quote, and a tick of a concentrated pool |
| `route/` | Composition and cost: depletion, impact, hops, and the mint |
| `search/` | Backward basket search: bisection, conduits, and ranking |
| `fit/` | One labeled direction, and the slope-merge of two such quotes |

`curve/MultiTick.v` compiles after `route/Split.v`. The tangent bound uses that file's cancellation lemma.

`cas/eval_fits.py <jsonl>` scores the hyperbola and the knot chain. `cas/select_fit.py <jsonl>` keeps the closest quote. The label is `chain_out`. Rows are grouped by `state.shape`.
