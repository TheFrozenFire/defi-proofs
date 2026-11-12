# defi-proofs

Idealized mathematics of a liquidity pool, and of routing across pools. The statements are exact arithmetic over the integers.

Proofs are in `rocq/`. PARI/GP witnesses are in `cas/`.

## Subjects

| | |
|---|---|
| `rocq/curve/` | One pool: constant product and its backward quote, a weighted pool, a stable pool, the cubic stable invariant, and concentrated liquidity across a tick |
| `rocq/route/` | How a quote composes: price impact, hops, hub labels, and the mint |
| `rocq/search/` | Backward search for a basket: bisection, conduits, and ranking |
| `rocq/fit/` | A quote for one direction, and merging two quotes by slope |

The claims are listed in [`docs/crosswalk.md`](docs/crosswalk.md).

## Neighbors

| Repo | Role |
|---|---|
| [`formal-verification`](https://github.com/TheFrozenFire/formal-verification) | The harness for this work. |
| [`rocq-proofs`](https://github.com/TheFrozenFire/rocq-proofs) | Shared algebra. |

## Check

```sh
bash run-check.sh
```
