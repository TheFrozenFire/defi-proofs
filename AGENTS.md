# defi-proofs — operating rules

This project formalizes **DeFi pool and routing mathematics**. It applies
the `formal-verification` harness's disciplines to that theory. Read
these before adding a definition, a proof, or a witness.

## Where work goes

- **Reusable, problem-agnostic algebra → `../rocq-proofs/`.** A lemma
  that a second development needs belongs in the shared library
  (`-R ../../rocq-proofs RocqProofs`). Prefer a focused file over
  growing an unrelated one.
- **DeFi-specific model + proofs → `rocq/<domain>/`.** Logical path
  `DeFiProofs.<domain>`. Domains are `curve` (one pool, including
  its backward quote), `route` (price impact, hops, hub labels, and the mint),
  `search` (backward bisection,
  conduits, and candidate ranking), and `fit` (increasing concave
  quotes and their slope-merge). Instantiate the library. Do not
  re-derive it. Write the proof against the formula modeled here.
- **Numerical witnesses → `cas/NN_<topic>.gp`.** One concern per file,
  numbered. Gate them with the harness `tooling/cas-gate.sh`.
- **Rocq checks → `tests/<domain>/`.** Logical path `DeFiProofsTests`.
  The library does not import this theory. Each computational
  definition has a concrete check in the matching file, one for each
  branch of that definition. `cp_num_at_20_1_5` in
  `tests/curve/ConstantProduct.v` is that shape. Step lemmas stay in
  `rocq/`.
- Work lives in `rocq/`, `cas/`, and `tests/`. Harness skills stay in
  `../formal-verification/.agents/skills/` (`orient`, `domain-model`,
  `rocq-sim`, `rocq-mcp`, `cas-witness`, `lamport-write`,
  `lamport-audit`, `testing`, `testing-rocq`, `testing-cas`,
  `print-assumptions`, `coverage-toc`,
  `adversarial-review`) and are used from there. Place a new
  definition with `domain-model` before proving it. `curve`,
  `route`, `search`, and `fit` are those domains. Write the proof
  with `lamport-write`: a non-obvious step is a lemma, and the
  theorem cites it. `nleg_tight_leg` in `rocq/route/Leontief.v` is
  that shape. A concrete check of a definition goes in `tests/`
  (`testing-rocq`).

The harness exemplar is `corpus/defi-pool-math`. This repo proves the
pool theory as exact rational arithmetic, cleared to polynomial
statements over `Z`.

Names in new text are the shape names (`constant_product`,
`concentrated`, `curve`, `balancer`, `metric`) and the formula names
in `cas/select_fit.py`. The claim index is `docs/crosswalk.md`.
The fitter is `docs/fit.md`. Directions outside the bar are
`docs/fit-error.md`. The pair conduit is `docs/conduit.md`.
The basket program is `docs/routing.md`. The shared ledger is
`docs/depletion.md`. Hub labels are `docs/hub.md`.

## Core disciplines

1. **Cross-confirm (≥2 tools that fail differently).** Every headline
   property is proved in Rocq and witnessed in PARI/GP. Name both
   beside the claim. Rocq can be vacuously green about the wrong
   object. CAS catches that.

2. **A green result is not a proof until you know what it
   constrained.** `Print Assumptions` on every headline theorem is
   *Closed under the global context* unless an assumption is
   disclosed in the statement. Snapshot the baseline with the harness
   `print-assumptions` skill after a green build.

3. **Model the idealized identity.** A proof here is the
   denominator-cleared polynomial over `Z`. The floored quote is
   `cas/pool_quote.py`. A labeled direction is accepted by the
   basis-point bar in `docs/fit.md`. A CAS witness checks the same
   identity the Rocq file states.

4. **State intent-derived properties, not only definitional ones.**
   "This function matches its defining formula" is definitional. "The
   ratio-matching split maximizes the Leontief mint quantity" is the
   claim. Prove the claim.

5. **Honest closure (never let a headline outrun its theorem).** Say
   what was proved: local versus global, conditional versus
   unconditional, one pool family versus all of them. A **new**
   plan or cut runs harness `lamport-audit` as a review. Do not
   check those writeups into `notes/`. The durable split is Rocq:
   an unused `*_open_named` for the strong sentence, the weaker
   theorem, and `Not [that_open_named]` on the subsection comment.
   `NamedRefuse` is out of model, not a ban on a nearby lemma.
   Never `Axiom` a refuse. `Admitted` is debt, not a gap marker.
   Lamport is not a confirming tool.

6. **Read the actual formula before modeling it.** Briefs go stale.
   The formula is the ground truth.

## Rocq proofs go through rocq-mcp

Writing, fixing, or querying a `.v` file means load
`../formal-verification/.agents/skills/rocq-mcp/SKILL.md` and drive
the prover there before the first tactic. `run-check.sh` compiles a
finished file. CAS and a Lamport audit are their own passes. `pet`
is this tree's Rocq: opam `rocq-lsp`, 9.1.
Pass `workspace=` as this directory's `rocq/` (the `_CoqProject`
directory). The workspace root that keeps `../rocq-proofs` inside the
sandbox is `/home/jmart/git/TheFrozenFire`.

## Toolchain

- **Rocq 9.1** (`rocq compile`), `From Stdlib Require Import`,
  `-native-compiler no`, opam switch `rocq-lsp`.
  `rocq/run-check.sh` builds `../rocq-proofs` and then this tree.
  Cancellation lemmas live in `RocqProofs.ZCancel`.
- **PARI/GP** (`gp`). `gp -q` exits 0 even on `error()`. Witnesses go
  through the harness `tooling/cas-gate.sh`.
- `bash run-check.sh` runs CAS, then the Rocq library, then `tests/`.
  A missing tool skips.
  `lamport-gate` skips when no `STATUS.yaml` exists. Do not add one.

## Rocq style (matches `rocq-proofs/PROOF_STYLE.md`)

- `(** * *)` / `(** ** *)` section headers are the coverage TOC. Do
  not cite a hand-written theory document from a `.v` file.
- Descriptive hypothesis names. Never `H0` / `H1`.
- `Set Default Proof Using "Type"` is the default. Omit it, with a
  note, in a file whose sections carry hypotheses used selectively.
