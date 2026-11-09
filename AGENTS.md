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
  `DeFiProofs.<domain>`. Domains are `curve` (one pool), `route`
  (composition, cost, and the mint), `search` (backward bisection,
  conduits, and candidate ranking), and `fit` (increasing concave
  quotes and their slope-merge). Instantiate the library. Do not
  re-derive it. Write the proof against the formula modeled here.
- **Numerical witnesses → `cas/NN_<topic>.gp`.** One concern per file,
  numbered. Gate them with the harness `tooling/cas-gate.sh`.
- This is a **dedicated theory repo**. Work lives at the repo root
  (`rocq/`, `cas/`). Do not introduce a `formal-verification/`
  subtree. Harness skills live in
  `../formal-verification/.agents/skills/` (`orient`, `rocq-sim`,
  `rocq-mcp`, `cas-witness`, `lamport-audit`, `print-assumptions`,
  `coverage-toc`, `adversarial-review`). Do not copy them.

The harness exemplar for this mathematics is `corpus/defi-pool-math`.
Constant-product facts over `Z` already have a home there. This repo
holds the idealized pool theory: exact rational arithmetic, cleared
to polynomial statements over `Z`.

New text uses the shape names (`constant_product`, `concentrated`,
`curve`, `balancer`, `metric`) and the formula names in
`cas/select_fit.py`. A venue, a product, or a deployment is not a
name in this repo. The claim index is `docs/crosswalk.md`. The labeled-direction
fitter is `docs/fit.md`. Directions still outside the bar are
`docs/fit-error.md`.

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
   denominator-cleared polynomial over `Z`. Production rounding is
   not a proof obligation. The floored quote is `cas/pool_quote.py`,
   and a labeled direction is accepted by the basis-point bar in
   `docs/fit.md`. A CAS witness checks the same identity the Rocq
   file states.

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

6. **Record why a tier was skipped.** Certora, Halmos, and the Rocq
   equivalence tier (Gallina ↔ solc Yul) are EVM-bound and skipped
   here. There is no bytecode in this repo. CAS + Rocq SIM are the
   two tools. A claim about a compiled contract belongs in that
   product's `formal-verification/` tree.

7. **Read the actual formula before modeling it.** Briefs go stale.
   The formula is the ground truth.

## Rocq proofs go through rocq-mcp

Writing, fixing, or querying a `.v` file means load
`../formal-verification/.agents/skills/rocq-mcp/SKILL.md` and drive
the prover there before the first tactic. `run-check.sh` confirms a
file that is already finished. CAS and a Lamport route audit are not
Rocq sessions. `pet` must be this tree's Rocq: opam `rocq-lsp`, 9.1.
Pass `workspace=` as this directory's `rocq/` (the `_CoqProject`
directory). The workspace root that keeps `../rocq-proofs` inside the
sandbox is `/home/jmart/git/TheFrozenFire`.

## Toolchain

- **Rocq 9.1** (`rocq compile`), `From Stdlib Require Import`,
  `-native-compiler no`. The Coq 8.20.1 pin is for rocq-of-solidity
  only. This tree does not take it. `rocq/run-check.sh` selects
  `opam exec --switch=rocq-lsp -- rocq compile` and builds
  `../rocq-proofs` before this tree once `.v` files exist.
- **PARI/GP** (`gp`). `gp -q` exits 0 even on `error()`. Witnesses go
  through the harness `tooling/cas-gate.sh`.
- `bash run-check.sh` runs CAS, then Rocq. A missing tool skips.
  `lamport-gate` skips when no `STATUS.yaml` exists. Do not add one.

## Rocq style (matches `rocq-proofs/PROOF_STYLE.md`)

- `(** * *)` / `(** ** *)` section headers are the coverage TOC. Do
  not cite a hand-written theory document from a `.v` file.
- Descriptive hypothesis names. Never `H0` / `H1`.
- `Set Default Proof Using "Type"` is the default. Omit it, with a
  note, in a file whose sections carry hypotheses used selectively.
