From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From DeFiProofs Require Import search.Conduit.

Import ListNotations.
Open Scope Z_scope.

Set Default Proof Using "Type".

(** * Best-quote outputs

    The empty conduit quotes [0]. A single quote is returned as
    itself. A longer list returns its maximum. The dominance
    theorem stays in [rocq/search/Conduit.v]. *)

Lemma best_quote_empty : best_quote [] = 0.
Proof. reflexivity. Qed.

Lemma best_quote_singleton : best_quote [-3] = -3.
Proof. reflexivity. Qed.

Lemma best_quote_interior_max : best_quote [1; 4; 2] = 4.
Proof. reflexivity. Qed.
