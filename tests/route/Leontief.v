From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From DeFiProofs Require Import route.Leontief.

Import ListNotations.
Open Scope Z_scope.

Set Default Proof Using "Type".

(** * Mint-vector outputs

    Sum and minimum of a short input vector, including the empty
    vector and a one-element vector. The balance theorem stays in
    [rocq/route/Leontief.v]. *)

Lemma sumZ_empty : sumZ [] = 0.
Proof. reflexivity. Qed.

Lemma sumZ_three : sumZ [1; 2; 3] = 6.
Proof. reflexivity. Qed.

Lemma sumZ_with_negative : sumZ [10; -4] = 6.
Proof. reflexivity. Qed.

Lemma list_min_empty : list_min [] = 0.
Proof. reflexivity. Qed.

Lemma list_min_singleton : list_min [5] = 5.
Proof. reflexivity. Qed.

Lemma list_min_interior : list_min [3; 1; 4] = 1.
Proof. reflexivity. Qed.
