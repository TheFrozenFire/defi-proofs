From Stdlib Require Import ZArith.
From DeFiProofs Require Import fit.Hyperbola.

Open Scope Z_scope.

Set Default Proof Using "Type".

(** * Hyperbola fit outputs

    The cleared parameters of the samples [(1, 4)] and [(2, 2)],
    evaluated at input [3]. The curve theorems stay in
    [rocq/fit/Hyperbola.v]. *)

Lemma hyp_D_at_sample : hyp_D 1 4 2 2 = 6.
Proof. reflexivity. Qed.

Lemma hyp_N_at_sample : hyp_N 1 4 2 2 = -4.
Proof. reflexivity. Qed.

Lemma hyp_A_at_sample : hyp_A 1 4 2 2 = 8.
Proof. reflexivity. Qed.

Lemma hyp_Q_at_3 : hyp_Q 1 4 2 2 3 = 14.
Proof. reflexivity. Qed.

Lemma hyp_P_at_3 : hyp_P 1 4 2 2 3 = 24.
Proof. reflexivity. Qed.
