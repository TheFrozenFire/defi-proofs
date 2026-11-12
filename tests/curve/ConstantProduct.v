From Stdlib Require Import ZArith.
From DeFiProofs Require Import curve.ConstantProduct.

Open Scope Z_scope.

Set Default Proof Using "Type".

(** * Constant product outputs

    Concrete values of [cp_num] and [cp_den]. A change to either
    definition fails this file. The quantified theorems stay in
    [rocq/curve/ConstantProduct.v]. *)

Lemma cp_num_at_20_1_5 : cp_num 20 1 5 = 100.
Proof. reflexivity. Qed.

Lemma cp_num_at_20_1_0 : cp_num 20 1 0 = 0.
Proof. reflexivity. Qed.

Lemma cp_den_at_10_1_5 : cp_den 10 1 5 = 15.
Proof. reflexivity. Qed.
