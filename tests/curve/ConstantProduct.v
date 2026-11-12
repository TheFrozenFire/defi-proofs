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

Lemma fee_num_at_20_5_997 : fee_num 20 5 997 = 99700.
Proof. reflexivity. Qed.

Lemma fee_num_at_full_keep : fee_num 20 5 1000 = 100000.
Proof. reflexivity. Qed.

Lemma fee_den_at_10_5_1000_997 : fee_den 10 5 1000 997 = 14985.
Proof. reflexivity. Qed.

Lemma fee_den_at_full_keep : fee_den 10 5 1000 1000 = 15000.
Proof. reflexivity. Qed.

Lemma retained_den2_at_second_piece : retained_den2 10 5 3 1000 997 = 17991.
Proof. reflexivity. Qed.

Lemma retained_den2_at_zero_second : retained_den2 10 5 0 1000 997 = 15000.
Proof. reflexivity. Qed.
