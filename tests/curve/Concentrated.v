From Stdlib Require Import ZArith.
From DeFiProofs Require Import curve.Concentrated.

Open Scope Z_scope.

Set Default Proof Using "Type".

(** * Concentrated-liquidity outputs

    [n = 3] shares of [cp_num 20 1 5], and a denominator with a
    wider virtual reserve [m = 4]. The quantified theorems stay in
    [rocq/curve/Concentrated.v]. *)

Lemma scaled_num_at_3_20_1_5 : scaled_num 3 20 1 5 = 300.
Proof. reflexivity. Qed.

Lemma scaled_den_at_3_4_10_1_5 : scaled_den 3 4 10 1 5 = 50.
Proof. reflexivity. Qed.
