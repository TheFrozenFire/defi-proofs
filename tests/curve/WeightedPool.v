From Stdlib Require Import ZArith.
From DeFiProofs Require Import curve.WeightedPool.

Open Scope Z_scope.

Set Default Proof Using "Type".

(** * Weighted-pool outputs

    A concrete value of [weight_inv]. The quantified theorems stay
    in [rocq/curve/WeightedPool.v]. *)

Lemma weight_inv_at_2_3_exponents : weight_inv 3 2 2 3 = 72.
Proof. reflexivity. Qed.
