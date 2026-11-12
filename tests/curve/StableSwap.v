From Stdlib Require Import ZArith.
From DeFiProofs Require Import curve.StableSwap.

Open Scope Z_scope.

Set Default Proof Using "Type".

(** * StableSwap outputs

    The peg reserves [x = y = 2], [D = 4], amplification [1]. Both
    sides of the invariant agree. The quantified theorems stay in
    [rocq/curve/StableSwap.v]. *)

Lemma stable_lhs_at_peg : stable_lhs 1 2 2 4 = 320.
Proof. reflexivity. Qed.

Lemma stable_rhs_at_peg : stable_rhs 1 2 2 4 = 320.
Proof. reflexivity. Qed.

Lemma stable_balanced_at_peg : stable_balanced 1 2 2 4.
Proof. unfold stable_balanced. reflexivity. Qed.
