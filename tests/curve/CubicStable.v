From Stdlib Require Import ZArith.
From DeFiProofs Require Import curve.CubicStable.

Open Scope Z_scope.

Set Default Proof Using "Type".

(** * Cubic invariant output

    [cubic_inv 2 3] is [8 * 3 + 2 * 27]. The factoring theorem stays
    in [rocq/curve/CubicStable.v]. *)

Lemma cubic_inv_at_2_3 : cubic_inv 2 3 = 78.
Proof. reflexivity. Qed.
