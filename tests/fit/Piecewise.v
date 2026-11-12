From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
From DeFiProofs Require Import fit.Piecewise.

Import ListNotations.
Open Scope Z_scope.

Set Default Proof Using "Type".

(** * Piecewise-chain outputs

    A singleton chain is accepted. Three rising points with a
    falling slope are accepted; the same knots with a rising slope
    are not. The chord numerator is the linear blend. The concavity
    theorems stay in [rocq/fit/Piecewise.v]. *)

Lemma chain_ok_singleton : chain_ok [(0, 0)].
Proof. reflexivity. Qed.

Lemma chain_ok_falling_slope : chain_ok [(0, 0); (2, 2); (4, 3)].
Proof. simpl. lia. Qed.

Lemma chain_ok_rising_slope : ~ chain_ok [(0, 0); (2, 1); (4, 4)].
Proof. simpl. lia. Qed.

Lemma last_xy_empty : last_xy [] = None.
Proof. reflexivity. Qed.

Lemma last_xy_singleton : last_xy [(1, 2)] = Some (1, 2).
Proof. reflexivity. Qed.

Lemma last_xy_three : last_xy [(0, 0); (1, 2); (3, 4)] = Some (3, 4).
Proof. reflexivity. Qed.

Lemma chord_num_midpoint : chord_num 0 0 4 8 2 = 16.
Proof. reflexivity. Qed.
