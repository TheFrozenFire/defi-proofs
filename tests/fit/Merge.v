From Stdlib Require Import ZArith.
From DeFiProofs Require Import fit.Merge.

Open Scope Z_scope.

Set Default Proof Using "Type".

(** * Slope-merge outputs

    A cap of slope [3] and width [4], inside the width and past it.
    A greedy pair fills the slope-[2] piece of width [3] before the
    slope-[5] piece of width [4]. The merge theorems stay in
    [rocq/fit/Merge.v]. *)

Lemma cap_out_inside : cap_out 3 4 2 = 6.
Proof. reflexivity. Qed.

Lemma cap_out_past_width : cap_out 3 4 10 = 12.
Proof. reflexivity. Qed.

Lemma greedy_pair_on_first : greedy_pair 2 3 5 4 2 = 4.
Proof. reflexivity. Qed.

Lemma greedy_pair_on_second : greedy_pair 2 3 5 4 5 = 16.
Proof. reflexivity. Qed.

Lemma greedy_pair_past_both : greedy_pair 2 3 5 4 10 = 26.
Proof. reflexivity. Qed.
