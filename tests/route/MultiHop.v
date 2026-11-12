From Stdlib Require Import ZArith.
From DeFiProofs Require Import route.MultiHop.

Open Scope Z_scope.

Set Default Proof Using "Type".

(** * Two-hop outputs

    First hop [cp_num 20 1 5 = 100] and [cp_den 10 1 5 = 15], second
    reserves [x2 = 8], [y2 = 10], unit multipliers. The subadditivity
    theorem stays in [rocq/route/MultiHop.v]. *)

Lemma hop_num_at_sample : hop_num 20 1 10 1 5 = 1000.
Proof. reflexivity. Qed.

Lemma hop_den_at_sample : hop_den 10 1 8 20 1 5 = 220.
Proof. reflexivity. Qed.
