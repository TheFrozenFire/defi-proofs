From Stdlib Require Import ZArith.
From DeFiProofs Require Import route.Hub.

Open Scope Z_scope.

Set Default Proof Using "Type".

(** * Two-hub outputs

    First leg reserves 8 and 8, middle reserves 4 and 16, outer
    reserves 8 and 8, input 8, unit multipliers. The comparison
    theorems stay in [rocq/route/Hub.v]. *)

Lemma two_hub_num_at_middle_4_16 : two_hub_num 8 1 16 1 8 1 8 = 8192.
Proof. reflexivity. Qed.

Lemma two_hub_den_at_middle_4_16 : two_hub_den 8 1 4 8 1 16 8 1 8 = 2048.
Proof. reflexivity. Qed.
