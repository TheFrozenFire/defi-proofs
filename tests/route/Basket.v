From Stdlib Require Import ZArith.
From Stdlib Require Import Lia.
From DeFiProofs Require Import route.Basket.

Open Scope Z_scope.

Set Default Proof Using "Type".

(** * Basket-count outputs

    Holding [10] against a requirement of [2] supports [4] and [5]
    baskets, and not [6]. [5] is the last count. The quantified
    theorems stay in [rocq/route/Basket.v]. *)

Lemma supported_at_4 : supported 10 2 4.
Proof. unfold supported. lia. Qed.

Lemma supported_at_5 : supported 10 2 5.
Proof. unfold supported. lia. Qed.

Lemma not_supported_at_6 : ~ supported 10 2 6.
Proof. unfold supported. lia. Qed.

Lemma last_count_at_5 : last_count 10 2 5.
Proof. unfold last_count, supported. lia. Qed.

Lemma not_last_count_at_4 : ~ last_count 10 2 4.
Proof. unfold last_count, supported. lia. Qed.
