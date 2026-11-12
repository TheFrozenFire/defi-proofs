From Stdlib Require Import ZArith.
From DeFiProofs Require Import route.Routing.

Open Scope Z_scope.

Set Default Proof Using "Type".

(** * Two-road outputs

    One unit of flow on the linear road, and the constant road's
    latency of [2]. The comparison theorems stay in
    [rocq/route/Routing.v]. *)

Lemma linear_latency_at_4 : linear_latency 4 = 4.
Proof. reflexivity. Qed.

Lemma constant_latency_is_2 : constant_latency = 2.
Proof. reflexivity. Qed.

Lemma linear_social_at_4 : linear_social 4 = 16.
Proof. reflexivity. Qed.

Lemma linear_marginal_social_at_4 : linear_marginal_social 4 = 8.
Proof. reflexivity. Qed.

Lemma pigou_cost_at_1 : pigou_cost 1 = 3.
Proof. reflexivity. Qed.

Lemma edge_linear_at_1 : edge_linear 1 = 1.
Proof. reflexivity. Qed.

Lemma edge_constant_is_2 : edge_constant = 2.
Proof. reflexivity. Qed.

Lemma edge_cross_is_0 : edge_cross = 0.
Proof. reflexivity. Qed.
