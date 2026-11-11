From Stdlib Require Import ZArith.
From Stdlib Require Import Lia.

Open Scope Z_scope.

Set Default Proof Using "Type".

(** * Latency On Two Roads

    Demand is 2. The linear road's latency equals its flow, so its
    social cost is the square of that flow and the marginal of the
    square is twice the flow. The other road's latency is the constant
    2. Flow [f] on the linear road and [2 - f] on the constant road
    costs [(2 - f) * 2 + f * f].

    Sending all of the demand down the linear road costs 4, and the
    unused constant road has the same latency, so neither road is
    strictly cheaper. Sending it all down the constant road leaves the
    linear road at latency 0. No split that uses both roads equalizes
    the two latencies. The cost is 3 only at flow 1, where the linear
    road's marginal social cost equals the constant latency. The corner
    cost and that minimum are in the ratio 4/3.

    A second network has the same two latencies on the way into a pair
    of roads, and a cross link of latency 0. The even split still costs
    3 on each path. Putting both units across the cross link costs 4,
    and each path that avoids the link costs 4 as well. *)

Definition linear_latency (f : Z) : Z := f.
Definition constant_latency : Z := 2.
Definition linear_social (f : Z) : Z := f * f.
Definition linear_marginal_social (f : Z) : Z := 2 * f.

Definition pigou_cost (f : Z) : Z :=
  (2 - f) * constant_latency + linear_social f.

Theorem linear_social_gap :
  forall f df,
  linear_social (f + df) - linear_social f
  = linear_marginal_social f * df + df * df.
Proof. intros. unfold linear_social, linear_marginal_social. ring. Qed.

Theorem pigou_cost_poly :
  forall f, pigou_cost f = 4 - 2 * f + f * f.
Proof. intros. unfold pigou_cost, constant_latency, linear_social. ring. Qed.

Theorem pigou_cost_gap :
  forall f, pigou_cost f - 3 = (f - 1) * (f - 1).
Proof. intros. unfold pigou_cost, constant_latency, linear_social. ring. Qed.

Theorem pigou_cost_at_least_three :
  forall f, 3 <= pigou_cost f.
Proof.
  intros f.
  assert (Hg : pigou_cost f - 3 = (f - 1) * (f - 1)) by apply pigou_cost_gap.
  assert (Hn : 0 <= (f - 1) * (f - 1)) by apply Z.square_nonneg.
  lia.
Qed.

Theorem pigou_unique_minimum :
  forall f, pigou_cost f = 3 <-> f = 1.
Proof.
  intros f. split.
  - intros Heq.
    assert (Hg : pigou_cost f - 3 = (f - 1) * (f - 1)) by apply pigou_cost_gap.
    assert (Hz : (f - 1) * (f - 1) = 0) by lia.
    apply Z.mul_eq_0 in Hz. lia.
  - intros ->.
    assert (Hg : pigou_cost 1 - 3 = (1 - 1) * (1 - 1)) by apply pigou_cost_gap.
    lia.
Qed.

Theorem pigou_costs :
  pigou_cost 0 = 4 /\ pigou_cost 1 = 3 /\ pigou_cost 2 = 4.
Proof. unfold pigou_cost, constant_latency, linear_social. repeat split; lia. Qed.

Theorem pigou_ratio :
  pigou_cost 2 * 3 = pigou_cost 1 * 4.
Proof. unfold pigou_cost, constant_latency, linear_social. lia. Qed.

Theorem pigou_linear_corner_ties :
  linear_latency 2 = constant_latency.
Proof. unfold linear_latency, constant_latency. lia. Qed.

Theorem pigou_constant_corner_loses :
  linear_latency 0 < constant_latency.
Proof. unfold linear_latency, constant_latency. lia. Qed.

Theorem pigou_split_latencies_differ :
  forall fl fc,
  0 < fl -> 0 < fc -> fl + fc = 2 ->
  linear_latency fl <> constant_latency.
Proof. intros. unfold linear_latency, constant_latency. lia. Qed.

Theorem pigou_optimum_equalizes_marginals :
  linear_marginal_social 1 = constant_latency.
Proof. unfold linear_marginal_social, constant_latency. lia. Qed.

Theorem pigou_equilibrium_marginals_differ :
  linear_latency 2 = constant_latency /\
  linear_marginal_social 2 <> constant_latency.
Proof. unfold linear_latency, linear_marginal_social, constant_latency. lia. Qed.

(** ** A cross link *)

Definition edge_linear (flow : Z) : Z := flow.
Definition edge_constant : Z := 2.
Definition edge_cross : Z := 0.

Theorem braess_split :
  edge_linear 1 + edge_constant = 3 /\
  edge_constant + edge_linear 1 = 3.
Proof. unfold edge_linear, edge_constant. lia. Qed.

Theorem braess_cross :
  edge_linear 2 + edge_cross + edge_linear 2 = 4 /\
  edge_linear 2 + edge_constant = 4 /\
  edge_constant + edge_linear 2 = 4.
Proof. unfold edge_linear, edge_constant, edge_cross. repeat split; lia. Qed.

Theorem braess_cross_raises_the_latency :
  edge_linear 1 + edge_constant < edge_linear 2 + edge_cross + edge_linear 2.
Proof. unfold edge_linear, edge_constant, edge_cross. lia. Qed.
