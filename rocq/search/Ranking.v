From Stdlib Require Import ZArith.
From Stdlib Require Import Lia.
From DeFiProofs Require Import curve.ConstantProduct.
From DeFiProofs Require Import route.MultiHop.

Open Scope Z_scope.

Set Default Proof Using "Type".

(** * Ranking Candidates

    Capacity and efficiency are different rankings. A deep pool can
    be the worse producer on a small trade and the better producer
    once the trade is large enough to exhaust the generous pool.
    A path of two hops can beat the direct market between the same
    tokens. The best of a set of candidates does not depend on the
    order they are considered, and dropping the better one lowers it. *)

(** At a small size the generous pool pays more. At a large size the
    deep pool pays more, and its output reserve is the larger cap. *)
Theorem capacity_efficiency_diverge :
  exists xA yA kA xB yB kB dx_small dx_large,
  0 < xA /\ 0 < yA /\ 0 < kA /\
  0 < xB /\ 0 < yB /\ 0 < kB /\
  0 < dx_small /\ 0 < dx_large /\
  yB < yA /\
  cp_num yB kB dx_small * cp_den xA kA dx_small
    > cp_num yA kA dx_small * cp_den xB kB dx_small /\
  cp_num yA kA dx_large * cp_den xB kB dx_large
    > cp_num yB kB dx_large * cp_den xA kA dx_large.
Proof.
  exists 1000, 100, 1, 10, 20, 1, 10, 1000.
  unfold cp_num, cp_den. repeat split; lia.
Qed.

(** Two hops through an intermediate token pay more, on this witness,
    than the direct pool at the same input. *)
Theorem multileg_beats_direct :
  exists x y k dx x1 y1 k1 x2 y2 k2,
  0 < x /\ 0 < y /\ 0 < k /\ 0 < dx /\
  0 < x1 /\ 0 < y1 /\ 0 < k1 /\
  0 < x2 /\ 0 < y2 /\ 0 < k2 /\
  hop_num y1 k1 y2 k2 dx * cp_den x k dx
    > cp_num y k dx * hop_den x1 k1 x2 y1 k2 dx.
Proof.
  exists 100, 10, 1, 10, 10, 10, 1, 10, 50, 1.
  unfold hop_num, hop_den, cp_num, cp_den. repeat split; lia.
Qed.

(** ** The candidate set *)

Theorem candidate_order_irrelevant :
  forall direct hub, Z.max direct hub = Z.max hub direct.
Proof.
  intros direct hub. apply Z.max_comm.
Qed.

Theorem dropping_a_better_candidate_loses :
  forall kept dropped,
  kept < dropped ->
  Z.max kept kept < Z.max kept dropped.
Proof.
  intros kept dropped Hlt.
  assert (Ekept : Z.max kept kept = kept) by (apply Z.max_l; lia).
  assert (Edrop : Z.max kept dropped = dropped) by (apply Z.max_r; lia).
  lia.
Qed.
