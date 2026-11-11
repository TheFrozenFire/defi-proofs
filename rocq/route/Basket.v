From Stdlib Require Import ZArith.
From Stdlib Require Import Lia.
From DeFiProofs Require Import curve.ConstantProduct.

Open Scope Z_scope.

Set Default Proof Using "Type".

(** * Basket Count

    A basket asks for [r] of an output. Holding [h] supports count [q]
    when [q * r <= h]. The last count is the largest such [q], and for
    [r > 0] it is [h / r]. Two outputs support the minimum of their
    last counts. A negative holding supports no nonnegative count, and
    a negative last count is a negative holding. Raising either holding
    cannot lower the count. Opening a pool for a fixed cost wins when
    the count it adds still exceeds the count without it.

    Two identical constant-product legs with reserves 6 and one budget
    of 6 support count 2 when the budget is split evenly, and count 1
    when it is split 4 and 2. The weight on a leg is its denominator
    and the holding is its numerator, which is the cleared form of one
    output token per basket. *)

Definition supported (h r q : Z) : Prop := q * r <= h.

Definition last_count (h r q : Z) : Prop :=
  supported h r q /\ ~ supported h r (q + 1).

Theorem support_monotone :
  forall h h' r q,
  h <= h' -> supported h r q -> supported h' r q.
Proof. unfold supported. intros. lia. Qed.

Theorem zero_count_supported :
  forall h r, 0 <= h -> supported h r 0.
Proof. unfold supported. intros. lia. Qed.

Theorem negative_holding_supports_no_nonnegative :
  forall h r q,
  h < 0 -> 0 < r -> 0 <= q -> ~ supported h r q.
Proof.
  intros h r q Hh Hr Hq Hs. unfold supported in Hs.
  assert (Hnn : 0 <= q * r) by (apply Z.mul_nonneg_nonneg; lia).
  assert (Hpos : q = 0 \/ 0 < q) by lia.
  destruct Hpos as [Hq0 | Hqpos].
  - subst q. lia.
  - assert (0 < q * r) by (apply Z.mul_pos_pos; assumption). lia.
Qed.

Theorem past_last_fails :
  forall h r q q',
  0 < r ->
  ~ supported h r q ->
  q <= q' ->
  ~ supported h r q'.
Proof.
  intros h r q q' Hr Hn Hle Hs. apply Hn.
  unfold supported in *.
  assert (q * r <= q' * r) by (apply Z.mul_le_mono_nonneg_r; lia).
  lia.
Qed.

Theorem nonnegative_count_needs_holding :
  forall h r q,
  0 <= q -> 0 <= r -> supported h r q -> 0 <= h.
Proof.
  intros h r q Hq Hr Hs. unfold supported in Hs.
  assert (0 <= q * r) by (apply Z.mul_nonneg_nonneg; assumption).
  lia.
Qed.

Theorem negative_count_means_negative_holding :
  forall h r q,
  0 < r -> last_count h r q -> q < 0 -> h < 0.
Proof.
  intros h r q Hr Hl Hq.
  destruct (Z_lt_le_dec h 0) as [Hlt | Hge].
  - exact Hlt.
  - exfalso.
    destruct Hl as [_ Hn].
    assert (Hle : q + 1 <= 0) by lia.
    assert (Hs0 : supported h r 0) by (unfold supported; lia).
    apply (past_last_fails h r (q + 1) 0 Hr Hn Hle). exact Hs0.
Qed.

Theorem last_count_is_div :
  forall h r,
  0 < r -> last_count h r (h / r).
Proof.
  intros h r Hr. unfold last_count, supported.
  assert (Hmod : h = r * (h / r) + (h mod r)).
  { apply Z.div_mod. lia. }
  assert (Hbound : 0 <= h mod r < r).
  { apply Z.mod_pos_bound. exact Hr. }
  split.
  - assert (E : (h / r) * r = r * (h / r)) by ring. lia.
  - intro Hs.
    assert (E : (h / r + 1) * r = r * (h / r) + r) by ring. lia.
Qed.

Theorem div_negative_iff_holding :
  forall h r,
  0 < r -> (h / r < 0 <-> h < 0).
Proof.
  intros h r Hr. split.
  - intros Hneg.
    destruct (Z_lt_le_dec h 0) as [Hlt | Hge].
    + exact Hlt.
    + assert (0 <= h / r) by (apply Z.div_pos; assumption). lia.
  - intros Hlt.
    destruct (Z_lt_le_dec (h / r) 0) as [Hok | Hnn].
    + exact Hok.
    + exfalso.
      assert (Hmod : h = r * (h / r) + (h mod r)).
      { apply Z.div_mod. lia. }
      assert (Hbound : 0 <= h mod r < r) by (apply Z.mod_pos_bound; exact Hr).
      assert (0 <= r * (h / r)) by (apply Z.mul_nonneg_nonneg; lia).
      lia.
Qed.

Theorem last_count_monotone :
  forall h h' r q q',
  0 < r ->
  h <= h' ->
  last_count h r q ->
  last_count h' r q' ->
  q <= q'.
Proof.
  intros h h' r q q' Hr Hle Hl Hl'.
  destruct Hl as [Hq Hn].
  destruct Hl' as [Hq' Hn'].
  unfold supported in *.
  destruct (Z_lt_le_dec q' q) as [Hlt | Hge].
  - exfalso. apply Hn'.
    assert (q' + 1 <= q) by lia.
    assert ((q' + 1) * r <= q * r).
    { apply Z.mul_le_mono_nonneg_r; lia. }
    lia.
  - exact Hge.
Qed.

Theorem count_is_min :
  forall h1 h2 r1 r2 q1 q2,
  0 < r1 -> 0 < r2 ->
  last_count h1 r1 q1 ->
  last_count h2 r2 q2 ->
  supported h1 r1 (Z.min q1 q2) /\
  supported h2 r2 (Z.min q1 q2) /\
  ~ (supported h1 r1 (Z.min q1 q2 + 1) /\
     supported h2 r2 (Z.min q1 q2 + 1)).
Proof.
  intros h1 h2 r1 r2 q1 q2 Hr1 Hr2 Hl1 Hl2.
  destruct Hl1 as [H1 H1n].
  destruct Hl2 as [H2 H2n].
  unfold supported in *.
  destruct (Z_le_dec q1 q2) as [Hle | Hgt].
  - assert (Emin : Z.min q1 q2 = q1) by (apply Z.min_l; exact Hle).
    split; [| split].
    + rewrite Emin. exact H1.
    + rewrite Emin.
      assert (q1 * r2 <= q2 * r2) by (apply Z.mul_le_mono_nonneg_r; lia).
      lia.
    + rewrite Emin. intro Habs. destruct Habs as [Ha _]. exact (H1n Ha).
  - assert (Hle : q2 <= q1) by lia.
    assert (Emin : Z.min q1 q2 = q2) by (apply Z.min_r; exact Hle).
    split; [| split].
    + rewrite Emin.
      assert (q2 * r1 <= q1 * r1) by (apply Z.mul_le_mono_nonneg_r; lia).
      lia.
    + rewrite Emin. exact H2.
    + rewrite Emin. intro Habs. destruct Habs as [_ Hb]. exact (H2n Hb).
Qed.

Theorem slack_leg :
  forall h r q q',
  0 < r -> last_count h r q -> q' < q -> q' * r < h.
Proof.
  intros h r q q' Hr Hl Hlt.
  destruct Hl as [Hq _]. unfold supported in Hq.
  assert (Hle : q' + 1 <= q) by lia.
  assert (Hmul : (q' + 1) * r <= q * r).
  { apply Z.mul_le_mono_nonneg_r; lia. }
  assert (E : (q' + 1) * r = q' * r + r) by ring.
  lia.
Qed.

Theorem binding_leg :
  forall h1 h2 r1 r2 q1 q2,
  0 < r1 -> 0 < r2 ->
  last_count h1 r1 q1 ->
  last_count h2 r2 q2 ->
  q1 < q2 ->
  ~ supported h1 r1 (q1 + 1) /\ q1 * r2 < h2.
Proof.
  intros h1 h2 r1 r2 q1 q2 Hr1 Hr2 Hl1 Hl2 Hlt.
  destruct Hl1 as [_ Hn]. split.
  - exact Hn.
  - apply (slack_leg h2 r2 q2 q1 Hr2 Hl2 Hlt).
Qed.

Theorem basket_count_monotone :
  forall h1 h1' h2 h2' r1 r2,
  0 < r1 -> 0 < r2 ->
  h1 <= h1' -> h2 <= h2' ->
  Z.min (h1 / r1) (h2 / r2) <= Z.min (h1' / r1) (h2' / r2).
Proof.
  intros h1 h1' h2 h2' r1 r2 Hr1 Hr2 Hle1 Hle2.
  assert (H1 : h1 / r1 <= h1' / r1) by (apply Z.div_le_mono; assumption).
  assert (H2 : h2 / r2 <= h2' / r2) by (apply Z.div_le_mono; assumption).
  destruct (Z_le_dec (h1' / r1) (h2' / r2)) as [Hord | Hgt].
  - rewrite (Z.min_l (h1' / r1) (h2' / r2) Hord).
    assert (Z.min (h1 / r1) (h2 / r2) <= h1 / r1) by apply Z.le_min_l.
    lia.
  - assert (Hord : h2' / r2 <= h1' / r1) by lia.
    rewrite (Z.min_r (h1' / r1) (h2' / r2) Hord).
    assert (Z.min (h1 / r1) (h2 / r2) <= h2 / r2) by apply Z.le_min_r.
    lia.
Qed.

(** Opening a pool is worth [q_open] baskets and costs [cost] baskets.
    The closed count wins exactly when the open count, net of that
    cost, is still smaller. *)
Theorem fixed_cost_comparison :
  forall q_open q_closed cost,
  q_open < q_closed + cost <-> q_open - cost < q_closed.
Proof. intros. lia. Qed.

(** Reserves [6, 6], multiplier 1, budget 6. Each leg's holding is its
    output numerator and its weight is its denominator. *)
Theorem uneven_split_lowers_the_count :
  last_count (cp_num 6 1 3) (cp_den 6 1 3) 2 /\
  last_count (cp_num 6 1 4) (cp_den 6 1 4) 2 /\
  last_count (cp_num 6 1 2) (cp_den 6 1 2) 1 /\
  Z.min 2 2 = 2 /\
  Z.min 2 1 = 1.
Proof.
  unfold last_count, supported, cp_num, cp_den. repeat split; lia.
Qed.
