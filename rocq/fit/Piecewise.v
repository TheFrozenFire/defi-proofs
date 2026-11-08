From Stdlib Require Import ZArith.
From Stdlib Require Import Lia.
From Stdlib Require Import List.

Open Scope Z_scope.

Set Default Proof Using "Type".

(** * Piecewise-Linear Fit

    Knots are pairs [(x, y)] with strictly increasing [x] and
    nondecreasing [y]. Adjacent secant slopes fall:

      [(y2 - y1) * (x1 - x0) <= (y1 - y0) * (x2 - x1)].

    The cleared chord is then increasing and concave, it lies under
    every concave curve through the same knots, and its backward cost
    is the same chain with the axes swapped. A flat tail past the last
    accepted input keeps the concavity and makes the capacity finite. *)

Lemma le_cancel_pos_r :
  forall a b c, 0 < c -> a * c <= b * c -> a <= b.
Proof.
  intros a b c Hc Hab.
  destruct (Z.lt_trichotomy a b) as [Hlt | [Heq | Hgt]].
  - lia.
  - lia.
  - exfalso. apply (Z.mul_lt_mono_pos_r c) in Hgt; lia.
Qed.

(** ** Chains *)

Fixpoint chain_ok (k : list (Z * Z)) : Prop :=
  match k with
  | (x0, y0) :: (((x1, y1) :: (x2, y2) :: _) as tail) =>
      x0 < x1 /\ x1 < x2 /\ y0 <= y1 /\ y1 <= y2 /\
      (y2 - y1) * (x1 - x0) <= (y1 - y0) * (x2 - x1) /\
      chain_ok tail
  | (x0, y0) :: (x1, y1) :: nil =>
      x0 < x1 /\ y0 <= y1
  | _ => True
  end.

Fixpoint last_xy (k : list (Z * Z)) : option (Z * Z) :=
  match k with
  | (x, y) :: nil => Some (x, y)
  | _ :: rest => last_xy rest
  | nil => None
  end.

Lemma last_one :
  forall x y, last_xy ((x, y) :: nil) = Some (x, y).
Proof. intros. reflexivity. Qed.

Lemma last_cons :
  forall x y x2 y2 rest,
  last_xy ((x, y) :: (x2, y2) :: rest) = last_xy ((x2, y2) :: rest).
Proof. intros. reflexivity. Qed.

Lemma chain_cons3_tail :
  forall x0 y0 x1 y1 x2 y2 rest,
  chain_ok ((x0, y0) :: (x1, y1) :: (x2, y2) :: rest) ->
  x0 < x1 /\ x1 < x2 /\ y0 <= y1 /\ y1 <= y2 /\
  (y2 - y1) * (x1 - x0) <= (y1 - y0) * (x2 - x1) /\
  chain_ok ((x1, y1) :: (x2, y2) :: rest).
Proof.
  intros. simpl in H. exact H.
Qed.

Lemma chain_ok_suffix :
  forall x0 y0 x1 y1 rest,
  chain_ok ((x0, y0) :: (x1, y1) :: rest) ->
  chain_ok ((x1, y1) :: rest).
Proof.
  intros x0 y0 x1 y1 rest Hok.
  destruct rest as [| [x2 y2] rest'].
  - exact I.
  - apply chain_cons3_tail in Hok.
    destruct Hok as [_ [_ [_ [_ [_ Htail]]]]].
    exact Htail.
Qed.

Lemma last_x_ge :
  forall k x y xn yn,
  chain_ok ((x, y) :: k) ->
  last_xy ((x, y) :: k) = Some (xn, yn) ->
  x <= xn.
Proof.
  induction k as [| [x2 y2] rest IH]; intros x y xn yn Hok Hlast.
  - rewrite last_one in Hlast. inversion Hlast. lia.
  - rewrite last_cons in Hlast.
    destruct rest as [| [x3 y3] rest'].
    + rewrite last_one in Hlast. inversion Hlast. simpl in Hok. lia.
    + assert (Htail : chain_ok ((x2, y2) :: (x3, y3) :: rest')).
      { apply chain_cons3_tail in Hok.
        destruct Hok as [_ [_ [_ [_ [_ Htail]]]]].
        exact Htail. }
      assert (Hx2 : x2 <= xn).
      { apply IH with (y := y2) (yn := yn); auto. }
      apply chain_cons3_tail in Hok.
      destruct Hok as [Hx [Hx23 [_ [_ [_ _]]]]].
      clear IH. lia.
Qed.

(** The chord from the first knot to the last is no steeper than the
    first piece. *)

Lemma chord_le_head :
  forall k x0 y0 x1 y1 xn yn,
  chain_ok ((x0, y0) :: (x1, y1) :: k) ->
  last_xy ((x1, y1) :: k) = Some (xn, yn) ->
  (yn - y0) * (x1 - x0) <= (y1 - y0) * (xn - x0).
Proof.
  induction k as [| [x2 y2] rest IH]; intros x0 y0 x1 y1 xn yn Hok Hlast.
  - rewrite last_one in Hlast. inversion Hlast. lia.
  - rewrite last_cons in Hlast.
    assert (Hparts := chain_cons3_tail x0 y0 x1 y1 x2 y2 rest Hok).
    destruct Hparts as [Hx01 [Hx12 [Hy01 [Hy12 [Hslope Htail]]]]].
    assert (IH1 :
      (yn - y1) * (x2 - x1) <= (y2 - y1) * (xn - x1)).
    { apply (IH x1 y1 x2 y2 xn yn Htail Hlast). }
    assert (Hdx12 : 0 < x2 - x1). { clear Hslope IH1. lia. }
    assert (Hdx01 : 0 <= x1 - x0). { clear Hslope IH1. lia. }
    assert (Hdx1n : 0 <= xn - x1).
    { assert (Hend_ok : chain_ok ((x2, y2) :: rest)).
      { destruct rest as [| [x3 y3] rest'].
        - exact I.
        - apply chain_cons3_tail in Htail.
          destruct Htail as [_ [_ [_ [_ [_ Hok2]]]]].
          exact Hok2. }
      assert (Hx2n : x2 <= xn).
      { apply last_x_ge with (k := rest) (y := y2) (yn := yn); auto. }
      clear Hslope IH1. lia. }
    assert (Hleft :
      (yn - y1) * (x2 - x1) * (x1 - x0)
        <= (y2 - y1) * (xn - x1) * (x1 - x0)).
    { apply Z.mul_le_mono_nonneg_r.
      - exact Hdx01.
      - exact IH1. }
    assert (Hright :
      (y2 - y1) * (x1 - x0) * (xn - x1)
        <= (y1 - y0) * (x2 - x1) * (xn - x1)).
    { apply Z.mul_le_mono_nonneg_r.
      - exact Hdx1n.
      - exact Hslope. }
    assert (Hchain :
      (yn - y1) * (x1 - x0) * (x2 - x1)
        <= (y1 - y0) * (xn - x1) * (x2 - x1)).
    { apply Z.le_trans with (m := (y2 - y1) * (x1 - x0) * (xn - x1)).
      - assert (EA :
          (yn - y1) * (x1 - x0) * (x2 - x1)
            = (yn - y1) * (x2 - x1) * (x1 - x0)) by ring.
        assert (EB :
          (y2 - y1) * (x1 - x0) * (xn - x1)
            = (y2 - y1) * (xn - x1) * (x1 - x0)) by ring.
        rewrite EA, EB. exact Hleft.
      - assert (EC :
          (y1 - y0) * (x2 - x1) * (xn - x1)
            = (y1 - y0) * (xn - x1) * (x2 - x1)) by ring.
        rewrite <- EC. exact Hright. }
    apply le_cancel_pos_r with (c := x2 - x1).
    + exact Hdx12.
    + assert (EL :
        (yn - y0) * (x1 - x0) * (x2 - x1)
          = (yn - y1) * (x1 - x0) * (x2 - x1)
            + (y1 - y0) * (x1 - x0) * (x2 - x1)) by ring.
      assert (ER :
        (y1 - y0) * (xn - x0) * (x2 - x1)
          = (y1 - y0) * (xn - x1) * (x2 - x1)
            + (y1 - y0) * (x1 - x0) * (x2 - x1)) by ring.
      rewrite EL, ER. apply Z.add_le_mono_r. exact Hchain.
Qed.

Lemma chain_end_y :
  forall k x0 y0 x1 y1 xn yn,
  chain_ok ((x0, y0) :: (x1, y1) :: k) ->
  last_xy ((x1, y1) :: k) = Some (xn, yn) ->
  y0 <= yn.
Proof.
  induction k as [| [x2 y2] rest IH]; intros x0 y0 x1 y1 xn yn Hok Hlast.
  - rewrite last_one in Hlast. inversion Hlast. simpl in Hok. lia.
  - rewrite last_cons in Hlast.
    assert (Hy01 : y0 <= y1).
    { apply chain_cons3_tail in Hok.
      destruct Hok as [_ [_ [Hy01 _]]]. exact Hy01. }
    assert (Htail : chain_ok ((x1, y1) :: (x2, y2) :: rest)).
    { apply chain_cons3_tail in Hok.
      destruct Hok as [_ [_ [_ [_ [_ Htail]]]]]. exact Htail. }
    clear Hok.
    assert (Hy1n : y1 <= yn).
    { apply (IH x1 y1 x2 y2 xn yn Htail Hlast). }
    lia.
Qed.

(** ** Three knots *)

Theorem span_left_ge_long :
  forall x0 y0 x1 y1 x2 y2,
  x0 < x1 -> x1 < x2 ->
  (y2 - y1) * (x1 - x0) <= (y1 - y0) * (x2 - x1) ->
  (y2 - y0) * (x1 - x0) <= (y1 - y0) * (x2 - x0).
Proof.
  intros x0 y0 x1 y1 x2 y2 Hx01 Hx12 Hslope.
  assert (Ediff :
    (y1 - y0) * (x2 - x0) - (y2 - y0) * (x1 - x0)
      = (y1 - y0) * (x2 - x1) - (y2 - y1) * (x1 - x0)) by ring.
  lia.
Qed.

Theorem span_long_ge_right :
  forall x0 y0 x1 y1 x2 y2,
  x0 < x1 -> x1 < x2 ->
  (y2 - y1) * (x1 - x0) <= (y1 - y0) * (x2 - x1) ->
  (y2 - y1) * (x2 - x0) <= (y2 - y0) * (x2 - x1).
Proof.
  intros x0 y0 x1 y1 x2 y2 Hx01 Hx12 Hslope.
  assert (Ediff :
    (y2 - y0) * (x2 - x1) - (y2 - y1) * (x2 - x0)
      = (y1 - y0) * (x2 - x1) - (y2 - y1) * (x1 - x0)) by ring.
  lia.
Qed.

Theorem three_increasing :
  forall x0 y0 x1 y1 x2 y2,
  x0 < x1 -> x1 < x2 -> y0 <= y1 -> y1 <= y2 ->
  y0 <= y2.
Proof.
  intros. lia.
Qed.

(** ** The chord under-quotes a concave curve *)

Definition chord_num (x0 y0 x1 y1 x : Z) : Z :=
  y0 * (x1 - x) + y1 * (x - x0).

Theorem concave_above_chord :
  forall x0 y0 x1 y1 x y,
  x0 <= x -> x <= x1 ->
  (y1 - y) * (x - x0) <= (y - y0) * (x1 - x) ->
  y0 * (x1 - x) + y1 * (x - x0) <= y * (x1 - x0).
Proof.
  intros x0 y0 x1 y1 x y Hx0 Hx1 Hslope.
  assert (Ediff :
    y * (x1 - x0) - (y0 * (x1 - x) + y1 * (x - x0))
      = (y - y0) * (x1 - x) - (y1 - y) * (x - x0)) by ring.
  lia.
Qed.

Theorem chord_point_balances :
  forall x0 y0 x1 y1 x y,
  y * (x1 - x0) = chord_num x0 y0 x1 y1 x ->
  (y - y0) * (x1 - x) = (y1 - y) * (x - x0).
Proof.
  intros x0 y0 x1 y1 x y Hon.
  unfold chord_num in Hon.
  assert (E :
    (y - y0) * (x1 - x) - (y1 - y) * (x - x0)
      = y * (x1 - x0) - (y0 * (x1 - x) + y1 * (x - x0))) by ring.
  lia.
Qed.

(** On one piece the interpolant is the chord, so a concave curve
    through the knots is at least the interpolant. *)

Theorem interpolant_under_concave :
  forall x0 y0 x1 y1 x y yi,
  x0 <= x -> x <= x1 ->
  yi * (x1 - x0) = chord_num x0 y0 x1 y1 x ->
  (y1 - y) * (x - x0) <= (y - y0) * (x1 - x) ->
  yi * (x1 - x0) <= y * (x1 - x0).
Proof.
  intros x0 y0 x1 y1 x y yi Hx0 Hx1 Hi Hc.
  pose proof (concave_above_chord x0 y0 x1 y1 x y Hx0 Hx1 Hc) as Habove.
  unfold chord_num in Hi. lia.
Qed.

(** ** Backward cost *)

Theorem ratio_ge_trans :
  forall a b c d e f,
  0 < b -> 0 < d -> 0 < f ->
  c * b <= a * d ->
  e * d <= c * f ->
  e * b <= a * f.
Proof.
  intros a b c d e f Hb Hd Hf H1 H2.
  assert (H3 : c * b * f <= a * d * f).
  { apply Z.mul_le_mono_nonneg_r; lia. }
  assert (H4 : e * d * b <= c * f * b).
  { apply Z.mul_le_mono_nonneg_r; lia. }
  assert (E1 : c * b * f = c * f * b) by ring.
  assert (E2 : a * d * f = a * f * d) by ring.
  assert (E3 : e * d * b = e * b * d) by ring.
  assert (Hprod : e * b * d <= a * f * d) by lia.
  apply le_cancel_pos_r with (c := d); lia.
Qed.

(** Swapping the axes turns falling output-slopes into rising
    input-slopes. The backward cost is convex, and strictly increasing
    when every piece has positive output. *)

Theorem swap_slopes_rise :
  forall x0 y0 x1 y1 x2 y2,
  0 < x1 - x0 -> 0 < x2 - x1 ->
  0 < y1 - y0 -> 0 < y2 - y1 ->
  (y2 - y1) * (x1 - x0) <= (y1 - y0) * (x2 - x1) ->
  (x1 - x0) * (y2 - y1) <= (x2 - x1) * (y1 - y0).
Proof.
  intros. lia.
Qed.

Theorem inverse_on_piece :
  forall x0 y0 x1 y1 q x,
  y0 <= q -> q <= y1 ->
  x * (y1 - y0) = x0 * (y1 - y0) + (x1 - x0) * (q - y0) ->
  q * (x1 - x0) = y0 * (x1 - x) + y1 * (x - x0) + y0 * (x0 - x0).
Proof.
  intros x0 y0 x1 y1 q x Hq0 Hq1 Hx.
  assert (E :
    q * (x1 - x0) - (y0 * (x1 - x) + y1 * (x - x0))
      = (x0 * (y1 - y0) + (x1 - x0) * (q - y0) - x * (y1 - y0))) by ring.
  lia.
Qed.

Theorem inverse_unique_on_piece :
  forall x0 y0 x1 y1 q x x',
  y0 < y1 ->
  x * (y1 - y0) = x0 * (y1 - y0) + (x1 - x0) * (q - y0) ->
  x' * (y1 - y0) = x0 * (y1 - y0) + (x1 - x0) * (q - y0) ->
  x = x'.
Proof.
  intros x0 y0 x1 y1 q x x' Hdy Hx Hx'.
  assert (Heq : x * (y1 - y0) = x' * (y1 - y0)) by lia.
  apply Z.mul_cancel_r in Heq; lia.
Qed.

(** ** Flat tail *)

Theorem flat_tail_slope :
  forall xp yp xn yn w,
  yp <= yn -> 0 < w ->
  (yn - yn) * (xn - xp) <= (yn - yp) * w.
Proof.
  intros xp yp xn yn w Hyp Hw.
  assert (Hl : (yn - yn) * (xn - xp) = 0) by ring.
  rewrite Hl.
  apply Z.mul_nonneg_nonneg; lia.
Qed.

Theorem flat_tail_constant :
  forall xn yn w x y,
  xn <= x -> x <= xn + w ->
  y * w = yn * w ->
  0 < w ->
  y = yn.
Proof.
  intros xn yn w x y Hlo Hhi Hon Hw.
  apply Z.mul_cancel_r in Hon; lia.
Qed.

Theorem flat_tail_capacity :
  forall xn yn w x,
  xn <= x -> x <= xn + w -> 0 < w ->
  yn * w = chord_num xn yn (xn + w) yn x.
Proof.
  intros. unfold chord_num. ring.
Qed.

(** Both ends of a flat piece quote the same output, so the forward
    map is not strictly increasing on the tail. *)

Theorem flat_tail_constant_ends :
  forall xn yn w,
  0 < w ->
  yn * w = chord_num xn yn (xn + w) yn xn /\
  yn * w = chord_num xn yn (xn + w) yn (xn + w).
Proof.
  intros xn yn w Hw.
  unfold chord_num. split; ring.
Qed.

(** An output above the flat tail is not a quote of that piece. *)

Theorem flat_above_capacity :
  forall yn w q,
  0 < w -> yn < q -> q * w <> yn * w.
Proof.
  intros yn w q Hw Hlt Heq.
  assert (E : q = yn).
  { apply Z.mul_cancel_r with (p := w).
    - lia.
    - exact Heq. }
  lia.
Qed.

(** Prepending the origin keeps the chain concave when that new slope
    is at least the next one. *)

Theorem origin_extension :
  forall x1 y1 x2 y2,
  0 < x1 -> x1 < x2 -> 0 <= y1 -> y1 <= y2 ->
  y2 * x1 <= y1 * x2 ->
  chain_ok ((0, 0) :: (x1, y1) :: (x2, y2) :: nil).
Proof.
  intros x1 y1 x2 y2 Hx1 Hx12 Hy1 Hy12 Havg.
  simpl.
  assert (Hslope : (y2 - y1) * x1 <= y1 * (x2 - x1)).
  { assert (E : y1 * x2 - y2 * x1 = y1 * (x2 - x1) - (y2 - y1) * x1) by ring.
    lia. }
  lia.
Qed.
