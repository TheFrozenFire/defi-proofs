From Stdlib Require Import ZArith.
From Stdlib Require Import Lia.
From DeFiProofs Require Import fit.Hyperbola.

Open Scope Z_scope.

Set Default Proof Using "Type".

(** * Joining Two Concave Pieces

    A kink is an allowed corner when the slope on the left of the join
    is at least the slope on the right. Two linear pieces then stay
    concave across the join, and so do two hyperbolas that meet in
    value and in that slope test. Triples that sit entirely on one
    hyperbola are [hyp_three_concave]. *)

Lemma ratio_ge_trans :
  forall a b c d e f,
  0 < b -> 0 < d -> 0 < f ->
  c * b <= a * d ->
  e * d <= c * f ->
  e * b <= a * f.
Proof.
  intros a b c d e f Hb Hd Hf Hleft Hright.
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

(** ** Two linear pieces *)

Lemma left_chord_gap :
  forall x0 y0 c yc v yv,
  yv * (c - x0) = y0 * (c - v) + yc * (v - x0) ->
  (yc - yv) * (c - x0) = (yc - y0) * (c - v).
Proof.
  intros x0 y0 c yc v yv Hon.
  apply Z.sub_move_0_r.
  assert (E :
    (yc - yv) * (c - x0) - (yc - y0) * (c - v)
    = yc * (c - x0) - yv * (c - x0) - (yc - y0) * (c - v)) by ring.
  rewrite Hon in E.
  assert (Em :
    yc * (c - x0) - (y0 * (c - v) + yc * (v - x0))
      - (yc - y0) * (c - v) = 0) by ring.
  rewrite Em in E. exact E.
Qed.

Lemma right_chord_gap :
  forall c yc x2 y2 w yw,
  yw * (x2 - c) = yc * (x2 - w) + y2 * (w - c) ->
  (yw - yc) * (x2 - c) = (y2 - yc) * (w - c).
Proof.
  intros c yc x2 y2 w yw Hon.
  apply Z.sub_move_0_r.
  assert (E :
    (yw - yc) * (x2 - c) - (y2 - yc) * (w - c)
    = yw * (x2 - c) - yc * (x2 - c) - (y2 - yc) * (w - c)) by ring.
  rewrite Hon in E.
  assert (Em :
    yc * (x2 - w) + y2 * (w - c) - yc * (x2 - c)
      - (y2 - yc) * (w - c) = 0) by ring.
  rewrite Em in E. exact E.
Qed.

(** The cross secant from a point on the left piece to a point on the
    right piece falls when the kink slope falls. *)

Theorem linear_kink_cross :
  forall x0 y0 c yc x2 y2 v yv w yw,
  x0 < c -> c < x2 ->
  x0 <= v -> v <= c ->
  c <= w -> w <= x2 ->
  yv * (c - x0) = y0 * (c - v) + yc * (v - x0) ->
  yw * (x2 - c) = yc * (x2 - w) + y2 * (w - c) ->
  (y2 - yc) * (c - x0) <= (yc - y0) * (x2 - c) ->
  (yw - yc) * (c - v) <= (yc - yv) * (w - c).
Proof.
  intros x0 y0 c yc x2 y2 v yv w yw
    Hxc Hcx Hv1 Hv2 Hw1 Hw2 Honv Honw Hkink.
  pose proof (left_chord_gap x0 y0 c yc v yv Honv) as Hleft.
  pose proof (right_chord_gap c yc x2 y2 w yw Honw) as Hright.
  destruct (Z.eq_dec v c) as [Hvc | Hvc].
  - subst v.
    assert (Hden : 0 < c - x0). { clear Hkink Honv Honw Hleft Hright. lia. }
    assert (Hy : yc = yv).
    { apply eq_cancel_pos_r with (c := c - x0).
      - exact Hden.
      - apply Z.sub_move_0_r.
        assert (E : yc * (c - x0) - yv * (c - x0) = (yc - yv) * (c - x0))
          by ring.
        rewrite E. rewrite Hleft. ring. }
    rewrite Hy.
    assert (EL0 : (yw - yv) * (c - c) = 0) by ring.
    assert (ER0 : (yv - yv) * (w - c) = 0) by ring.
    rewrite EL0, ER0. apply Z.le_refl.
  - destruct (Z.eq_dec w c) as [Hwc | Hwc].
    + subst w.
      assert (Hden : 0 < x2 - c). { clear Hkink Honv Honw Hleft Hright. lia. }
      assert (Hy : yw = yc).
      { apply eq_cancel_pos_r with (c := x2 - c).
        - exact Hden.
        - apply Z.sub_move_0_r.
          assert (E : yw * (x2 - c) - yc * (x2 - c) = (yw - yc) * (x2 - c))
            by ring.
          rewrite E. rewrite Hright. ring. }
      rewrite Hy.
      assert (EL0 : (yc - yc) * (c - v) = 0) by ring.
      assert (ER0 : (yc - yv) * (c - c) = 0) by ring.
      rewrite EL0, ER0. apply Z.le_refl.
    + assert (Hdv : 0 < c - v). { clear Hkink Honv Honw Hleft Hright. lia. }
      assert (Hdw : 0 < w - c). { clear Hkink Honv Honw Hleft Hright. lia. }
      assert (Hdl : 0 < c - x0). { clear Hkink Honv Honw Hleft Hright. lia. }
      assert (Hdr : 0 < x2 - c). { clear Hkink Honv Honw Hleft Hright. lia. }
      assert (Hden : 0 < (c - x0) * (x2 - c)).
      { apply Z.mul_pos_pos; assumption. }
      apply le_cancel_pos_r with (c := (c - x0) * (x2 - c)).
      * exact Hden.
      * assert (EL :
          (yw - yc) * (c - v) * ((c - x0) * (x2 - c))
          = (y2 - yc) * (c - x0) * ((c - v) * (w - c))).
        { assert (Eform :
            (yw - yc) * (c - v) * ((c - x0) * (x2 - c))
            = (yw - yc) * (x2 - c) * (c - v) * (c - x0)) by ring.
          rewrite Eform. rewrite Hright. ring. }
        assert (ER :
          (yc - yv) * (w - c) * ((c - x0) * (x2 - c))
          = (yc - y0) * (x2 - c) * ((c - v) * (w - c))).
        { assert (Eform :
            (yc - yv) * (w - c) * ((c - x0) * (x2 - c))
            = (yc - yv) * (c - x0) * (w - c) * (x2 - c)) by ring.
          rewrite Eform. rewrite Hleft. ring. }
        rewrite EL, ER.
        apply Z.mul_le_mono_nonneg_r.
        -- apply Z.mul_nonneg_nonneg.
           ++ apply Z.lt_le_incl. exact Hdv.
           ++ apply Z.lt_le_incl. exact Hdw.
        -- exact Hkink.
Qed.

(** ** Two hyperbolic pieces *)

Theorem hyp_values_meet :
  forall A1 B1 A2 B2 c y,
  0 < c ->
  y * (B1 + c) = A1 * c ->
  y * (B2 + c) = A2 * c ->
  A1 * (B2 + c) = A2 * (B1 + c).
Proof.
  intros A1 B1 A2 B2 c y Hc Hon1 Hon2.
  apply eq_cancel_pos_r with (c := c).
  - exact Hc.
  - apply Z.sub_move_0_r.
    assert (E :
      A1 * (B2 + c) * c - A2 * (B1 + c) * c
      = (A1 * c - y * (B1 + c)) * (B2 + c)
        - (A2 * c - y * (B2 + c)) * (B1 + c)) by ring.
    assert (E1 : A1 * c - y * (B1 + c) = 0) by lia.
    assert (E2 : A2 * c - y * (B2 + c) = 0) by lia.
    rewrite E1, E2 in E.
    assert (Ez : 0 * (B2 + c) - 0 * (B1 + c) = 0) by ring.
    rewrite Ez in E. exact E.
Qed.

(** Left end-slope at least the right start-slope implies every cross
    secant from the left piece to the right piece falls. *)

Theorem hyp_join_slopes :
  forall A1 B1 A2 B2 v c w,
  0 <= A1 -> 0 < B1 -> 0 <= A2 -> 0 < B2 ->
  0 <= v -> v <= c -> c <= w ->
  A2 * B2 * ((B1 + c) * (B1 + c))
    <= A1 * B1 * ((B2 + c) * (B2 + c)) ->
  A2 * B2 * ((B1 + v) * (B1 + c))
    <= A1 * B1 * ((B2 + c) * (B2 + w)).
Proof.
  intros A1 B1 A2 B2 v c w HA1 HB1 HA2 HB2 Hv Hvc Hcw Hkink.
  assert (Hsec :
    A1 * B1 * ((B1 + v) * (B1 + c))
      <= A1 * B1 * ((B1 + c) * (B1 + c))).
  { apply hyp_secant_ge_right_derivative.
    - exact HA1.
    - apply Z.lt_le_incl. exact HB1.
    - exact Hv.
    - exact Hvc. }
  assert (Hder :
    A2 * B2 * ((B2 + c) * (B2 + c))
      <= A2 * B2 * ((B2 + c) * (B2 + w))).
  { apply hyp_left_derivative_ge_secant.
    - exact HA2.
    - apply Z.lt_le_incl. exact HB2.
    - apply Z.le_trans with (m := v); assumption.
    - exact Hcw. }
  assert (Hb : 0 < (B1 + v) * (B1 + c)).
  { apply Z.mul_pos_pos; clear Hkink; lia. }
  assert (Hd : 0 < (B1 + c) * (B1 + c)).
  { apply Z.mul_pos_pos; clear Hkink; lia. }
  assert (Hf : 0 < (B2 + c) * (B2 + c)).
  { apply Z.mul_pos_pos; clear Hkink; lia. }
  assert (Hmid :
    A2 * B2 * ((B1 + v) * (B1 + c))
      <= A1 * B1 * ((B2 + c) * (B2 + c))).
  { apply ratio_ge_trans with
      (c := A1 * B1) (d := (B1 + c) * (B1 + c)).
    - exact Hb.
    - exact Hd.
    - exact Hf.
    - exact Hsec.
    - exact Hkink. }
  assert (Hf2 : 0 < (B2 + c) * (B2 + w)).
  { apply Z.mul_pos_pos; clear Hkink Hsec Hmid; lia. }
  apply ratio_ge_trans with
    (c := A2 * B2) (d := (B2 + c) * (B2 + c)).
  - exact Hb.
  - exact Hf.
  - exact Hf2.
  - exact Hmid.
  - exact Hder.
Qed.

(** Outputs on the two pieces, matched at the join, stay concave
    across it. *)

Theorem hyp_join_concave :
  forall A1 B1 A2 B2 v c w yv yc yw,
  0 <= A1 -> 0 < B1 -> 0 <= A2 -> 0 < B2 ->
  0 <= v -> v <= c -> c <= w ->
  yv * (B1 + v) = A1 * v ->
  yc * (B1 + c) = A1 * c ->
  yc * (B2 + c) = A2 * c ->
  yw * (B2 + w) = A2 * w ->
  A2 * B2 * ((B1 + c) * (B1 + c))
    <= A1 * B1 * ((B2 + c) * (B2 + c)) ->
  (yw - yc) * (c - v) <= (yc - yv) * (w - c).
Proof.
  intros A1 B1 A2 B2 v c w yv yc yw
    HA1 HB1 HA2 HB2 Hv Hvc Hcw Honv Honc Honc2 Honw Hkink.
  pose proof (hyp_join_slopes A1 B1 A2 B2 v c w
    HA1 HB1 HA2 HB2 Hv Hvc Hcw Hkink) as Hslopes.
  destruct (Z.eq_dec v c) as [Hvc_eq | Hvc_ne].
  - subst v.
    assert (Hden : 0 < B1 + c). { clear Honv Honc Honc2 Honw Hkink Hslopes. lia. }
    assert (Hy : yv = yc).
    { apply eq_cancel_pos_r with (c := B1 + c).
      - exact Hden.
      - lia. }
    lia.
  - destruct (Z.eq_dec w c) as [Hwc_eq | Hwc_ne].
    + subst w.
      assert (Hden : 0 < B2 + c). { clear Honv Honc Honc2 Honw Hkink Hslopes. lia. }
      assert (Hy : yw = yc).
      { apply eq_cancel_pos_r with (c := B2 + c).
        - exact Hden.
        - lia. }
      lia.
    + pose proof (hyp_secant_identity A1 B1 v c yv yc Honv Honc) as Hleft.
      pose proof (hyp_secant_identity A2 B2 c w yc yw Honc2 Honw) as Hright.
      assert (Hdv : 0 < c - v).
      { clear Honv Honc Honc2 Honw Hkink Hslopes Hleft Hright. lia. }
      assert (Hdw : 0 < w - c).
      { clear Honv Honc Honc2 Honw Hkink Hslopes Hleft Hright. lia. }
      assert (Hden : 0 < (B1 + v) * (B1 + c) * ((B2 + c) * (B2 + w))).
      { apply Z.mul_pos_pos.
        - apply Z.mul_pos_pos.
          + clear Honv Honc Honc2 Honw Hkink Hslopes Hleft Hright. lia.
          + clear Honv Honc Honc2 Honw Hkink Hslopes Hleft Hright. lia.
        - apply Z.mul_pos_pos.
          + clear Honv Honc Honc2 Honw Hkink Hslopes Hleft Hright. lia.
          + clear Honv Honc Honc2 Honw Hkink Hslopes Hleft Hright. lia. }
      apply le_cancel_pos_r with
        (c := (B1 + v) * (B1 + c) * ((B2 + c) * (B2 + w))).
      * exact Hden.
      * assert (EL :
          (yw - yc) * (c - v)
            * ((B1 + v) * (B1 + c) * ((B2 + c) * (B2 + w)))
          = A2 * B2 * ((B1 + v) * (B1 + c)) * ((c - v) * (w - c))).
        { assert (Eform :
            (yw - yc) * (c - v)
              * ((B1 + v) * (B1 + c) * ((B2 + c) * (B2 + w)))
            = (yw - yc) * (B2 + c) * (B2 + w)
              * (c - v) * ((B1 + v) * (B1 + c))) by ring.
          rewrite Eform. rewrite Hright. ring. }
        assert (ER :
          (yc - yv) * (w - c)
            * ((B1 + v) * (B1 + c) * ((B2 + c) * (B2 + w)))
          = A1 * B1 * ((B2 + c) * (B2 + w)) * ((c - v) * (w - c))).
        { assert (Eform :
            (yc - yv) * (w - c)
              * ((B1 + v) * (B1 + c) * ((B2 + c) * (B2 + w)))
            = (yc - yv) * (B1 + v) * (B1 + c)
              * (w - c) * ((B2 + c) * (B2 + w))) by ring.
          rewrite Eform. rewrite Hleft. ring. }
        rewrite EL, ER.
        apply Z.mul_le_mono_nonneg_r.
        -- apply Z.mul_nonneg_nonneg.
           ++ apply Z.lt_le_incl. exact Hdv.
           ++ apply Z.lt_le_incl. exact Hdw.
        -- exact Hslopes.
Qed.
