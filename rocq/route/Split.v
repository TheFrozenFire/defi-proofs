From Stdlib Require Import ZArith.
From Stdlib Require Import Lia.
From DeFiProofs Require Import curve.ConstantProduct.

Open Scope Z_scope.

Set Default Proof Using "Type".

(** * Budget Split

    One budget [B] is split between two constant-product legs. The
    ratio of their outputs is strictly monotone in the split, so a
    ratio-matching split is unique. That split maximizes the Leontief
    mint: no other split supports a larger cleared quantity [Q]. *)

(** Cancel a positive factor on the right of a product inequality. *)
Lemma le_cancel_pos_r :
  forall a b c, 0 < c -> a * c <= b * c -> a <= b.
Proof.
  intros a b c Hc Hab.
  destruct (Z.lt_trichotomy a b) as [Hlt | [Heq | Hgt]].
  - lia.
  - lia.
  - exfalso. apply (Z.mul_lt_mono_pos_r c) in Hgt; lia.
Qed.

(** ** Output ratio *)

Theorem cp_split_ratio_monotone :
  forall x1 y1 k1 x2 y2 k2 B s t,
  0 <= s -> s <= t -> t <= B ->
  0 <= x1 -> 0 <= y1 -> 0 <= k1 ->
  0 <= x2 -> 0 <= y2 -> 0 <= k2 ->
  cp_num y1 k1 s * cp_den x1 k1 t * cp_num y2 k2 (B - t) * cp_den x2 k2 (B - s)
  <= cp_num y1 k1 t * cp_den x1 k1 s * cp_num y2 k2 (B - s) * cp_den x2 k2 (B - t).
Proof.
  intros x1 y1 k1 x2 y2 k2 B s t Hs Hst HtB
         Hx1 Hy1 Hk1 Hx2 Hy2 Hk2.
  unfold cp_num, cp_den.
  assert (E :
    y1 * k1 * s * (x1 + k1 * t) * y2 * k2 * (B - t) * (x2 + k2 * (B - s))
    - y1 * k1 * t * (x1 + k1 * s) * y2 * k2 * (B - s) * (x2 + k2 * (B - t))
    = y1 * y2 * k1 * k2 * (s - t)
      * (k1 * x2 * s * t + k2 * x1 * (B - s) * (B - t) + x1 * x2 * B)) by ring.
  set (q := k1 * x2 * s * t + k2 * x1 * (B - s) * (B - t) + x1 * x2 * B) in *.
  set (coeff := y1 * y2 * k1 * k2) in *.
  assert (Hq : 0 <= q).
  { unfold q.
    assert (Hsterm : 0 <= k1 * x2 * s * t) by (repeat apply Z.mul_nonneg_nonneg; lia).
    assert (Hcross : 0 <= k2 * x1 * (B - s) * (B - t)) by (repeat apply Z.mul_nonneg_nonneg; lia).
    assert (Hbase : 0 <= x1 * x2 * B) by (repeat apply Z.mul_nonneg_nonneg; lia).
    lia. }
  assert (Hcoeff : 0 <= coeff) by (unfold coeff; repeat apply Z.mul_nonneg_nonneg; lia).
  assert (Hdiff : (s - t) * q <= 0) by (apply Z.mul_nonpos_nonneg; lia).
  assert (Hnonpos : coeff * ((s - t) * q) <= 0) by (apply Z.mul_nonneg_nonpos; [exact Hcoeff | exact Hdiff]).
  assert (Hre : coeff * (s - t) * q = coeff * ((s - t) * q)) by ring.
  lia.
Qed.

Theorem cp_split_ratio_strict :
  forall x1 y1 k1 x2 y2 k2 B s t,
  0 <= s -> s < t -> t <= B ->
  0 < x1 -> 0 < y1 -> 0 < k1 ->
  0 < x2 -> 0 < y2 -> 0 < k2 -> 0 < B ->
  cp_num y1 k1 s * cp_den x1 k1 t * cp_num y2 k2 (B - t) * cp_den x2 k2 (B - s)
  < cp_num y1 k1 t * cp_den x1 k1 s * cp_num y2 k2 (B - s) * cp_den x2 k2 (B - t).
Proof.
  intros x1 y1 k1 x2 y2 k2 B s t Hs Hst HtB
         Hx1 Hy1 Hk1 Hx2 Hy2 Hk2 HB.
  unfold cp_num, cp_den.
  assert (E :
    y1 * k1 * t * (x1 + k1 * s) * y2 * k2 * (B - s) * (x2 + k2 * (B - t))
    - y1 * k1 * s * (x1 + k1 * t) * y2 * k2 * (B - t) * (x2 + k2 * (B - s))
    = y1 * y2 * k1 * k2 * (t - s)
      * (k1 * x2 * s * t + k2 * x1 * (B - s) * (B - t) + x1 * x2 * B)) by ring.
  set (q := k1 * x2 * s * t + k2 * x1 * (B - s) * (B - t) + x1 * x2 * B) in *.
  set (coeff := y1 * y2 * k1 * k2) in *.
  assert (Hq : 0 < q).
  { unfold q.
    assert (Hbase : 0 < x1 * x2 * B).
    { apply Z.mul_pos_pos; [apply Z.mul_pos_pos; lia | lia]. }
    assert (Hrest : 0 <= k1 * x2 * s * t + k2 * x1 * (B - s) * (B - t)).
    { assert (Hsterm : 0 <= k1 * x2 * s * t) by (repeat apply Z.mul_nonneg_nonneg; lia).
      assert (Hcross : 0 <= k2 * x1 * (B - s) * (B - t)) by (repeat apply Z.mul_nonneg_nonneg; lia).
      lia. }
    lia. }
  assert (Hcoeff : 0 < coeff).
  { unfold coeff.
    apply Z.mul_pos_pos; [apply Z.mul_pos_pos; [apply Z.mul_pos_pos; lia | lia] | lia]. }
  assert (Hstep : 0 < (t - s) * q) by (apply Z.mul_pos_pos; lia).
  assert (Hpos : 0 < coeff * ((t - s) * q)) by (apply Z.mul_pos_pos; [exact Hcoeff | exact Hstep]).
  assert (Hre : coeff * (t - s) * q = coeff * ((t - s) * q)) by ring.
  lia.
Qed.

(** ** Leontief mint *)

(** Moving the split toward a larger input on one leg cannot support
    a smaller cleared quantity on that leg. *)
Theorem leontief_leg_monotone :
  forall x y k dx1 dx2 r Q,
  0 <= x -> 0 <= y -> 0 <= k -> 0 <= dx1 -> dx1 <= dx2 ->
  0 <= r -> 0 < cp_den x k dx1 ->
  Q * r * cp_den x k dx1 <= cp_num y k dx1 ->
  Q * r * cp_den x k dx2 <= cp_num y k dx2.
Proof.
  intros x y k dx1 dx2 r Q Hx Hy Hk Hd1 Hle Hr Hden Hfeas.
  assert (Hm : cp_num y k dx1 * cp_den x k dx2 <= cp_num y k dx2 * cp_den x k dx1)
    by (apply cp_monotone; lia).
  assert (Hden2 : 0 <= cp_den x k dx2).
  { unfold cp_den.
    assert (Hkdx : 0 <= k * dx2) by (apply Z.mul_nonneg_nonneg; lia).
    lia. }
  assert (Hscaled : Q * r * cp_den x k dx1 * cp_den x k dx2
                    <= cp_num y k dx1 * cp_den x k dx2).
  { apply Z.mul_le_mono_nonneg_r; [exact Hden2 | exact Hfeas]. }
  assert (Eassoc :
    Q * r * cp_den x k dx1 * cp_den x k dx2
    = Q * r * cp_den x k dx2 * cp_den x k dx1) by ring.
  rewrite Eassoc in Hscaled.
  assert (Hchain : Q * r * cp_den x k dx2 * cp_den x k dx1
                   <= cp_num y k dx2 * cp_den x k dx1).
  { apply Z.le_trans with (m := cp_num y k dx1 * cp_den x k dx2).
    - exact Hscaled.
    - exact Hm. }
  apply le_cancel_pos_r with (c := cp_den x k dx1).
  - exact Hden.
  - exact Hchain.
Qed.

(** Below the ratio-matching split, feasibility on the first leg is
    capped by that leg at the match. *)
Theorem leontief_below_balance :
  forall x1 y1 k1 s sstar r1 Q,
  0 <= x1 -> 0 <= y1 -> 0 <= k1 ->
  0 <= s -> s <= sstar ->
  0 <= r1 -> 0 < cp_den x1 k1 s ->
  Q * r1 * cp_den x1 k1 s <= cp_num y1 k1 s ->
  Q * r1 * cp_den x1 k1 sstar <= cp_num y1 k1 sstar.
Proof.
  intros x1 y1 k1 s sstar r1 Q Hx1 Hy1 Hk1 Hs Hss Hr1 Hden Hfeas.
  apply leontief_leg_monotone with (dx1 := s); lia.
Qed.

(** Above the match, feasibility on the second leg is capped by the
    second leg at the match, which the balance equation identifies
    with the first leg. *)
Theorem leontief_above_balance :
  forall x1 y1 k1 x2 y2 k2 B r1 r2 s sstar Q,
  0 <= x1 -> 0 <= k1 -> 0 <= x2 -> 0 <= y2 -> 0 <= k2 ->
  0 <= sstar -> sstar <= s -> s <= B ->
  0 <= r1 -> 0 < r2 ->
  0 < cp_den x2 k2 (B - s) ->
  0 < cp_den x2 k2 (B - sstar) ->
  cp_num y1 k1 sstar * r2 * cp_den x2 k2 (B - sstar)
    = cp_num y2 k2 (B - sstar) * r1 * cp_den x1 k1 sstar ->
  Q * r2 * cp_den x2 k2 (B - s) <= cp_num y2 k2 (B - s) ->
  Q * r1 * cp_den x1 k1 sstar <= cp_num y1 k1 sstar.
Proof.
  intros x1 y1 k1 x2 y2 k2 B r1 r2 s sstar Q
         Hx1 Hk1 Hx2 Hy2 Hk2 Hsstar Hss HsB Hr1 Hr2
         Hden Hdenstar Hbal Hfeas.
  assert (Hleg : Q * r2 * cp_den x2 k2 (B - sstar) <= cp_num y2 k2 (B - sstar)).
  { apply leontief_leg_monotone with (dx1 := B - s) (dx2 := B - sstar); lia. }
  apply le_cancel_pos_r with (c := r2 * cp_den x2 k2 (B - sstar)).
  - apply Z.mul_pos_pos; [exact Hr2 | exact Hdenstar].
  - assert (Hfactor : 0 <= r1 * cp_den x1 k1 sstar).
    { apply Z.mul_nonneg_nonneg.
      - exact Hr1.
      - unfold cp_den.
        assert (Hk1s : 0 <= k1 * sstar) by (apply Z.mul_nonneg_nonneg; lia).
        lia. }
    assert (Hmul :
      Q * r2 * cp_den x2 k2 (B - sstar) * (r1 * cp_den x1 k1 sstar)
      <= cp_num y2 k2 (B - sstar) * (r1 * cp_den x1 k1 sstar)).
    { apply Z.mul_le_mono_nonneg_r; [exact Hfactor | exact Hleg]. }
    assert (Eleg :
      Q * r1 * cp_den x1 k1 sstar * (r2 * cp_den x2 k2 (B - sstar))
      = Q * r2 * cp_den x2 k2 (B - sstar) * (r1 * cp_den x1 k1 sstar)) by ring.
    assert (Ebal :
      cp_num y1 k1 sstar * (r2 * cp_den x2 k2 (B - sstar))
      = cp_num y2 k2 (B - sstar) * (r1 * cp_den x1 k1 sstar)).
    { assert (Eswap :
        cp_num y1 k1 sstar * r2 * cp_den x2 k2 (B - sstar)
        = cp_num y1 k1 sstar * (r2 * cp_den x2 k2 (B - sstar))) by ring.
      rewrite <- Eswap. rewrite Hbal. ring. }
    rewrite Eleg. rewrite Ebal. exact Hmul.
Qed.
