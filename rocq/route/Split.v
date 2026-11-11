From Stdlib Require Import ZArith.
From Stdlib Require Import Lia.
From DeFiProofs Require Import curve.ConstantProduct.

Open Scope Z_scope.

Set Default Proof Using "Type".

(** * Budget Split

    One budget [B] is split between two constant-product legs. The
    ratio of their outputs is strictly monotone in the split, so a
    ratio-matching split is unique. The mint that split supports is
    [route.Leontief]. *)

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
