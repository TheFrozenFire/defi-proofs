From Stdlib Require Import ZArith.
From Stdlib Require Import Lia.
From DeFiProofs Require Import curve.ConstantProduct.

Open Scope Z_scope.

Set Default Proof Using "Type".

(** * Multi-Hop

    A nondecreasing subadditive outer quote preserves subadditivity of
    an inner quote. Two constant-product hops are the concrete case:
    the cleared gap factors into nonnegative pieces. Zero input quotes
    zero, the denominator stays positive on positive reserves, and a
    larger input does not lower the cleared quote. *)

Theorem compose_subadditive :
  forall (f g : Z -> Z) (a b : Z),
  0 <= a -> 0 <= b ->
  0 <= f a -> 0 <= f b -> 0 <= f (a + b) ->
  f (a + b) <= f a + f b ->
  (forall u v, 0 <= u -> 0 <= v -> u <= v -> g u <= g v) ->
  (forall u v, 0 <= u -> 0 <= v -> g (u + v) <= g u + g v) ->
  g (f (a + b)) <= g (f a) + g (f b).
Proof.
  intros f g a b Ha Hb Hfa Hfb Hfab Hinner Hmono Houter.
  assert (Hsum : 0 <= f a + f b) by lia.
  assert (Hstep : g (f (a + b)) <= g (f a + f b)).
  { apply Hmono. exact Hfab. exact Hsum. exact Hinner. }
  assert (Hsplit : g (f a + f b) <= g (f a) + g (f b)).
  { apply Houter; assumption. }
  lia.
Qed.

(** Cleared two-hop output. The first hop quotes [y1 * k1 * dx / (x1 + k1 * dx)],
    and the second hop takes that quote as its input. *)
Definition hop_num (y1 k1 y2 k2 dx : Z) : Z :=
  y2 * k2 * cp_num y1 k1 dx.

Definition hop_den (x1 k1 x2 y1 k2 dx : Z) : Z :=
  x2 * cp_den x1 k1 dx + k2 * cp_num y1 k1 dx.

Theorem two_hop_subadditive :
  forall x1 y1 k1 x2 y2 k2 a b,
  0 <= x1 -> 0 <= y1 -> 0 <= k1 ->
  0 <= x2 -> 0 <= y2 -> 0 <= k2 ->
  0 <= a -> 0 <= b ->
  hop_num y1 k1 y2 k2 (a + b)
    * (hop_den x1 k1 x2 y1 k2 a * hop_den x1 k1 x2 y1 k2 b)
  <= (hop_num y1 k1 y2 k2 a * hop_den x1 k1 x2 y1 k2 b
      + hop_num y1 k1 y2 k2 b * hop_den x1 k1 x2 y1 k2 a)
     * hop_den x1 k1 x2 y1 k2 (a + b).
Proof.
  intros x1 y1 k1 x2 y2 k2 a b Hx1 Hy1 Hk1 Hx2 Hy2 Hk2 Ha Hb.
  unfold hop_num, hop_den, cp_num, cp_den.
  assert (E :
    (y2 * k2 * y1 * k1 * a * (x2 * (x1 + k1 * b) + k2 * y1 * k1 * b)
     + y2 * k2 * y1 * k1 * b * (x2 * (x1 + k1 * a) + k2 * y1 * k1 * a))
      * (x2 * (x1 + k1 * (a + b)) + k2 * y1 * k1 * (a + b))
    - y2 * k2 * y1 * k1 * (a + b)
      * ((x2 * (x1 + k1 * a) + k2 * y1 * k1 * a)
         * (x2 * (x1 + k1 * b) + k2 * y1 * k1 * b))
    = a * b * k2 * y2 * k1 * k1 * y1 * (x2 + k2 * y1)
      * (2 * x2 * x1 + (a + b) * k1 * (x2 + k2 * y1))) by ring.
  assert (Hrest : 0 <= x2 + k2 * y1).
  { assert (Hk2y : 0 <= k2 * y1) by (apply Z.mul_nonneg_nonneg; lia). lia. }
  assert (Hlast : 0 <= 2 * x2 * x1 + (a + b) * k1 * (x2 + k2 * y1)).
  { assert (Hbase : 0 <= (2 * x2) * x1).
    { apply Z.mul_nonneg_nonneg.
      - apply Z.mul_nonneg_nonneg; lia.
      - exact Hx1. }
    assert (Hstep : 0 <= (a + b) * k1 * (x2 + k2 * y1)).
    { apply Z.mul_nonneg_nonneg.
      - apply Z.mul_nonneg_nonneg; lia.
      - exact Hrest. }
    lia. }
  assert (Hnn :
    0 <= a * b * k2 * y2 * k1 * k1 * y1 * (x2 + k2 * y1)
         * (2 * x2 * x1 + (a + b) * k1 * (x2 + k2 * y1))).
  { apply Z.mul_nonneg_nonneg.
    - apply Z.mul_nonneg_nonneg.
      + repeat apply Z.mul_nonneg_nonneg; lia.
      + exact Hrest.
    - exact Hlast. }
  lia.
Qed.

(** ** Monotone quote *)

Theorem hop_zero_input :
  forall y1 k1 y2 k2, hop_num y1 k1 y2 k2 0 = 0.
Proof.
  intros y1 k1 y2 k2. unfold hop_num, cp_num. ring.
Qed.

Theorem hop_den_pos :
  forall x1 k1 x2 y1 k2 dx,
  0 < x1 -> 0 < x2 ->
  0 <= k1 -> 0 <= y1 -> 0 <= k2 -> 0 <= dx ->
  0 < hop_den x1 k1 x2 y1 k2 dx.
Proof.
  intros x1 k1 x2 y1 k2 dx Hx1 Hx2 Hk1 Hy1 Hk2 Hdx.
  unfold hop_den, cp_den, cp_num.
  assert (Hbase : 0 < x2 * x1) by (apply Z.mul_pos_pos; assumption).
  assert (Htail : 0 <= x2 * (k1 * dx) + k2 * (y1 * k1 * dx)).
  { assert (Hstep : 0 <= k1 * dx) by (apply Z.mul_nonneg_nonneg; assumption).
    assert (Hleft : 0 <= x2 * (k1 * dx)).
    { apply Z.mul_nonneg_nonneg. lia. exact Hstep. }
    assert (Hyk : 0 <= y1 * k1) by (apply Z.mul_nonneg_nonneg; assumption).
    assert (Hright : 0 <= k2 * (y1 * k1 * dx)).
    { apply Z.mul_nonneg_nonneg. exact Hk2.
      apply Z.mul_nonneg_nonneg. exact Hyk. exact Hdx. }
    lia. }
  assert (E : x2 * (x1 + k1 * dx) + k2 * (y1 * k1 * dx)
              = x2 * x1 + (x2 * (k1 * dx) + k2 * (y1 * k1 * dx))) by ring.
  lia.
Qed.

Theorem hop_monotone :
  forall x1 y1 k1 x2 y2 k2 dx1 dx2,
  0 <= x1 -> 0 <= y1 -> 0 <= k1 ->
  0 <= x2 -> 0 <= y2 -> 0 <= k2 ->
  0 <= dx1 -> dx1 <= dx2 ->
  hop_num y1 k1 y2 k2 dx1 * hop_den x1 k1 x2 y1 k2 dx2
  <= hop_num y1 k1 y2 k2 dx2 * hop_den x1 k1 x2 y1 k2 dx1.
Proof.
  intros x1 y1 k1 x2 y2 k2 dx1 dx2 Hx1 Hy1 Hk1 Hx2 Hy2 Hk2 Hd1 Hle.
  unfold hop_num, hop_den, cp_num, cp_den.
  assert (E :
    y2 * k2 * (y1 * k1 * dx2)
      * (x2 * (x1 + k1 * dx1) + k2 * (y1 * k1 * dx1))
    - y2 * k2 * (y1 * k1 * dx1)
      * (x2 * (x1 + k1 * dx2) + k2 * (y1 * k1 * dx2))
    = y2 * k2 * y1 * k1 * x2 * x1 * (dx2 - dx1)) by ring.
  assert (Hnn : 0 <= y2 * k2 * y1 * k1 * x2 * x1 * (dx2 - dx1)).
  { repeat apply Z.mul_nonneg_nonneg; lia. }
  lia.
Qed.

Theorem hop_strict_monotone :
  forall x1 y1 k1 x2 y2 k2 dx1 dx2,
  0 < x1 -> 0 < y1 -> 0 < k1 ->
  0 < x2 -> 0 < y2 -> 0 < k2 ->
  0 <= dx1 -> dx1 < dx2 ->
  hop_num y1 k1 y2 k2 dx1 * hop_den x1 k1 x2 y1 k2 dx2
  < hop_num y1 k1 y2 k2 dx2 * hop_den x1 k1 x2 y1 k2 dx1.
Proof.
  intros x1 y1 k1 x2 y2 k2 dx1 dx2 Hx1 Hy1 Hk1 Hx2 Hy2 Hk2 Hd1 Hlt.
  unfold hop_num, hop_den, cp_num, cp_den.
  assert (E :
    y2 * k2 * (y1 * k1 * dx2)
      * (x2 * (x1 + k1 * dx1) + k2 * (y1 * k1 * dx1))
    - y2 * k2 * (y1 * k1 * dx1)
      * (x2 * (x1 + k1 * dx2) + k2 * (y1 * k1 * dx2))
    = y2 * k2 * y1 * k1 * x2 * x1 * (dx2 - dx1)) by ring.
  assert (Hpos : 0 < y2 * k2 * y1 * k1 * x2 * x1 * (dx2 - dx1)).
  { repeat apply Z.mul_pos_pos; lia. }
  lia.
Qed.
