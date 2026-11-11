From Stdlib Require Import ZArith.
From Stdlib Require Import Lia.
From DeFiProofs Require Import curve.ConstantProduct.

Open Scope Z_scope.

Set Default Proof Using "Type".

(** * Multi-Hop

    A nondecreasing subadditive outer quote preserves subadditivity of
    an inner quote. Two constant-product hops are the concrete case:
    the cleared gap factors into nonnegative pieces. *)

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
