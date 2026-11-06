From Stdlib Require Import ZArith.
From Stdlib Require Import Lia.

Open Scope Z_scope.

Set Default Proof Using "Type".

(** * Weighted Pool

    A two-asset weighted pool conserves the monomial
    [x^a * y^b] for positive integer weights [a] and [b]. Trading
    along the invariant raises one reserve and lowers the other.
    When the two exponents agree, the monomial is a power of the
    ordinary product, so the pool is constant-product. *)

Definition weight_inv (a b x y : Z) : Z := x ^ a * y ^ b.

(** ** Equal exponents *)

Theorem equal_exponents_collapse :
  forall a x y x' y',
  0 < a -> 0 <= x -> 0 <= y -> 0 <= x' -> 0 <= y' ->
  weight_inv a a x y = weight_inv a a x' y' ->
  x * y = x' * y'.
Proof.
  intros a x y x' y' Ha Hx Hy Hx' Hy' Heq.
  unfold weight_inv in Heq.
  assert (Eleft : (x * y) ^ a = x ^ a * y ^ a) by (apply Z.pow_mul_l; lia).
  assert (Eright : (x' * y') ^ a = x' ^ a * y' ^ a) by (apply Z.pow_mul_l; lia).
  apply Z.pow_inj_l with (c := a).
  - apply Z.mul_nonneg_nonneg; lia.
  - apply Z.mul_nonneg_nonneg; lia.
  - exact Ha.
  - rewrite Eleft. rewrite Eright. exact Heq.
Qed.

Theorem unit_weights_are_product :
  forall x y, weight_inv 1 1 x y = x * y.
Proof.
  intros x y. unfold weight_inv.
  rewrite Z.pow_1_r. rewrite Z.pow_1_r. ring.
Qed.

(** ** Trades along the invariant *)

(** The output reserve of a preserving trade is unique. *)
Theorem preserving_output_unique :
  forall a b x y1 y2,
  0 < b -> 0 <= y1 -> 0 <= y2 -> 0 < x ^ a ->
  weight_inv a b x y1 = weight_inv a b x y2 ->
  y1 = y2.
Proof.
  intros a b x y1 y2 Hb Hy1 Hy2 Hx Heq.
  unfold weight_inv in Heq.
  apply Z.mul_cancel_l in Heq; [| lia].
  apply Z.pow_inj_l with (c := b).
  - lia.
  - lia.
  - exact Hb.
  - exact Heq.
Qed.

(** A larger input reserve forces a strictly smaller output reserve. *)
Theorem preserving_output_shrinks :
  forall a b x y x' y',
  0 < a -> 0 < b ->
  0 < x -> 0 < y -> 0 < x' -> 0 < y' ->
  x < x' ->
  weight_inv a b x y = weight_inv a b x' y' ->
  y' < y.
Proof.
  intros a b x y x' y' Ha Hb Hx Hy Hx' Hy' Hxlt Heq.
  destruct (Z.lt_ge_cases y' y) as [Hlt | Hge].
  - exact Hlt.
  - exfalso.
    assert (Hxp : x ^ a < x' ^ a) by (apply Z.pow_lt_mono_l; lia).
    assert (Hyp : y ^ b <= y' ^ b) by (apply Z.pow_le_mono_l; lia).
    assert (Hyb : 0 < y ^ b) by (apply Z.pow_pos_nonneg; lia).
    assert (Hxl : x ^ a * y ^ b < x' ^ a * y ^ b).
    { apply Z.mul_lt_mono_pos_r; [exact Hyb | exact Hxp]. }
    assert (Hxnonneg : 0 <= x' ^ a) by (apply Z.pow_nonneg; lia).
    assert (Hle : x' ^ a * y ^ b <= x' ^ a * y' ^ b).
    { apply Z.mul_le_mono_nonneg_l; [exact Hxnonneg | exact Hyp]. }
    unfold weight_inv in Heq. lia.
Qed.

(** ** Marginal price

    Along the invariant the output reserve per unit of input reserve
    falls as the input reserve grows. Cleared of both powers, with
    [D] the input reserve and [e = 2a + b]:

      [y2^b * D2^a * D1^e <= y1^b * D1^a * D2^e].

    Both sides equal the common monomial times [D^e], and [D1 <= D2]. *)

Theorem weight_marginal_falls :
  forall a b D1 D2 y1 y2,
  0 <= a -> 0 <= b ->
  0 <= D1 -> D1 <= D2 ->
  0 <= y1 -> 0 <= y2 ->
  D1 ^ a * y1 ^ b = D2 ^ a * y2 ^ b ->
  y2 ^ b * D2 ^ a * D1 ^ (2 * a + b)
  <= y1 ^ b * D1 ^ a * D2 ^ (2 * a + b).
Proof.
  intros a b D1 D2 y1 y2 Ha Hb HD1 Hle Hy1 Hy2 Heq.
  set (e := 2 * a + b).
  assert (Hk : 0 <= D1 ^ a * y1 ^ b).
  { apply Z.mul_nonneg_nonneg; apply Z.pow_nonneg; lia. }
  assert (Hpow : D1 ^ e <= D2 ^ e) by (apply Z.pow_le_mono_l; lia).
  assert (Hscale : D1 ^ a * y1 ^ b * D1 ^ e <= D1 ^ a * y1 ^ b * D2 ^ e).
  { apply Z.mul_le_mono_nonneg_l; [exact Hk | exact Hpow]. }
  assert (Eleft : y2 ^ b * D2 ^ a * D1 ^ e = D1 ^ a * y1 ^ b * D1 ^ e).
  { assert (Eswap : y2 ^ b * D2 ^ a = D2 ^ a * y2 ^ b) by ring.
    rewrite Eswap. rewrite <- Heq. ring. }
  assert (Eright : y1 ^ b * D1 ^ a * D2 ^ e = D1 ^ a * y1 ^ b * D2 ^ e) by ring.
  lia.
Qed.
