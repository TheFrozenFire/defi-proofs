From Stdlib Require Import ZArith.
From Stdlib Require Import Lia.

Open Scope Z_scope.

Set Default Proof Using "Type".

(** * Cubic Stable Invariant

    Two reserves [a] and [b] sit on

      [a^3 * b + a * b^3 = a * b * (a^2 + b^2)].

    The left side is strictly increasing in each reserve when the
    other is positive, so a preserving trade that raises one reserve
    must lower the other. *)

Definition cubic_inv (a b : Z) : Z :=
  a * a * a * b + a * b * b * b.

Theorem cubic_inv_factored :
  forall a b, cubic_inv a b = a * b * (a * a + b * b).
Proof.
  intros a b. unfold cubic_inv. ring.
Qed.

Lemma cubic_quad_nonneg :
  forall a1 a2, 0 <= a1 * a1 + a1 * a2 + a2 * a2.
Proof.
  intros a1 a2.
  assert (E : 4 * (a1 * a1 + a1 * a2 + a2 * a2)
              = (2 * a1 + a2) * (2 * a1 + a2) + 3 * (a2 * a2)) by ring.
  assert (Hsq : 0 <= (2 * a1 + a2) * (2 * a1 + a2)) by apply Z.square_nonneg.
  assert (Hrest : 0 <= 3 * (a2 * a2)).
  { apply Z.mul_nonneg_nonneg. lia. apply Z.square_nonneg. }
  assert (Hsum : 0 <= (2 * a1 + a2) * (2 * a1 + a2) + 3 * (a2 * a2)) by lia.
  rewrite <- E in Hsum.
  destruct (Z.lt_trichotomy (a1 * a1 + a1 * a2 + a2 * a2) 0) as [Hlt | [Heq | Hgt]].
  - exfalso.
    assert (Hneg : 4 * (a1 * a1 + a1 * a2 + a2 * a2) < 4 * 0).
    { apply Z.mul_lt_mono_pos_l. lia. exact Hlt. }
    lia.
  - lia.
  - lia.
Qed.

Theorem cubic_inv_increasing_a :
  forall a1 a2 b,
  0 <= a1 -> a1 < a2 -> 0 < b ->
  cubic_inv a1 b < cubic_inv a2 b.
Proof.
  intros a1 a2 b Ha1 Hlt Hb.
  unfold cubic_inv.
  assert (E :
    (a2 * a2 * a2 * b + a2 * b * b * b) - (a1 * a1 * a1 * b + a1 * b * b * b)
    = b * (a2 - a1) * (a1 * a1 + a1 * a2 + a2 * a2 + b * b)) by ring.
  assert (Hquad : 0 <= a1 * a1 + a1 * a2 + a2 * a2) by apply cubic_quad_nonneg.
  assert (Hbb : 0 < b * b).
  { apply Z.mul_pos_pos; lia. }
  assert (Hfactor : 0 < a1 * a1 + a1 * a2 + a2 * a2 + b * b) by lia.
  assert (Hstep : 0 < (a2 - a1) * (a1 * a1 + a1 * a2 + a2 * a2 + b * b)).
  { apply Z.mul_pos_pos; lia. }
  assert (Hpos : 0 < b * ((a2 - a1) * (a1 * a1 + a1 * a2 + a2 * a2 + b * b))).
  { apply Z.mul_pos_pos; lia. }
  assert (Hre :
    b * (a2 - a1) * (a1 * a1 + a1 * a2 + a2 * a2 + b * b)
    = b * ((a2 - a1) * (a1 * a1 + a1 * a2 + a2 * a2 + b * b))) by ring.
  lia.
Qed.

Theorem cubic_preserving_shrinks :
  forall a b a' b',
  0 < a -> 0 < b -> 0 < a' -> 0 < b' ->
  a < a' ->
  cubic_inv a b = cubic_inv a' b' ->
  b' < b.
Proof.
  intros a b a' b' Ha Hb Ha' Hb' Hlt Heq.
  destruct (Z.lt_ge_cases b' b) as [Hsmaller | Hge].
  - exact Hsmaller.
  - exfalso.
    assert (Hgrow : cubic_inv a b < cubic_inv a' b).
    { apply cubic_inv_increasing_a; lia. }
    assert (Hother : cubic_inv a' b <= cubic_inv a' b').
    { destruct (Z.eq_dec b b') as [E | Hneq].
      - subst. lia.
      - assert (Hltb : b < b') by lia.
        assert (Hinc : cubic_inv b a' < cubic_inv b' a').
        { apply cubic_inv_increasing_a; lia. }
        assert (Eswap : cubic_inv a' b = cubic_inv b a' /\ cubic_inv a' b' = cubic_inv b' a').
        { split; unfold cubic_inv; ring. }
        lia. }
    lia.
Qed.
