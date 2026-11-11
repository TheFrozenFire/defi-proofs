From Stdlib Require Import ZArith.
From Stdlib Require Import Lia.
From DeFiProofs Require Import curve.ConstantProduct.

Open Scope Z_scope.

Set Default Proof Using "Type".

(** * Stable Swap

    The two-coin stable invariant, cleared of the denominator [4xy].
    With amplification [A], reserves [x] and [y], and conserved total
    [D], the pool sits on

      16 A x y (x + y) + 4 D x y = 16 A D x y + D^3.

    [A = 0] is constant product in the normalization [D^2 = 4 x y].
    The comparison "positive amplification beats constant product on
    a balanced pool" is stated and left open: it is a root comparison,
    not an identity. *)

Definition stable_lhs (A x y D : Z) : Z :=
  16 * A * x * y * (x + y) + 4 * D * x * y.

Definition stable_rhs (A x y D : Z) : Z :=
  16 * A * D * x * y + D * D * D.

Definition stable_balanced (A x y D : Z) : Prop :=
  stable_lhs A x y D = stable_rhs A x y D.

(** ** Peg and the product limit

    The peg, the [A = 0] collapse, and the product-preserving trade
    are proved here. Not [stable_dominates_cp_open_named]. *)

(** A balanced pool [x = y], [D = 2x] lies on the invariant for every [A]. *)
Theorem stable_peg :
  forall A x, stable_balanced A x x (2 * x).
Proof.
  intros A x. unfold stable_balanced, stable_lhs, stable_rhs. ring.
Qed.

(** With no amplification the invariant is [4 D x y = D^3]. *)
Theorem stable_zero_A_equation :
  forall x y D,
  stable_balanced 0 x y D <-> 4 * D * x * y = D * D * D.
Proof.
  intros x y D. unfold stable_balanced, stable_lhs, stable_rhs.
  assert (E :
    (16 * 0 * x * y * (x + y) + 4 * D * x * y)
    - (16 * 0 * D * x * y + D * D * D)
    = 4 * D * x * y - D * D * D) by ring.
  split; intros Heq; lia.
Qed.

(** Two reserve pairs on the same [D], at [A = 0] and [D <> 0], have
    the same product. *)
Theorem stable_zero_A_same_product :
  forall x y x' y' D,
  D <> 0 ->
  stable_balanced 0 x y D ->
  stable_balanced 0 x' y' D ->
  x * y = x' * y'.
Proof.
  intros x y x' y' D HD Hxy Hx'y'.
  unfold stable_balanced, stable_lhs, stable_rhs in Hxy, Hx'y'.
  assert (Hxy_eq : 4 * D * x * y = D * D * D).
  { assert (E :
      (16 * 0 * x * y * (x + y) + 4 * D * x * y)
      - (16 * 0 * D * x * y + D * D * D)
      = 4 * D * x * y - D * D * D) by ring.
    lia. }
  assert (Hx'y'_eq : 4 * D * x' * y' = D * D * D).
  { assert (E :
      (16 * 0 * x' * y' * (x' + y') + 4 * D * x' * y')
      - (16 * 0 * D * x' * y' + D * D * D)
      = 4 * D * x' * y' - D * D * D) by ring.
    lia. }
  assert (Hprod : 4 * D * (x * y) = 4 * D * (x' * y')).
  { replace (4 * D * (x * y)) with (4 * D * x * y) by ring.
    replace (4 * D * (x' * y')) with (4 * D * x' * y') by ring.
    rewrite Hxy_eq. rewrite <- Hx'y'_eq. reflexivity. }
  apply Z.mul_cancel_l in Hprod; [| lia].
  exact Hprod.
Qed.

(** The reserve move that preserves the product is the fee-free
    constant-product output. *)
Theorem product_output_is_constant_product :
  forall x y dx y',
  x * y = (x + dx) * y' ->
  (y - y') * cp_den x 1 dx = cp_num y 1 dx.
Proof.
  intros x y dx y' Heq.
  unfold cp_num, cp_den.
  replace (1 * dx) with dx by ring.
  assert (E : (y - y') * (x + dx) = y * (x + dx) - (x + dx) * y') by ring.
  rewrite E. rewrite <- Heq. ring.
Qed.

(** ** Open comparison

    On a balanced pool the constant-product remaining reserve after
    an input [dx] is the [ycp] with [ycp * (R + dx) = R * R]. Positive
    amplification should leave an even smaller reserve (more output).
    Not [stable_dominates_cp_open_named]. *)

Definition stable_dominates_cp_open_named : Prop :=
  forall (A R dx y' ycp : Z),
    0 < A -> 0 < R -> 0 <= dx ->
    0 <= y' -> 0 <= ycp ->
    ycp * (R + dx) = R * R ->
    stable_balanced A (R + dx) y' (2 * R) ->
    y' <= ycp.
