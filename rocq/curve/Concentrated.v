From Stdlib Require Import ZArith.
From Stdlib Require Import Lia.
From DeFiProofs Require Import curve.ConstantProduct.

Open Scope Z_scope.

Set Default Proof Using "Type".

(** * Concentrated Liquidity

    Inside one tick, virtual reserves [(x, y)] and a fee multiplier [k]
    quote with the constant-product formula. A tick whose reserves are
    the rational scale [n/m] of a deeper tick, with [0 < n <= m], pays
    at most as much as the deep tick and at least [n/m] of it. *)

(** ** One tick *)

Theorem tick_is_constant_product :
  forall x y k dx,
  cp_num y k dx = y * k * dx /\ cp_den x k dx = x + k * dx.
Proof.
  intros x y k dx. unfold cp_num, cp_den. split; reflexivity.
Qed.

Theorem tick_subadditive :
  forall x y k a b,
  0 <= x -> 0 <= y -> 0 <= k -> 0 <= a -> 0 <= b ->
  cp_num y k (a + b) * (cp_den x k a * cp_den x k b)
  <= (cp_num y k a * cp_den x k b + cp_num y k b * cp_den x k a)
     * cp_den x k (a + b).
Proof.
  intros. apply cp_subadditive; assumption.
Qed.

(** ** Scaled virtual reserves

    Scaling both reserves by [n/m] replaces the quote with
    [n * y * k * dx / (n * x + m * k * dx)]. *)

Definition scaled_num (n y k dx : Z) : Z := n * cp_num y k dx.
Definition scaled_den (n m x k dx : Z) : Z := n * x + m * k * dx.

Theorem scaled_reserves_upper :
  forall n m x y k dx,
  0 <= n -> n <= m -> 0 <= y -> 0 <= k -> 0 <= dx ->
  scaled_num n y k dx * cp_den x k dx
  <= cp_num y k dx * scaled_den n m x k dx.
Proof.
  intros n m x y k dx Hn Hnm Hy Hk Hdx.
  unfold scaled_num, scaled_den, cp_num, cp_den.
  assert (E :
    y * k * dx * (n * x + m * k * dx) - n * (y * k * dx) * (x + k * dx)
    = y * k * dx * k * dx * (m - n)) by ring.
  assert (Hnn : 0 <= y * k * dx * k * dx * (m - n)).
  { repeat apply Z.mul_nonneg_nonneg; lia. }
  lia.
Qed.

Theorem scaled_reserves_lower :
  forall n m x y k dx,
  0 <= n -> n <= m -> 0 <= x -> 0 <= y -> 0 <= k -> 0 <= dx ->
  n * cp_num y k dx * scaled_den n m x k dx
  <= n * cp_num y k dx * m * cp_den x k dx.
Proof.
  intros n m x y k dx Hn Hnm Hx Hy Hk Hdx.
  unfold scaled_den, cp_num, cp_den.
  assert (E :
    n * (y * k * dx) * m * (x + k * dx)
    - n * (y * k * dx) * (n * x + m * k * dx)
    = n * y * k * dx * x * (m - n)) by ring.
  assert (Hnn : 0 <= n * y * k * dx * x * (m - n)).
  { repeat apply Z.mul_nonneg_nonneg; lia. }
  lia.
Qed.
