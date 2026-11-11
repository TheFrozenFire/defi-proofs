From Stdlib Require Import ZArith.
From Stdlib Require Import Lia.
From DeFiProofs Require Import curve.ConstantProduct.

Open Scope Z_scope.

Set Default Proof Using "Type".

(** * Impact Ceiling

    The constant-product price impact of an input [dx] is the fraction
    of the input reserve the pool's denominator grows by:

      [k * dx / (x + k * dx)].

    A ceiling of [n/m], with [0 <= n <= m], allows input only while

      [k * dx * (m - n) <= n * x],

    and the output along that range stays at or under [y * n / m]
    of the output reserve. *)

(** The cleared ceiling. [k * dx * m <= n * (x + k * dx)] is the same
    statement as [k * dx * (m - n) <= n * x]. *)
Theorem impact_ceiling_iff :
  forall x k dx n m,
  n * x - k * dx * (m - n) = n * cp_den x k dx - k * dx * m.
Proof.
  intros x k dx n m. unfold cp_den. ring.
Qed.

Theorem impact_ceiling_input :
  forall x k dx n m,
  0 <= n -> n <= m ->
  (k * dx * (m - n) <= n * x <-> k * dx * m <= n * cp_den x k dx).
Proof.
  intros x k dx n m Hn Hnm.
  unfold cp_den.
  assert (E : n * x - k * dx * (m - n) = n * (x + k * dx) - k * dx * m) by ring.
  split; intros Hle; lia.
Qed.

(** At the ceiling input, the cleared output is the ceiling fraction
    of the output reserve. *)
Theorem impact_ceiling_output :
  forall x y k dx n m,
  k * dx * (m - n) = n * x ->
  y * k * dx * m = y * n * cp_den x k dx.
Proof.
  intros x y k dx n m Hceil.
  unfold cp_den.
  assert (Egap : n * x - k * dx * (m - n) = 0) by lia.
  assert (E0 : y * (n * x - k * dx * (m - n)) = 0) by (rewrite Egap; ring).
  assert (E : y * n * (x + k * dx) - y * k * dx * m
              = y * (n * x - k * dx * (m - n))) by ring.
  rewrite E0 in E. lia.
Qed.

(** Below the ceiling the output fraction stays at or under [n/m]. *)
Theorem impact_output_under_ceiling :
  forall x y k dx n m,
  0 <= y -> 0 <= k -> 0 <= dx -> 0 <= n -> n <= m ->
  k * dx * (m - n) <= n * x ->
  y * k * dx * m <= y * n * cp_den x k dx.
Proof.
  intros x y k dx n m Hy Hk Hdx Hn Hnm Hceil.
  unfold cp_den.
  assert (E : y * n * (x + k * dx) - y * k * dx * m
              = y * (n * x - k * dx * (m - n))) by ring.
  assert (Hgap : 0 <= n * x - k * dx * (m - n)) by lia.
  assert (Hnn : 0 <= y * (n * x - k * dx * (m - n))).
  { apply Z.mul_nonneg_nonneg; lia. }
  lia.
Qed.
