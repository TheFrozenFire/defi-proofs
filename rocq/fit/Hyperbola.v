From Stdlib Require Import ZArith.
From Stdlib Require Import Lia.

Open Scope Z_scope.

Set Default Proof Using "Type".

(** * One Hyperbola

    The one-piece fit is the curve through the origin

      [y * (B + x) = A * x],

    with [0 < A] and [0 < B]. Two positive samples with a falling
    average price determine one such curve. A third sample lies on it
    exactly when a polynomial residual is zero, and that residual is
    the acceptance test. The backward input is the same relation solved
    for [x]. *)

Lemma le_cancel_pos_r :
  forall a b c, 0 < c -> a * c <= b * c -> a <= b.
Proof.
  intros a b c Hc Hab.
  destruct (Z.lt_trichotomy a b) as [Hlt | [Heq | Hgt]].
  - lia.
  - lia.
  - exfalso. apply (Z.mul_lt_mono_pos_r c) in Hgt; lia.
Qed.

Lemma eq_cancel_pos_r :
  forall a b c, 0 < c -> a * c = b * c -> a = b.
Proof.
  intros a b c Hc Heq.
  apply Z.mul_cancel_r in Heq; lia.
Qed.

(** ** Shape *)

Theorem hyp_below_asymptote :
  forall A B x y,
  0 < A -> 0 < B -> 0 < x ->
  y * (B + x) = A * x ->
  y < A.
Proof.
  intros A B x y HA HB Hx Hon.
  assert (Hgap : x * (A - y) = y * B) by lia.
  assert (Hy : 0 < y).
  { destruct (Z.lt_trichotomy y 0) as [Hneg | [Hz | Hposy]].
    - assert (Hlt : y * (B + x) < 0).
      { apply Z.mul_neg_pos; lia. }
      lia.
    - lia.
    - exact Hposy. }
  assert (Hpos : 0 < y * B) by (apply Z.mul_pos_pos; lia).
  destruct (Z.lt_trichotomy (A - y) 0) as [Hneg | [Hz | Hpos']].
  - assert (Hlt : x * (A - y) < 0) by (apply Z.mul_pos_neg; lia).
    lia.
  - lia.
  - lia.
Qed.

Theorem hyp_monotone :
  forall A B x1 x2,
  0 <= A -> 0 < B -> 0 <= x1 -> x1 <= x2 ->
  A * x1 * (B + x2) <= A * x2 * (B + x1).
Proof.
  intros A B x1 x2 HA HB Hx1 Hx12.
  assert (Ediff :
    A * x2 * (B + x1) - A * x1 * (B + x2) = A * B * (x2 - x1)) by ring.
  assert (Hnonneg : 0 <= A * B * (x2 - x1)).
  { apply Z.mul_nonneg_nonneg.
    - apply Z.mul_nonneg_nonneg; lia.
    - lia. }
  lia.
Qed.

Theorem hyp_strict_mono :
  forall A B x1 x2,
  0 < A -> 0 < B -> 0 <= x1 -> x1 < x2 ->
  A * x1 * (B + x2) < A * x2 * (B + x1).
Proof.
  intros A B x1 x2 HA HB Hx1 Hx12.
  assert (Ediff :
    A * x2 * (B + x1) - A * x1 * (B + x2) = A * B * (x2 - x1)) by ring.
  assert (Hpos : 0 < A * B * (x2 - x1)).
  { apply Z.mul_pos_pos.
    - apply Z.mul_pos_pos; lia.
    - lia. }
  lia.
Qed.

(** Secant slope from [p] to [q] is [A * B / ((B + p) * (B + q))].
    Moving the segment right grows the denominator, so the slope falls. *)

Theorem hyp_secant_identity :
  forall A B p q yp yq,
  yp * (B + p) = A * p ->
  yq * (B + q) = A * q ->
  (yq - yp) * (B + p) * (B + q) = A * B * (q - p).
Proof.
  intros A B p q yp yq Hp Hq.
  apply Z.sub_move_0_r.
  assert (E :
    (yq - yp) * (B + p) * (B + q) - A * B * (q - p)
    = (yq * (B + q) - A * q) * (B + p)
      - (yp * (B + p) - A * p) * (B + q)) by ring.
  assert (Ez : yq * (B + q) - A * q = 0) by lia.
  assert (Ep : yp * (B + p) - A * p = 0) by lia.
  rewrite Ez, Ep in E. exact E.
Qed.

Theorem hyp_secants_fall :
  forall A B p q r,
  0 <= A -> 0 <= B -> 0 <= p -> p <= q -> q <= r ->
  A * B * ((B + p) * (B + q)) <= A * B * ((B + q) * (B + r)).
Proof.
  intros A B p q r HA HB Hp Hpq Hqr.
  assert (Ediff :
    A * B * ((B + q) * (B + r)) - A * B * ((B + p) * (B + q))
      = A * B * (B + q) * (r - p)) by ring.
  assert (Hnonneg : 0 <= A * B * (B + q) * (r - p)).
  { apply Z.mul_nonneg_nonneg.
    - apply Z.mul_nonneg_nonneg.
      + apply Z.mul_nonneg_nonneg; lia.
      + lia.
    - lia. }
  lia.
Qed.

(** A secant on [p <= q] is at least the derivative at the right end,
    and at most the derivative at the left end. *)

Theorem hyp_secant_ge_right_derivative :
  forall A B p q,
  0 <= A -> 0 <= B -> 0 <= p -> p <= q ->
  A * B * ((B + p) * (B + q)) <= A * B * ((B + q) * (B + q)).
Proof.
  intros A B p q HA HB Hp Hpq.
  assert (Ediff :
    A * B * ((B + q) * (B + q)) - A * B * ((B + p) * (B + q))
      = A * B * (B + q) * (q - p)) by ring.
  assert (Hnonneg : 0 <= A * B * (B + q) * (q - p)).
  { apply Z.mul_nonneg_nonneg.
    - apply Z.mul_nonneg_nonneg.
      + apply Z.mul_nonneg_nonneg; lia.
      + lia.
    - lia. }
  lia.
Qed.

Theorem hyp_left_derivative_ge_secant :
  forall A B p q,
  0 <= A -> 0 <= B -> 0 <= p -> p <= q ->
  A * B * ((B + p) * (B + p)) <= A * B * ((B + p) * (B + q)).
Proof.
  intros A B p q HA HB Hp Hpq.
  assert (Ediff :
    A * B * ((B + p) * (B + q)) - A * B * ((B + p) * (B + p))
      = A * B * (B + p) * (q - p)) by ring.
  assert (Hnonneg : 0 <= A * B * (B + p) * (q - p)).
  { apply Z.mul_nonneg_nonneg.
    - apply Z.mul_nonneg_nonneg.
      + apply Z.mul_nonneg_nonneg; lia.
      + lia.
    - lia. }
  lia.
Qed.

(** ** Two samples determine the curve *)

Definition hyp_D (x1 y1 x2 y2 : Z) : Z := x2 * y1 - x1 * y2.

Definition hyp_N (x1 y1 x2 y2 : Z) : Z := x1 * x2 * (y2 - y1).

Definition hyp_A (x1 y1 x2 y2 : Z) : Z := y1 * y2 * (x2 - x1).

Definition hyp_Q (x1 y1 x2 y2 x : Z) : Z :=
  hyp_N x1 y1 x2 y2 + hyp_D x1 y1 x2 y2 * x.

Definition hyp_P (x1 y1 x2 y2 x : Z) : Z :=
  x * hyp_A x1 y1 x2 y2.

Lemma hyp_endpoint_clear :
  forall x1 y1 x2 y2,
  y1 * (hyp_N x1 y1 x2 y2 + hyp_D x1 y1 x2 y2 * x1)
    = x1 * hyp_A x1 y1 x2 y2.
Proof.
  intros. unfold hyp_N, hyp_D, hyp_A. ring.
Qed.

Lemma hyp_gap_is_cross :
  forall x1 y1 x2 y2 x y,
  x1 * (y * hyp_Q x1 y1 x2 y2 x - hyp_P x1 y1 x2 y2 x)
    = - (hyp_N x1 y1 x2 y2 * (x * y1 - x1 * y)
         - hyp_D x1 y1 x2 y2 * x1 * x * (y - y1)).
Proof.
  intros. unfold hyp_Q, hyp_P, hyp_N, hyp_D, hyp_A. ring.
Qed.

Lemma hyp_N_from_curve :
  forall A B x1 y1 x2 y2,
  y1 * (B + x1) = A * x1 ->
  y2 * (B + x2) = A * x2 ->
  hyp_N x1 y1 x2 y2 = B * hyp_D x1 y1 x2 y2.
Proof.
  intros A B x1 y1 x2 y2 H1 H2.
  unfold hyp_N, hyp_D.
  apply Z.sub_move_0_r.
  assert (E :
    x1 * x2 * (y2 - y1) - B * (x2 * y1 - x1 * y2)
      = x1 * (y2 * (B + x2) - A * x2)
        - x2 * (y1 * (B + x1) - A * x1)) by ring.
  assert (E1 : y1 * (B + x1) - A * x1 = 0) by lia.
  assert (E2 : y2 * (B + x2) - A * x2 = 0) by lia.
  rewrite E1, E2 in E.
  assert (Ez : x1 * 0 - x2 * 0 = 0) by ring.
  rewrite Ez in E. exact E.
Qed.

Lemma hyp_cross_from_curve :
  forall A B x1 y1 x2 y2 x y,
  y1 * (B + x1) = A * x1 ->
  y2 * (B + x2) = A * x2 ->
  y * (B + x) = A * x ->
  hyp_N x1 y1 x2 y2 * (x * y1 - x1 * y)
    = hyp_D x1 y1 x2 y2 * x1 * x * (y - y1).
Proof.
  intros A B x1 y1 x2 y2 x y H1 H2 H3.
  pose proof (hyp_N_from_curve A B x1 y1 x2 y2 H1 H2) as HN.
  assert (HN1 : x1 * x * (y - y1) = B * (x * y1 - x1 * y)).
  { apply Z.sub_move_0_r.
    assert (E :
      x1 * x * (y - y1) - B * (x * y1 - x1 * y)
        = x1 * (y * (B + x) - A * x)
          - x * (y1 * (B + x1) - A * x1)) by ring.
    assert (Ea : y * (B + x) - A * x = 0) by lia.
    assert (Eb : y1 * (B + x1) - A * x1 = 0) by lia.
    rewrite Ea, Eb in E.
    assert (Ez : x1 * 0 - x * 0 = 0) by ring.
    rewrite Ez in E. exact E. }
  rewrite HN.
  apply Z.sub_move_0_r.
  assert (E :
    B * hyp_D x1 y1 x2 y2 * (x * y1 - x1 * y)
      - hyp_D x1 y1 x2 y2 * x1 * x * (y - y1)
    = hyp_D x1 y1 x2 y2
        * (B * (x * y1 - x1 * y) - x1 * x * (y - y1))) by ring.
  rewrite <- HN1 in E.
  assert (Ez :
    hyp_D x1 y1 x2 y2
      * (x1 * x * (y - y1) - x1 * x * (y - y1)) = 0) by ring.
  rewrite Ez in E. exact E.
Qed.

Theorem hyperbola_third_point :
  forall A B x1 y1 x2 y2 x y,
  0 < x1 ->
  y1 * (B + x1) = A * x1 ->
  y2 * (B + x2) = A * x2 ->
  y * (B + x) = A * x ->
  y * hyp_Q x1 y1 x2 y2 x = hyp_P x1 y1 x2 y2 x.
Proof.
  intros A B x1 y1 x2 y2 x y Hx1 H1 H2 H3.
  pose proof (hyp_cross_from_curve A B x1 y1 x2 y2 x y H1 H2 H3) as Hcross.
  pose proof (hyp_gap_is_cross x1 y1 x2 y2 x y) as Hgap.
  assert (Hz :
    (y * hyp_Q x1 y1 x2 y2 x - hyp_P x1 y1 x2 y2 x) * x1 = 0 * x1) by lia.
  apply eq_cancel_pos_r in Hz; lia.
Qed.

(** A sample whose residual is nonzero does not lie on the hyperbola
    fixed by the other two samples. *)

Theorem hyperbola_off_curve :
  forall A B x1 y1 x2 y2 x y,
  0 < x1 ->
  y1 * (B + x1) = A * x1 ->
  y2 * (B + x2) = A * x2 ->
  y * hyp_Q x1 y1 x2 y2 x <> hyp_P x1 y1 x2 y2 x ->
  y * (B + x) <> A * x.
Proof.
  intros A B x1 y1 x2 y2 x y Hx1 H1 H2 Hres Hon.
  apply Hres.
  apply (hyperbola_third_point A B x1 y1 x2 y2 x y Hx1 H1 H2 Hon).
Qed.

Theorem hyperbola_output_unique :
  forall x1 y1 x2 y2 x y y',
  0 < hyp_Q x1 y1 x2 y2 x ->
  y * hyp_Q x1 y1 x2 y2 x = hyp_P x1 y1 x2 y2 x ->
  y' * hyp_Q x1 y1 x2 y2 x = hyp_P x1 y1 x2 y2 x ->
  y = y'.
Proof.
  intros x1 y1 x2 y2 x y y' HQ Hy Hy'.
  assert (Heq : y * hyp_Q x1 y1 x2 y2 x = y' * hyp_Q x1 y1 x2 y2 x) by lia.
  apply eq_cancel_pos_r with (c := hyp_Q x1 y1 x2 y2 x); lia.
Qed.

Theorem two_point_positive :
  forall x1 y1 x2 y2,
  0 < x1 -> x1 < x2 -> 0 < y1 -> y1 < y2 ->
  0 < x2 * y1 - x1 * y2 ->
  0 < hyp_D x1 y1 x2 y2 /\
  0 < hyp_N x1 y1 x2 y2 /\
  0 < hyp_A x1 y1 x2 y2.
Proof.
  intros x1 y1 x2 y2 Hx1 Hx12 Hy1 Hy12 HD.
  unfold hyp_D, hyp_N, hyp_A.
  split; [exact HD | split].
  - apply Z.mul_pos_pos.
    + apply Z.mul_pos_pos; lia.
    + lia.
  - apply Z.mul_pos_pos.
    + apply Z.mul_pos_pos; lia.
    + lia.
Qed.

Theorem two_point_monotone :
  forall x1 y1 x2 y2 p q,
  0 < x1 -> x1 < x2 -> 0 < y1 -> y1 < y2 ->
  0 < hyp_D x1 y1 x2 y2 ->
  0 <= p -> p <= q ->
  hyp_A x1 y1 x2 y2 * p * hyp_Q x1 y1 x2 y2 q
    <= hyp_A x1 y1 x2 y2 * q * hyp_Q x1 y1 x2 y2 p.
Proof.
  intros x1 y1 x2 y2 p q Hx1 Hx12 Hy1 Hy12 HD Hp Hpq.
  destruct (two_point_positive x1 y1 x2 y2 Hx1 Hx12 Hy1 Hy12 HD)
    as [HD0 [HN HA]].
  unfold hyp_Q.
  assert (Ediff :
    hyp_A x1 y1 x2 y2 * q * (hyp_N x1 y1 x2 y2 + hyp_D x1 y1 x2 y2 * p)
      - hyp_A x1 y1 x2 y2 * p * (hyp_N x1 y1 x2 y2 + hyp_D x1 y1 x2 y2 * q)
    = hyp_A x1 y1 x2 y2 * hyp_N x1 y1 x2 y2 * (q - p)) by ring.
  assert (Hnonneg :
    0 <= hyp_A x1 y1 x2 y2 * hyp_N x1 y1 x2 y2 * (q - p)).
  { apply Z.mul_nonneg_nonneg.
    - apply Z.mul_nonneg_nonneg; lia.
    - lia. }
  lia.
Qed.

(** ** Backward input *)

Theorem hyp_backward :
  forall A B x y,
  y * (B + x) = A * x ->
  x * (A - y) = y * B.
Proof.
  intros. lia.
Qed.

Theorem hyp_backward_monotone :
  forall A B y1 y2,
  0 <= B -> 0 <= y1 -> y1 <= y2 -> y2 <= A ->
  y1 * B * (A - y2) <= y2 * B * (A - y1).
Proof.
  intros A B y1 y2 HB Hy1 Hy12 Hy2A.
  assert (Ediff :
    y2 * B * (A - y1) - y1 * B * (A - y2) = A * B * (y2 - y1)) by ring.
  assert (Hnonneg : 0 <= A * B * (y2 - y1)).
  { apply Z.mul_nonneg_nonneg.
    - apply Z.mul_nonneg_nonneg; lia.
    - lia. }
  lia.
Qed.

Theorem hyp_backward_strict :
  forall A B y1 y2,
  0 < B -> 0 <= y1 -> y1 < y2 -> y2 < A ->
  y1 * B * (A - y2) < y2 * B * (A - y1).
Proof.
  intros A B y1 y2 HB Hy1 Hy12 Hy2A.
  assert (Ediff :
    y2 * B * (A - y1) - y1 * B * (A - y2) = A * B * (y2 - y1)) by ring.
  assert (Hpos : 0 < A * B * (y2 - y1)).
  { apply Z.mul_pos_pos.
    - apply Z.mul_pos_pos; lia.
    - lia. }
  lia.
Qed.

(** Cleared backward map of the two-point curve:
    [x * (hyp_A - q * hyp_D) = q * hyp_N]. *)

Theorem two_point_backward :
  forall x1 y1 x2 y2 x q,
  q * hyp_Q x1 y1 x2 y2 x = hyp_P x1 y1 x2 y2 x ->
  x * (hyp_A x1 y1 x2 y2 - q * hyp_D x1 y1 x2 y2)
    = q * hyp_N x1 y1 x2 y2.
Proof.
  intros x1 y1 x2 y2 x q Hon.
  unfold hyp_Q, hyp_P in Hon.
  apply Z.sub_move_0_r.
  assert (E :
    x * (hyp_A x1 y1 x2 y2 - q * hyp_D x1 y1 x2 y2)
      - q * hyp_N x1 y1 x2 y2
    = x * hyp_A x1 y1 x2 y2
      - q * (hyp_N x1 y1 x2 y2 + hyp_D x1 y1 x2 y2 * x)) by ring.
  rewrite <- Hon in E.
  assert (Ez :
    q * (hyp_N x1 y1 x2 y2 + hyp_D x1 y1 x2 y2 * x)
    - q * (hyp_N x1 y1 x2 y2 + hyp_D x1 y1 x2 y2 * x) = 0) by ring.
  rewrite Ez in E. exact E.
Qed.

(** Three points on one hyperbola are concave: the later secant is at
    most the earlier one. *)

Theorem hyp_three_concave :
  forall A B p q r yp yq yr,
  0 <= A -> 0 < B -> 0 <= p -> p <= q -> q <= r ->
  yp * (B + p) = A * p ->
  yq * (B + q) = A * q ->
  yr * (B + r) = A * r ->
  (yr - yq) * (q - p) <= (yq - yp) * (r - q).
Proof.
  intros A B p q r yp yq yr HA HB Hp Hpq Hqr Honp Honq Honr.
  pose proof (hyp_secant_identity A B p q yp yq Honp Honq) as Hab.
  pose proof (hyp_secant_identity A B q r yq yr Honq Honr) as Hbc.
  assert (Ez1 : (yq - yp) * (B + p) * (B + q) - A * B * (q - p) = 0) by lia.
  assert (Ez2 : (yr - yq) * (B + q) * (B + r) - A * B * (r - q) = 0) by lia.
  clear Hab Hbc Honp Honq Honr.
  assert (Hden : 0 < (B + p) * (B + q) * (B + q) * (B + r)).
  { apply Z.mul_pos_pos.
    - apply Z.mul_pos_pos.
      + apply Z.mul_pos_pos; lia.
      + lia.
    - lia. }
  apply le_cancel_pos_r with
    (c := (B + p) * (B + q) * (B + q) * (B + r)).
  - exact Hden.
  - apply Z.le_0_sub.
    assert (E :
      (yq - yp) * (r - q) * ((B + p) * (B + q) * (B + q) * (B + r))
      - (yr - yq) * (q - p) * ((B + p) * (B + q) * (B + q) * (B + r))
      = (B + q) * (B + r) * (r - q)
          * ((yq - yp) * (B + p) * (B + q) - A * B * (q - p))
        - (B + p) * (B + q) * (q - p)
          * ((yr - yq) * (B + q) * (B + r) - A * B * (r - q))
        + A * B * (q - p) * (r - q) * (B + q) * (r - p)) by ring.
    rewrite Ez1, Ez2 in E.
    assert (Em :
      (B + q) * (B + r) * (r - q) * 0
      - (B + p) * (B + q) * (q - p) * 0
      + A * B * (q - p) * (r - q) * (B + q) * (r - p)
      = A * B * (q - p) * (r - q) * (B + q) * (r - p)) by ring.
    rewrite Em in E.
    assert (Hnn : 0 <= A * B * (q - p) * (r - q) * (B + q) * (r - p)).
    { apply Z.mul_nonneg_nonneg.
      - apply Z.mul_nonneg_nonneg.
        + apply Z.mul_nonneg_nonneg.
          * apply Z.mul_nonneg_nonneg.
            -- apply Z.mul_nonneg_nonneg; lia.
            -- lia.
          * lia.
        + lia.
      - lia. }
    rewrite E. exact Hnn.
Qed.
