From Stdlib Require Import ZArith.
From Stdlib Require Import Lia.

Open Scope Z_scope.

Set Default Proof Using "Type".

(** * Constant Product

    Exact rational arithmetic for the constant-product swap. A unit of
    the fee multiplier [k] means the pool sees [k * dx] of a tendered
    input [dx]:

      out = (y * k * dx) / (x + k * dx).

    [k = 1] is the fee-free pool. Every statement below is the
    denominator-cleared form of that identity, so it is a polynomial
    fact over [Z] and agrees with the rational statement whenever the
    denominators are positive. A fee that accrues to the reserves,
    rather than scaling the input, is the last section. *)

Definition cp_num (y k dx : Z) : Z := y * k * dx.
Definition cp_den (x k dx : Z) : Z := x + k * dx.

(** ** Shape *)

(** No input, no output. *)
Theorem cp_zero_input :
  forall y k, cp_num y k 0 = 0.
Proof. intros y k. unfold cp_num. ring. Qed.

(** The denominator stays positive on the domain the swap is quoted. *)
Theorem cp_den_pos :
  forall x k dx,
  0 < x -> 0 <= k -> 0 <= dx ->
  0 < cp_den x k dx.
Proof.
  intros x k dx Hx Hk Hdx. unfold cp_den. nia.
Qed.

(** Output is strictly below the output reserve. *)
Theorem cp_bounded :
  forall x y k dx,
  0 < x -> 0 < y -> 0 <= k -> 0 <= dx ->
  cp_num y k dx < y * cp_den x k dx.
Proof.
  intros x y k dx Hx Hy Hk Hdx. unfold cp_num, cp_den.
  assert (E : y * (x + k * dx) - y * k * dx = y * x) by ring.
  assert (Hpos : 0 < y * x) by (apply Z.mul_pos_pos; lia).
  lia.
Qed.

(** More input pays at least as much output. *)
Theorem cp_monotone :
  forall x y k dx1 dx2,
  0 <= x -> 0 <= y -> 0 <= k -> 0 <= dx1 -> dx1 <= dx2 ->
  cp_num y k dx1 * cp_den x k dx2 <= cp_num y k dx2 * cp_den x k dx1.
Proof.
  intros x y k dx1 dx2 Hx Hy Hk Hd1 Hle. unfold cp_num, cp_den.
  assert (E : y * k * dx2 * (x + k * dx1) - y * k * dx1 * (x + k * dx2)
              = y * k * x * (dx2 - dx1)) by ring.
  assert (Hnn : 0 <= y * k * x * (dx2 - dx1)).
  { apply Z.mul_nonneg_nonneg; [apply Z.mul_nonneg_nonneg; [apply Z.mul_nonneg_nonneg; lia | lia] | lia]. }
  lia.
Qed.

(** The increase is strict once every reserve and the multiplier are positive. *)
Theorem cp_strict_monotone :
  forall x y k dx1 dx2,
  0 < x -> 0 < y -> 0 < k -> 0 <= dx1 -> dx1 < dx2 ->
  cp_num y k dx1 * cp_den x k dx2 < cp_num y k dx2 * cp_den x k dx1.
Proof.
  intros x y k dx1 dx2 Hx Hy Hk Hd1 Hlt. unfold cp_num, cp_den.
  assert (E : y * k * dx2 * (x + k * dx1) - y * k * dx1 * (x + k * dx2)
              = y * k * x * (dx2 - dx1)) by ring.
  assert (Hpos : 0 < y * k * x * (dx2 - dx1)).
  { apply Z.mul_pos_pos; [apply Z.mul_pos_pos; [apply Z.mul_pos_pos; lia | lia] | lia]. }
  lia.
Qed.

(** ** Invariant and inverse *)

(** The multiplier model conserves [x * y] against the virtual input
    [k * dx]: [(x + k * dx) * (y - out) = x * y]. *)
Theorem cp_invariant :
  forall x y k dx,
  cp_den x k dx * (y * cp_den x k dx - cp_num y k dx)
  = x * y * cp_den x k dx.
Proof.
  intros x y k dx. unfold cp_num, cp_den. ring.
Qed.

(** Feeding the output back through the inverted reserves returns the
    input. Cleared: [x * out_num = dx * k * (y * out_den - out_num)]. *)
Theorem cp_inverse_round_trip :
  forall x y k dx,
  x * cp_num y k dx
  = dx * k * (y * cp_den x k dx - cp_num y k dx).
Proof.
  intros x y k dx. unfold cp_num, cp_den. ring.
Qed.

(** The forward swap of the rational input that targets [dy] returns [dy].
    The input is [x * dy / (k * (y - dy))]. *)
Theorem cp_forward_of_inverse :
  forall x y k dy,
  y * k * (x * dy) = dy * (x * (k * (y - dy)) + k * (x * dy)).
Proof. intros x y k dy. ring. Qed.

(** ** Backward quote

    The input that buys a fixed output [dy] is
    [x * dy / (k * (y - dy))]. Cleared, a larger input reserve, a
    smaller output reserve, or a larger target raises that input.
    The comparison never divides. *)

Theorem depletion_input_reserve :
  forall x1 x2 y k dy,
  0 <= x1 -> x1 <= x2 -> 0 <= k -> 0 <= dy -> dy <= y ->
  x1 * dy * (k * (y - dy)) <= x2 * dy * (k * (y - dy)).
Proof.
  intros x1 x2 y k dy Hx1 Hle Hk Hdy Hy.
  assert (Hfactor : 0 <= dy * (k * (y - dy))).
  { apply Z.mul_nonneg_nonneg.
    - exact Hdy.
    - apply Z.mul_nonneg_nonneg; lia. }
  assert (Hscaled : x1 * (dy * (k * (y - dy))) <= x2 * (dy * (k * (y - dy)))).
  { apply Z.mul_le_mono_nonneg_r; [exact Hfactor | exact Hle]. }
  assert (E :
    x1 * dy * (k * (y - dy)) = x1 * (dy * (k * (y - dy))) /\
    x2 * dy * (k * (y - dy)) = x2 * (dy * (k * (y - dy)))) by (split; ring).
  lia.
Qed.

Theorem depletion_output_reserve :
  forall x y1 y2 k dy,
  0 <= x -> 0 <= k -> 0 <= dy -> dy <= y2 -> y2 <= y1 ->
  x * dy * (k * (y2 - dy)) <= x * dy * (k * (y1 - dy)).
Proof.
  intros x y1 y2 k dy Hx Hk Hdy Hy2 Hy1.
  assert (Hrest : y2 - dy <= y1 - dy) by lia.
  assert (Hden : k * (y2 - dy) <= k * (y1 - dy)).
  { apply Z.mul_le_mono_nonneg_l; lia. }
  assert (Hfactor : 0 <= x * dy) by (apply Z.mul_nonneg_nonneg; lia).
  assert (Hscaled : x * dy * (k * (y2 - dy)) <= x * dy * (k * (y1 - dy))).
  { apply Z.mul_le_mono_nonneg_l; [exact Hfactor | exact Hden]. }
  exact Hscaled.
Qed.

Theorem depletion_combined :
  forall x1 x2 y1 y2 k dy,
  0 <= x1 -> x1 <= x2 -> 0 <= k ->
  0 <= dy -> dy <= y2 -> y2 <= y1 ->
  x1 * dy * (k * (y2 - dy)) <= x2 * dy * (k * (y1 - dy)).
Proof.
  intros x1 x2 y1 y2 k dy Hx1 Hle Hk Hdy Hy2 Hy1.
  assert (Hleft : x1 * dy * (k * (y2 - dy)) <= x1 * dy * (k * (y1 - dy))).
  { apply depletion_output_reserve with (y1 := y1); lia. }
  assert (Hright : x1 * dy * (k * (y1 - dy)) <= x2 * dy * (k * (y1 - dy))).
  { apply depletion_input_reserve; lia. }
  lia.
Qed.

Theorem cp_backward_monotone :
  forall x y k q1 q2,
  0 <= x -> 0 <= y -> 0 <= k ->
  0 <= q1 -> q1 <= q2 -> q2 <= y ->
  x * q1 * (k * (y - q2)) <= x * q2 * (k * (y - q1)).
Proof.
  intros x y k q1 q2 Hx Hy Hk Hq1 Hle Hq2.
  assert (E : x * q2 * (k * (y - q1)) - x * q1 * (k * (y - q2))
              = x * k * (q2 - q1) * y) by ring.
  assert (Hstep : 0 <= q2 - q1) by lia.
  assert (Hxk : 0 <= x * k) by (apply Z.mul_nonneg_nonneg; lia).
  assert (Hleft : 0 <= (x * k) * (q2 - q1)).
  { apply Z.mul_nonneg_nonneg; assumption. }
  assert (Hnn : 0 <= (x * k) * (q2 - q1) * y).
  { apply Z.mul_nonneg_nonneg. exact Hleft. exact Hy. }
  assert (Eassoc : x * k * (q2 - q1) * y = (x * k) * (q2 - q1) * y) by ring.
  lia.
Qed.

(** ** Concavity *)

(** Splitting a trade never loses output:
    [out(a + b) <= out(a) + out(b)]. The gap factors as
    [y * k^2 * a * b * (2x + k(a + b))]. *)
Theorem cp_subadditive :
  forall x y k a b,
  0 <= x -> 0 <= y -> 0 <= k -> 0 <= a -> 0 <= b ->
  cp_num y k (a + b) * (cp_den x k a * cp_den x k b)
  <= (cp_num y k a * cp_den x k b + cp_num y k b * cp_den x k a)
     * cp_den x k (a + b).
Proof.
  intros x y k a b Hx Hy Hk Ha Hb. unfold cp_num, cp_den.
  assert (E :
    (y * k * a * (x + k * b) + y * k * b * (x + k * a)) * (x + k * (a + b))
    - y * k * (a + b) * ((x + k * a) * (x + k * b))
    = y * k * k * a * b * (2 * x + k * (a + b))) by ring.
  assert (Hnn : 0 <= y * k * k * a * b * (2 * x + k * (a + b))).
  { repeat apply Z.mul_nonneg_nonneg; lia. }
  lia.
Qed.

(** Two-point concavity, cleared of the half. The right-hand side is
    [2 * out((a + b) / 2)], because
    [out((a + b) / 2) = y * k * (a + b) / (2x + k(a + b))].
    The gap is the square [y * k^2 * (a - b)^2 * x]. *)
Theorem cp_midpoint_concave :
  forall x y k a b,
  0 <= x -> 0 <= y -> 0 <= k -> 0 <= a -> 0 <= b ->
  (cp_num y k a * cp_den x k b + cp_num y k b * cp_den x k a)
    * (2 * x + k * (a + b))
  <= 2 * y * k * (a + b) * (cp_den x k a * cp_den x k b).
Proof.
  intros x y k a b Hx Hy Hk Ha Hb. unfold cp_num, cp_den.
  assert (E :
    2 * y * k * (a + b) * ((x + k * a) * (x + k * b))
    - (y * k * a * (x + k * b) + y * k * b * (x + k * a)) * (2 * x + k * (a + b))
    = y * k * k * (a - b) * (a - b) * x) by ring.
  assert (Hsq : 0 <= (a - b) * (a - b)) by apply Z.square_nonneg.
  assert (Hnn : 0 <= y * (k * k) * ((a - b) * (a - b)) * x).
  { apply Z.mul_nonneg_nonneg.
    - apply Z.mul_nonneg_nonneg.
      + apply Z.mul_nonneg_nonneg; lia.
      + exact Hsq.
    - lia. }
  assert (E' : y * k * k * (a - b) * (a - b) * x
               = y * (k * k) * ((a - b) * (a - b)) * x) by ring.
  lia.
Qed.

(** ** Marginal price *)

(** The tangent at zero sits above the curve:
    [out(dx) <= (y * k / x) * dx]. *)
Theorem cp_spot_upper :
  forall x y k dx,
  0 <= x -> 0 <= y -> 0 <= k -> 0 <= dx ->
  cp_num y k dx * x <= y * k * dx * cp_den x k dx.
Proof.
  intros x y k dx Hx Hy Hk Hdx. unfold cp_num, cp_den.
  assert (E : y * k * dx * (x + k * dx) - y * k * dx * x = y * k * k * dx * dx) by ring.
  assert (Hnn : 0 <= y * k * k * dx * dx).
  { repeat apply Z.mul_nonneg_nonneg; lia. }
  lia.
Qed.

(** Exact gap between that tangent and the curve. Cleared against
    [x * (x + k * dx)], the numerator is [y * k^2 * dx^2]. *)
Theorem cp_gap_exact :
  forall x y k dx,
  y * k * dx * cp_den x k dx - cp_num y k dx * x
  = y * k * k * dx * dx.
Proof.
  intros x y k dx. unfold cp_num, cp_den. ring.
Qed.

(** The gap is at most the pure quadratic [y * k^2 * dx^2 / x^2],
    because [x * (x + k * dx) >= x^2]. *)
Theorem cp_gap_quadratic :
  forall x y k dx,
  0 <= x -> 0 <= y -> 0 <= k -> 0 <= dx ->
  y * k * k * dx * dx * x <= y * k * k * dx * dx * cp_den x k dx.
Proof.
  intros x y k dx Hx Hy Hk Hdx. unfold cp_den.
  assert (E : y * k * k * dx * dx * (x + k * dx) - y * k * k * dx * dx * x
              = y * k * k * dx * dx * k * dx) by ring.
  assert (Hnn : 0 <= y * k * k * dx * dx * k * dx).
  { repeat apply Z.mul_nonneg_nonneg; lia. }
  lia.
Qed.

(** Average output per unit input falls as the trade grows:
    [out(dx) / dx = y * k / (x + k * dx)]. *)
Theorem cp_average_rate_decreasing :
  forall x y k dx1 dx2,
  0 <= y -> 0 <= k -> 0 < dx1 -> dx1 <= dx2 ->
  cp_num y k dx1 * dx2 * cp_den x k dx2
  >= cp_num y k dx2 * dx1 * cp_den x k dx1.
Proof.
  intros x y k dx1 dx2 Hy Hk Hd1 Hle. unfold cp_num, cp_den.
  assert (E :
    y * k * dx1 * dx2 * (x + k * dx2) - y * k * dx2 * dx1 * (x + k * dx1)
    = y * k * dx1 * dx2 * k * (dx2 - dx1)) by ring.
  assert (Hnn : 0 <= y * k * dx1 * dx2 * k * (dx2 - dx1)).
  { repeat apply Z.mul_nonneg_nonneg; lia. }
  lia.
Qed.

(** Marginal price [y * k * x / (x + k * dx)^2] falls with [dx].
    Cleared: the larger trade has the larger denominator square. *)
Theorem cp_marginal_decreasing :
  forall x y k dx1 dx2,
  0 <= x -> 0 <= y -> 0 <= k -> 0 <= dx1 -> dx1 <= dx2 ->
  y * k * x * cp_den x k dx2 * cp_den x k dx2
  >= y * k * x * cp_den x k dx1 * cp_den x k dx1.
Proof.
  intros x y k dx1 dx2 Hx Hy Hk Hd1 Hle. unfold cp_den.
  assert (Hden : k * dx1 <= k * dx2) by (apply Z.mul_le_mono_nonneg_l; lia).
  assert (Hsq : (x + k * dx1) * (x + k * dx1) <= (x + k * dx2) * (x + k * dx2)).
  { apply Z.square_le_mono_nonneg; lia. }
  assert (Hscale : 0 <= y * k * x) by (repeat apply Z.mul_nonneg_nonneg; lia).
  assert (Hscaled :
    y * k * x * ((x + k * dx1) * (x + k * dx1))
    <= y * k * x * ((x + k * dx2) * (x + k * dx2))).
  { apply Z.mul_le_mono_nonneg_l; [exact Hscale | exact Hsq]. }
  assert (Hassoc :
    y * k * x * (x + k * dx2) * (x + k * dx2)
    = y * k * x * ((x + k * dx2) * (x + k * dx2))
    /\ y * k * x * (x + k * dx1) * (x + k * dx1)
    = y * k * x * ((x + k * dx1) * (x + k * dx1))) by (split; ring).
  lia.
Qed.

(** ** Accrued fee

    A fee of [fee] parts per [den] keeps [kept = den - fee] of the
    input inside the product and deposits the rest into the reserve.
    The output is [y * dx * kept / (x * den + dx * kept)]. *)

Definition fee_num (y dx kept : Z) : Z := y * dx * kept.
Definition fee_den (x dx den kept : Z) : Z := x * den + dx * kept.

(** The reserve product grows by exactly the fee contribution
    [y * x * dx * fee], cleared against the output denominator. *)
Theorem fee_product_growth :
  forall x y dx den kept fee,
  kept = den - fee ->
  (x + dx) * (y * fee_den x dx den kept - fee_num y dx kept)
  - x * y * fee_den x dx den kept
  = y * x * dx * fee.
Proof.
  intros x y dx den kept fee Hkept. unfold fee_num, fee_den. subst kept. ring.
Qed.

(** Swapping the output back returns strictly less input when the fee
    is positive. The cleared shortfall is [dx * y * x * (den^2 - kept^2)]. *)
Theorem fee_round_trip_shortfall :
  forall x y dx den kept,
  dx * (y * x * den * den + y * dx * kept * kept)
  - (x + dx) * y * dx * kept * kept
  = dx * y * x * (den * den - kept * kept).
Proof. intros x y dx den kept. ring. Qed.

Theorem fee_shortfall_factors :
  forall den kept fee,
  kept = den - fee ->
  den * den - kept * kept = fee * (den + kept).
Proof. intros den kept fee Hkept. subst kept. ring. Qed.

(** With a zero fee the round trip is exact. *)
Theorem fee_round_trip_exact :
  forall x y dx den,
  dx * (y * x * den * den + y * dx * den * den)
  - (x + dx) * y * dx * den * den = 0.
Proof. intros. ring. Qed.

(** ** Second submission

    The fee stays in the pool, so a second submission sees input
    reserve [x + dx1]. Its denominator is [retained_den2], not
    [fee_den] of the original reserve. The output reserve left by
    the first submission is the level-set numerator [y * x * den]. *)

Definition retained_den2 (x dx1 dx2 den kept : Z) : Z :=
  (x + dx1) * den + dx2 * kept.

Theorem fee_den_drops_input :
  forall x dx den kept,
  fee_den x dx den kept - kept * dx = x * den.
Proof. intros. unfold fee_den. ring. Qed.

Theorem fee_residual_output :
  forall x y dx den kept,
  y * fee_den x dx den kept - fee_num y dx kept = y * x * den.
Proof. intros. unfold fee_num, fee_den. ring. Qed.

Theorem fee_den_pos :
  forall x dx den kept,
  0 < x -> 0 <= dx -> 0 < den -> 0 <= kept ->
  0 < fee_den x dx den kept.
Proof.
  intros x dx den kept Hx Hdx Hden Hkept. unfold fee_den.
  assert (Hscale : 0 < x * den) by (apply Z.mul_pos_pos; lia).
  assert (Hrest : 0 <= dx * kept) by (apply Z.mul_nonneg_nonneg; lia).
  lia.
Qed.

Theorem retained_den2_pos :
  forall x dx1 dx2 den kept,
  0 < x -> 0 <= dx1 -> 0 <= dx2 -> 0 < den -> 0 <= kept ->
  0 < retained_den2 x dx1 dx2 den kept.
Proof.
  intros x dx1 dx2 den kept Hx Hdx1 Hdx2 Hden Hkept.
  unfold retained_den2.
  assert (Hscale : 0 < (x + dx1) * den) by (apply Z.mul_pos_pos; lia).
  assert (Hrest : 0 <= dx2 * kept) by (apply Z.mul_nonneg_nonneg; lia).
  lia.
Qed.

(** One submission of [dx1 + dx2] against the original reserves, cleared
    by the one-shot denominator and by both sequential denominators,
    exceeds [dx1] followed by [dx2] by [y * kept * x * dx1 * dx2 * den * (den - kept)].
    The third term is the second receipt: the residual output
    [y * x * den], cleared by [fee_den] of the first submission. *)
Theorem retained_split_gap :
  forall x y dx1 dx2 den kept,
  y * kept * (dx1 + dx2) * fee_den x dx1 den kept * retained_den2 x dx1 dx2 den kept
  - y * kept * dx1 * fee_den x (dx1 + dx2) den kept * retained_den2 x dx1 dx2 den kept
  - y * x * den * kept * dx2 * fee_den x (dx1 + dx2) den kept
  = y * kept * x * dx1 * dx2 * den * (den - kept).
Proof.
  intros x y dx1 dx2 den kept.
  unfold fee_den, retained_den2. ring.
Qed.

Theorem retained_split_gap_pos :
  forall x y dx1 dx2 den kept,
  0 < x -> 0 < y -> 0 < dx1 -> 0 < dx2 ->
  0 < den -> 0 < kept -> kept < den ->
  0 < y * kept * x * dx1 * dx2 * den * (den - kept).
Proof.
  intros x y dx1 dx2 den kept Hx Hy Hdx1 Hdx2 Hden Hkept Hfee.
  assert (Hspan : 0 < den - kept) by lia.
  repeat apply Z.mul_pos_pos; lia.
Qed.

Theorem retained_split_pays_less :
  forall x y dx1 dx2 den kept,
  0 < x -> 0 < y -> 0 < dx1 -> 0 < dx2 ->
  0 < den -> 0 < kept -> kept < den ->
  y * kept * dx1 * fee_den x (dx1 + dx2) den kept * retained_den2 x dx1 dx2 den kept
  + y * x * den * kept * dx2 * fee_den x (dx1 + dx2) den kept
  < y * kept * (dx1 + dx2) * fee_den x dx1 den kept * retained_den2 x dx1 dx2 den kept.
Proof.
  intros x y dx1 dx2 den kept Hx Hy Hdx1 Hdx2 Hden Hkept Hfee.
  assert (E := retained_split_gap x y dx1 dx2 den kept).
  assert (Hpos := retained_split_gap_pos x y dx1 dx2 den kept
                    Hx Hy Hdx1 Hdx2 Hden Hkept Hfee).
  lia.
Qed.

Theorem retained_split_no_gap_without_fee :
  forall x y dx1 dx2 den,
  y * den * (dx1 + dx2) * fee_den x dx1 den den * retained_den2 x dx1 dx2 den den
  - y * den * dx1 * fee_den x (dx1 + dx2) den den * retained_den2 x dx1 dx2 den den
  - y * x * den * den * dx2 * fee_den x (dx1 + dx2) den den
  = 0.
Proof.
  intros x y dx1 dx2 den.
  rewrite (retained_split_gap x y dx1 dx2 den den). ring.
Qed.

Theorem retained_split_no_gap_on_zero_piece :
  forall x y dx den kept,
  y * kept * (dx + 0) * fee_den x dx den kept * retained_den2 x dx 0 den kept
  - y * kept * dx * fee_den x (dx + 0) den kept * retained_den2 x dx 0 den kept
  - y * x * den * kept * 0 * fee_den x (dx + 0) den kept
  = 0.
Proof.
  intros x y dx den kept.
  rewrite (retained_split_gap x y dx 0 den kept). ring.
Qed.

(** The cleared numerator treats the two pieces alike. The sequential
    denominators do not: submitting 100 then 50 is not the same
    denominator product as submitting 50 then 100, at reserves 1000,
    denominator 1000, and kept 997. *)
Theorem retained_order_denominators_differ :
  fee_den 1000 100 1000 997 * retained_den2 1000 100 50 1000 997
  <> fee_den 1000 50 1000 997 * retained_den2 1000 50 100 1000 997.
Proof. unfold fee_den, retained_den2. lia. Qed.
