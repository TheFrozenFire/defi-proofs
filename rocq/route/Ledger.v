From Stdlib Require Import ZArith.
From Stdlib Require Import Lia.
From DeFiProofs Require Import curve.ConstantProduct.

Open Scope Z_scope.

Set Default Proof Using "Type".

(** * Trading-Set Ledger

    One submission against a constant-product pool. [kept / den] is the
    share of the tender that enters the reserve. The receipt polynomial
    is [fee_num] / [fee_den]. The input reserve, scaled by [den], becomes
    [fee_den]. That is not the accrued-fee reserve update: there the whole
    tender is deposited and the input reserve becomes [x + dx].

    Two tenders in the same direction pay the receipt of their sum, in
    either order, and end on that one submission's reserves. Selling the
    receipt back returns less of the input when [kept < den]. Quoting
    each tender from the original reserves pays at least the one
    submission. On a three-coin product pool, the same two legs can end
    at different reserves when their order is swapped. *)

(** The scaled input reserve after one submission. *)
Definition trading_input (x dx den kept : Z) : Z :=
  fee_den x dx den kept.

Theorem trading_input_step :
  forall x dx1 dx2 den kept,
  trading_input x dx1 den kept + kept * dx2
  = trading_input x (dx1 + dx2) den kept.
Proof. intros. unfold trading_input, fee_den. ring. Qed.

(** The second receipt, cleared by the first submission's denominator,
    fills the gap between the first receipt and the one-shot receipt. *)
Theorem trading_set_combines :
  forall x y dx1 dx2 den kept,
  fee_num y (dx1 + dx2) kept * fee_den x dx1 den kept
  = fee_num y dx1 kept * fee_den x (dx1 + dx2) den kept
    + y * x * den * kept * dx2.
Proof. intros. unfold fee_num, fee_den. ring. Qed.

Theorem trading_set_either_order :
  forall x y dx1 dx2 den kept,
  fee_num y (dx1 + dx2) kept * fee_den x dx1 den kept
    = fee_num y dx1 kept * fee_den x (dx1 + dx2) den kept
      + y * x * den * kept * dx2 /\
  fee_num y (dx2 + dx1) kept * fee_den x dx2 den kept
    = fee_num y dx2 kept * fee_den x (dx2 + dx1) den kept
      + y * x * den * kept * dx1.
Proof.
  intros x y dx1 dx2 den kept. split; apply trading_set_combines.
Qed.

Theorem trading_set_sum_commutes :
  forall x y dx1 dx2 den kept,
  fee_num y (dx1 + dx2) kept = fee_num y (dx2 + dx1) kept /\
  fee_den x (dx1 + dx2) den kept = fee_den x (dx2 + dx1) den kept.
Proof. intros. unfold fee_num, fee_den. split; ring. Qed.

(** New scaled input times the cleared residual output equals the old
    scaled product times the new scaled input. The residual output
    numerator is [y * x * den], so the product is unchanged. *)
Theorem trading_set_on_level :
  forall x y dx den kept,
  fee_den x dx den kept * (y * fee_den x dx den kept - fee_num y dx kept)
  = (x * den) * y * fee_den x dx den kept.
Proof.
  intros x y dx den kept.
  rewrite fee_residual_output. ring.
Qed.

(** ** Round trip

    The receipt of the first submission, sold back through the updated
    pool, returns [round_trip_num / round_trip_den] of the original
    input. *)

Definition round_trip_num (x dx den kept : Z) : Z :=
  kept * kept * dx * (x * den + kept * dx).

Definition round_trip_den (x dx den kept : Z) : Z :=
  den * (x * den * den + kept * kept * dx).

Theorem trading_set_round_trip :
  forall x dx den kept,
  dx * round_trip_den x dx den kept - round_trip_num x dx den kept
  = dx * (den - kept) * (x * den * (den + kept) + kept * kept * dx).
Proof. intros. unfold round_trip_num, round_trip_den. ring. Qed.

Theorem trading_set_round_trip_exact :
  forall x dx den,
  dx * round_trip_den x dx den den - round_trip_num x dx den den = 0.
Proof.
  intros x dx den.
  rewrite (trading_set_round_trip x dx den den). ring.
Qed.

Theorem trading_set_round_trip_den_pos :
  forall x dx den kept,
  0 < x -> 0 <= dx -> 0 < den -> 0 <= kept ->
  0 < round_trip_den x dx den kept.
Proof.
  intros x dx den kept Hx Hdx Hden Hkept. unfold round_trip_den.
  assert (Hxx : 0 < x * den) by (apply Z.mul_pos_pos; lia).
  assert (Hcube : 0 < x * den * den) by (apply Z.mul_pos_pos; lia).
  assert (Hrest : 0 <= kept * kept * dx).
  { apply Z.mul_nonneg_nonneg; [apply Z.mul_nonneg_nonneg; lia | lia]. }
  assert (Hsum : 0 < x * den * den + kept * kept * dx) by lia.
  apply Z.mul_pos_pos; assumption.
Qed.

Theorem trading_set_round_trip_pos :
  forall x dx den kept,
  0 < x -> 0 < dx -> 0 < den -> 0 <= kept -> kept < den ->
  0 < dx * round_trip_den x dx den kept - round_trip_num x dx den kept.
Proof.
  intros x dx den kept Hx Hdx Hden Hkept Hfee.
  rewrite trading_set_round_trip.
  assert (Hspan : 0 < den - kept) by lia.
  assert (Hsk : 0 < x * den) by (apply Z.mul_pos_pos; lia).
  assert (Hboth : 0 < den + kept) by lia.
  assert (Hmain : 0 < x * den * (den + kept)) by (apply Z.mul_pos_pos; lia).
  assert (Hrest : 0 <= kept * kept * dx).
  { apply Z.mul_nonneg_nonneg; [apply Z.mul_nonneg_nonneg; lia | lia]. }
  assert (Hsum : 0 < x * den * (den + kept) + kept * kept * dx) by lia.
  repeat apply Z.mul_pos_pos; lia.
Qed.

(** ** Separate quotes

    [fee_num] and [fee_den] are the constant-product quote at scaled
    reserve [x * den]. Two quotes from that reserve sum to at least
    the quote of the combined tender. *)

Lemma fee_num_as_cp :
  forall y dx kept, fee_num y dx kept = cp_num y kept dx.
Proof. intros. unfold fee_num, cp_num. ring. Qed.

Lemma fee_den_as_cp :
  forall x dx den kept,
  fee_den x dx den kept = cp_den (x * den) kept dx.
Proof. intros. unfold fee_den, cp_den. ring. Qed.

Theorem separate_quotes_exceed_net :
  forall x y a b den kept,
  0 <= x * den -> 0 <= y -> 0 <= kept -> 0 <= a -> 0 <= b ->
  fee_num y (a + b) kept * (fee_den x a den kept * fee_den x b den kept)
  <= (fee_num y a kept * fee_den x b den kept
      + fee_num y b kept * fee_den x a den kept)
     * fee_den x (a + b) den kept.
Proof.
  intros x y a b den kept Hx Hy Hk Ha Hb.
  rewrite (fee_num_as_cp y (a + b) kept).
  rewrite (fee_num_as_cp y a kept).
  rewrite (fee_num_as_cp y b kept).
  rewrite (fee_den_as_cp x a den kept).
  rewrite (fee_den_as_cp x b den kept).
  rewrite (fee_den_as_cp x (a + b) den kept).
  apply cp_subadditive; assumption.
Qed.

(** ** Three coins

    Reserves start at 12. A fee-free leg spends 6 of the input reserve
    and keeps the product: the receipt is 4, and that output reserve
    falls to 8. The input reserve is then 18. The other output, spent
    second, returns 3 and falls to 9. Swapping the outputs swaps 8 and
    9. *)

Theorem three_coin_orders_differ :
  4 * (12 + 6) = 12 * 6 /\
  3 * ((12 + 6) + 6) = 12 * 6 /\
  (12 + 6) = 18 /\
  (12 - 4) = 8 /\
  (12 - 3) = 9 /\
  8 <> 9.
Proof. repeat split; lia. Qed.
