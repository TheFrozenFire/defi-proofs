From Stdlib Require Import ZArith.
From Stdlib Require Import Lia.
From DeFiProofs Require Import curve.ConstantProduct.
From DeFiProofs Require Import route.Split.

Open Scope Z_scope.

Set Default Proof Using "Type".

(** * Across a Tick Boundary

    Inside one tick the quote is constant product. At a boundary of
    width [W], the ending marginal of the first tick is

      [y0 * k0 * x0 / (x0 + k0 * W)^2],

    and the next tick opens at spot [y1 * k1 / x1]. When the opening
    spot is no steeper, input spent on the next tick pays no more than
    the first tick's ending tangent. If the next spot is steeper, that
    bound is false. *)

Theorem kink_second_tick_under_tangent :
  forall x0 y0 k0 W x1 y1 k1 e,
  0 <= x0 -> 0 <= y0 -> 0 <= k0 -> 0 <= W ->
  0 < x1 -> 0 <= y1 -> 0 <= k1 -> 0 <= e ->
  y1 * k1 * (cp_den x0 k0 W * cp_den x0 k0 W)
    <= (y0 * k0 * x0) * x1 ->
  cp_num y1 k1 e * (cp_den x0 k0 W * cp_den x0 k0 W)
    <= (y0 * k0 * x0) * e * cp_den x1 k1 e.
Proof.
  intros x0 y0 k0 W x1 y1 k1 e Hx0 Hy0 Hk0 HW Hx1 Hy1 Hk1 He Hkink.
  set (M := cp_den x0 k0 W * cp_den x0 k0 W) in *.
  assert (HM : 0 <= M).
  { unfold M. apply Z.mul_nonneg_nonneg; unfold cp_den.
    - assert (HkW : 0 <= k0 * W) by (apply Z.mul_nonneg_nonneg; lia). lia.
    - assert (HkW : 0 <= k0 * W) by (apply Z.mul_nonneg_nonneg; lia). lia. }
  assert (Hspot : cp_num y1 k1 e * x1 <= y1 * k1 * e * cp_den x1 k1 e).
  { apply cp_spot_upper; lia. }
  assert (HspotM :
    cp_num y1 k1 e * x1 * M <= y1 * k1 * e * cp_den x1 k1 e * M).
  { apply Z.mul_le_mono_nonneg_r; [exact HM | exact Hspot]. }
  assert (Ekink :
    y1 * k1 * M * (e * cp_den x1 k1 e)
    <= (y0 * k0 * x0) * x1 * (e * cp_den x1 k1 e)).
  { apply Z.mul_le_mono_nonneg_r.
    - apply Z.mul_nonneg_nonneg.
      + exact He.
      + unfold cp_den.
        assert (Hke : 0 <= k1 * e) by (apply Z.mul_nonneg_nonneg; lia).
        lia.
    - exact Hkink. }
  assert (Eassoc :
    y1 * k1 * e * cp_den x1 k1 e * M
    = y1 * k1 * M * (e * cp_den x1 k1 e) /\
    cp_num y1 k1 e * x1 * M
    = cp_num y1 k1 e * M * x1 /\
    (y0 * k0 * x0) * x1 * (e * cp_den x1 k1 e)
    = (y0 * k0 * x0) * e * cp_den x1 k1 e * x1) by (repeat split; ring).
  destruct Eassoc as [E1 [E2 E3]].
  assert (Hchain :
    cp_num y1 k1 e * M * x1
    <= (y0 * k0 * x0) * e * cp_den x1 k1 e * x1) by lia.
  apply le_cancel_pos_r with (c := x1).
  - exact Hx1.
  - exact Hchain.
Qed.

(** A steeper next tick pays more than the ending tangent. The bound
    above uses the falling-slope hypothesis for this reason. *)
Theorem kink_bound_fails_when_slope_rises :
  exists x0 y0 k0 W x1 y1 k1 e,
  0 < x0 /\ 0 < y0 /\ 0 < k0 /\ 0 < W /\
  0 < x1 /\ 0 < y1 /\ 0 < k1 /\ 0 < e /\
  (y0 * k0 * x0) * x1 < y1 * k1 * (cp_den x0 k0 W * cp_den x0 k0 W) /\
  (y0 * k0 * x0) * e * cp_den x1 k1 e
    < cp_num y1 k1 e * (cp_den x0 k0 W * cp_den x0 k0 W).
Proof.
  exists 10, 10, 1, 10, 1, 10, 1, 1.
  unfold cp_num, cp_den. repeat split; lia.
Qed.
