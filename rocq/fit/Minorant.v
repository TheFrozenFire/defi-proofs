From Stdlib Require Import ZArith.
From Stdlib Require Import Lia.
From Stdlib Require Import List.
From RocqProofs Require Import ZCancel.
From DeFiProofs Require Import fit.Piecewise.

Open Scope Z_scope.

Set Default Proof Using "Type".

(** * Concave Minorants

    An increasing concave curve through the origin has a nonincreasing
    average slope, so its terminal output is bounded by every sample's
    average. The samples themselves are the pointwise greatest minorant
    when their slopes already fall. When a slope rises, no single
    increasing concave minorant dominates the others: the capacity ray
    and the left-to-right extension cap are both minorants, and each
    beats the other at a different knot. *)

(** ** Averages fall along a concave chain from the origin *)

Lemma origin_drop_first :
  forall x y x2 y2 rest,
  chain_ok ((0, 0) :: (x, y) :: (x2, y2) :: rest) ->
  chain_ok ((0, 0) :: (x2, y2) :: rest).
Proof.
  intros x y x2 y2 rest Hok.
  assert (Hparts := chain_cons3_tail 0 0 x y x2 y2 rest Hok).
  destruct Hparts as [Hx [Hx12 [Hy [Hy2 [Hslope Htail]]]]].
  assert (Hslope_x : (y2 - y) * x <= y * (x2 - x)).
  { assert (Ex : (y2 - y) * (x - 0) = (y2 - y) * x) by ring.
    assert (Ey : (y - 0) * (x2 - x) = y * (x2 - x)) by ring.
    rewrite <- Ex, <- Ey. exact Hslope. }
  assert (Havg : y2 * x <= y * x2).
  { apply Z.le_0_sub.
    assert (Eavg : y * x2 - y2 * x = y * (x2 - x) - (y2 - y) * x) by ring.
    rewrite Eavg. apply Z.le_0_sub in Hslope_x. exact Hslope_x. }
  destruct rest as [| [x3 y3] rest'].
  - simpl. split.
    + clear Hslope Hslope_x Havg. lia.
    + clear Hslope Hslope_x Havg. lia.
  - assert (Hnext := chain_cons3_tail x y x2 y2 x3 y3 rest' Htail).
    destruct Hnext as [Hx23 [Hx3 [Hy23 [Hy3 [Hslope2 Hsuffix]]]]].
    assert (Hdx : 0 < x2 - x). { clear Hslope Hslope_x Havg Hslope2. lia. }
    assert (Hdx3 : 0 < x3 - x2). { clear Hslope Hslope_x Havg Hslope2. lia. }
    assert (Hx2pos : 0 < x2). { clear Hslope Hslope_x Havg Hslope2. lia. }
    assert (Hpiece : (y2 - y) * x2 <= y2 * (x2 - x)).
    { apply Z.le_0_sub.
      assert (Epiece : y2 * (x2 - x) - (y2 - y) * x2 = y * x2 - y2 * x)
        by ring.
      rewrite Epiece. apply Z.le_0_sub in Havg. exact Havg. }
    assert (Hnew : (y3 - y2) * x2 <= y2 * (x3 - x2)).
    { apply ratio_ge_trans with (c := y2 - y) (d := x2 - x).
      - exact Hx2pos.
      - exact Hdx.
      - exact Hdx3.
      - exact Hpiece.
      - exact Hslope2. }
    simpl.
    split. { clear Hslope Hslope_x Havg Hslope2 Hpiece. lia. }
    split. { clear Hslope Hslope_x Havg Hslope2 Hpiece. lia. }
    split. { clear Hslope Hslope_x Havg Hslope2 Hpiece. lia. }
    split. { clear Hslope Hslope_x Havg Hslope2 Hpiece. lia. }
    split.
    { assert (Ex : (y3 - y2) * (x2 - 0) = (y3 - y2) * x2) by ring.
      assert (Ey : (y2 - 0) * (x3 - x2) = y2 * (x3 - x2)) by ring.
      rewrite Ex, Ey. exact Hnew. }
    exact Hsuffix.
Qed.

Lemma avgs_fall :
  forall k x y xn yn,
  chain_ok ((0, 0) :: (x, y) :: k) ->
  last_xy ((x, y) :: k) = Some (xn, yn) ->
  yn * x <= y * xn /\ (forall u v, In (u, v) k -> yn * u <= v * xn).
Proof.
  induction k as [| [x2 y2] rest IH]; intros x y xn yn Hok Hlast.
  - rewrite last_one in Hlast.
    injection Hlast as Hxn Hyn.
    subst xn yn.
    split.
    + apply Z.le_refl.
    + intros u v Hin. simpl in Hin. contradiction.
  - rewrite last_cons in Hlast.
    assert (Hparts := chain_cons3_tail 0 0 x y x2 y2 rest Hok).
    destruct Hparts as [Hx [Hx12 [Hy [Hy2 [Hslope Htail]]]]].
    assert (Hslope_x : (y2 - y) * x <= y * (x2 - x)).
    { assert (Ex : (y2 - y) * (x - 0) = (y2 - y) * x) by ring.
      assert (Ey : (y - 0) * (x2 - x) = y * (x2 - x)) by ring.
      rewrite <- Ex, <- Ey. exact Hslope. }
    assert (Havg : y2 * x <= y * x2).
    { apply Z.le_0_sub.
      assert (Eavg : y * x2 - y2 * x = y * (x2 - x) - (y2 - y) * x) by ring.
      rewrite Eavg. apply Z.le_0_sub in Hslope_x. exact Hslope_x. }
    assert (Htailok : chain_ok ((0, 0) :: (x2, y2) :: rest)).
    { apply origin_drop_first with (x := x) (y := y). exact Hok. }
    destruct (IH x2 y2 xn yn Htailok Hlast) as [Hend Hlater].
    assert (Hx2pos : 0 < x2). { clear Hslope Hslope_x Havg Hend. lia. }
    assert (Hxn : 0 <= xn).
    { assert (Hx2n : x2 <= xn).
      { apply last_x_ge with (k := rest) (y := y2) (yn := yn).
        - apply chain_ok_suffix with (x0 := 0) (y0 := 0). exact Htailok.
        - exact Hlast. }
      clear Hslope Hslope_x Havg Hend. lia. }
    assert (Hp1 : yn * x2 * x <= y2 * xn * x).
    { apply Z.mul_le_mono_nonneg_r.
      - apply Z.lt_le_incl. exact Hx.
      - exact Hend. }
    assert (Hp2 : y2 * x * xn <= y * x2 * xn).
    { apply Z.mul_le_mono_nonneg_r.
      - exact Hxn.
      - exact Havg. }
    assert (Hlong : yn * x <= y * xn).
    { apply le_cancel_pos_r with (c := x2).
      - exact Hx2pos.
      - assert (E1 : yn * x * x2 = yn * x2 * x) by ring.
        assert (E2 : y2 * xn * x = y2 * x * xn) by ring.
        assert (E3 : y * xn * x2 = y * x2 * xn) by ring.
        rewrite E1, E3.
        apply Z.le_trans with (m := y2 * x * xn).
        + rewrite <- E2. exact Hp1.
        + exact Hp2. }
    split.
    + exact Hlong.
    + intros u v Hin.
      destruct Hin as [Heq | Hin].
      * apply pair_equal_spec in Heq.
        destruct Heq as [Hu Hv]. subst u v. exact Hend.
      * apply Hlater. exact Hin.
Qed.

Theorem terminal_under_knot :
  forall k x y xn yn u v,
  chain_ok ((0, 0) :: (x, y) :: k) ->
  last_xy ((x, y) :: k) = Some (xn, yn) ->
  In (u, v) ((x, y) :: k) ->
  yn * u <= v * xn.
Proof.
  intros k x y xn yn u v Hok Hlast Hin.
  destruct (avgs_fall k x y xn yn Hok Hlast) as [Hfirst Hlater].
  destruct Hin as [Heq | Hin].
  - apply pair_equal_spec in Heq.
    destruct Heq as [Hu Hv]. subst u v. exact Hfirst.
  - apply Hlater. exact Hin.
Qed.

(** A minorant sits under the samples, so the same terminal bound holds
    against the sample averages. *)

Theorem minorant_terminal_le_sample :
  forall xn u v yn zu,
  0 <= xn ->
  zu <= v ->
  yn * u <= zu * xn ->
  yn * u <= v * xn.
Proof.
  intros xn u v yn zu Hxn Hcap Hbound.
  apply Z.le_trans with (m := zu * xn).
  - exact Hbound.
  - apply Z.mul_le_mono_nonneg_r.
    + exact Hxn.
    + exact Hcap.
Qed.

(** ** The extension cap *)

(** Sitting under the linear extension of the previous slope is the
    same inequality as the new slope falling. *)

Theorem slope_iff_under_extension :
  forall x0 y0 x1 y1 x2 y2,
  (y2 - y1) * (x1 - x0) <= (y1 - y0) * (x2 - x1)
    <-> y2 * (x1 - x0)
        <= y1 * (x1 - x0) + (y1 - y0) * (x2 - x1).
Proof.
  intros x0 y0 x1 y1 x2 y2.
  assert (E :
    y1 * (x1 - x0) + (y1 - y0) * (x2 - x1) - y2 * (x1 - x0)
    = (y1 - y0) * (x2 - x1) - (y2 - y1) * (x1 - x0)) by ring.
  split.
  - intros Hslope.
    apply Z.le_0_sub. rewrite E.
    apply Z.le_0_sub in Hslope. exact Hslope.
  - intros Hext.
    apply Z.le_0_sub. rewrite <- E.
    apply Z.le_0_sub in Hext. exact Hext.
Qed.

(** ** A witness with no greatest minorant

    Samples [(0,0), (1,15), (2,18), (3,21), (4,60)]. The slope rises
    on the last piece. The capacity ray of slope 7 and the left-greedy
    cap are both increasing concave minorants, and neither dominates
    the other. *)

Theorem sample_slopes_rise :
  ~ chain_ok ((0, 0) :: (1, 15) :: (2, 18) :: (3, 21) :: (4, 60) :: nil).
Proof.
  intro Hok.
  simpl in Hok.
  destruct Hok as [_ [_ [_ [_ [_ Htail]]]]].
  destruct Htail as [_ [_ [_ [_ [_ Htail2]]]]].
  destruct Htail2 as [_ [_ [_ [_ [Hbad _]]]]].
  lia.
Qed.

Theorem ray_is_concave :
  chain_ok ((0, 0) :: (1, 7) :: (2, 14) :: (3, 21) :: (4, 28) :: nil).
Proof.
  simpl. repeat split; lia.
Qed.

Theorem greedy_is_concave :
  chain_ok ((0, 0) :: (1, 15) :: (2, 18) :: (3, 21) :: (4, 24) :: nil).
Proof.
  simpl. repeat split; lia.
Qed.

Theorem ray_under_samples :
  7 <= 15 /\ 14 <= 18 /\ 21 <= 21 /\ 28 <= 60.
Proof.
  lia.
Qed.

Theorem greedy_under_samples :
  15 <= 15 /\ 18 <= 18 /\ 21 <= 21 /\ 24 <= 60.
Proof.
  lia.
Qed.

Theorem ray_and_greedy_incomparable :
  7 < 15 /\ 24 < 28.
Proof.
  lia.
Qed.

Lemma rises_to_nine :
  forall a b c d,
  b - a <= 3 ->
  c - b <= b - a ->
  d - c <= c - b ->
  d <= a + 9.
Proof.
  intros a b c d Hgap Hbc Hcd. lia.
Qed.

(** Any increasing concave minorant that keeps the first sample at 15
    has terminal output at most 24, which is the greedy cap. *)

Theorem efficiency_prefix_caps_terminal :
  forall w1 w2 w3 w4,
  w1 = 15 ->
  w2 <= 18 ->
  (w3 - w2) * (2 - 1) <= (w2 - w1) * (3 - 2) ->
  (w4 - w3) * (3 - 2) <= (w3 - w2) * (4 - 3) ->
  w4 <= 24.
Proof.
  intros w1 w2 w3 w4 Hw1 Hw2 Hs2 Hs3.
  subst w1.
  assert (Hr1 : w2 - 15 <= 3). { clear Hs2 Hs3. lia. }
  assert (Hr2 : w3 - w2 <= w2 - 15).
  { apply le_cancel_pos_r with (c := 1).
    - apply Z.lt_0_1.
    - assert (E1 : (w3 - w2) * (2 - 1) = (w3 - w2) * 1) by ring.
      assert (E2 : (w2 - 15) * (3 - 2) = (w2 - 15) * 1) by ring.
      rewrite <- E1, <- E2. exact Hs2. }
  assert (Hr3 : w4 - w3 <= w3 - w2).
  { apply le_cancel_pos_r with (c := 1).
    - apply Z.lt_0_1.
    - assert (E1 : (w4 - w3) * (3 - 2) = (w4 - w3) * 1) by ring.
      assert (E2 : (w3 - w2) * (4 - 3) = (w3 - w2) * 1) by ring.
      rewrite <- E1, <- E2. exact Hs3. }
  clear Hs2 Hs3.
  assert (Hw4 : w4 <= 15 + 9).
  { apply (rises_to_nine 15 w2 w3 w4 Hr1 Hr2 Hr3). }
  lia.
Qed.

(** Nothing that stays under the samples and keeps falling slopes can
    sit above both the ray and the greedy cap. The ray wins at the
    terminal knot and the greedy cap wins at the first sample. *)

Theorem no_pointwise_greatest_minorant :
  forall w1 w2 w3 w4,
  w1 <= 15 -> w2 <= 18 -> w3 <= 21 -> w4 <= 60 ->
  (w2 - w1) * (1 - 0) <= (w1 - 0) * (2 - 1) ->
  (w3 - w2) * (2 - 1) <= (w2 - w1) * (3 - 2) ->
  (w4 - w3) * (3 - 2) <= (w3 - w2) * (4 - 3) ->
  15 <= w1 ->
  28 <= w4 ->
  False.
Proof.
  intros w1 w2 w3 w4 Hc1 Hc2 Hc3 Hc4 Hs1 Hs2 Hs3 Hlow Hhigh.
  assert (Hw1 : w1 = 15). { clear Hs1 Hs2 Hs3. lia. }
  assert (Hw4 : w4 <= 24).
  { apply efficiency_prefix_caps_terminal with (w1 := w1) (w2 := w2) (w3 := w3).
    - exact Hw1.
    - exact Hc2.
    - exact Hs2.
    - exact Hs3. }
  clear Hs1 Hs2 Hs3.
  lia.
Qed.

(** The binding sample is [(3, 21)]. Every concave chain from the
    origin is at most that average at the terminal knot, and the ray
    meets the bound. *)

Theorem binding_average_is_seven :
  forall x y,
  In (x, y)
    ((1, 15) :: (2, 18) :: (3, 21) :: (4, 60) :: nil) ->
  21 * x <= y * 3.
Proof.
  intros x y Hin.
  destruct Hin as [Heq | Hin].
  - apply pair_equal_spec in Heq. destruct Heq as [Hx Hy]. subst. lia.
  - destruct Hin as [Heq | Hin].
    + apply pair_equal_spec in Heq. destruct Heq as [Hx Hy]. subst. lia.
    + destruct Hin as [Heq | Hin].
      * apply pair_equal_spec in Heq. destruct Heq as [Hx Hy]. subst. lia.
      * destruct Hin as [Heq | Hin].
        -- apply pair_equal_spec in Heq. destruct Heq as [Hx Hy]. subst. lia.
        -- contradiction.
Qed.

Theorem ray_meets_capacity :
  28 * 3 = 21 * 4.
Proof.
  lia.
Qed.

Theorem greedy_below_capacity :
  24 * 3 < 21 * 4.
Proof.
  lia.
Qed.

(** The constant-slope ray is concave, and its height at each sample
    abscissa stays under that sample when the slope is a minimum
    average. *)

Theorem ray_piece_concave :
  forall s x1 x2,
  0 < x1 -> x1 < x2 -> 0 <= s ->
  chain_ok ((0, 0) :: (x1, s * x1) :: (x2, s * x2) :: nil).
Proof.
  intros s x1 x2 Hx1 Hx12 Hs.
  simpl.
  split. { exact Hx1. }
  split. { exact Hx12. }
  split. { clear Hx12. apply Z.mul_nonneg_nonneg; lia. }
  split. { apply Z.mul_le_mono_nonneg_l; lia. }
  split.
  - assert (E : (s * x2 - s * x1) * (x1 - 0) = (s * x1 - 0) * (x2 - x1))
      by ring.
    rewrite E. apply Z.le_refl.
  - split.
    + exact Hx12.
    + apply Z.mul_le_mono_nonneg_l.
      * exact Hs.
      * clear Hx1. lia.
Qed.
