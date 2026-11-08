From Stdlib Require Import ZArith.
From Stdlib Require Import Lia.
From Stdlib Require Import List.
From DeFiProofs Require Import fit.Piecewise.

Open Scope Z_scope.

Set Default Proof Using "Type".

(** * Slope Merge

    The conduit of two increasing concave curves is the merge of their
    marginal slopes, steepest first. That split dominates every other
    division of the same input, and the merged curve stays increasing
    and concave. The pointwise maximum of the two curves need not be
    concave: an upward kink appears where the lower curve is still
    rising after the upper one has gone flat. *)

Definition cap_out (slope width amount : Z) : Z :=
  slope * Z.min amount width.

Definition greedy_pair (sF a sG b x : Z) : Z :=
  sF * Z.min x a + sG * Z.min (Z.max (x - a) 0) b.

(** Growing the input of one cap by [d] raises its output by at most
    [slope * d]. *)

Lemma min_window_grows :
  forall z d b,
  0 <= d ->
  Z.min (z + d) b - Z.min z b <= d.
Proof.
  intros z d b Hd.
  destruct (Z.min_dec (z + d) b) as [Hhi | Hhi];
  destruct (Z.min_dec z b) as [Hlo | Hlo];
  rewrite Hhi, Hlo; lia.
Qed.

Theorem cap_increment_bounded :
  forall slope width z d,
  0 <= slope -> 0 <= d ->
  cap_out slope width (z + d) - cap_out slope width z <= slope * d.
Proof.
  intros slope width z d Hslope Hd.
  unfold cap_out.
  assert (Hwin : Z.min (z + d) width - Z.min z width <= d).
  { apply min_window_grows. exact Hd. }
  assert (E :
    slope * Z.min (z + d) width - slope * Z.min z width
    = slope * (Z.min (z + d) width - Z.min z width)) by ring.
  rewrite E.
  apply Z.mul_le_mono_nonneg_l.
  - exact Hslope.
  - exact Hwin.
Qed.

Lemma exchange_gain :
  forall sF sG u v t,
  sF * (u + t) + sG * (v - t) - (sF * u + sG * v) = (sF - sG) * t.
Proof.
  intros. ring.
Qed.

(** With the steeper slope consumed first, every split of the input
    pays at most the greedy merge. *)

Theorem greedy_dominates_split :
  forall sF a sG b x u v,
  0 <= sG -> sG <= sF ->
  0 <= a -> 0 <= b ->
  0 <= x ->
  0 <= u -> 0 <= v ->
  u + v <= x ->
  cap_out sF a u + cap_out sG b v <= greedy_pair sF a sG b x.
Proof.
  intros sF a sG b x u v HsG Hs HsA HsB Hx Hu Hv Hsum.
  unfold cap_out, greedy_pair.
  set (uF := Z.min u a).
  set (uG := Z.min v b).
  destruct (Z.le_gt_cases x a) as [Hxa | Hax].
  - assert (Esteep : Z.min x a = x). { apply Z.min_l. exact Hxa. }
    assert (Esh : Z.max (x - a) 0 = 0).
    { apply Z.max_r. clear HsG Hs. lia. }
    assert (Esh0 : Z.min (Z.max (x - a) 0) b = 0).
    { rewrite Esh. apply Z.min_l. exact HsB. }
    rewrite Esteep, Esh0.
    assert (Ez : sF * x + sG * 0 = sF * x) by ring.
    rewrite Ez.
    assert (HuF : uF <= u). { unfold uF. apply Z.le_min_l. }
    assert (HuG : uG <= v). { unfold uG. apply Z.le_min_l. }
    assert (HuG0 : 0 <= uG).
    { unfold uG. apply Z.min_glb; assumption. }
    assert (Hadd : uF + uG <= x).
    { apply Z.le_trans with (m := u + v).
      - apply Z.add_le_mono; assumption.
      - exact Hsum. }
    assert (Hsg : sG * uG <= sF * uG).
    { apply Z.mul_le_mono_nonneg_r; assumption. }
    assert (Hf : sF * (uF + uG) <= sF * x).
    { apply Z.mul_le_mono_nonneg_l.
      - apply Z.le_trans with (m := sG); assumption.
      - exact Hadd. }
    assert (Esum : sF * uF + sF * uG = sF * (uF + uG)) by ring.
    apply Z.le_trans with (m := sF * uF + sF * uG).
    + apply Z.add_le_mono_l. exact Hsg.
    + rewrite Esum. exact Hf.
  - assert (Esteep : Z.min x a = a). { apply Z.min_r. clear HsG Hs. lia. }
    assert (Emax : Z.max (x - a) 0 = x - a).
    { apply Z.max_l. clear HsG Hs. lia. }
    set (shallow := Z.min (x - a) b).
    rewrite Esteep, Emax.
    assert (Hslack : uG - shallow <= a - uF).
    { assert (HuF_le : uF <= a). { unfold uF. apply Z.le_min_r. }
      assert (HuG_le : uG <= b). { unfold uG. apply Z.le_min_r. }
      assert (HuF_u : uF <= u). { unfold uF. apply Z.le_min_l. }
      assert (HuG_v : uG <= v). { unfold uG. apply Z.le_min_l. }
      assert (Hboth : uF + uG <= x).
      { apply Z.le_trans with (m := u + v).
        - apply Z.add_le_mono; assumption.
        - exact Hsum. }
      unfold shallow.
      destruct (Z.le_gt_cases (x - a) b) as [Hxb | Hbx].
      - rewrite (Z.min_l (x - a) b Hxb). clear HsG Hs. lia.
      - assert (Hble : b <= x - a). { clear HsG Hs. lia. }
        rewrite (Z.min_r (x - a) b Hble).
        clear HsG Hs. lia. }
    assert (HsF : 0 <= sF).
    { apply Z.le_trans with (m := sG); assumption. }
    assert (Hgap : 0 <= a - uF).
    { assert (HuFa : uF <= a). { unfold uF. apply Z.le_min_r. }
      clear HsG Hs. lia. }
    assert (Hdelta : sG * (uG - shallow) <= sF * (a - uF)).
    { destruct (Z.lt_trichotomy (uG - shallow) 0) as [Hneg | [Heq | Hpos]].
      - apply Z.le_trans with (m := 0).
        + apply Z.mul_nonneg_nonpos.
          * exact HsG.
          * clear Hs. lia.
        + apply Z.mul_nonneg_nonneg.
          * exact HsF.
          * exact Hgap.
      - rewrite Heq.
        assert (Ez0 : sG * 0 = 0) by ring.
        rewrite Ez0.
        apply Z.mul_nonneg_nonneg.
        + exact HsF.
        + exact Hgap.
      - apply Z.le_trans with (m := sF * (uG - shallow)).
        + apply Z.mul_le_mono_nonneg_r.
          * clear Hs. lia.
          * exact Hs.
        + apply Z.mul_le_mono_nonneg_l.
          * exact HsF.
          * exact Hslack. }
    assert (Ebal :
      sF * uF + sG * uG
      = sF * a + sG * shallow + sG * (uG - shallow) - sF * (a - uF))
      by ring.
    rewrite Ebal.
    apply Z.le_0_sub.
    assert (Ediff :
      (sF * a + sG * shallow)
      - (sF * a + sG * shallow + sG * (uG - shallow) - sF * (a - uF))
      = sF * (a - uF) - sG * (uG - shallow)) by ring.
    unfold shallow in *.
    rewrite Ediff.
    apply Z.le_0_sub in Hdelta. exact Hdelta.
Qed.

(** The greedy knots are an increasing concave chain when the first
    slope is the steeper one. *)

Theorem greedy_knots_concave :
  forall sF sG a b,
  0 <= sG -> sG <= sF -> 0 < a -> 0 < b ->
  chain_ok
    ((0, 0) :: (a, sF * a) :: (a + b, sF * a + sG * b) :: nil).
Proof.
  intros sF sG a b HsG Hs Ha Hb.
  assert (HsF : 0 <= sF).
  { apply Z.le_trans with (m := sG); assumption. }
  assert (Ha0 : 0 <= a). { apply Z.lt_le_incl. exact Ha. }
  assert (Hb0 : 0 <= b). { apply Z.lt_le_incl. exact Hb. }
  assert (Eb : 0 <= sG * b).
  { apply Z.mul_nonneg_nonneg.
    - exact HsG.
    - exact Hb0. }
  assert (Eya : 0 <= sF * a).
  { apply Z.mul_nonneg_nonneg.
    - exact HsF.
    - exact Ha0. }
  simpl.
  split. { exact Ha. }
  split. { clear HsG Hs HsF Ha0 Hb0 Eb Eya. lia. }
  split. { exact Eya. }
  split.
  { apply Z.le_0_sub.
    assert (Esum : sF * a + sG * b - sF * a = sG * b) by ring.
    rewrite Esum. exact Eb. }
  split.
  - assert (E :
      (sF * a + sG * b - sF * a) * (a - 0) = sG * a * b) by ring.
    assert (F : (sF * a - 0) * (a + b - a) = sF * a * b) by ring.
    rewrite E, F.
    apply Z.mul_le_mono_nonneg_r.
    + exact Hb0.
    + apply Z.mul_le_mono_nonneg_r.
      * exact Ha0.
      * exact Hs.
  - split.
    + clear HsG Hs HsF Ha0 Hb0 Eb Eya. lia.
    + apply Z.le_0_sub.
      assert (Esum : sF * a + sG * b - sF * a = sG * b) by ring.
      rewrite Esum. exact Eb.
Qed.

(** ** The pointwise maximum can kink upward *)

(** [F] is flat after input 1. [G] is the line of slope 4. Their
    pointwise maximum at inputs 0, 1, 2, 3 is 0, 10, 10, 12. *)

Theorem separate_curves_are_concave :
  chain_ok ((0, 0) :: (1, 10) :: (3, 10) :: nil) /\
  chain_ok ((0, 0) :: (1, 4) :: (2, 8) :: (3, 12) :: nil).
Proof.
  split; simpl; repeat split; lia.
Qed.

Theorem pointwise_max_values :
  Z.max 0 0 = 0 /\ Z.max 10 4 = 10 /\ Z.max 10 8 = 10 /\ Z.max 10 12 = 12.
Proof.
  repeat split; lia.
Qed.

Theorem pointwise_max_kinks_up :
  (10 - 10) * (2 - 1) <= (10 - 0) * (1 - 0) /\
  ~ ((12 - 10) * (2 - 1) <= (10 - 10) * (3 - 2)).
Proof.
  split.
  - lia.
  - intro Hbad. lia.
Qed.
