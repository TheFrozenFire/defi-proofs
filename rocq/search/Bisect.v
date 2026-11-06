From Stdlib Require Import ZArith.
From Stdlib Require Import Lia.
From DeFiProofs Require Import curve.ConstantProduct.

Open Scope Z_scope.

Set Default Proof Using "Type".

(** * Bisect on the Basket

    The mint is read backward. A basket count [Q] asks each output
    for [Q] times its weight, and the required input [I(Q)] is what
    the pools need in order to deliver that. When [I] is strictly
    increasing, the feasible counts are exactly [0 .. Q*], where [Q*]
    is the last count whose required input still fits the budget.
    One bisection step keeps that bracket and shortens it. Two
    independent budgets bind at the minimum of their thresholds. *)

(** ** One budget *)

Lemma strict_mono_le :
  forall (I : Z -> Z) (a b : Z),
  (forall u v, 0 <= u -> u < v -> I u < I v) ->
  0 <= a -> a <= b ->
  I a <= I b.
Proof.
  intros I a b Hmono Ha Hab.
  destruct (Z.eq_dec a b) as [Eab | Hneq].
  - subst. lia.
  - assert (Hlt : a < b) by lia.
    assert (HIl : I a < I b) by (apply Hmono; assumption).
    lia.
Qed.

(** A strictly increasing cost that starts feasible and ends past the
    budget has a last feasible count. *)
Theorem threshold_exists :
  forall (I : Z -> Z) (B hi : Z),
  (forall a b, 0 <= a -> a < b -> I a < I b) ->
  0 <= hi ->
  I 0 <= B ->
  B < I hi ->
  exists Q, 0 <= Q /\ Q < hi /\ I Q <= B /\ B < I (Q + 1).
Proof.
  intros I B hi Hmono Hhi Hzero Habove.
  remember (Z.to_nat hi) as n eqn:Hn.
  revert hi Hn Hhi Hzero Habove.
  induction n as [| n IH]; intros hi Hn Hhi Hzero Habove.
  - assert (Ehi : hi = 0).
    { apply (f_equal Z.of_nat) in Hn.
      rewrite Z2Nat.id in Hn by exact Hhi.
      simpl in Hn. symmetry. exact Hn. }
    subst hi. lia.
  - assert (Hpred_nn : 0 <= hi - 1) by lia.
    assert (Hnpred : n = Z.to_nat (hi - 1)).
    { assert (Eid : Z.of_nat (Z.to_nat hi) = hi) by (apply Z2Nat.id; exact Hhi).
      rewrite <- Hn in Eid.
      assert (Epred : hi - 1 = Z.of_nat n).
      { rewrite <- Eid. rewrite Nat2Z.inj_succ. lia. }
      rewrite Epred. symmetry. apply Nat2Z.id. }
    destruct (Z.lt_ge_cases B (I (hi - 1))) as [Hlt | Hge].
    + destruct (IH (hi - 1) Hnpred Hpred_nn Hzero Hlt)
        as [Q [HQ [HQhi [Hfeas HaboveQ]]]].
      exists Q. repeat split; try assumption. lia.
    + exists (hi - 1). split. { lia. } split. { lia. } split.
      * exact Hge.
      * assert (Esucc : (hi - 1) + 1 = hi) by ring. rewrite Esucc. exact Habove.
Qed.

Theorem threshold_unique :
  forall (I : Z -> Z) (B Q1 Q2 : Z),
  (forall a b, 0 <= a -> a < b -> I a < I b) ->
  0 <= Q1 -> 0 <= Q2 ->
  I Q1 <= B -> B < I (Q1 + 1) ->
  I Q2 <= B -> B < I (Q2 + 1) ->
  Q1 = Q2.
Proof.
  intros I B Q1 Q2 Hmono HQ1 HQ2 Hfeas1 Habove1 Hfeas2 Habove2.
  destruct (Z.lt_trichotomy Q1 Q2) as [Hlt | [Heq | Hgt]].
  - exfalso.
    assert (Hstep : Q1 + 1 <= Q2) by lia.
    assert (Hle : I (Q1 + 1) <= I Q2).
    { apply strict_mono_le. exact Hmono. lia. exact Hstep. }
    lia.
  - exact Heq.
  - exfalso.
    assert (Hstep : Q2 + 1 <= Q1) by lia.
    assert (Hle : I (Q2 + 1) <= I Q1).
    { apply strict_mono_le. exact Hmono. lia. exact Hstep. }
    lia.
Qed.

(** The bracket [lo, lo+1] has already found [Q*]. Every larger count
    costs more than the budget. *)
Theorem bisection_terminal :
  forall (I : Z -> Z) (B lo Q : Z),
  (forall a b, 0 <= a -> a < b -> I a < I b) ->
  0 <= lo -> 0 <= Q ->
  I lo <= B -> B < I (lo + 1) ->
  I Q <= B ->
  Q <= lo.
Proof.
  intros I B lo Q Hmono Hlo HQ Hfeas Habove HQfeas.
  destruct (Z.lt_ge_cases Q (lo + 1)) as [Hlt | Hge].
  - lia.
  - exfalso.
    assert (Hle : I (lo + 1) <= I Q).
    { apply strict_mono_le. exact Hmono. lia. exact Hge. }
    lia.
Qed.

Lemma mid_strict_between :
  forall lo hi, lo + 2 <= hi ->
  lo < (lo + hi) / 2 /\ (lo + hi) / 2 < hi.
Proof.
  intros lo hi Hgap.
  set (d := hi - lo).
  assert (Hd : 2 <= d) by lia.
  assert (Emid : (lo + hi) / 2 = lo + d / 2).
  { unfold d.
    assert (Esum : lo + hi = lo * 2 + (hi - lo)) by ring.
    rewrite Esum. apply Z.div_add_l. lia. }
  assert (Hhalf : 1 <= d / 2).
  { apply Z.div_le_lower_bound. lia. lia. }
  assert (Hshort : d / 2 < d).
  { apply Z.div_lt_upper_bound. lia. lia. }
  rewrite Emid. lia.
Qed.

(** One step. The midpoint stays strictly inside the bracket, and
    exactly one side remains a feasible/infeasible pair. The new
    width is strictly smaller, so the search ends. *)
Theorem bisection_shrinks_the_bracket :
  forall (I : Z -> Z) (B lo hi : Z),
  0 <= lo -> lo + 2 <= hi ->
  I lo <= B -> B < I hi ->
  exists lo' hi',
    lo <= lo' /\ hi' <= hi /\ lo' < hi' /\
    hi' - lo' < hi - lo /\
    I lo' <= B /\ B < I hi'.
Proof.
  intros I B lo hi Hlo Hgap Hfeas Hinfeas.
  set (mid := (lo + hi) / 2).
  assert (Hbet : lo < mid /\ mid < hi) by (apply mid_strict_between; exact Hgap).
  destruct (Z.lt_ge_cases B (I mid)) as [Hmid_hi | Hmid_lo].
  - exists lo, mid. repeat split; lia.
  - exists mid, hi. repeat split; lia.
Qed.

(** ** Backward from the output

    The input that buys a target output [q] from a constant-product
    pool is [x * q / (k * (y - q))]. A larger target costs more input.
    Cleared, the comparison never divides. A basket of weight [r]
    asks for output [Q * r], so the same fact is monotone in [Q]. *)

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

Theorem basket_backward_monotone :
  forall x y k r Q1 Q2,
  0 <= x -> 0 <= y -> 0 <= k -> 0 <= r ->
  0 <= Q1 -> Q1 <= Q2 -> Q2 * r <= y ->
  x * (Q1 * r) * (k * (y - Q2 * r))
  <= x * (Q2 * r) * (k * (y - Q1 * r)).
Proof.
  intros x y k r Q1 Q2 Hx Hy Hk Hr HQ1 Hle Hcap.
  apply cp_backward_monotone.
  - exact Hx.
  - exact Hy.
  - exact Hk.
  - apply Z.mul_nonneg_nonneg; lia.
  - apply Z.mul_le_mono_nonneg_r; lia.
  - exact Hcap.
Qed.

(** ** Two budgets *)

(** Each budget has its own last feasible count. The counts that fit
    both budgets stop at the smaller of those two. *)
Theorem joint_threshold_is_min :
  forall (I1 I2 : Z -> Z) (B1 B2 Q1 Q2 : Z),
  (forall a b, 0 <= a -> a < b -> I1 a < I1 b) ->
  (forall a b, 0 <= a -> a < b -> I2 a < I2 b) ->
  0 <= Q1 -> 0 <= Q2 ->
  I1 Q1 <= B1 -> B1 < I1 (Q1 + 1) ->
  I2 Q2 <= B2 -> B2 < I2 (Q2 + 1) ->
  let Q := Z.min Q1 Q2 in
  0 <= Q /\
  I1 Q <= B1 /\ I2 Q <= B2 /\
  (B1 < I1 (Q + 1) \/ B2 < I2 (Q + 1)).
Proof.
  intros I1 I2 B1 B2 Q1 Q2 Hmono1 Hmono2 HQ1 HQ2
         Hfeas1 Habove1 Hfeas2 Habove2 Q.
  destruct (Z.min_dec Q1 Q2) as [Emin | Emin].
  - assert (HQ : Q1 <= Q2).
    { destruct (Z.le_gt_cases Q1 Q2) as [Hle | Hgt].
      - exact Hle.
      - assert (Ealt : Z.min Q1 Q2 = Q2) by (apply Z.min_r; lia).
        rewrite Ealt in Emin. lia. }
    unfold Q. rewrite Emin.
    split. { lia. }
    split. { exact Hfeas1. }
    split.
    + apply Z.le_trans with (m := I2 Q2).
      * apply strict_mono_le. exact Hmono2. lia. exact HQ.
      * exact Hfeas2.
    + left. exact Habove1.
  - assert (HQ : Q2 <= Q1).
    { destruct (Z.le_gt_cases Q2 Q1) as [Hle | Hgt].
      - exact Hle.
      - assert (Ealt : Z.min Q1 Q2 = Q1) by (apply Z.min_l; lia).
        rewrite Ealt in Emin. lia. }
    unfold Q. rewrite Emin.
    split. { lia. }
    split.
    + apply Z.le_trans with (m := I1 Q1).
      * apply strict_mono_le. exact Hmono1. lia. exact HQ.
      * exact Hfeas1.
    + split.
      * exact Hfeas2.
      * right. exact Habove2.
Qed.
