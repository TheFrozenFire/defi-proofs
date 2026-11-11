From Stdlib Require Import ZArith.
From Stdlib Require Import Lia.
From Stdlib Require Import List.
From RocqProofs Require Import ZCancel.
From DeFiProofs Require Import curve.ConstantProduct.

Open Scope Z_scope.

Set Default Proof Using "Type".

(** * Leontief Mint

    [Q] baskets are feasible when every leg supports them. With one
    budget split across any number of constant-product legs, the split
    that makes every leg tight maximizes [Q]. With several independent
    input caps, the same [Q] is their minimum. *)

Fixpoint sumZ (xs : list Z) : Z :=
  match xs with
  | nil => 0
  | z :: rest => z + sumZ rest
  end.

Fixpoint list_min (xs : list Z) : Z :=
  match xs with
  | nil => 0
  | z :: rest =>
      match rest with
      | nil => z
      | _ => Z.min z (list_min rest)
      end
  end.

(** A nonnegative vector that sums to no more than another has some
    component at most as large. Otherwise every component would be
    strictly larger and the sums could not match. *)
Lemma exists_component_le :
  forall s star,
  length s = length star ->
  sumZ s <= sumZ star ->
  (forall z, In z s -> 0 <= z) ->
  (forall z, In z star -> 0 <= z) ->
  s <> nil ->
  exists n, (n < length s)%nat /\ nth n s 0 <= nth n star 0.
Proof.
  induction s as [| a s IHs]; intros star Hlen Hsum Hs Hstar Hnil.
  - congruence.
  - destruct star as [| b star'].
    + simpl in Hlen. lia.
    + destruct (Z.le_gt_cases a b) as [Hab | Hab].
      * exists O. split. simpl. lia. simpl. exact Hab.
      * assert (Hsnil : s <> nil).
        { intro Hs0. subst s. simpl in Hlen, Hsum.
          destruct star' as [| c star'']; simpl in Hlen, Hsum; lia. }
        assert (Hlen' : length s = length star').
        { simpl in Hlen. lia. }
        assert (Hsum' : sumZ s <= sumZ star').
        { simpl in Hsum. lia. }
        assert (Hs' : forall z, In z s -> 0 <= z).
        { intros z Hin. apply Hs. simpl. right. exact Hin. }
        assert (Hstar' : forall z, In z star' -> 0 <= z).
        { intros z Hin. apply Hstar. simpl. right. exact Hin. }
        destruct (IHs star' Hlen' Hsum' Hs' Hstar' Hsnil) as [n [Hn Hle]].
        exists (S n). split. simpl. lia. simpl. exact Hle.
Qed.

Lemma Forall_nth :
  forall (A : Type) (P : A -> Prop) (xs : list A) (n : nat) (d : A),
  Forall P xs -> (n < length xs)%nat -> P (nth n xs d).
Proof.
  intros A P xs n d HP Hn.
  revert n Hn.
  induction HP as [| x xs' Hx HPs IH]; intros n Hn.
  - simpl in Hn. lia.
  - destruct n as [| n'].
    + simpl. exact Hx.
    + simpl. apply IH. simpl in Hn. lia.
Qed.

Lemma Forall2_nth :
  forall (A B : Type) (P : A -> B -> Prop) xs ys n da db,
  Forall2 P xs ys ->
  (n < length xs)%nat ->
  P (nth n xs da) (nth n ys db).
Proof.
  intros A B P xs ys n da db HP.
  revert n.
  induction HP as [| x y xs' ys' Hxy HPs IH]; intros n Hn.
  - simpl in Hn. lia.
  - destruct n as [| n'].
    + simpl. exact Hxy.
    + simpl. apply IH. simpl in Hn. lia.
Qed.

(** ** Several input caps *)

Lemma list_min_in :
  forall xs, xs <> nil -> In (list_min xs) xs.
Proof.
  induction xs as [| x xs IH]; intros Hnil.
  - congruence.
  - destruct xs as [| y ys].
    + simpl. left. reflexivity.
    + assert (Emin : list_min (x :: y :: ys) = Z.min x (list_min (y :: ys)))
        by reflexivity.
      rewrite Emin.
      destruct (Z.min_dec x (list_min (y :: ys))) as [E | E].
      * rewrite E. left. reflexivity.
      * rewrite E. right. apply IH. discriminate.
Qed.

Lemma list_min_le_in :
  forall xs c, In c xs -> list_min xs <= c.
Proof.
  induction xs as [| x xs IH]; intros c Hin.
  - simpl in Hin. contradiction.
  - destruct xs as [| y ys].
    + simpl. destruct Hin as [Heq | Hno]. subst. lia. contradiction.
    + simpl in Hin. destruct Hin as [Heq | Hin].
      * subst. simpl. apply Z.le_min_l.
      * simpl. apply Z.le_trans with (m := list_min (y :: ys)).
        -- apply Z.le_min_r.
        -- apply IH. exact Hin.
Qed.

Theorem le_every_cap :
  forall Q caps,
  caps <> nil ->
  (forall c, In c caps -> Q <= c) ->
  Q <= list_min caps.
Proof.
  intros Q caps Hnil Hcaps.
  apply Hcaps. apply list_min_in. exact Hnil.
Qed.

Theorem past_the_min_breaks_a_cap :
  forall caps Q,
  caps <> nil ->
  list_min caps < Q ->
  exists c, In c caps /\ c < Q.
Proof.
  intros caps Q Hnil Hlt.
  exists (list_min caps). split.
  - apply list_min_in. exact Hnil.
  - exact Hlt.
Qed.

(** A larger mint needs at least as much of a monotone input. *)
Theorem need_downward_closed :
  forall (need : Z -> Z) budget Q Q',
  (forall a b, 0 <= a -> a <= b -> need a <= need b) ->
  0 <= Q' -> Q' <= Q ->
  need Q <= budget ->
  need Q' <= budget.
Proof.
  intros need budget Q Q' Hmono HQ' Hle Hfeas.
  assert (Hneed : need Q' <= need Q) by (apply Hmono; lia).
  lia.
Qed.

(** ** Two legs

    Moving the split toward a larger input on one leg cannot support
    a smaller cleared quantity on that leg. Below the ratio-matching
    split the first leg caps the mint, and above it the second leg
    does. *)

Theorem leontief_leg_monotone :
  forall x y k dx1 dx2 r Q,
  0 <= x -> 0 <= y -> 0 <= k -> 0 <= dx1 -> dx1 <= dx2 ->
  0 <= r -> 0 < cp_den x k dx1 ->
  Q * r * cp_den x k dx1 <= cp_num y k dx1 ->
  Q * r * cp_den x k dx2 <= cp_num y k dx2.
Proof.
  intros x y k dx1 dx2 r Q Hx Hy Hk Hd1 Hle Hr Hden Hfeas.
  assert (Hm : cp_num y k dx1 * cp_den x k dx2 <= cp_num y k dx2 * cp_den x k dx1)
    by (apply cp_monotone; lia).
  assert (Hden2 : 0 <= cp_den x k dx2).
  { unfold cp_den.
    assert (Hkdx : 0 <= k * dx2) by (apply Z.mul_nonneg_nonneg; lia).
    lia. }
  assert (Hscaled : Q * r * cp_den x k dx1 * cp_den x k dx2
                    <= cp_num y k dx1 * cp_den x k dx2).
  { apply Z.mul_le_mono_nonneg_r; [exact Hden2 | exact Hfeas]. }
  assert (Eassoc :
    Q * r * cp_den x k dx1 * cp_den x k dx2
    = Q * r * cp_den x k dx2 * cp_den x k dx1) by ring.
  rewrite Eassoc in Hscaled.
  assert (Hchain : Q * r * cp_den x k dx2 * cp_den x k dx1
                   <= cp_num y k dx2 * cp_den x k dx1).
  { apply Z.le_trans with (m := cp_num y k dx1 * cp_den x k dx2).
    - exact Hscaled.
    - exact Hm. }
  apply le_cancel_pos_r with (c := cp_den x k dx1).
  - exact Hden.
  - exact Hchain.
Qed.

Theorem leontief_below_balance :
  forall x1 y1 k1 s sstar r1 Q,
  0 <= x1 -> 0 <= y1 -> 0 <= k1 ->
  0 <= s -> s <= sstar ->
  0 <= r1 -> 0 < cp_den x1 k1 s ->
  Q * r1 * cp_den x1 k1 s <= cp_num y1 k1 s ->
  Q * r1 * cp_den x1 k1 sstar <= cp_num y1 k1 sstar.
Proof.
  intros x1 y1 k1 s sstar r1 Q Hx1 Hy1 Hk1 Hs Hss Hr1 Hden Hfeas.
  apply leontief_leg_monotone with (dx1 := s); lia.
Qed.

Theorem leontief_above_balance :
  forall x1 y1 k1 x2 y2 k2 B r1 r2 s sstar Q,
  0 <= x1 -> 0 <= k1 -> 0 <= x2 -> 0 <= y2 -> 0 <= k2 ->
  0 <= sstar -> sstar <= s -> s <= B ->
  0 <= r1 -> 0 < r2 ->
  0 < cp_den x2 k2 (B - s) ->
  0 < cp_den x2 k2 (B - sstar) ->
  cp_num y1 k1 sstar * r2 * cp_den x2 k2 (B - sstar)
    = cp_num y2 k2 (B - sstar) * r1 * cp_den x1 k1 sstar ->
  Q * r2 * cp_den x2 k2 (B - s) <= cp_num y2 k2 (B - s) ->
  Q * r1 * cp_den x1 k1 sstar <= cp_num y1 k1 sstar.
Proof.
  intros x1 y1 k1 x2 y2 k2 B r1 r2 s sstar Q
         Hx1 Hk1 Hx2 Hy2 Hk2 Hsstar Hss HsB Hr1 Hr2
         Hden Hdenstar Hbal Hfeas.
  assert (Hleg : Q * r2 * cp_den x2 k2 (B - sstar) <= cp_num y2 k2 (B - sstar)).
  { apply leontief_leg_monotone with (dx1 := B - s) (dx2 := B - sstar); lia. }
  apply le_cancel_pos_r with (c := r2 * cp_den x2 k2 (B - sstar)).
  - apply Z.mul_pos_pos; [exact Hr2 | exact Hdenstar].
  - assert (Hfactor : 0 <= r1 * cp_den x1 k1 sstar).
    { apply Z.mul_nonneg_nonneg.
      - exact Hr1.
      - unfold cp_den.
        assert (Hk1s : 0 <= k1 * sstar) by (apply Z.mul_nonneg_nonneg; lia).
        lia. }
    assert (Hmul :
      Q * r2 * cp_den x2 k2 (B - sstar) * (r1 * cp_den x1 k1 sstar)
      <= cp_num y2 k2 (B - sstar) * (r1 * cp_den x1 k1 sstar)).
    { apply Z.mul_le_mono_nonneg_r; [exact Hfactor | exact Hleg]. }
    assert (Eleg :
      Q * r1 * cp_den x1 k1 sstar * (r2 * cp_den x2 k2 (B - sstar))
      = Q * r2 * cp_den x2 k2 (B - sstar) * (r1 * cp_den x1 k1 sstar)) by ring.
    assert (Ebal :
      cp_num y1 k1 sstar * (r2 * cp_den x2 k2 (B - sstar))
      = cp_num y2 k2 (B - sstar) * (r1 * cp_den x1 k1 sstar)).
    { assert (Eswap :
        cp_num y1 k1 sstar * r2 * cp_den x2 k2 (B - sstar)
        = cp_num y1 k1 sstar * (r2 * cp_den x2 k2 (B - sstar))) by ring.
      rewrite <- Eswap. rewrite Hbal. ring. }
    rewrite Eleg. rewrite Ebal. exact Hmul.
Qed.

(** ** One budget, any number of legs *)

Record Pool := mkPool {
  pool_x : Z;
  pool_y : Z;
  pool_k : Z;
  pool_r : Z
}.

(** Some leg received no more input than at the balance point.
    That leg is supported at the smaller input and tight at the
    balance input. *)
Lemma nleg_tight_leg :
  forall (pools : list Pool) (dxs dxstar : list Z) (Q Q' : Z),
  length pools = length dxs ->
  length dxs = length dxstar ->
  sumZ dxs = sumZ dxstar ->
  dxs <> nil ->
  Forall (fun d => 0 <= d) dxs ->
  Forall (fun d => 0 <= d) dxstar ->
  Forall (fun p => 0 <= pool_x p /\ 0 <= pool_y p /\ 0 <= pool_k p /\ 0 < pool_r p) pools ->
  Forall2 (fun p dx =>
    0 < cp_den (pool_x p) (pool_k p) dx /\
    Q * pool_r p * cp_den (pool_x p) (pool_k p) dx
      = cp_num (pool_y p) (pool_k p) dx) pools dxstar ->
  Forall2 (fun p dx =>
    0 < cp_den (pool_x p) (pool_k p) dx /\
    Q' * pool_r p * cp_den (pool_x p) (pool_k p) dx
      <= cp_num (pool_y p) (pool_k p) dx) pools dxs ->
  exists (p : Pool) (dx dxS : Z),
    (0 <= pool_x p /\ 0 <= pool_y p /\ 0 <= pool_k p /\ 0 < pool_r p) /\
    0 <= dx /\ dx <= dxS /\
    (0 < cp_den (pool_x p) (pool_k p) dx /\
     Q' * pool_r p * cp_den (pool_x p) (pool_k p) dx
       <= cp_num (pool_y p) (pool_k p) dx) /\
    (0 < cp_den (pool_x p) (pool_k p) dxS /\
     Q * pool_r p * cp_den (pool_x p) (pool_k p) dxS
       = cp_num (pool_y p) (pool_k p) dxS).
Proof.
  intros pools dxs dxstar Q Q' HlenP Hlen Hsum Hnil Hdxs Hdxstar Hpools Htight Hsup.
  assert (Hs_in : forall z, In z dxs -> 0 <= z).
  { intros z Hin. rewrite Forall_forall in Hdxs. apply Hdxs. exact Hin. }
  assert (Hstar_in : forall z, In z dxstar -> 0 <= z).
  { intros z Hin. rewrite Forall_forall in Hdxstar. apply Hdxstar. exact Hin. }
  destruct (exists_component_le dxs dxstar Hlen (Z.eq_le_incl _ _ Hsum) Hs_in Hstar_in Hnil)
    as [n [Hn Hcmp]].
  assert (Hlen_pool : (n < length pools)%nat) by lia.
  set (p := nth n pools (mkPool 0 0 0 1)).
  set (dx := nth n dxs 0).
  set (dxS := nth n dxstar 0).
  assert (Hp : 0 <= pool_x p /\ 0 <= pool_y p /\ 0 <= pool_k p /\ 0 < pool_r p).
  { apply Forall_nth with (n := n) (d := mkPool 0 0 0 1). exact Hpools. exact Hlen_pool. }
  assert (Hdx_nn : 0 <= dx).
  { unfold dx. apply Forall_nth with (n := n) (d := 0). exact Hdxs. exact Hn. }
  assert (Hsup_n :
    0 < cp_den (pool_x p) (pool_k p) dx /\
    Q' * pool_r p * cp_den (pool_x p) (pool_k p) dx
      <= cp_num (pool_y p) (pool_k p) dx).
  { apply Forall2_nth with (n := n) (da := mkPool 0 0 0 1) (db := 0).
    exact Hsup. exact Hlen_pool. }
  assert (Htight_n :
    0 < cp_den (pool_x p) (pool_k p) dxS /\
    Q * pool_r p * cp_den (pool_x p) (pool_k p) dxS
      = cp_num (pool_y p) (pool_k p) dxS).
  { apply Forall2_nth with (n := n) (da := mkPool 0 0 0 1) (db := 0).
    exact Htight. exact Hlen_pool. }
  exists p, dx, dxS. repeat split.
  - exact (proj1 Hp).
  - exact (proj1 (proj2 Hp)).
  - exact (proj1 (proj2 (proj2 Hp))).
  - exact (proj2 (proj2 (proj2 Hp))).
  - exact Hdx_nn.
  - exact Hcmp.
  - exact (proj1 Hsup_n).
  - exact (proj2 Hsup_n).
  - exact (proj1 Htight_n).
  - exact (proj2 Htight_n).
Qed.

(** Every leg tight at [dxstar] for the same [Q], and the two input
    vectors sum to the same budget. Then no larger cleared mint is
    supported at [dxs]: some leg received no more input than at the
    balance point, and that leg is already tight there. *)
Theorem nleg_balance_maximizes :
  forall (pools : list Pool) (dxs dxstar : list Z) (Q Q' : Z),
  length pools = length dxs ->
  length dxs = length dxstar ->
  sumZ dxs = sumZ dxstar ->
  dxs <> nil ->
  Forall (fun d => 0 <= d) dxs ->
  Forall (fun d => 0 <= d) dxstar ->
  Forall (fun p => 0 <= pool_x p /\ 0 <= pool_y p /\ 0 <= pool_k p /\ 0 < pool_r p) pools ->
  Forall2 (fun p dx =>
    0 < cp_den (pool_x p) (pool_k p) dx /\
    Q * pool_r p * cp_den (pool_x p) (pool_k p) dx
      = cp_num (pool_y p) (pool_k p) dx) pools dxstar ->
  Forall2 (fun p dx =>
    0 < cp_den (pool_x p) (pool_k p) dx /\
    Q' * pool_r p * cp_den (pool_x p) (pool_k p) dx
      <= cp_num (pool_y p) (pool_k p) dx) pools dxs ->
  Q' <= Q.
Proof.
  intros pools dxs dxstar Q Q' HlenP Hlen Hsum Hnil Hdxs Hdxstar Hpools Htight Hsup.
  destruct (nleg_tight_leg pools dxs dxstar Q Q'
              HlenP Hlen Hsum Hnil Hdxs Hdxstar Hpools Htight Hsup)
    as [p [dx [dxS [Hp [Hdx_nn [Hcmp [Hsup_n Htight_n]]]]]]].
  assert (Hleg :
    Q' * pool_r p * cp_den (pool_x p) (pool_k p) dxS
      <= cp_num (pool_y p) (pool_k p) dxS).
  { apply leontief_leg_monotone with (dx1 := dx).
    - lia.
    - lia.
    - lia.
    - exact Hdx_nn.
    - exact Hcmp.
    - lia.
    - lia.
    - lia. }
  assert (Hfact : 0 < pool_r p * cp_den (pool_x p) (pool_k p) dxS).
  { apply Z.mul_pos_pos. lia. lia. }
  apply le_cancel_pos_r with (c := pool_r p * cp_den (pool_x p) (pool_k p) dxS).
  - exact Hfact.
  - replace (Q' * (pool_r p * cp_den (pool_x p) (pool_k p) dxS))
      with (Q' * pool_r p * cp_den (pool_x p) (pool_k p) dxS) by ring.
    replace (Q * (pool_r p * cp_den (pool_x p) (pool_k p) dxS))
      with (Q * pool_r p * cp_den (pool_x p) (pool_k p) dxS) by ring.
    rewrite (proj2 Htight_n). exact Hleg.
Qed.
