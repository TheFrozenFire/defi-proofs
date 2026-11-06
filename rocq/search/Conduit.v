From Stdlib Require Import ZArith.
From Stdlib Require Import Lia.
From Stdlib Require Import List.
From DeFiProofs Require Import curve.ConstantProduct.

Open Scope Z_scope.

Set Default Proof Using "Type".

(** * Pair Conduit

    Between two tokens the candidate actions are collapsed ahead of
    time into one meta-action. Picking the best quote loses nothing:
    the conduit's quote is one of the candidates, and it is at least
    every candidate. Splitting input across two copies of one curve
    is at least the quote of either copy used alone, and for a
    balanced split it is strictly more. *)

(** ** Pick the best action *)

Fixpoint best_quote (qs : list Z) : Z :=
  match qs with
  | nil => 0
  | q :: rest =>
      match rest with
      | nil => q
      | _ => Z.max q (best_quote rest)
      end
  end.

Lemma best_quote_in :
  forall qs, qs <> nil -> In (best_quote qs) qs.
Proof.
  induction qs as [| q qs IH]; intros Hnil.
  - congruence.
  - destruct qs as [| q2 qs'].
    + simpl. left. reflexivity.
    + assert (Emax : best_quote (q :: q2 :: qs') = Z.max q (best_quote (q2 :: qs')))
        by reflexivity.
      rewrite Emax.
      destruct (Z.max_dec q (best_quote (q2 :: qs'))) as [E | E].
      * rewrite E. left. reflexivity.
      * rewrite E. right. apply IH. discriminate.
Qed.

Theorem best_quote_dominates :
  forall qs q, qs <> nil -> In q qs -> q <= best_quote qs.
Proof.
  induction qs as [| q0 qs IH]; intros q Hnil Hin.
  - simpl in Hin. contradiction.
  - destruct qs as [| q1 qs'].
    + simpl. destruct Hin as [Heq | Hno]. subst. lia. contradiction.
    + simpl in Hin. destruct Hin as [Heq | Hin].
      * subst. simpl. apply Z.le_max_l.
      * simpl. apply Z.le_trans with (m := best_quote (q1 :: qs')).
        -- apply IH. discriminate. exact Hin.
        -- apply Z.le_max_r.
Qed.

(** ** Split across two copies *)

(** Giving the whole input to the first copy and nothing to the second
    reproduces the first copy's quote. The summed numerator is
    [n1 * d2 + n2 * d1], and [n2] is zero. *)
Theorem corner_split_is_first_leg :
  forall x1 y1 k1 x2 y2 k2 dx,
  (cp_num y1 k1 dx * cp_den x2 k2 0 + cp_num y2 k2 0 * cp_den x1 k1 dx)
    * cp_den x1 k1 dx
  = cp_num y1 k1 dx * (cp_den x1 k1 dx * cp_den x2 k2 0).
Proof.
  intros x1 y1 k1 x2 y2 k2 dx.
  unfold cp_num, cp_den. ring.
Qed.

(** Two separate copies of one curve, each seeing only its own share
    of the input, pay at least as much as sending the whole input
    through one copy. *)
Theorem parallel_copies_dominate :
  forall x y k a b,
  0 <= x -> 0 <= y -> 0 <= k -> 0 <= a -> 0 <= b ->
  cp_num y k (a + b) * (cp_den x k a * cp_den x k b)
  <= (cp_num y k a * cp_den x k b + cp_num y k b * cp_den x k a)
     * cp_den x k (a + b).
Proof.
  intros x y k a b Hx Hy Hk Ha Hb.
  apply cp_subadditive; assumption.
Qed.

(** The dominance is sometimes strict. An even split of two equal
    copies pays more than either corner. *)
Theorem parallel_split_beats_corner :
  exists x y k dx s,
  0 < x /\ 0 < y /\ 0 < k /\ 0 < s /\ s < dx /\
  cp_num y k dx * (cp_den x k s * cp_den x k (dx - s))
  < (cp_num y k s * cp_den x k (dx - s)
     + cp_num y k (dx - s) * cp_den x k s)
    * cp_den x k dx.
Proof.
  exists 10, 10, 1, 10, 5.
  unfold cp_num, cp_den. repeat split; lia.
Qed.
