From Stdlib Require Import ZArith.
From Stdlib Require Import Lia.
From DeFiProofs Require Import curve.ConstantProduct.
From DeFiProofs Require Import route.MultiHop.

Open Scope Z_scope.

Set Default Proof Using "Type".

(** * Hub Labels

    A label is the directed quote from a token to one hub. The opposite
    direction is a different label. Search from one token to another
    meets on a hub that appears in both labels.

    The same hub on both labels is the two-hop quote. Its subadditivity
    is [two_hop_subadditive]. Two different hubs insert the quote from
    the first hub to the second. That nesting is [two_hub_num] over
    [two_hub_den]. The direct quote stays in the candidate set. The
    indexed choice is the maximum of the cleared cross keys. Adding a
    key cannot lower the maximum, and the maximum equals one of the keys.

    Which hub wins can depend on the trade size. The two directions of
    one pool are different quotes. A bridge through a token that is not
    a hub can pay more than the direct pool and more than the hub path. *)

(** Three constant-product hops. The first two are [hop_num] over
    [hop_den]. The third hop takes that quote as its input. *)
Definition two_hub_num (y1 k1 y2 k2 y3 k3 dx : Z) : Z :=
  y3 * k3 * hop_num y1 k1 y2 k2 dx.

Definition two_hub_den (x1 k1 x2 y1 k2 y2 x3 k3 dx : Z) : Z :=
  x3 * hop_den x1 k1 x2 y1 k2 dx + k3 * hop_num y1 k1 y2 k2 dx.

(** ** The nested quote *)

Theorem two_hub_zero :
  forall y1 k1 y2 k2 y3 k3,
  two_hub_num y1 k1 y2 k2 y3 k3 0 = 0.
Proof.
  intros y1 k1 y2 k2 y3 k3.
  unfold two_hub_num. rewrite hop_zero_input. ring.
Qed.

Theorem two_hub_den_pos :
  forall x1 k1 x2 y1 k2 y2 x3 k3 dx,
  0 < x1 -> 0 < x2 -> 0 < x3 ->
  0 <= k1 -> 0 <= y1 -> 0 <= k2 -> 0 <= y2 -> 0 <= k3 ->
  0 <= dx ->
  0 < two_hub_den x1 k1 x2 y1 k2 y2 x3 k3 dx.
Proof.
  intros x1 k1 x2 y1 k2 y2 x3 k3 dx
    Hx1 Hx2 Hx3 Hk1 Hy1 Hk2 Hy2 Hk3 Hdx.
  unfold two_hub_den.
  assert (Hhop : 0 < hop_den x1 k1 x2 y1 k2 dx) by (apply hop_den_pos; assumption).
  assert (Hbase : 0 < x3 * hop_den x1 k1 x2 y1 k2 dx).
  { apply Z.mul_pos_pos; assumption. }
  assert (Hrest : 0 <= k3 * hop_num y1 k1 y2 k2 dx).
  { unfold hop_num, cp_num. repeat apply Z.mul_nonneg_nonneg; lia. }
  lia.
Qed.

Theorem two_hub_monotone :
  forall x1 y1 k1 x2 y2 k2 x3 y3 k3 dx1 dx2,
  0 <= x1 -> 0 <= y1 -> 0 <= k1 ->
  0 <= x2 -> 0 <= y2 -> 0 <= k2 ->
  0 <= x3 -> 0 <= y3 -> 0 <= k3 ->
  0 <= dx1 -> dx1 <= dx2 ->
  two_hub_num y1 k1 y2 k2 y3 k3 dx1
    * two_hub_den x1 k1 x2 y1 k2 y2 x3 k3 dx2
  <= two_hub_num y1 k1 y2 k2 y3 k3 dx2
    * two_hub_den x1 k1 x2 y1 k2 y2 x3 k3 dx1.
Proof.
  intros x1 y1 k1 x2 y2 k2 x3 y3 k3 dx1 dx2
    Hx1 Hy1 Hk1 Hx2 Hy2 Hk2 Hx3 Hy3 Hk3 Hd1 Hle.
  unfold two_hub_num, two_hub_den, hop_num, hop_den, cp_num, cp_den.
  assert (E :
    y3 * k3 * (y2 * k2 * (y1 * k1 * dx2))
      * (x3 * (x2 * (x1 + k1 * dx1) + k2 * (y1 * k1 * dx1))
         + k3 * (y2 * k2 * (y1 * k1 * dx1)))
    - y3 * k3 * (y2 * k2 * (y1 * k1 * dx1))
      * (x3 * (x2 * (x1 + k1 * dx2) + k2 * (y1 * k1 * dx2))
         + k3 * (y2 * k2 * (y1 * k1 * dx2)))
    = y3 * k3 * y2 * k2 * y1 * k1 * x3 * x2 * x1 * (dx2 - dx1)) by ring.
  assert (Hnn :
    0 <= y3 * k3 * y2 * k2 * y1 * k1 * x3 * x2 * x1 * (dx2 - dx1)).
  { repeat apply Z.mul_nonneg_nonneg; lia. }
  lia.
Qed.

Theorem two_hub_strict_monotone :
  forall x1 y1 k1 x2 y2 k2 x3 y3 k3 dx1 dx2,
  0 < x1 -> 0 < y1 -> 0 < k1 ->
  0 < x2 -> 0 < y2 -> 0 < k2 ->
  0 < x3 -> 0 < y3 -> 0 < k3 ->
  0 <= dx1 -> dx1 < dx2 ->
  two_hub_num y1 k1 y2 k2 y3 k3 dx1
    * two_hub_den x1 k1 x2 y1 k2 y2 x3 k3 dx2
  < two_hub_num y1 k1 y2 k2 y3 k3 dx2
    * two_hub_den x1 k1 x2 y1 k2 y2 x3 k3 dx1.
Proof.
  intros x1 y1 k1 x2 y2 k2 x3 y3 k3 dx1 dx2
    Hx1 Hy1 Hk1 Hx2 Hy2 Hk2 Hx3 Hy3 Hk3 Hd1 Hlt.
  unfold two_hub_num, two_hub_den, hop_num, hop_den, cp_num, cp_den.
  assert (E :
    y3 * k3 * (y2 * k2 * (y1 * k1 * dx2))
      * (x3 * (x2 * (x1 + k1 * dx1) + k2 * (y1 * k1 * dx1))
         + k3 * (y2 * k2 * (y1 * k1 * dx1)))
    - y3 * k3 * (y2 * k2 * (y1 * k1 * dx1))
      * (x3 * (x2 * (x1 + k1 * dx2) + k2 * (y1 * k1 * dx2))
         + k3 * (y2 * k2 * (y1 * k1 * dx2)))
    = y3 * k3 * y2 * k2 * y1 * k1 * x3 * x2 * x1 * (dx2 - dx1)) by ring.
  assert (Hpos :
    0 < y3 * k3 * y2 * k2 * y1 * k1 * x3 * x2 * x1 * (dx2 - dx1)).
  { repeat apply Z.mul_pos_pos; lia. }
  lia.
Qed.

(** ** Indexed choice

    Each candidate enters as a cleared cross key. The choice is the
    maximum of those keys. Both keys of a pair sit at or under the
    maximum, the two orders agree, a third key cannot lower the
    maximum, and the three-way maximum equals one of the three keys.
    The direct key wins when its cross product is at least the via
    key. Those keys order the quotes when the denominators are positive. *)

Theorem label_choice_admits_both :
  forall a b, a <= Z.max a b /\ b <= Z.max a b.
Proof.
  intros a b. split.
  - apply Z.le_max_l.
  - apply Z.le_max_r.
Qed.

Theorem label_choice_order :
  forall a b, Z.max a b = Z.max b a.
Proof. intros a b. apply Z.max_comm. Qed.

Theorem added_label_cannot_lower :
  forall a b c, Z.max a b <= Z.max a (Z.max b c).
Proof.
  intros a b c. apply Z.max_le_compat_l. apply Z.le_max_l.
Qed.

Theorem label_choice_is_one_candidate :
  forall a b c,
  Z.max a (Z.max b c) = a
  \/ Z.max a (Z.max b c) = b
  \/ Z.max a (Z.max b c) = c.
Proof.
  intros a b c.
  destruct (Z_le_dec b c) as [Hbc | Hcb].
  - rewrite (Z.max_r b c Hbc).
    destruct (Z_le_dec a c) as [Hac | Hca].
    + rewrite (Z.max_r a c Hac). right. right. reflexivity.
    + assert (Hc_le_a : c <= a) by lia.
      rewrite (Z.max_l a c Hc_le_a). left. reflexivity.
  - assert (Hc_le_b : c <= b) by lia.
    rewrite (Z.max_l b c Hc_le_b).
    destruct (Z_le_dec a b) as [Hab | Hba].
    + rewrite (Z.max_r a b Hab). right. left. reflexivity.
    + assert (Hb_le_a : b <= a) by lia.
      rewrite (Z.max_l a b Hb_le_a). left. reflexivity.
Qed.

Theorem larger_cross_wins :
  forall dnum dden vnum vden,
  vnum * dden <= dnum * vden ->
  Z.max (dnum * vden) (vnum * dden) = dnum * vden.
Proof.
  intros dnum dden vnum vden Hle. apply Z.max_l. exact Hle.
Qed.

(** ** Witnesses *)

(** One pool, reserves 10 and 100, input 10, multiplier 1. Spending
    the reserve 10 quotes 1000/20. The opposite direction quotes
    100/110. The cleared cross keys differ. *)
Theorem direction_quotes_differ :
  cp_num 100 1 10 * cp_den 100 1 10
  <> cp_num 10 1 10 * cp_den 10 1 10.
Proof. unfold cp_num, cp_den. lia. Qed.

(** Hub reserves 1000 and 100 against hub reserves 10 and 20,
    multiplier 1. At input 10 the second hub's cross key is larger.
    At input 1000 the first hub's cross key is larger. *)
Theorem hub_winner_depends_on_size :
  cp_num 20 1 10 * cp_den 1000 1 10
    > cp_num 100 1 10 * cp_den 10 1 10
  /\ cp_num 100 1 1000 * cp_den 10 1 1000
    > cp_num 20 1 1000 * cp_den 1000 1 1000.
Proof. unfold cp_num, cp_den. lia. Qed.

(** First leg reserves 8 and 8, outer reserves 8 and 8, input 8,
    multiplier 1. Middle reserves 4 and 16 quote 8192/2048. Middle
    reserves 16 and 4 quote 2048/2816. The cleared cross keys differ. *)
Theorem hub_order_differs :
  two_hub_num 8 1 16 1 8 1 8
    * two_hub_den 8 1 16 8 1 4 8 1 8
  <> two_hub_num 8 1 4 1 8 1 8
    * two_hub_den 8 1 4 8 1 16 8 1 8.
Proof. unfold two_hub_num, two_hub_den, hop_num, hop_den, cp_num, cp_den. lia. Qed.

(** Direct pool reserves 100 and 10, input 10, multiplier 1, quotes
    100/110. Two hub legs of reserves 50 and 20 quote 4000/3200 and
    beat the direct pool. A bridge of reserves 10 and 50 quotes 500/20
    and beats both. *)
Theorem hub_index_misses_outside_bridge :
  hop_num 20 1 20 1 10 * cp_den 100 1 10
    > cp_num 10 1 10 * hop_den 50 1 50 20 1 10
  /\ cp_num 50 1 10 * hop_den 50 1 50 20 1 10
    > hop_num 20 1 20 1 10 * cp_den 10 1 10
  /\ cp_num 50 1 10 * cp_den 100 1 10
    > cp_num 10 1 10 * cp_den 10 1 10.
Proof. unfold hop_num, hop_den, cp_num, cp_den. lia. Qed.
