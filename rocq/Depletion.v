From Stdlib Require Import ZArith.
From Stdlib Require Import Lia.

Open Scope Z_scope.

Set Default Proof Using "Type".

(** * Depletion

    The input that buys a fixed output [dy] from a constant-product
    pool is [x * dy / (k * (y - dy))]. A larger input reserve, or a
    smaller output reserve, raises that required input. Cleared, the
    comparison never divides. *)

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
