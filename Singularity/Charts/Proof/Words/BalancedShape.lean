/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.Words.ShapeInstantiate

/-!
# Balanced shapes

Block B3.2a of route R1 for Statement C, issue #1435. A shape is balanced when each move letter
`((i, ε), j)` occurs as often as `((i, !ε), j)`. Balanced shapes are closed under concatenation,
permutation and renaming of block constants. A shape followed by its inverse shape is balanced,
and so is a balanced shape between a shape and its inverse. Hence conjugate shapes of balanced
shapes are balanced, and commutator shapes are always balanced.

## Main results

* `Words.IsBalanced.append`, `Words.IsBalanced.of_perm`, `Words.IsBalanced.map_reindex`
* `Words.isBalanced_shapeInv_append`: `sh⁻¹ ⬝ sh` is balanced.
* `Words.IsBalanced.conjugateShape`, `Words.isBalanced_commutatorShape`

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

namespace Singularity.Words

variable {I J J' : Type*} {r : ℕ}

theorem IsBalanced.append {a b : List (ShapeLetter I J)} (ha : IsBalanced a)
    (hb : IsBalanced b) : IsBalanced (a ++ b) := by
  rw [IsBalanced, List.map_append]
  exact List.Perm.append ha hb

theorem IsBalanced.of_perm {a b : List (ShapeLetter I J)} (h : a.Perm b) (ha : IsBalanced a) :
    IsBalanced b :=
  ((h.map _).symm.trans ha).trans h

theorem isBalanced_nil : IsBalanced ([] : List (ShapeLetter I J)) :=
  List.Perm.nil

theorem isBalanced_inr (b : Bool) : IsBalanced ([.inr b] : List (ShapeLetter I J)) :=
  List.Perm.refl _

/-- A shape letter next to its inverse letter. -/
theorem isBalanced_inv_cons (t : ShapeLetter I J) : IsBalanced [t.inv, t] := by
  rcases t with ⟨⟨i, ε⟩, j⟩ | b
  · simp only [IsBalanced, ShapeLetter.inv, ShapeLetter.flip, List.map_cons, List.map_nil,
      Sum.map_inl, Bool.not_not]
    exact List.Perm.swap _ _ _
  · exact List.Perm.refl _

/-- The inverse of a shape followed by the shape is balanced. -/
theorem isBalanced_shapeInv_append (sh : List (ShapeLetter I J)) :
    IsBalanced (shapeInv sh ++ sh) := by
  induction sh with
  | nil => exact isBalanced_nil
  | cons t sh ih =>
    have e : shapeInv (t :: sh) ++ t :: sh = shapeInv sh ++ t.inv :: t :: sh := by
      simp [shapeInv]
    rw [e]
    refine ((isBalanced_inv_cons t).append ih).of_perm ?_
    exact ((List.perm_middle (a := t.inv) (l₁ := shapeInv sh) (l₂ := t :: sh)).trans
      (List.Perm.cons _ (List.perm_middle (a := t) (l₁ := shapeInv sh) (l₂ := sh)))).symm

/-- A balanced shape between a shape and its inverse is balanced. -/
theorem IsBalanced.sandwich (pre : List (ShapeLetter I J)) {mid : List (ShapeLetter I J)}
    (h : IsBalanced mid) : IsBalanced (pre ++ (mid ++ shapeInv pre)) := by
  refine (h.append (isBalanced_shapeInv_append pre)).of_perm ?_
  have := List.perm_append_comm (l₁ := mid ++ shapeInv pre) (l₂ := pre)
  simpa only [List.append_assoc] using this

theorem ShapeLetter.flip_reindex (f : J → J') (t : ShapeLetter I J) :
    (t.reindex f).flip = t.flip.reindex f := by
  rcases t with ⟨⟨i, ε⟩, j⟩ | b <;> rfl

theorem IsBalanced.map_reindex (f : J → J') {sh : List (ShapeLetter I J)} (h : IsBalanced sh) :
    IsBalanced (sh.map (ShapeLetter.reindex f)) := by
  rw [IsBalanced, List.map_map]
  have e : ShapeLetter.flip ∘ ShapeLetter.reindex f =
      ShapeLetter.reindex (I := I) f ∘ ShapeLetter.flip := funext (ShapeLetter.flip_reindex f)
  rw [e, ← List.map_map]
  exact h.map _

theorem IsBalanced.conjugateShape (ℓ : Fin r → I × Bool) {sh : List (ShapeLetter I J)}
    (h : IsBalanced sh) : IsBalanced (conjugateShape ℓ sh) :=
  (h.map_reindex Sum.inr).sandwich _

/-- `a⁻¹ ⬝ b⁻¹ ⬝ a ⬝ b` is balanced. -/
theorem isBalanced_shapeInv_append_shapeInv_append (a b : List (ShapeLetter I J)) :
    IsBalanced (shapeInv a ++ shapeInv b ++ a ++ b) := by
  refine ((isBalanced_shapeInv_append a).append (isBalanced_shapeInv_append b)).of_perm ?_
  have := ((List.perm_append_comm (l₁ := a) (l₂ := shapeInv b)).append_left
    (shapeInv a)).append_right b
  simpa only [List.append_assoc] using this

/-- A commutator shape `c⁻¹ ⬝ sh⁻¹ ⬝ c ⬝ sh` is balanced, whatever `sh` is. -/
theorem isBalanced_commutatorShape (sh : List (ShapeLetter I J)) (ℓ : Fin r → I × Bool) (i : I) :
    IsBalanced (commutatorShape sh ℓ i) :=
  isBalanced_shapeInv_append_shapeInv_append _ _

end Singularity.Words
