/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Algebra.Algebra.Equiv
import Mathlib.Algebra.Field.Basic
import Mathlib.Data.List.Perm.Basic

/-!
# Words and shapes of moves

Item Θ2e-1 of issue #1435. A word of moves is data: a list of letters, each a move `(i, ε)` with a tuple of parameters, or an additive letter `ρ t`. A shape is a word whose parameters are block constants `α j` or `±s`, so that a shape and a value of `s` give a word. This file has only the combinatorics of letters; the action of a word on classes is in `Singularity.Charts.Proof.Words.MoveSystem`.

## Main definitions

* `Words.Letter`, `Words.ShapeLetter`: letters of words and of shapes, and `Words.instantiate`, which turns a shape letter into a letter.
* `Words.Letter.inv`, `Words.wordInv`: the inverse letter and the inverse word, and `Words.Letter.map`, the image of a letter under an automorphism of the parameter field.
* `Words.IsBalanced`: each move letter of a shape occurs as often as its inverse letter.
* `Words.defectWord`: the word `sh(s + t)⁻¹ sh(s) sh(t)` of a shape `sh`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

namespace Singularity.Words

/-- A letter: the move `(i, ε)` with parameters `c : Fin N → κ` (`ε = false` is the inverse letter), or `inr t`, the additive letter `ρ t`. -/
abbrev Letter (I κ : Type*) (N : ℕ) := ((I × Bool) × (Fin N → κ)) ⊕ κ

/-- A shape letter: `inl ((i, ε), j)` is the move `(i, ε)` at the block constant `α j`, and `inr b` is `ρ s` (`b = true`) or `ρ (-s)`. -/
abbrev ShapeLetter (I J : Type*) := ((I × Bool) × J) ⊕ Bool

variable {I J κ : Type*} {N : ℕ}

section Neg

variable [Neg κ]

/-- The letter of a shape letter at the block constants `α` and the value `s`. -/
def instantiate (α : J → Fin N → κ) (s : κ) : ShapeLetter I J → Letter I κ N
  | .inl (l, j) => .inl (l, α j)
  | .inr b => .inr (if b then s else -s)

/-- The inverse letter: `(i, ε)` becomes `(i, !ε)` with the same parameters, and `ρ t` becomes `ρ (-t)`. -/
def Letter.inv : Letter I κ N → Letter I κ N
  | .inl ((i, ε), c) => .inl ((i, !ε), c)
  | .inr t => .inr (-t)

/-- The inverse word. Words run from left to right, so the inverse word reads the inverse letters from right to left. -/
def wordInv (w : List (Letter I κ N)) : List (Letter I κ N) :=
  (w.map Letter.inv).reverse

theorem wordInv_nil : wordInv ([] : List (Letter I κ N)) = [] :=
  rfl

theorem wordInv_cons (t : Letter I κ N) (w : List (Letter I κ N)) :
    wordInv (t :: w) = wordInv w ++ [t.inv] := by
  simp [wordInv]

theorem wordInv_append (w w' : List (Letter I κ N)) :
    wordInv (w ++ w') = wordInv w' ++ wordInv w := by
  simp [wordInv]

end Neg

theorem Letter.inv_inv [InvolutiveNeg κ] (t : Letter I κ N) : t.inv.inv = t := by
  rcases t with ⟨⟨i, ε⟩, c⟩ | t <;> simp [Letter.inv]

theorem wordInv_wordInv [InvolutiveNeg κ] (w : List (Letter I κ N)) : wordInv (wordInv w) = w := by
  simp [wordInv, List.map_reverse, Function.comp_def, Letter.inv_inv]

/-- The shape letter of the inverse move: `((i, ε), j)` becomes `((i, !ε), j)`. -/
def ShapeLetter.flip : ShapeLetter I J → ShapeLetter I J :=
  Sum.map (fun p => ((p.1.1, !p.1.2), p.2)) id

/-- A balanced shape: each move letter `((i, ε), j)` occurs as often as `((i, !ε), j)`. -/
def IsBalanced (sh : List (ShapeLetter I J)) : Prop :=
  (sh.map ShapeLetter.flip).Perm sh

/-- The defect word `D = sh(s + t)⁻¹ sh(s) sh(t)` of a shape, as a run: first `sh(t)`, then `sh(s)`, then the inverse of `sh(s + t)`. -/
def defectWord [Add κ] [Neg κ] (sh : List (ShapeLetter I J)) (α : J → Fin N → κ) (s t : κ) :
    List (Letter I κ N) :=
  sh.map (instantiate α t) ++ sh.map (instantiate α s) ++ wordInv (sh.map (instantiate α (s + t)))

section Map

variable {F : Type*} [CommSemiring F] [Ring κ] [Algebra F κ]

/-- The image of a letter under an automorphism `τ` of the parameter field. -/
def Letter.map (τ : κ ≃ₐ[F] κ) : Letter I κ N → Letter I κ N
  | .inl (l, c) => .inl (l, fun j => τ (c j))
  | .inr t => .inr (τ t)

theorem Letter.map_inv (τ : κ ≃ₐ[F] κ) (t : Letter I κ N) : (t.inv).map τ = (t.map τ).inv := by
  rcases t with ⟨⟨i, ε⟩, c⟩ | t <;> simp [Letter.inv, Letter.map]

theorem map_wordInv (τ : κ ≃ₐ[F] κ) (w : List (Letter I κ N)) :
    (wordInv w).map (Letter.map τ) = wordInv (w.map (Letter.map τ)) := by
  simp [wordInv, List.map_reverse, Function.comp_def, Letter.map_inv]

@[simp]
theorem Letter.map_one (t : Letter I κ N) : t.map (1 : κ ≃ₐ[F] κ) = t := by
  rcases t with ⟨l, c⟩ | t <;> rfl

theorem Letter.map_instantiate (τ : κ ≃ₐ[F] κ) (α : J → Fin N → κ) (s : κ) (t : ShapeLetter I J) :
    (instantiate α s t).map τ = instantiate (fun j k => τ (α j k)) (τ s) t := by
  rcases t with ⟨l, j⟩ | b
  · rfl
  · cases b <;> simp [instantiate, Letter.map]

end Map

end Singularity.Words
