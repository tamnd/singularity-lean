/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.Words.LegalWord

/-!
# Evaluating a shape

Item Θ2e-4 of issue #1435. A shape `sh` with block constants `α` and a value `s` gives the word `sh(α, s)`, and `evalShape R sh α s` is its run. The shape is legal at `y` for `s` when this word is legal at `y`, and it is additive at `y` when `s ↦ sh(α, s)` is an action of the additive group on `y`. For an additive and legal shape the defect word `sh(s + t)⁻¹ sh(s) sh(t)` runs back to `y`.

## Main definitions

* `Words.MoveSystem.evalShape`: the run of a shape at block constants `α` and a value `s`.
* `Words.MoveSystem.IsLegalShape`: each move letter of `sh(α, s)` is legal where it is read.
* `Words.MoveSystem.IsAdditiveAt`: exact additivity of the shape at `y`.

## Main results

* `Words.MoveSystem.isLegalShape_iff`: legality, one move letter at a time.
* `Words.MoveSystem.run_defectWord`: the defect word of a legal additive shape runs back to `y`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open Set

namespace Singularity.Words.MoveSystem

variable {F κ 𝒜 Y Ξ I J : Type*} [Field F] [Field κ] [Algebra F κ] [Group 𝒜] [MulAction 𝒜 Y]
  [MulAction 𝒜 Ξ] {N n : ℕ} {S : MoveSystem F κ 𝒜 Y Ξ I N n} {i₀ : I} {j₀ : Fin N}

/-- The run of the shape `sh` at the block constants `α` and the value `s`. -/
def evalShape (R : S.AdditiveFamily i₀ j₀) (sh : List (ShapeLetter I J)) (α : J → Fin N → κ) (s : κ)
    (y : Y) : Y :=
  runWord R (sh.map (instantiate α s)) y

/-- The shape `sh` is legal at `y` for the value `s`: each move letter of `sh(α, s)` is legal at the class it acts on. -/
def IsLegalShape (R : S.AdditiveFamily i₀ j₀) (sh : List (ShapeLetter I J)) (α : J → Fin N → κ)
    (s : κ) (y : Y) : Prop :=
  IsLegalWord R (sh.map (instantiate α s)) y

/-- The shape `sh` is additive at `y`: `sh(α, s + t)` and `sh(α, s) sh(α, t)` run the same way on `y`. -/
def IsAdditiveAt (R : S.AdditiveFamily i₀ j₀) (sh : List (ShapeLetter I J)) (α : J → Fin N → κ)
    (y : Y) : Prop :=
  ∀ s t, evalShape R sh α (s + t) y = evalShape R sh α s (evalShape R sh α t y)

variable {R : S.AdditiveFamily i₀ j₀} {sh sh' : List (ShapeLetter I J)} {α : J → Fin N → κ} {s t : κ}
  {y y' : Y}

theorem evalShape_eq_runWord (sh : List (ShapeLetter I J)) (α : J → Fin N → κ) (s : κ) (y : Y) :
    evalShape R sh α s y = runWord R (sh.map (instantiate α s)) y :=
  rfl

@[simp]
theorem evalShape_nil (α : J → Fin N → κ) (s : κ) (y : Y) :
    evalShape R ([] : List (ShapeLetter I J)) α s y = y :=
  rfl

theorem evalShape_cons_inl (l : I × Bool) (j : J) (sh : List (ShapeLetter I J)) (α : J → Fin N → κ)
    (s : κ) (y : Y) : evalShape R (.inl (l, j) :: sh) α s y = evalShape R sh α s (S.mv l (α j) y) :=
  rfl

theorem evalShape_cons_inr (b : Bool) (sh : List (ShapeLetter I J)) (α : J → Fin N → κ) (s : κ)
    (y : Y) : evalShape R (.inr b :: sh) α s y = evalShape R sh α s (R.rho (if b then s else -s) y) :=
  rfl

theorem evalShape_append (sh sh' : List (ShapeLetter I J)) (α : J → Fin N → κ) (s : κ) (y : Y) :
    evalShape R (sh ++ sh') α s y = evalShape R sh' α s (evalShape R sh α s y) := by
  simp only [evalShape, List.map_append, runWord_append]

theorem isLegalShape_append :
    IsLegalShape R (sh ++ sh') α s y ↔ IsLegalShape R sh α s y ∧
      IsLegalShape R sh' α s (evalShape R sh α s y) := by
  simp only [IsLegalShape, List.map_append, isLegalWord_append, evalShape]

/-- Legality of a shape, one move letter at a time: the block constant `α j` of each move letter is legal at the class where the letter is read. -/
theorem isLegalShape_iff :
    IsLegalShape R sh α s y ↔ ∀ p q l j, sh = p ++ .inl (l, j) :: q →
      S.IsLegal (evalShape R p α s y) (α j) := by
  induction sh generalizing y with
  | nil =>
    refine ⟨fun _ p q l j e => ?_, fun _ => trivial⟩
    exact absurd e.symm (by simp)
  | cons a sh ih =>
    have e0 : IsLegalShape R (a :: sh) α s y ↔
        IsLegalLetter S (instantiate α s a) y ∧ IsLegalShape R sh α s (evalShape R [a] α s y) :=
      Iff.rfl
    rw [e0, ih]
    constructor
    · rintro ⟨h1, h2⟩ (_ | ⟨t', p⟩) q l j e
      · obtain ⟨rfl, -⟩ := List.cons.inj e
        exact h1
      · obtain ⟨rfl, rfl⟩ := List.cons.inj e
        exact h2 p q l j rfl
    · intro h
      refine ⟨?_, fun p q l j e => h (a :: p) q l j (by subst e; rfl)⟩
      rcases a with ⟨l, j⟩ | b
      · exact h [] sh l j rfl
      · trivial

theorem IsLegalShape.of_grade_eq (h : IsLegalShape R sh α s y) (e : S.grade y' = S.grade y) :
    IsLegalShape R sh α s y' ∧ S.grade (evalShape R sh α s y') = S.grade (evalShape R sh α s y) :=
  IsLegalWord.of_grade_eq h e

/-- The defect word `sh(s + t)⁻¹ sh(s) sh(t)` of a shape that is additive at `y` runs back to `y`, as soon as `sh(s + t)` is legal at `y`. -/
theorem run_defectWord (hL : IsLegalShape R sh α (s + t) y) (h : IsAdditiveAt R sh α y) :
    runWord R (defectWord sh α s t) y = y := by
  rw [defectWord, runWord_append, runWord_append]
  change runWord R (Words.wordInv _) (evalShape R sh α s (evalShape R sh α t y)) = y
  rw [← h]
  exact hL.wordInv.2

end Singularity.Words.MoveSystem
