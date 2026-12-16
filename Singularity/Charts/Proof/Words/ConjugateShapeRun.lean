/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.Words.CommutatorShape
import Singularity.Charts.Proof.Words.EvalShape

/-!
# Runs of conjugate shapes past a move

Block B3.2a of route R1 for Statement C, issue #1435. Running a word of moves with one tuple per
letter is running its conjugating word. Suppose a legal move `(l, c)` exchanges the runs of two
conjugating words with generic parameters on a fibre of `grade`. Then it also exchanges the runs
of the two conjugate shapes `C ⬝ sh ⬝ C⁻¹` built on them, provided `sh` keeps the grade.

## Main results

* `Words.MoveSystem.evalWord_eq_runWord_conjugatingWord`
* `Words.MoveSystem.evalShape_conjugateShape_mv`: a move that exchanges the conjugating words
  exchanges the conjugate shapes.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open Set

namespace Singularity.Words

variable {I J κ : Type*} {N r : ℕ}

namespace MoveSystem

variable {F 𝒜 Y Ξ : Type*} [Field F] [Field κ] [Algebra F κ] [Group 𝒜] [MulAction 𝒜 Y]
  [MulAction 𝒜 Ξ] {n : ℕ} {S : MoveSystem F κ 𝒜 Y Ξ I N n} {i₀ : I} {j₀ : Fin N}
  {R : S.AdditiveFamily i₀ j₀} {y : Y} {B : Set κ} {ℓ : Fin r → I × Bool} {m : ℕ}

/-- Running the word `u` with the tuples `a` is running the conjugating word of `u` at `a`. -/
theorem evalWord_eq_runWord_conjugatingWord (R : S.AdditiveFamily i₀ j₀) (u : List (I × Bool))
    (a : Fin u.length → Fin N → κ) (y : Y) :
    S.evalWord u a y = runWord R (conjugatingWord u.get a) y := by
  induction u generalizing y with
  | nil => rfl
  | cons l u ih =>
    rw [evalWord_cons, ih, conjugatingWord_succ (r := u.length)]
    rfl

/-- The runs of a commutator shape at generic block constants keep the grade. -/
theorem IsCommutatorShape.grade_runWord {sh : List (ShapeLetter I J)}
    (hP : IsCommutatorShape R sh m) {β : J → Fin N → κ}
    (hβ : IsGenericFamilyOver F (S.defField (S.grade y) : Set κ) β) (s : κ) :
    S.grade (runWord R (sh.map (instantiate β s)) y) = S.grade y := by
  obtain ⟨φ, zs, -, -, -, -, hl⟩ := hP y β hβ
  rw [← ((hl s).1 y rfl).2]
  exact (hl s).grade_apply rfl

/-- **A move past conjugate shapes.** Let `α` and `α'` be generic over `B`, with the same block
constants for `sh`. Suppose the legal move `(l, c)` carries the run of the conjugating word at
`α'` to the run of the conjugating word at `α`, on the fibre of `grade` through `y`. Then it does
the same for the conjugate shapes of `sh`. -/
theorem evalShape_conjugateShape_mv {sh : List (ShapeLetter I J)} (hP : IsCommutatorShape R sh m)
    {l : I × Bool} {c : Fin N → κ} (hc : S.IsLegal y c)
    (hL : (S.defField (S.grade y) : Set κ) ⊆ B) (hcB : range c ⊆ B)
    {α α' : Fin r ⊕ J → Fin N → κ} (hα : IsGenericFamilyOver F B α)
    (hα' : IsGenericFamilyOver F B α') (e : (fun j => α (.inr j)) = fun j => α' (.inr j))
    (hu : ∀ y', S.grade y' = S.grade y → runWord R (conjugatingWord ℓ fun k => α' (.inl k)) y' =
      runWord R (conjugatingWord ℓ fun k => α (.inl k)) (S.mv l c y'))
    (s : κ) {y' : Y} (hy : S.grade y' = S.grade y) :
    evalShape R (conjugateShape ℓ sh) α s (S.mv l c y') =
      S.mv l c (evalShape R (conjugateShape ℓ sh) α' s y') := by
  obtain ⟨ha, -⟩ := isGenericFamilyOver_sum_iff.1 hα
  obtain ⟨ha', hβ⟩ := isGenericFamilyOver_sum_iff.1 hα'
  simp only [evalShape_eq_runWord, map_instantiate_conjugateShape, runWord_append]
  rw [e, ← hu y' hy]
  set a := fun k => α (.inl k)
  set a' := fun k => α' (.inl k)
  set β := fun j => α' (.inr j)
  have hB : B ⊆ (AlgebraicIndependent.matroid F κ).closure B :=
    (AlgebraicIndependent.matroid F κ).subset_closure B (subset_univ _)
  -- the conjugating word at `a'` is legal at `y'`, and `sh` keeps the grade after it
  have hL' : (S.defField (S.grade y') : Set κ) ⊆ (AlgebraicIndependent.matroid F κ).closure B := by
    rw [hy]
    exact hL.trans hB
  have u1 := (isLegalWord_conjugatingWord (R := R) (ℓ := ℓ) (ha'.of_subset_closure hL')).1
  have hβ' : IsGenericFamilyOver F
      (S.defField (S.grade (runWord R (conjugatingWord ℓ a') y')) : Set κ) β :=
    (isGenericTupleOver_intermediateField_iff _).2
      (algebraicIndependent_defField_runWord_conjugatingWord hL' ha' hβ)
  obtain ⟨-, v2, v3⟩ := u1.wordInv_of_grade_eq (hP.grade_runWord hβ' s)
  generalize runWord R (wordInv (conjugatingWord ℓ a'))
    (runWord R (sh.map (instantiate β s)) (runWord R (conjugatingWord ℓ a') y')) = y'' at v2 v3 ⊢
  have hy'' : S.grade y'' = S.grade y := v2.trans hy
  have hc'' : S.IsLegal y'' c := by
    unfold IsLegal
    rw [hy'']
    exact hc
  have hLm : (S.defField (S.grade (S.mv l c y'')) : Set κ) ⊆
      (AlgebraicIndependent.matroid F κ).closure B := by
    refine (S.defField_move_subset_closure l hc'').trans
      ((AlgebraicIndependent.matroid F κ).closure_subset_closure_of_subset_closure ?_)
    rw [hy'']
    exact union_subset (hL.trans hB) (hcB.trans hB)
  have u2 := (isLegalWord_conjugatingWord (R := R) (ℓ := ℓ) (ha.of_subset_closure hLm)).1
  rw [← v3, hu y'' hy'', u2.wordInv.2]

end MoveSystem

end Singularity.Words
