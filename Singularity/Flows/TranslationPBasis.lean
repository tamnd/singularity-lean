/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.FieldTheory.RatFunc.IntermediateField
import Singularity.Control.TaylorLocus
import Singularity.Flows.Translation

/-!
# The translation is polynomial on a `p`-basis

This file proves condition (F5) of Example 18.3.9 of Volume 10 in the abstract form of `Singularity.Flows.Translation`. Let `F` be an F-finite field of characteristic `p` with a finite `p`-basis `B`. By Theorem 3.2.4(a), applied to the transcendental element `Y`, the set `B ∪ {Y}` is a `p`-basis of `F(Y)`. The translation `θ(g)(t) = g(Y + t)` fixes `B` and sends `Y` to `Y + t`, so it is polynomial on this `p`-basis. With Steps 2 to 4 this makes the translation an approximate additive flow.

## Main results

* `Singularity.RatFuncTranslation.isPBasis_image_union_X`: Theorem 3.2.4(a) for `F(Y)`, the `p`-basis `B ∪ {Y}`.
* `Singularity.RatFuncTranslation.isFFiniteField_ratFunc`: `F(Y)` is F-finite if `F` is.
* `Singularity.RatFuncTranslation.exists_isAbsolutePBasis_translate`: condition (F5) for the translation.
* `Singularity.RatFuncTranslation.translation_isApproximateAdditiveFlow`: Example 18.3.9(5) in abstract form, the translation is an approximate additive flow of radius `ρ`.
-/

open Polynomial NNReal Singularity.Algebra

noncomputable section

namespace Singularity

namespace RatFuncTranslation

section PBasis

variable {F : Type*} [Field F] {p : ℕ} [Fact p.Prime] [CharP F p]

/-- Theorem 3.2.4(a) for `F(Y)`: a finite `p`-basis `B` of `F`, together with `Y`, is a `p`-basis of `F(Y)`. -/
theorem isPBasis_image_union_X [DecidableEq (RatFunc F)] {B : Finset F}
    (hB : IsPBasis (⊥ : Subfield F) p B) :
    IsPBasis (⊥ : Subfield (RatFunc F)) p
      (B.image (algebraMap F (RatFunc F)) ∪ {(RatFunc.X : RatFunc F)}) := by
  have ht : AlgebraicIndependent F fun _ : Unit => (RatFunc.X : RatFunc F) :=
    algebraicIndependent_unique_type_iff.2 RatFunc.transcendental_X
  have htop : IntermediateField.adjoin F (Set.range fun _ : Unit => (RatFunc.X : RatFunc F)) =
      ⊤ := by
    rw [Set.range_const]
    exact RatFunc.adjoin_X
  have : Algebra.IsSeparable
      (IntermediateField.adjoin F (Set.range fun _ : Unit => (RatFunc.X : RatFunc F)))
      (RatFunc F) :=
    ⟨fun g => _root_.isSeparable_algebraMap
      (⟨g, htop ▸ trivial⟩ : IntermediateField.adjoin F _)⟩
  simpa using (isPBasis_union_of_algebraicIndependent ht hB).1

/-- If `F` is F-finite, so is `F(Y)`. -/
theorem isFFiniteField_ratFunc (hF : IsFFiniteField F p) : IsFFiniteField (RatFunc F) p := by
  classical
  obtain ⟨B, hB⟩ := isFFiniteField_iff_hasPBasis.1 hF
  exact isFFiniteField_iff_hasPBasis.2 ⟨_, isPBasis_image_union_X hB⟩

/-- Example 18.3.9, condition (F5): if `F` is F-finite, the translation sends each member of a finite `p`-basis of `F(Y)` to a polynomial. The `p`-basis is `B ∪ {Y}` for a `p`-basis `B` of `F`, with `θ(b) = b` and `θ(Y) = Y + t`. -/
theorem exists_isAbsolutePBasis_translate (hF : IsFFiniteField F p) :
    ∃ (d : ℕ) (τ : Fin d → RatFunc F), IsAbsolutePBasis p τ ∧
      ∀ i, ∃ P : (RatFunc F)[X], translate (τ i) = (P : PowerSeries (RatFunc F)) := by
  classical
  obtain ⟨B, hB⟩ := isFFiniteField_iff_hasPBasis.1 hF
  set S := B.image (algebraMap F (RatFunc F)) ∪ {(RatFunc.X : RatFunc F)}
  refine ⟨S.card, _, ((isAbsolutePBasis_iff_isPBasis p S).2
    (isPBasis_image_union_X hB)).comp_equiv S.equivFin.symm, fun i => ?_⟩
  rcases Finset.mem_union.1 (S.equivFin.symm i).2 with hb | hb
  · obtain ⟨a, -, ha⟩ := Finset.mem_image.1 hb
    refine ⟨C (algebraMap F[X] (RatFunc F) (C a)), ?_⟩
    rw [Function.comp_apply, ← ha, RatFunc.algebraMap_eq_C, ← RatFunc.algebraMap_C,
      translate_algebraMap_C, Polynomial.coe_C]
  · refine ⟨C (algebraMap F[X] (RatFunc F) X) + X, ?_⟩
    rw [Function.comp_apply, Finset.mem_singleton.1 hb, ← RatFunc.algebraMap_X,
      translate_algebraMap_X, Polynomial.coe_add, Polynomial.coe_C, Polynomial.coe_X]

end PBasis

section Valued

variable {F : Type*} [Field F] {K : Type*} [Field K] {φ : F →+* K} {y : K}
  (hy : ∀ P : F[X], P ≠ 0 → eval₂ φ y P ≠ 0) {v : Valuation K ℝ≥0} {ρ : ℝ≥0}

/-- Example 18.3.9(5): under the hypotheses of `translation_isApproximateFlow`, if `F` is F-finite of characteristic `p`, the translation is an approximate additive flow of radius `ρ`. Condition (F4) is `translation_tendsto` and (F5) is `exists_isAbsolutePBasis_translate`. -/
theorem translation_isApproximateAdditiveFlow [IsAlgClosed K] [DecidableEq K] {p : ℕ}
    [Fact p.Prime] [CharP F p] (hF : IsFFiniteField F p) (hρ : 0 < ρ)
    (hdist : ∀ P : F[X], P ≠ 0 → ∀ α ∈ (P.map φ).roots, ρ < v (y - α))
    (hsharp : ∀ Λ₁, ρ < Λ₁ → ∃ P : F[X], P ≠ 0 ∧ ∃ α₀ ∈ (P.map φ).roots, v (y - α₀) ≤ Λ₁ ∧
      ∀ α ∈ (P.map φ).roots.erase α₀, v (y - α₀) < v (y - α)) :
    IsApproximateAdditiveFlow p (v.comap (ev φ y hy)) translate ρ where
  toIsApproximateFlow := translation_isApproximateFlow hy hρ hdist hsharp
  tendsto g := translation_tendsto hy hdist g
  polynomial := exists_isAbsolutePBasis_translate hF

end Valued

end RatFuncTranslation

end Singularity
