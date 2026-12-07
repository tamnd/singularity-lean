/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.AlgebraicGeometry.ValuativeCriterion
import Singularity.Link.Restrict
import Singularity.Link.ValuationRing

/-!
# Points of the link over a model

This file proves the surjectivity half of Theorem 7.3.5 of Volume 10. Let `p : Y ⟶ X` be universally closed and an isomorphism over an open set `U` that contains the complement of `V(π)`. Every point of the normalized link `L(X, π)` is the restriction of a point of `L(Y, π 𝒪_Y)`.

The proof is the valuative criterion. A point `w` of `L(X, π)` is a morphism `Spec κ(ξ_w)° ⟶ X` (`BethPoint.toSpec`). Since `|π|_w ≠ 0`, the morphism `Spec κ(ξ_w) ⟶ X` lands in `U` (`BethPoint.range_toSpecField_subset`), so it lifts to `Y` through the inverse of `p` over `U`. The valuative criterion for the universally closed map `p` then lifts `Spec κ(ξ_w)° ⟶ X` to `Y`, and the lift is a point of `Y^beth` over `w` (`BethPoint.liesOver_ofSpec`).

## Main results

* `Singularity.exists_lift_of_isIso_morphismRestrict`: a morphism into `X` that lands in `U` lifts to `Y` when `p` is an isomorphism over `U`.
* `Singularity.eq_of_comp_eq_of_isIso_morphismRestrict`: such a lift is unique.
* `Singularity.BethPoint.exists_toSpec_lift`: the valuative criterion for `w` with `|π|_w ≠ 0`.
* `Singularity.LinkPoint.comap_surjective`: the restriction map `L(Y, π 𝒪_Y) → L(X, π)` is surjective.
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace Singularity

variable {X Y T : Scheme.{u}}

/-- If `p : Y ⟶ X` is an isomorphism over `U`, a morphism `g : T ⟶ X` whose image lies in `U` lifts
to `Y`. -/
theorem exists_lift_of_isIso_morphismRestrict (p : Y ⟶ X) {U : X.Opens} [IsIso (p ∣_ U)]
    (g : T ⟶ X) (hg : Set.range g ⊆ U) : ∃ h : T ⟶ Y, h ≫ p = g := by
  refine ⟨IsOpenImmersion.lift U.ι g (by rwa [Scheme.Opens.range_ι]) ≫ inv (p ∣_ U) ≫
    (p ⁻¹ᵁ U).ι, ?_⟩
  rw [Category.assoc, Category.assoc, ← morphismRestrict_ι, IsIso.inv_hom_id_assoc,
    IsOpenImmersion.lift_fac]

/-- If `p : Y ⟶ X` is an isomorphism over `U`, two morphisms `g₁, g₂ : T ⟶ Y` with the same
composite with `p`, whose image lies over `U`, are equal. -/
theorem eq_of_comp_eq_of_isIso_morphismRestrict (p : Y ⟶ X) {U : X.Opens} [IsIso (p ∣_ U)]
    {g₁ g₂ : T ⟶ Y} (h : g₁ ≫ p = g₂ ≫ p) (hr : Set.range (g₁ ≫ p) ⊆ U) : g₁ = g₂ := by
  have hr₁ : Set.range g₁ ⊆ Set.range (p ⁻¹ᵁ U).ι := by
    rintro _ ⟨t, rfl⟩
    rw [Scheme.Opens.range_ι]
    exact hr ⟨t, rfl⟩
  have hr₂ : Set.range g₂ ⊆ Set.range (p ⁻¹ᵁ U).ι := by
    rintro _ ⟨t, rfl⟩
    rw [Scheme.Opens.range_ι]
    exact (h ▸ hr) ⟨t, rfl⟩
  rw [← IsOpenImmersion.lift_fac _ _ hr₁, ← IsOpenImmersion.lift_fac _ _ hr₂]
  congr 1
  rw [← cancel_mono (p ∣_ U), ← cancel_mono U.ι, Category.assoc, Category.assoc,
    morphismRestrict_ι, ← Category.assoc, ← Category.assoc, IsOpenImmersion.lift_fac,
    IsOpenImmersion.lift_fac, h]

namespace BethPoint

/-- The valuative criterion at a point `w` of `X^beth` with `|π|_w ≠ 0`: if `p : Y ⟶ X` is
universally closed and an isomorphism over an open set `U` that contains the complement of `V(π)`,
then `Spec κ(ξ_w)° ⟶ X` lifts to `Y`. -/
theorem exists_toSpec_lift (p : Y ⟶ X) [UniversallyClosed p] {U : X.Opens} [IsIso (p ∣_ U)]
    {π : X.IdealSheafData} (hU : (π.support : Set X)ᶜ ⊆ U) (w : BethPoint X)
    (hw : w.idealNorm π ≠ 0) :
    ∃ l : Spec (CommRingCat.of w.valuationRing) ⟶ Y, l ≫ p = w.toSpec := by
  obtain ⟨i₁, hi₁⟩ :=
    exists_lift_of_isIso_morphismRestrict p w.toSpecField ((w.range_toSpecField_subset hw).trans hU)
  have hE : ValuativeCriterion.Existence p := by
    have h := ‹UniversallyClosed p›
    rw [UniversallyClosed.eq_valuativeCriterion] at h
    exact h.1
  let S : ValuativeCommSq p :=
    { R := w.valuationRing
      K := w.ValuationField
      i₁ := i₁
      i₂ := w.toSpec
      commSq := ⟨by rw [hi₁, map_toSpec]⟩ }
  obtain ⟨⟨l, -, hl⟩⟩ := (hE S).exists_lift
  exact ⟨l, hl⟩

end BethPoint

namespace LinkPoint

/-- The surjectivity half of Theorem 7.3.5: if `p : Y ⟶ X` is universally closed and an isomorphism
over an open set `U` that contains the complement of `V(π)`, then every point of `L(X, π)` is the
restriction of a point of `L(Y, π 𝒪_Y)`. -/
theorem comap_surjective (p : Y ⟶ X) [UniversallyClosed p] {U : X.Opens} [IsIso (p ∣_ U)]
    {π : X.IdealSheafData} (hU : (π.support : Set X)ᶜ ⊆ U) :
    Function.Surjective (comap (π := π) p) := fun w => by
  have hw : w.idealNorm π ≠ 0 := by
    rw [w.idealNorm_boundary]
    exact (Real.exp_pos _).ne'
  obtain ⟨l, hl⟩ := w.toBethPoint.exists_toSpec_lift p hU hw
  obtain ⟨v, -, hv⟩ := exists_comap_eq_of_liesOver (BethPoint.liesOver_ofSpec w.toBethPoint l hl)
  exact ⟨v, hv⟩

end LinkPoint

end Singularity
