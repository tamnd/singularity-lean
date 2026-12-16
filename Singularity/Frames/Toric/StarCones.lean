/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.Toric.ProjectiveFan

/-!
# The cones of a star subdivision inside a cone

This file proves the second claim of Theorem 6.4.5(1) of Volume 10. Let `F` be a fan, `v` an integer vector and `σ ∈ F`.

* If `v ∉ σ`, the cones of `F^*(v)` contained in `σ` are the faces of `σ` (`setOf_starSubdivision_le_of_notMem`).
* If `v ∈ σ`, they are the faces `τ` of `σ` with `v ∉ τ` and the cones `⟨τ, v⟩` for such `τ` (`setOf_starSubdivision_le_of_mem`). This is the description of Step 3 of the proof in the book.
* On such a cone `⟨τ, v⟩` the support function `φ_v = starHeight F v` of (6.4.3) is a rational linear form `g` with `g(v) = 1`, and `g ≥ φ_v` on `σ` (`exists_starHeight_eq_dotProduct`).

## The proof

A cone `ρ ∈ F` inside `σ ∈ F` is the face `ρ ∩ σ` of `σ`, by the intersection axiom of a fan. A cone `⟨τ, v⟩` inside `σ` has `τ ⊆ σ` and `v ∈ σ`, so it does not occur when `v ∉ σ`, and otherwise `τ` is a face of `σ`. Conversely a face of `σ` is a cone of `F`, as `F` is closed under faces, and it lies in `σ`. The linear form is the form of `exists_height_functional_of_isFan`. Its value `a = g(v)` is `φ_v(v)`, and `a ≥ 1` since `v - v = 0 ∈ σ`. As `v - a v ∈ σ`, we get `a (1 - a) = g(v - a v) ≥ φ_v(v - a v) ≥ 0`, so `a = 1`.

## The facet form

The book states the case `v ∈ σ` with the facets of `σ`: the cones are the faces of the cones `⟨F, v⟩` for the facets `F ∌ v`, and `φ_v` is `m_F = n_F / n_F(v)` on `⟨F, v⟩`. This file states the equivalent description by faces from Step 3 of the proof, and gives a linear form on `⟨τ, v⟩` for every face `τ ∌ v`, a facet or not. The facet form is derived from it in `Singularity/Frames/Toric/StarFacets.lean` (`Toric.setOf_starSubdivision_le_of_mem_eq_facets`, `Toric.starHeight_eq_div_of_isFace`).

## Main results

* `Toric.setOf_starSubdivision_le_of_notMem`: the cones of `F^*(v)` inside a cone `σ ∌ v`.
* `Toric.setOf_starSubdivision_le_of_mem`: the cones of `F^*(v)` inside a cone `σ ∋ v`.
* `Toric.exists_starHeight_eq_dotProduct`: `φ_v` is linear on `⟨τ, v⟩`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open scoped Matrix

namespace Singularity

namespace Toric

variable {r : ℕ} {F : Set (PointedCone ℝ (Fin r → ℝ))}

/-- In a fan, a cone of `F` contained in a cone `σ ∈ F` is a face of `σ`. -/
lemma isFace_of_le_of_isFan (hF : IsFan F) {ρ σ : PointedCone ℝ (Fin r → ℝ)} (hρ : ρ ∈ F)
    (hσ : σ ∈ F) (h : ρ ≤ σ) : IsFace ρ σ := by
  have := (hF.2.2.2 ρ hρ σ hσ).2
  rwa [inf_eq_left.mpr h] at this

/-- Theorem 6.4.5(1), second claim, for a cone `σ ∈ F` with `v ∉ σ`: the cones of `F^*(v)` contained in `σ` are the faces of `σ`. -/
theorem setOf_starSubdivision_le_of_notMem (hF : IsFan F) {v : Fin r → ℤ}
    {σ : PointedCone ℝ (Fin r → ℝ)} (hσ : σ ∈ F) (hx : toReal v ∉ σ) :
    {ρ | ρ ∈ starSubdivision F v ∧ ρ ≤ σ} = {τ | IsFace τ σ} := by
  ext ρ
  refine ⟨?_, fun h => ⟨Or.inl ⟨hF.2.2.1 σ hσ ρ h, fun hρ => hx (h.le hρ)⟩, h.le⟩⟩
  rintro ⟨⟨hρ, -⟩ | ⟨τ, -, -, -, rfl⟩, hle⟩
  · exact isFace_of_le_of_isFan hF hρ hσ hle
  · exact absurd (hle (Submodule.mem_sup_right (mem_hull_singleton_self _))) hx

/-- Theorem 6.4.5(1), second claim, for a cone `σ ∈ F` with `v ∈ σ`: the cones of `F^*(v)` contained in `σ` are the faces `τ` of `σ` with `v ∉ τ` and the cones `⟨τ, v⟩` for such `τ`. -/
theorem setOf_starSubdivision_le_of_mem (hF : IsFan F) {v : Fin r → ℤ}
    {σ : PointedCone ℝ (Fin r → ℝ)} (hσ : σ ∈ F) (hx : toReal v ∈ σ) :
    {ρ | ρ ∈ starSubdivision F v ∧ ρ ≤ σ} =
      {τ | IsFace τ σ ∧ toReal v ∉ τ} ∪
        {ρ | ∃ τ, IsFace τ σ ∧ toReal v ∉ τ ∧ ρ = τ ⊔ PointedCone.hull ℝ {toReal v}} := by
  ext ρ
  constructor
  · rintro ⟨⟨hρ, hxρ⟩ | ⟨τ, hτ, hxτ, -, rfl⟩, hle⟩
    · exact Or.inl ⟨isFace_of_le_of_isFan hF hρ hσ hle, hxρ⟩
    · exact Or.inr ⟨τ, isFace_of_le_of_isFan hF hτ hσ (le_trans le_sup_left hle), hxτ, rfl⟩
  · rintro (⟨hρ, hxρ⟩ | ⟨τ, hτ, hxτ, rfl⟩)
    · exact ⟨Or.inl ⟨hF.2.2.1 σ hσ ρ hρ, hxρ⟩, hρ.le⟩
    · exact ⟨Or.inr ⟨τ, hF.2.2.1 σ hσ τ hτ, hxτ, ⟨σ, hσ, hτ.le, hx⟩, rfl⟩,
        sup_le hτ.le (hull_singleton_le hx)⟩

/-- Theorem 6.4.5(1), the support function on a cone of `F^*(v)`: for a face `τ` of a cone `σ ∈ F` with `v ∈ σ` and `v ∉ τ`, there is a rational form `g` with `g(v) = 1` and `g ≥ φ_v` on `σ` that equals `φ_v = starHeight F v` on `⟨τ, v⟩`. -/
theorem exists_starHeight_eq_dotProduct (hF : IsFan F) {v : Fin r → ℤ}
    {σ τ : PointedCone ℝ (Fin r → ℝ)} (hσ : σ ∈ F) (hx : toReal v ∈ σ) (hτ : IsFace τ σ)
    (hxτ : toReal v ∉ τ) :
    ∃ g : Fin r → ℚ, ratToReal g ⬝ᵥ toReal v = 1 ∧
      (∀ u ∈ σ, starHeight F (toReal v) u ≤ ratToReal g ⬝ᵥ u) ∧
      ∀ u ∈ τ ⊔ PointedCone.hull ℝ {toReal v}, starHeight F (toReal v) u = ratToReal g ⬝ᵥ u := by
  have hv : toReal v ≠ 0 := fun h => hxτ (by rw [h]; exact zero_mem τ)
  obtain ⟨g, hg⟩ := exists_height_functional_of_isFan hF hv hσ hx hτ hxτ
  have heq : ∀ u ∈ τ ⊔ PointedCone.hull ℝ {toReal v},
      starHeight F (toReal v) u = ratToReal g ⬝ᵥ u := fun u hu =>
    ((hg u (sup_le hτ.le (hull_singleton_le hx) hu)).2.1.mpr hu).symm
  refine ⟨g, ?_, fun u hu => (hg u hu).1, heq⟩
  set a := starHeight F (toReal v) (toReal v) with ha
  have hga : ratToReal g ⬝ᵥ toReal v = a :=
    (heq _ (Submodule.mem_sup_right (mem_hull_singleton_self _))).symm
  obtain ⟨h1, h2⟩ := starHeight_spec_of_isFan hF hv hσ hx hx
  have hone : 1 ≤ a := h2 1 zero_le_one (by rw [one_smul, sub_self]; exact zero_mem σ)
  have hle := (hg _ h1).1
  rw [dotProduct_sub, dotProduct_smul, hga, smul_eq_mul] at hle
  have h0 := starHeight_nonneg F (toReal v) (toReal v - a • toReal v)
  rw [hga]
  refine le_antisymm ?_ hone
  nlinarith
