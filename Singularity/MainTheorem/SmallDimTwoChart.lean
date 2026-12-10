/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T8Completion
import Singularity.Valuation.T8ModelScheme
import Singularity.Valuation.T8Reductions
import Singularity.Valuation.T8RegularLocus
import Singularity.Valuation.Uniformization.TrdegTwoSplit

/-!
# A regular affine model from local uniformization

This file proves Step 2 of the proofs of Propositions 22.3.2 and 22.3.4 of Volume 10 from local uniformization, in place of the resolution of surfaces [Lip78]. Let `A ⊆ V` be an affine model of `K/k`. If `V` has local uniformization, then there is an affine model `A₀ ⊇ A` in `V` with `Spec A₀` regular.

Local uniformization gives an affine model `A₁ ⊇ A` in `V` whose local ring at the center of `V` is regular. The regular locus of `Spec A₁` is open (`T8RegularLocus.isOpen_regularLocus_of_fg`), so it contains a basic open set `D(b)` around the center of `V`. Then `v(b) = 1`, and `A₀ = A₁[1/b]` lies in `V`. Its spectrum is `D(b)`, which is regular: for each valuation `W ⊇ A₀`, the local rings of `A₀` and `A₁` at the center of `W` are equal, and the center of `W` on `Spec A₁` lies in `D(b)`.

## Main results

* `IsAffineModel.isFunctionField`: a field with an affine model is a function field.
* `exists_isRegularScheme_affineModel_of_hasLocalUniformization`: Step 2 for one valuation with local uniformization.
* `exists_isRegularScheme_affineModel_of_localUniformizationTrdegTwo`: Step 2 in transcendence degree two, from the hypothesis `LocalUniformizationTrdegTwo` (Volume 5, Proposition 3.1.2).

## References

* [Lip78] J. Lipman, *Desingularization of two-dimensional schemes*, Ann. of Math. 107 (1978) 151-207.
-/

open AlgebraicGeometry

universe u

namespace Singularity

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {V : ValuationSubring K}

/-- **A field with an affine model is a function field.** If `A = k[s]` is an affine model of `K/k`, then each element of `K` is a quotient of two elements of `A`, so `K = k(s)`. -/
theorem IsAffineModel.isFunctionField {A : Subalgebra k K} (hA : IsAffineModel A) :
    IsFunctionField k K := by
  obtain ⟨s, rfl⟩ := hA.1
  have := hA.2
  refine ⟨s, eq_top_iff.mpr fun x _ => ?_⟩
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := Algebra.adjoin k (s : Set K)) x
  exact div_mem (IntermediateField.algebra_adjoin_le_adjoin k _ a.2)
    (IntermediateField.algebra_adjoin_le_adjoin k _ b.2)

open T8Join T8Completion T8Reductions in
/-- **Step 2 of the proofs of Propositions 22.3.2 and 22.3.4, from local uniformization.** Let `V` be a valuation ring of `K` with local uniformization over `k`, and let `A ⊆ V` be an affine model. Then there is an affine model `A₀ ⊇ A` in `V` with `Spec A₀` regular.

Local uniformization gives an affine model `A₁ ⊇ A` in `V` with a regular local ring at the center of `V`. The regular locus of `Spec A₁` is open, so it contains a basic open set `D(b)` that contains the center. The chart `A₀ = A₁[1/b]` lies in `V`, and at the center of each valuation `W ⊇ A₀` it has the local ring of `A₁` at a point of `D(b)`, which is regular. -/
theorem exists_isRegularScheme_affineModel_of_hasLocalUniformization
    (hLU : HasLocalUniformization k V) {A : Subalgebra k K} (hA : IsAffineModel A)
    (hAV : ∀ a ∈ A, a ∈ V) :
    ∃ A₀ : Subalgebra k K, A ≤ A₀ ∧ IsAffineModel A₀ ∧ (∀ a ∈ A₀, a ∈ V) ∧
      IsRegularScheme (Spec (.of A₀)) := by
  obtain ⟨s, rfl⟩ := hA.1
  obtain ⟨A₁, h₁, hA₁, hsA₁, hreg⟩ :=
    hLU s fun x hx => hAV x (Algebra.subset_adjoin (Finset.mem_coe.mpr hx))
  -- A basic open set `D(b)` in the regular locus of `Spec A₁` that contains the center of `V`.
  let P : PrimeSpectrum A₁ := ⟨valuationCenter V A₁ h₁, inferInstance⟩
  have hP : P ∈ Singularity.Algebra.regularLocus A₁ :=
    Singularity.Algebra.mem_regularLocus.mpr hreg
  obtain ⟨_, ⟨b, rfl⟩, hPb, hbG⟩ :=
    (PrimeSpectrum.isTopologicalBasis_basic_opens).isOpen_iff.mp
      (T8RegularLocus.isOpen_regularLocus_of_fg A₁ hA₁.1) P hP
  have hPb' : b ∉ valuationCenter V A₁ h₁ := (PrimeSpectrum.mem_basicOpen _ _).mp hPb
  have hb1 : V.valuation (b : K) = 1 := by
    refine le_antisymm ((V.valuation_le_one_iff _).mpr (h₁ b)) (not_lt.mp fun hlt => ?_)
    exact hPb' (mem_valuationCenter_iff'.mpr hlt)
  have hb0 : (b : K) ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hb1
    exact zero_ne_one hb1
  have hbV : (b : K)⁻¹ ∈ V :=
    (V.valuation_le_one_iff _).mp (by rw [map_inv₀, hb1, inv_one])
  -- The chart `A₀ = A₁[1/b]`.
  set A₀ : Subalgebra k K := A₁ ⊔ Algebra.adjoin k (({(b : K)⁻¹} : Finset K) : Set K)
  have hI : ∀ y ∈ ({(b : K)⁻¹} : Finset K), y ≠ 0 ∧ y⁻¹ ∈ A₁ := by
    intro y hy
    rw [Finset.mem_singleton.mp hy, inv_inv]
    exact ⟨inv_ne_zero hb0, b.2⟩
  have hA₀V : ∀ d : A₀, (d : K) ∈ V := by
    refine sup_subset_valuationSubring h₁
      (forall_mem_adjoin (fun c => h₁ ⟨_, A₁.algebraMap_mem c⟩) fun y hy => ?_)
    rw [Finset.coe_singleton, Set.mem_singleton_iff] at hy
    rw [hy]
    exact hbV
  refine ⟨A₀, (Algebra.adjoin_le hsA₁).trans le_sup_left,
    isAffineModel_sup hA₁ (Subalgebra.fg_adjoin_finset _), fun a ha => hA₀V ⟨a, ha⟩, ?_⟩
  -- At the center of each valuation `W ⊇ A₀`, the chart `A₀` has the local ring of `A₁`.
  rw [T8ModelScheme.isRegularScheme_spec_iff_forall_valuation]
  intro W hW
  have hW₁ : ∀ a : A₁, (a : K) ∈ W := fun a => hW ⟨a, Algebra.mem_sup_left a.2⟩
  have hbW : (b : K)⁻¹ ∈ W :=
    hW ⟨_, Algebra.mem_sup_right (Algebra.subset_adjoin (by simp))⟩
  have hQb : (⟨valuationCenter W A₁ hW₁, inferInstance⟩ : PrimeSpectrum A₁) ∈
      PrimeSpectrum.basicOpen b := by
    have hunit : IsUnit (⟨b, hW₁ b⟩ : W) :=
      IsUnit.of_mul_eq_one ⟨(b : K)⁻¹, hbW⟩ (Subtype.ext (mul_inv_cancel₀ hb0))
    have hb1W : W.valuation (b : K) = 1 := (W.valuation_eq_one_iff _).mp hunit
    refine (PrimeSpectrum.mem_basicOpen _ _).mpr fun hbW' => ?_
    have hlt : W.valuation (b : K) < 1 := mem_valuationCenter_iff'.mp hbW'
    rw [hb1W] at hlt
    exact lt_irrefl _ hlt
  have hle : A₀ ≤ centerLocalSubalgebra W A₁ := sup_adjoin_le_centerLocalSubalgebra hI hW
  have hsub : (A₀ : Set K) ⊆ centerLocalRing W A₁ := by
    rw [← coe_centerLocalSubalgebra]
    exact hle
  have hcl : centerLocalRing W A₁ = centerLocalRing W A₀ :=
    (centerLocalRing_eq_of_le (le_sup_left : A₁ ≤ A₀) hsub).symm
  have hregW : IsRegularLocalRing (Localization.AtPrime (valuationCenter W A₁ hW₁)) :=
    Singularity.Algebra.mem_regularLocus.mp (hbG hQb)
  exact isRegularLocalRing_of_centerLocalRing_eq hW₁ hW hcl hregW

/-- **Step 2 of the proofs of Propositions 22.3.2 and 22.3.4 in transcendence degree two.** Let `trdeg_k K = 2`, let `V` be a valuation ring of `K` and `A ⊆ V` an affine model. Assume `LocalUniformizationTrdegTwo` (Volume 5, Proposition 3.1.2), which the library does not prove. Then there is an affine model `A₀ ⊇ A` in `V` with `Spec A₀` regular. The field `K` is a function field, since it has an affine model, and `V` contains `k`, since it contains `A`. -/
theorem exists_isRegularScheme_affineModel_of_localUniformizationTrdegTwo
    (H : LocalUniformizationTrdegTwo.{u}) (htr : Algebra.trdeg k K = 2) {A : Subalgebra k K}
    (hA : IsAffineModel A) (hAV : ∀ a ∈ A, a ∈ V) :
    ∃ A₀ : Subalgebra k K, A ≤ A₀ ∧ IsAffineModel A₀ ∧ (∀ a ∈ A₀, a ∈ V) ∧
      IsRegularScheme (Spec (.of A₀)) := by
  let _ : Algebra k V :=
    ((algebraMap k K).codRestrict V.toSubring fun c => hAV _ (A.algebraMap_mem c)).toAlgebra
  have : IsScalarTower k V K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact exists_isRegularScheme_affineModel_of_hasLocalUniformization
    (H k K hA.isFunctionField htr V) hA hAV

end Singularity
