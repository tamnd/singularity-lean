/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Singularity.Monomialization.Valuation.ModelLimit
import Singularity.Statements.Fundamental

/-!
# Two facts on the models of Zariski

The models of `K/k` in the sense of Zariski are the finite sets of affine models of `Singularity/Statements/Fundamental.lean`, and a morphism of models that is the identity on `K` is a domination `ModelDominates W M`. This file proves two facts that the Lean work on Target T8 uses for its models, and with them the gluing of the charts of a proper model into a scheme for Proposition 4.2.5 of Volume 10 of the handbook.

## Main results

* `modelDominates_refl`: a model dominates itself, by the identity morphism.
* `hasLocalUniformization_top`: the trivial valuation of a function field has local uniformization. Its centre on each affine model is the generic point, and the local ring there is the function field. So each function field has an affine model.
-/

open IsLocalRing

namespace Singularity

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- **A model dominates itself.** Each chart lies in its own local ring at the centre of each valuation (`Singularity.Monomialization.subset_centerLocalRing`). -/
theorem modelDominates_refl (M : Set (Subalgebra k K)) : ModelDominates M M :=
  fun B hB V _ => ⟨B, hB, Monomialization.subset_centerLocalRing V B⟩

/-- **The trivial valuation `⊤` of a function field `K` over `k` has local uniformization.** Let `s` be a finite subset of `K`, and let `t` be a finite set that generates `K` as a field. Take `A = k[s, t]`. The centre of `⊤` on `Spec A` is the zero ideal, so the local ring at the centre is `K`, a field. -/
theorem hasLocalUniformization_top (hK : IsFunctionField k K) :
    HasLocalUniformization k (⊤ : ValuationSubring K) := by
  classical
  obtain ⟨t, ht⟩ := hK
  intro s _
  set A := Algebra.adjoin k ((s ∪ t : Finset K) : Set K)
  have hfrac : IsFractionRing A K := by
    refine IsFractionRing.of_field A K fun z => ?_
    have hz : z ∈ IntermediateField.adjoin k (t : Set K) := by
      rw [ht]
      exact IntermediateField.mem_top
    obtain ⟨x, hx, y, hy, rfl⟩ := IntermediateField.mem_adjoin_iff_div.mp hz
    have hle : Algebra.adjoin k (t : Set K) ≤ A :=
      Algebra.adjoin_mono (Finset.coe_subset.mpr Finset.subset_union_right)
    exact ⟨⟨x, hle hx⟩, ⟨y, hle hy⟩, rfl⟩
  have h : ∀ a : A, (a : K) ∈ (⊤ : ValuationSubring K) := fun a => ValuationSubring.mem_top _
  refine ⟨A, h, ⟨⟨s ∪ t, rfl⟩, hfrac⟩,
    fun x hx => Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_union_left t hx)), ?_⟩
  have hP : (valuationCenter (⊤ : ValuationSubring K) A h).primeCompl = nonZeroDivisors A := by
    ext a
    rw [Ideal.mem_primeCompl_iff, mem_nonZeroDivisors_iff_ne_zero]
    constructor
    · rintro ha rfl
      exact ha (Ideal.zero_mem _)
    · intro ha hmem
      have hne : (a : K) ≠ 0 := fun h0 => ha (Subtype.ext h0)
      rw [valuationCenter, Ideal.mem_comap, mem_maximalIdeal, mem_nonunits_iff] at hmem
      exact hmem (isUnit_iff_exists_inv.mpr
        ⟨⟨(a : K)⁻¹, ValuationSubring.mem_top _⟩, Subtype.ext (mul_inv_cancel₀ hne)⟩)
  have : IsLocalization (valuationCenter (⊤ : ValuationSubring K) A h).primeCompl K := by
    rw [hP]
    exact hfrac
  exact IsRegularLocalRing.of_ringEquiv (IsLocalization.algEquiv
    (valuationCenter (⊤ : ValuationSubring K) A h).primeCompl K
    (Localization.AtPrime (valuationCenter (⊤ : ValuationSubring K) A h))).toRingEquiv

end Singularity
