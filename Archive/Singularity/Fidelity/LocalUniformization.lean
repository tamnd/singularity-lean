/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.Valuation.ZariskiModel

/-!
# Fidelity of the statements of local uniformization

The definition `HasLocalUniformization` of `Singularity/Statements/LocalUniformization.lean` must not be empty, and the condition on the model must not be vacuous. This file checks both, in the style of spec 06.3. The trivial valuation of a function field has local uniformization by `Singularity.hasLocalUniformization_top` of `Singularity/Monomialization/Valuation/ZariskiModel.lean`, so the definition is not empty.

* `algebraMap_mem_of_hasLocalUniformization`: a valuation subring with local uniformization over `k` contains `k`.
* `isFunctionField_of_hasLocalUniformization`: if a valuation subring of `K` has local uniformization over `k`, then `K` is finitely generated over `k`. So no valuation of a field that is not finitely generated over `k` has local uniformization.
* `exists_regularCenter_of_hasLocalUniformization`: local uniformization implies the weak form, in which the center is regular on one affine model. The converse is not known in general.
-/

open IsLocalRing

namespace Singularity.Fidelity

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- A valuation subring with local uniformization over `k` contains the image of `k`, because it contains a `k`-subalgebra. Apply the definition to the empty set. -/
theorem algebraMap_mem_of_hasLocalUniformization {V : ValuationSubring K}
    (h : HasLocalUniformization k V) (a : k) : algebraMap k K a ∈ V := by
  obtain ⟨A, hAV, -, -, -⟩ := h ∅ (by simp)
  exact hAV ⟨algebraMap k K a, A.algebraMap_mem a⟩

/-- If a valuation subring of `K` has local uniformization over `k`, then `K` is a function field over `k`: the generators of the model of the empty set generate `K` as a field. -/
theorem isFunctionField_of_hasLocalUniformization {V : ValuationSubring K}
    (h : HasLocalUniformization k V) : IsFunctionField k K := by
  obtain ⟨A, -, ⟨⟨s, hs⟩, hA⟩, -, -⟩ := h ∅ (by simp)
  refine ⟨s, eq_top_iff.mpr fun x _ => ?_⟩
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := A) x
  have hle : ∀ c : A, (c : K) ∈ IntermediateField.adjoin k (s : Set K) := fun c =>
    IntermediateField.algebra_adjoin_le_adjoin k _ (by rw [hs]; exact c.2)
  exact div_mem (hle a) (hle b)

/-- Local uniformization implies the weak form: there is one affine model `A ⊆ V` of `K/k` such that the localization of `A` at the center of `V` is a regular local ring. Apply the definition to the empty set. The converse is not known in general. -/
theorem exists_regularCenter_of_hasLocalUniformization {V : ValuationSubring K}
    (h : HasLocalUniformization k V) :
    ∃ (A : Subalgebra k K) (hA : ∀ a : A, (a : K) ∈ V), IsAffineModel A ∧
      IsRegularLocalRing (Localization.AtPrime (valuationCenter V A hA)) := by
  obtain ⟨A, hA, hmod, -, hreg⟩ := h ∅ (by simp)
  exact ⟨A, hA, hmod, hreg⟩

end Singularity.Fidelity
