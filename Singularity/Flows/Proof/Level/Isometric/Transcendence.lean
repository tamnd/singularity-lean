/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Level.IsometricDefs

/-!
# The base field of a level

This file is step F26-12 of item F26 of the plan for Statement F (issue #1434), the step `Singularity.Model.BaseFieldTranscendence`. Let `t_0, ..., t_{n-1}` be a transcendence basis of `K` over `k` such that `K` is separable over `k(t)`, and let `j ≤ n`. Over the base field `F = k(t_0, ..., t_{j-1})` of level `j`, the elements `t_j, ..., t_{n-1}` are algebraically independent, and they generate over `F` the same subfield `k(t)` of `K`. So `K` is separable over `F(t_j, ..., t_{n-1})`, the family `t_j, ..., t_{n-1}` is a transcendence basis of `K` over `F`, and `K` has transcendence degree `n - j` over `F`.

## Main results

* `Singularity.Model.algebraicIndependent_baseField`: `t_j, ..., t_{n-1}` are algebraically independent over `k(t_0, ..., t_{j-1})`.
* `Singularity.Model.restrictScalars_adjoin_baseField`: they generate `k(t)` over `k(t_0, ..., t_{j-1})`.
* `Singularity.Model.baseFieldTranscendence`: the step `BaseFieldTranscendence k` holds.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

universe u

namespace Singularity

namespace Model

section Transcendence

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {n : ℕ} (t : Fin n → K) {j : ℕ}
  (hj : j ≤ n)

/-- The indices `j, ..., n - 1` of the variables above level `j`. -/
def upperIndex (i : Fin (n - j)) : Fin n :=
  ⟨j + i, by omega⟩

theorem upperIndex_injective : Function.Injective (upperIndex hj) := fun a b h => by
  have := congrArg Fin.val h
  simp only [upperIndex] at this
  exact Fin.ext (by omega)

/-- The variables `t_j, ..., t_{n-1}` above level `j`. -/
def upperVars : Fin (n - j) → K :=
  t ∘ upperIndex hj

omit [Field K] in
/-- The variables below level `j` and above level `j` together are all the variables. -/
theorem image_union_range_upperVars :
    t '' {m | (m : ℕ) < j} ∪ Set.range (upperVars t hj) = Set.range t := by
  ext x
  constructor
  · rintro (⟨m, -, rfl⟩ | ⟨i, rfl⟩)
    · exact ⟨m, rfl⟩
    · exact ⟨_, rfl⟩
  · rintro ⟨m, rfl⟩
    by_cases hm : (m : ℕ) < j
    · exact Or.inl ⟨m, hm, rfl⟩
    · refine Or.inr ⟨⟨m - j, by omega⟩, ?_⟩
      simp only [upperVars, Function.comp_apply, upperIndex]
      congr 1
      exact Fin.ext (by simp only; omega)

variable {t}

/-- If `t` is algebraically independent over `k`, then `t_j, ..., t_{n-1}` are algebraically
independent over `k(t_0, ..., t_{j-1})`. -/
theorem algebraicIndependent_baseField (ht : AlgebraicIndependent k t) :
    AlgebraicIndependent (baseField k t j) (upperVars t hj) := by
  have h1 := ((AlgebraicIndependent.iff_adjoin_image {m : Fin n | (m : ℕ) < j}).1 ht).2
  have h2 : AlgebraicIndependent (Algebra.adjoin k (t '' {m : Fin n | (m : ℕ) < j}))
      (upperVars t hj) :=
    h1.comp (fun i => ⟨upperIndex hj i, fun h => by
      have h' : j + (i : ℕ) < j := h
      omega⟩)
      (fun a b h => upperIndex_injective hj (congrArg Subtype.val h))
  exact IntermediateField.algebraicIndependent_adjoin_iff.2 h2

variable (t) in
/-- The field generated over `k(t_0, ..., t_{j-1})` by `t_j, ..., t_{n-1}` is `k(t)`. -/
theorem restrictScalars_adjoin_baseField :
    (IntermediateField.adjoin (baseField k t j) (Set.range (upperVars t hj))).restrictScalars k =
      IntermediateField.adjoin k (Set.range t) :=
  (IntermediateField.adjoin_adjoin_left k (t '' {m | (m : ℕ) < j})
    (Set.range (upperVars t hj))).trans (by rw [image_union_range_upperVars])

/-- If `K` is separable over `k(t)`, then it is separable over the field generated over
`k(t_0, ..., t_{j-1})` by `t_j, ..., t_{n-1}`. -/
theorem isSeparable_adjoin_baseField
    (hsep : Algebra.IsSeparable (IntermediateField.adjoin k (Set.range t)) K) :
    Algebra.IsSeparable
      (IntermediateField.adjoin (baseField k t j) (Set.range (upperVars t hj))) K :=
  Algebra.IsSeparable.of_equiv_equiv
    (IntermediateField.equivOfEq (restrictScalars_adjoin_baseField t hj).symm).toRingEquiv
    (RingEquiv.refl K) (by ext; rfl)

/-- For a transcendence basis `t` of `K` over `k` with `K` separable over `k(t)`, the variables
`t_j, ..., t_{n-1}` are a transcendence basis of `K` over `k(t_0, ..., t_{j-1})`. -/
theorem isTranscendenceBasis_baseField (ht : IsTranscendenceBasis k t)
    (hsep : Algebra.IsSeparable (IntermediateField.adjoin k (Set.range t)) K) :
    IsTranscendenceBasis (baseField k t j) (upperVars t hj) := by
  have := isSeparable_adjoin_baseField hj hsep
  refine (algebraicIndependent_baseField hj ht.1).isTranscendenceBasis_iff_isAlgebraic.2 ?_
  exact IntermediateField.isAlgebraic_adjoin_iff_top.1 (Algebra.IsSeparable.isAlgebraic _ _)

end Transcendence

variable (k : Type u) [Field k]

/-- **The base field** (step F26-12 of item F26). For a transcendence basis `t` of `K` over `k`
with `K` separable over `k(t)`, and `j ≤ n`: `K` has transcendence degree `n - j` over
`k(t_0, ..., t_{j-1})`, `n` is the transcendence degree of `K` over `k`, and `t_j, ..., t_{n-1}`
are algebraically independent over `k(t_0, ..., t_{j-1})` and generate a field over which `K` is
separable. -/
theorem baseFieldTranscendence : BaseFieldTranscendence k := by
  intro K _ _ n t j hj ht hsep
  have hb := isTranscendenceBasis_baseField hj ht hsep
  have h1 := hb.lift_cardinalMk_eq_trdeg
  have h2 := ht.lift_cardinalMk_eq_trdeg
  simp only [Cardinal.mk_fin, Cardinal.lift_natCast, Cardinal.lift_uzero] at h1 h2
  exact ⟨h1.symm.le, h2, upperVars t hj, hb.1, isSeparable_adjoin_baseField hj hsep⟩

end Model

end Singularity
