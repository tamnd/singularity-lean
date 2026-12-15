/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Letter.Additive.CoverValueWord
import Singularity.Charts.Letter.Additive.DegreeCondition
import Singularity.Charts.Letter.Additive.KPointParam

/-!
# The existence of additive covers

Statement C, issue #1435 (R1 block B3.3), step (10) and the assembly of the proof of the existence
of additive covers. Let `(u, h)` be a word family with frame length `e`, and let `β` be a family of
`e` tuples with entries in `L` at which `u` does not vanish. If `h` at a generic family `α` is
parametrized by the value word `Θ` at `β`, with the degree bound and an invertible top matrix,
then `Θ` is an additive cover. It is additive, its range is the generic values subgroup, so its
kernel is algebraic over `L`, and the degree condition follows from the parametrization, as every
automorphism over `L` fixes the entries of `β`.

The frame length comes from `exists_frameLength`, and a point `a` over `k` with such a
parametrization at its image in `κ` comes from `exists_kPoint_param`. This proves
`ExistsAdditiveCover` of `Singularity/Charts/Letter/Additive/Defs.lean`.

* `isAdditiveCover_valueWord`: the value word at a family with entries in `L` that parametrizes
  `h` at a generic family is an additive cover.
* `existsAdditiveCover`: the statement `ExistsAdditiveCover`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

namespace Singularity.Charts.Letter

open Set Polynomial Dimension

universe u v w

section AdditiveCover

variable (p : ℕ) {L : Type u} {κ : Type v} [Field L] [Field κ] [Algebra L κ] [IsAlgClosed κ]
  [Fact p.Prime] [CharP κ p] {N : ℕ} {G : Type w} [Group G] [MulDistribMulAction (κ ≃ₐ[L] κ) G]
  {u : MvPolynomial (Fin N) L} {h : (Fin N → κ) → κ → G}

/-- The value word at a family `β` of `e` tuples with entries in `L` where `u` does not vanish is an
additive cover, if it parametrizes `h` at a generic family `α` with coefficients in the closure of
the entries of `α`, the degree bound and an invertible top matrix. The hypotheses `he`, `hcons` and
`he1` come from `exists_frameLength`. -/
theorem isAdditiveCover_valueWord
    (hinf : ¬ (AlgebraicIndependent.matroid L κ).IsRkFinite univ) (hu : IsWordFamily L u h)
    {n : ℕ} (hF : HasBoundedSupport (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ) G n) {e : ℕ}
    (he : ∀ β : Fin e → Fin N → κ, Words.IsGenericFamilyOver L ∅ β →
      dim (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ)
        (Subgroup.closure (range (valueWord h (fun _ => 1) β))) = e)
    (hcons : ∀ (α : Fin N → κ) (β : Fin e → Fin N → κ),
      Words.IsGenericFamilyOver L ∅ (Fin.cons α β : Fin (e + 1) → Fin N → κ) →
      ∀ s, ∃ z, valueWord h (fun _ => 1) β z = h α s)
    (he1 : 1 ≤ e) {β : Fin e → Fin N → κ} (hβL : ∀ j i, β j i ∈ range (algebraMap L κ))
    (hβ : ∀ j, MvPolynomial.aeval (β j) u ≠ 0)
    {α : Fin e → Fin N → κ} (hα : Words.IsGenericFamilyOver L ∅ α)
    {P : Fin e → κ[X]} {Q : Fin e → Fin e → κ[X]} (hP : ∀ i, P i ≠ 0)
    (hPc : ∀ i, CoeffsMem ((AlgebraicIndependent.matroid L κ).closure (⋃ i, range (α i))) (P i))
    (hQc : ∀ i l,
      CoeffsMem ((AlgebraicIndependent.matroid L κ).closure (⋃ i, range (α i))) (Q i l))
    (hPQ : ∀ i t, h (α i) (additivePolyEval p (P i) t) =
      valueWord h (fun _ => 1) β fun l => additivePolyEval p (Q i l) t)
    (hd : ∀ i l, (Q i l).natDegree ≤ (P i).natDegree)
    (hdet : (Matrix.of fun i l => (Q i l).coeff (P i).natDegree).det ≠ 0) :
    IsAdditiveCover p L h (valueWord h (fun _ => 1) β) := by
  have hrange := range_valueWord_eq_genericValuesSubgroup p hinf hu hF he hcons he1 hβL hβ hα hP hPQ
  have hdim : dim (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ)
      (Subgroup.closure (range (valueWord h (fun _ => 1) β))) = e := by
    rw [hrange, Subgroup.closure_eq, dim_genericValuesSubgroup hinf hu hF he hcons]
  have hker : ∀ z, valueWord h (fun _ => 1) β z = 1 → ∀ l, IsAlgebraic L (z l) :=
    fun z hz l => isAlgebraic_of_valueWord_eq_one hinf hu hF hβL hβ hdim.ge hz l
  have hfix : ∀ (σ : κ ≃ₐ[L] κ) j i, σ (β j i) = β j i := fun σ j i => by
    obtain ⟨c, hc⟩ := hβL j i
    rw [← hc, AlgEquiv.commutes]
  have hΘ : ∀ (σ : κ ≃ₐ[L] κ) z,
      σ • valueWord h (fun _ => 1) β z = valueWord h (fun _ => 1) β fun l => σ (z l) := by
    intro σ z
    rw [hu.smul_valueWord σ _ β hβ]
    simp only [hfix]
  exact ⟨valueWord_add_of_aeval hinf hu hβ, hrange, hker,
    characterDegreeCondition_of_param p hinf hu (valueWord_add_of_aeval hinf hu hβ) hker hΘ hα hP
      hPc hQc hPQ hd hdet⟩

end AdditiveCover

/-- **The existence of additive covers.** For a word family over a field of infinite rank with a
bound on the supports, there are a frame length `e ≥ 1` and a point over `k` where `u` does not
vanish, whose value word is an additive cover. -/
theorem existsAdditiveCover : ExistsAdditiveCover.{u, v, w} := by
  intro k L κ _ _ _ _ _ _ _ p _ _ hinf G _ _ n hF N u h hu
  obtain ⟨e, he1, he, hcons⟩ := exists_frameLength hinf hu hF
  obtain ⟨α, a, P, Q, hα, hua, hP, hPc, hQc, hPQ, hd, hdet⟩ :=
    exists_kPoint_param hinf hu hF p k he hcons
  exact ⟨e, a, he1, hua, isAdditiveCover_valueWord p hinf hu hF he hcons he1
    (fun j i => ⟨_, rfl⟩) hua hα hP hPc hQc hPQ hd hdet⟩

end Singularity.Charts.Letter
