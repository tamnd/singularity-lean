/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Large.Norm
import Singularity.Flows.Proof.Wound.GoodBasis
import Singularity.Flows.Proof.Wound.GoodCoordinate
import Singularity.Flows.Proof.Wound.GoodTransport
import Singularity.Monomialization.PBasis.Infinite
import Singularity.Monomialization.PBasis.Perfect

/-!
# Flows from a good coordinate

This file proves `Singularity.Model.FlowOfGoodCoordinate`, a part of item F41 of the plan for
Statement F (issue #1434): over a perfect field `k` of characteristic `p`, a good coordinate of
`(K, v)` gives a separating flow. With it, item F41 (`Singularity.Model.FlowOfNotWound`) reduces
to `Singularity.Model.FlowOfNotWoundNoGood` (`Singularity.Model.flowOfNotWound_of_noGood`).

## The proof

Let `(P, w, η, M, y)` be a good coordinate, `C` the closure of the algebraic closure of `η(M)`
and `K'` the image of `K` in `P`.

* The distance `ρ` from `η y` to `C` is positive and not attained
  (`Singularity.IsLargeValuedField.exists_radius_closureAlgClosure`). So `η y` is not algebraic
  over `η(M)`, `y` is transcendental over `M`, and some finite `S ⊆ M` makes `{y} ∪ S` a
  separating transcendence basis of `K / k` (`Singularity.Model.exists_isTranscendenceBasis_insert`).
  Its image in `K'` is a separating transcendence basis of `K'` for the structure of `k`-algebra
  that `K ≃ K'` gives, so it is a `p`-basis of `K'`.
* Theorem 19.2.6 (`tameTranslation_isApproximateAdditiveFlow_of_infDist`) gives the tame
  translation `θ'` of `K'`, an approximate additive flow of radius `ρ` that fixes `η(M)`, sends
  `η y` to `η y + X` and fixes the image of `S`.
* `Singularity.hasSeparatingFlow_of_ringEquiv` moves `θ'` back to `K` along `K ≃ K'`.
-/

open NNReal

universe u

namespace Singularity

namespace Model

open RatFuncTranslation

variable {k : Type u} [Field k] {p : ℕ}

/-- **A good coordinate gives a separating flow.** Over a perfect field `k` of characteristic
`p`, the tame translation of `η y` over the closure of the algebraic closure of `η(M)`, moved back
from the image of `K`, is a separating flow of `(K, v)`. -/
theorem hasSeparatingFlow_of_hasGoodCoordinate [Fact p.Prime] [PerfectField k] {K : Type u}
    [Field K] [CharP K p] [Algebra k K] {v : Valuation K ℝ≥0} (hg : HasGoodCoordinate k v) :
    HasSeparatingFlow k v := by
  classical
  obtain ⟨P, _, _, w, η, M, y, hL, hη, hM, hsep, hc, hna⟩ := hg
  let := hL.normedField
  have : IsUltrametricDist P := hL.isUltrametricDist
  have : CompleteSpace P := hL.completeSpace
  have : IsAlgClosed P := hL.isAlgClosed
  have : CharP P p := charP_of_injective_ringHom (f := (η : K →+* P)) (η : K →+* P).injective p
  set ML : Subfield P := (M.map η).toSubfield with hML
  obtain ⟨ρ, hρ, ha, hb⟩ := hL.exists_radius_closureAlgClosure ML hna
  have hy : η y ∉ (algebraicClosure ML P : Set P) := fun h => by
    have h' := hb _ (algebraicClosure_le_closureAlgClosure ML h)
    rw [sub_self, norm_zero] at h'
    exact absurd h' (not_lt.2 ρ.coe_nonneg)
  have := hsep
  obtain ⟨S, hSM, -, hT, hs⟩ :=
    exists_isTranscendenceBasis_insert M hM (transcendental_of_not_mem_algebraicClosure η M hy)
  -- the image `K'` of `K` in `P` and the image of the basis `{y} ∪ S`
  set KL := (η : K →+* P).fieldRange
  obtain ⟨σ, hσ⟩ : ∃ σ : K ≃+* KL, ∀ g, (σ g : P) = η g :=
    ⟨_, RingHom.rangeRestrictFieldEquiv_apply_coe _⟩
  have : CharP KL p := charP_of_injective_ringHom (f := (σ : K →+* KL)) σ.injective p
  have := hs
  have hB' : IsPBasisSet (⊥ : Subfield KL) p (((insert y S).image σ : Finset KL) : Set KL) := by
    let : Algebra k KL := ((σ : K →+* KL).comp (algebraMap k K)).toAlgebra
    let σk : K ≃ₐ[k] KL := AlgEquiv.ofRingEquiv (f := σ) fun _ => rfl
    have hT' : AlgebraicIndependent k ((↑) : ((insert y S).image σ : Finset KL) → KL) :=
      (hT.1.map' (f := σk.toAlgHom) σk.injective).to_subtype_range' <| by
        ext x
        simp only [Set.mem_range, Function.comp_apply, Finset.coe_image, Set.mem_image]
        exact ⟨fun ⟨b, hb⟩ => ⟨b, b.2, hb⟩, fun ⟨b, hb, h⟩ => ⟨⟨b, hb⟩, h⟩⟩
    have he : (IntermediateField.adjoin k ((insert y S : Finset K) : Set K)).map σk.toAlgHom =
        IntermediateField.adjoin k (((insert y S).image σ : Finset KL) : Set KL) := by
      rw [IntermediateField.adjoin_map, Finset.coe_image]
      rfl
    have : Algebra.IsSeparable
        (IntermediateField.adjoin k (((insert y S).image σ : Finset KL) : Set KL)) KL :=
      Algebra.IsSeparable.of_equiv_equiv
        (((IntermediateField.adjoin k _).equivMap σk.toAlgHom).toRingEquiv.trans
          (IntermediateField.equivOfEq he).toRingEquiv) σ (by ext; rfl)
    exact (isPBasisSet_coe_iff _).2 (isPBasis_of_algebraicIndependent_of_isSeparable hT')
  have hcK : KL ≤ tameField ML (η y) := fun x hx => by
    obtain ⟨g, rfl⟩ := RingHom.mem_fieldRange.1 hx
    change η g ∈ (tameField ML (η y) : Set P)
    rw [hL.coe_tameField ML (η y)]
    exact hc g
  have hMK : ML ≤ KL := fun x hx => by
    obtain ⟨g, -, rfl⟩ := (IntermediateField.mem_map _).1 hx
    exact RingHom.mem_fieldRange.2 ⟨g, rfl⟩
  have hBM : ∀ b ∈ (((insert y S).image σ : Finset KL) : Set KL),
      (b : P) = η y ∨ (b : P) ∈ ML := fun b hb => by
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hb)
    rcases Finset.mem_insert.1 hg with rfl | hg
    · exact Or.inl (hσ _)
    · exact Or.inr ((IntermediateField.mem_map _).2 ⟨g, hSM g hg, (hσ g).symm⟩)
  have hF := tameTranslation_isApproximateAdditiveFlow_of_infDist (M := ML) (y := η y) (K := KL)
    (hB := hB') hρ ha hb hcK hMK (RingHom.mem_fieldRange.2 ⟨y, rfl⟩) (Finset.finite_toSet _) hBM
  refine hasSeparatingFlow_of_ringEquiv σ (fun g => ?_) hF.toIsApproximateFlow hF.tendsto
    (fun c => ?_) hT hs fun b hb => ?_
  · rw [subfieldValuation_apply, hL.valuation_eq, hσ]
    exact hη g
  · refine tameTranslation_eq_C_of_mem (M := ML) (K := KL) (hB := hB') hρ hb hcK hBM ?_
    rw [hσ, η.commutes]
    exact (M.map η).algebraMap_mem c
  · have e := tameTranslation_basis (y := η y) (K := KL) (hB := hB')
      ⟨σ b, Finset.mem_coe.2 (Finset.mem_image_of_mem σ hb)⟩
    rw [basisValue] at e
    split_ifs at e
    · exact ⟨Polynomial.C (σ b) + Polynomial.X, by
        rw [Polynomial.coe_add, Polynomial.coe_C, Polynomial.coe_X]; exact e⟩
    · exact ⟨Polynomial.C (σ b), by rw [Polynomial.coe_C]; rw [add_zero] at e; exact e⟩

variable (k p)

/-- **Flows from a good coordinate** (part of item F41): `Singularity.Model.FlowOfGoodCoordinate`
holds. -/
theorem flowOfGoodCoordinate [Fact p.Prime] : FlowOfGoodCoordinate k p := by
  intro _ K _ _ _ v hg
  exact hasSeparatingFlow_of_hasGoodCoordinate hg

variable {k p}

/-- **(F41) without good coordinates suffices.** `Singularity.Model.FlowOfNotWoundNoGood` gives
item F41, `Singularity.Model.FlowOfNotWound`, since a good coordinate gives a separating flow. -/
theorem flowOfNotWound_of_noGood (hN : FlowOfNotWoundNoGood k p) : FlowOfNotWound k p :=
  flowOfNotWound_of_split (fun _ => flowOfGoodCoordinate k p) hN

end Model

end Singularity
