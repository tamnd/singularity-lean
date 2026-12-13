/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.PBasis.Infinite
import Singularity.Statements.Flow

/-!
# Transport of p-bases and approximate flows along ring isomorphisms

This file proves three transport facts used for the flows from a good coordinate in item F41 of
the plan for Statement F (issue #1434), `Singularity.Model.FlowOfGoodCoordinate`. There the flow
is built on a subfield of a large valued field and is moved back to `K` along a ring isomorphism.

* `Singularity.IsPBasisSet.map_ringEquiv`: a ring isomorphism `σ : K ≃ K'` carries an absolute
  `p`-basis `B` of `K` to the absolute `p`-basis `σ(B)` of `K'`.
* `Singularity.Model.IsApproximateFlow.ofRingEquiv`: if `σ` is isometric and `θ'` is an
  approximate flow of `K'` of radius `Λ`, then `σ⁻¹ ∘ θ' ∘ σ` is an approximate flow of `K` of
  radius `Λ`.
* `Singularity.Model.tendsto_coeff_ofRingEquiv`: the same for the decay of the terms
  `|θ_m g| Λ^m`.

The isomorphism `σ` maps `K^p` onto `K'^p`, and the subfield that `K^p` and a set `T` generate
onto the subfield that `K'^p` and `σ(T)` generate. So it keeps the degrees `[K^p(T) : K^p]`, which
decide `p`-independence. No hypothesis on the characteristic is needed.
-/

open NNReal PowerSeries Filter Topology Singularity.Algebra

namespace Singularity

/-- A ring isomorphism `σ : K ≃ K'` carries an absolute `p`-basis `B` of `K` to the absolute
`p`-basis `σ(B)` of `K'`. -/
theorem IsPBasisSet.map_ringEquiv {p : ℕ} [Fact p.Prime] {K K' : Type*} [Field K] [Field K']
    (σ : K ≃+* K') {B : Set K} (hB : IsPBasisSet (⊥ : Subfield K) p B) :
    IsPBasisSet (⊥ : Subfield K') p (σ '' B) := by
  classical
  -- `σ` maps `K^p` onto `K'^p`.
  have hA : (pSubring (K := K) (⊥ : Subfield K) p).map σ.toRingHom =
      pSubring (K := K') (⊥ : Subfield K') p := by
    have hr : Set.range (algebraMap (⊥ : Subfield K) K) = ((⊥ : Subfield K) : Set K) :=
      Subtype.range_coe
    have hr' : Set.range (algebraMap (⊥ : Subfield K') K') = ((⊥ : Subfield K') : Set K') :=
      Subtype.range_coe
    have h₁ : σ.toRingHom '' Set.range (algebraMap (⊥ : Subfield K) K) =
        Set.range (algebraMap (⊥ : Subfield K') K') := by
      rw [hr, hr', ← Subfield.coe_map, Subfield.map_bot]
    have h₂ : σ.toRingHom '' Set.range (fun a : K => a ^ p) = Set.range (fun a : K' => a ^ p) := by
      ext x
      constructor
      · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
        exact ⟨σ a, (map_pow σ a p).symm⟩
      · rintro ⟨b, rfl⟩
        exact ⟨σ.symm b ^ p, ⟨σ.symm b, rfl⟩, by simp⟩
    rw [pSubring, pSubring, RingHom.map_closure, Set.image_union, h₁, h₂]
  -- `σ` maps `K^p(T)` onto `K'^p(σ T)`.
  have hT : ∀ T : Set K,
      (IntermediateField.adjoin (pSubring (K := K) (⊥ : Subfield K) p) T).toSubfield.map
          σ.toRingHom =
        (IntermediateField.adjoin (pSubring (K := K') (⊥ : Subfield K') p)
          (σ.toRingHom '' T)).toSubfield := by
    intro T
    have hr : Set.range (algebraMap (pSubring (K := K) (⊥ : Subfield K) p) K) =
        (pSubring (K := K) (⊥ : Subfield K) p : Set K) := Subtype.range_coe
    have hr' : Set.range (algebraMap (pSubring (K := K') (⊥ : Subfield K') p) K') =
        (pSubring (K := K') (⊥ : Subfield K') p : Set K') := Subtype.range_coe
    rw [IntermediateField.adjoin_toSubfield, IntermediateField.adjoin_toSubfield,
      RingHom.map_field_closure, Set.image_union, hr, hr', ← Subring.coe_map, hA]
  -- Hence `σ` keeps the degrees `[K^p(T) : K^p]`.
  have hfin : ∀ T : Set K,
      Module.finrank (pSubring (K := K) (⊥ : Subfield K) p)
          (IntermediateField.adjoin (pSubring (K := K) (⊥ : Subfield K) p) T) =
        Module.finrank (pSubring (K := K') (⊥ : Subfield K') p)
          (IntermediateField.adjoin (pSubring (K := K') (⊥ : Subfield K') p)
            (σ.toRingHom '' T)) := by
    intro T
    have hT' := congrArg Subfield.toSubring (hT T)
    exact Algebra.finrank_eq_of_equiv_equiv
      ((RingEquiv.subringMap (s := pSubring (K := K) (⊥ : Subfield K) p) σ).trans
        (RingEquiv.subringCongr hA))
      ((RingEquiv.subringMap (s := (IntermediateField.adjoin
          (pSubring (K := K) (⊥ : Subfield K) p) T).toSubfield.toSubring) σ).trans
        (RingEquiv.subringCongr hT')) (RingHom.ext fun _ => rfl)
  refine ⟨fun F hF => ?_, ?_⟩
  · -- A finite subset `F` of `σ B` is `σ F₀` for the finite subset `F₀ = σ⁻¹ F` of `B`.
    set F₀ := F.image σ.symm with hF₀
    have hF₀B : (F₀ : Set K) ⊆ B := by
      intro x hx
      rw [hF₀, Finset.coe_image] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      obtain ⟨b, hb, rfl⟩ := hF hy
      simpa using hb
    have hcard : F₀.card = F.card := Finset.card_image_of_injective _ σ.symm.injective
    have himg : σ.toRingHom '' (F₀ : Set K) = F := by
      ext x
      simp [hF₀]
    have h₀ := (isPIndependent_iff_finrank F₀).1 (hB.1 F₀ hF₀B)
    rw [isPIndependent_iff_finrank, ← himg, ← hfin, h₀, hcard]
  · refine eq_top_iff.2 fun x _ => ?_
    have hx : x ∈ (IntermediateField.adjoin (pSubring (K := K) (⊥ : Subfield K) p) B).toSubfield.map
        σ.toRingHom := by
      refine Subfield.mem_map.2 ⟨σ.symm x, ?_, σ.apply_symm_apply x⟩
      show σ.symm x ∈ IntermediateField.adjoin (pSubring (K := K) (⊥ : Subfield K) p) B
      rw [hB.2]
      exact IntermediateField.mem_top
    rw [hT] at hx
    exact hx

namespace Model

variable {K K' : Type*} [Field K] [Field K'] {v : Valuation K ℝ≥0} {v' : Valuation K' ℝ≥0}

/-- An approximate flow `θ'` of `K'` moved to `K` along an isometric ring isomorphism
`σ : K ≃ K'`, `g ↦ σ⁻¹(θ'(σ g))`, is an approximate flow of the same radius. -/
theorem IsApproximateFlow.ofRingEquiv (σ : K ≃+* K') (hσ : ∀ g, v' (σ g) = v g)
    {θ' : K' →+* K'⟦X⟧} {Λ : ℝ≥0} (h : IsApproximateFlow v' θ' Λ) :
    IsApproximateFlow v (((PowerSeries.map (σ.symm : K' →+* K)).comp θ').comp (σ : K →+* K'))
      Λ := by
  set θ := ((PowerSeries.map (σ.symm : K' →+* K)).comp θ').comp (σ : K →+* K') with hθ
  have hv : ∀ x, v (σ.symm x) = v' x := fun x => by rw [← hσ, σ.apply_symm_apply]
  have hc : ∀ (g : K) (m : ℕ), coeff m (θ g) = σ.symm (coeff m (θ' (σ g))) := fun g m => by
    simp only [hθ, RingHom.comp_apply, PowerSeries.coeff_map, RingEquiv.coe_toRingHom]
  obtain ⟨c₀, hc₀, hc₀'⟩ := h.almostAdditive
  refine ⟨h.pos, fun g => ?_, fun g hg m hm => ?_, ⟨c₀, hc₀, fun g l m => ?_⟩, fun Λ₁ hΛ₁ => ?_⟩
  · rw [← coeff_zero_eq_constantCoeff_apply, hc, coeff_zero_eq_constantCoeff_apply,
      h.constantCoeff_eq, σ.symm_apply_apply]
  · rw [hc, hv, ← hσ g]
    exact h.lt (σ g) ((map_ne_zero σ).2 hg) m hm
  · have e : coeff m (θ (coeff l (θ g))) - ((m + l).choose l : K) * coeff (m + l) (θ g) =
        σ.symm (coeff m (θ' (coeff l (θ' (σ g)))) -
          ((m + l).choose l : K') * coeff (m + l) (θ' (σ g))) := by
      simp only [hc, σ.apply_symm_apply, map_sub, map_mul, map_natCast]
    rw [e, hv, ← hσ g]
    exact hc₀' (σ g) l m
  · obtain ⟨g', hg', m, hm, hle⟩ := h.sharp Λ₁ hΛ₁
    refine ⟨σ.symm g', (map_ne_zero σ.symm).2 hg', m, hm, ?_⟩
    rw [hc, σ.apply_symm_apply, hv, hv]
    exact hle

/-- The decay of the terms `|θ'_m g| Λ^m` moves along an isometric ring isomorphism
`σ : K ≃ K'`. -/
theorem tendsto_coeff_ofRingEquiv (σ : K ≃+* K') (hσ : ∀ g, v' (σ g) = v g)
    {θ' : K' →+* K'⟦X⟧} {Λ : ℝ≥0}
    (h : ∀ g, Tendsto (fun m : ℕ => v' (coeff m (θ' g)) * Λ ^ m) atTop (𝓝 0)) (g : K) :
    Tendsto (fun m : ℕ => v (coeff m (PowerSeries.map (σ.symm : K' →+* K) (θ' (σ g)))) * Λ ^ m)
      atTop (𝓝 0) := by
  have hv : ∀ x, v (σ.symm x) = v' x := fun x => by rw [← hσ, σ.apply_symm_apply]
  refine (h (σ g)).congr fun m => ?_
  simp only [PowerSeries.coeff_map, RingEquiv.coe_toRingHom, hv]

end Model

end Singularity
