/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Reduction

/-!
# Separating flows along an isometric isomorphism

This file moves a separating flow back along an isometric ring isomorphism `σ : K → K'`. It is
used for the flows from a good coordinate in item F41 of the plan for Statement F (issue #1434),
`Singularity.Model.FlowOfGoodCoordinate`: there the flow is built on the image `K'` of `K` in a
large valued field, and `σ` is the corestriction of the embedding to its image.

* `Singularity.flowComap σ θ'`: the ring map `g ↦ σ⁻¹(θ'(σ g))`, with `σ⁻¹` applied to the
  coefficients.
* `Singularity.IsApproximateFlow.flowComap`: if `v' ∘ σ = v` and `θ'` is an approximate flow of
  radius `Λ` for `v'`, then `flowComap σ θ'` is an approximate flow of radius `Λ` for `v`.
* `Singularity.hasSeparatingFlow_of_ringEquiv`: if moreover `θ'` fixes the image of `k`, the
  terms `|θ'_m g| Λ^m` tend to `0` and `θ'` is polynomial on the image of a separating
  transcendence basis `B` of `K / k`, then `(K, v)` has a separating flow.
-/

open PowerSeries NNReal Filter Topology

namespace Singularity

variable {K K' : Type*} [Field K] [Field K'] {v : Valuation K ℝ≥0} {v' : Valuation K' ℝ≥0}

/-- The ring map `g ↦ σ⁻¹(θ'(σ g))` of `K` to `K⟦X⟧`, with `σ⁻¹` applied to the coefficients. -/
noncomputable def flowComap (σ : K ≃+* K') (θ' : K' →+* K'⟦X⟧) : K →+* K⟦X⟧ :=
  ((PowerSeries.map (σ.symm : K' →+* K)).comp θ').comp (σ : K →+* K')

/-- The coefficients of `flowComap σ θ'` are those of `θ'` moved back by `σ⁻¹`. -/
theorem coeff_flowComap (σ : K ≃+* K') (θ' : K' →+* K'⟦X⟧) (m : ℕ) (g : K) :
    coeff m (flowComap σ θ' g) = σ.symm (coeff m (θ' (σ g))) :=
  rfl

/-- **Approximate flows move along isometric isomorphisms.** If `σ : K → K'` carries `v` to `v'`
and `θ'` is an approximate flow of radius `Λ` for `v'`, then `flowComap σ θ'` is an approximate
flow of radius `Λ` for `v`. -/
theorem IsApproximateFlow.flowComap {σ : K ≃+* K'} (hσ : ∀ g, v' (σ g) = v g)
    {θ' : K' →+* K'⟦X⟧} {Λ : ℝ≥0} (h : IsApproximateFlow v' θ' Λ) :
    IsApproximateFlow v (Singularity.flowComap σ θ') Λ := by
  have hv (x : K') : v (σ.symm x) = v' x := by rw [← hσ, σ.apply_symm_apply]
  refine ⟨h.pos, fun g => ?_, fun g hg m hm => ?_, ?_, fun Λ₁ h₁ => ?_⟩
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_flowComap,
      PowerSeries.coeff_zero_eq_constantCoeff_apply,
      h.constantCoeff_eq, σ.symm_apply_apply]
  · rw [coeff_flowComap, hv, ← hσ g]
    exact h.lt _ ((map_ne_zero σ).2 hg) m hm
  · obtain ⟨c, hc, hcl⟩ := h.almostAdditive
    refine ⟨c, hc, fun g l m => ?_⟩
    have e := hcl (σ g) l m
    rw [hσ, ← hv, map_sub, map_mul, map_natCast] at e
    simpa only [coeff_flowComap, σ.apply_symm_apply] using e
  · obtain ⟨g, hg, m, hm, hle⟩ := h.sharp Λ₁ h₁
    refine ⟨σ.symm g, (map_ne_zero σ.symm).2 hg, m, hm, ?_⟩
    rwa [coeff_flowComap, σ.apply_symm_apply, hv, hv]

/-- **Separating flows move along isometric isomorphisms.** Let `σ : K → K'` carry `v` to `v'`,
and let `θ'` be an approximate flow of radius `Λ` for `v'` with `|θ'_m g| Λ^m → 0`, that fixes
the image of `k` and is polynomial on the image of a separating transcendence basis `B` of
`K / k`. Then `(K, v)` has a separating flow, namely `flowComap σ θ'`. -/
theorem hasSeparatingFlow_of_ringEquiv {k : Type*} [Field k] [Algebra k K] (σ : K ≃+* K')
    (hσ : ∀ g, v' (σ g) = v g) {θ' : K' →+* K'⟦X⟧} {Λ : ℝ≥0} (h : IsApproximateFlow v' θ' Λ)
    (ht : ∀ g, Tendsto (fun m : ℕ => v' (coeff m (θ' g)) * Λ ^ m) atTop (𝓝 0))
    (hk : ∀ c : k, θ' (σ (algebraMap k K c)) = C (σ (algebraMap k K c))) {B : Finset K}
    (hB : IsTranscendenceBasis k ((↑) : B → K))
    (hs : Algebra.IsSeparable (IntermediateField.adjoin k (B : Set K)) K)
    (hP : ∀ b ∈ B, ∃ P : Polynomial K', θ' (σ b) = (P : K'⟦X⟧)) : HasSeparatingFlow k v := by
  have hv (x : K') : v (σ.symm x) = v' x := by rw [← hσ, σ.apply_symm_apply]
  let θ : K →ₐ[k] K⟦X⟧ :=
    { flowComap σ θ' with
      commutes' := fun c => by
        change map (σ.symm : K' →+* K) (θ' (σ (algebraMap k K c))) = _
        rw [hk, PowerSeries.map_C, PowerSeries.algebraMap_apply]
        exact congrArg C (σ.symm_apply_apply _) }
  refine ⟨θ, Λ, h.flowComap hσ, fun g => ?_, B, hB, hs, fun b hb => ?_⟩
  · show Tendsto (fun m : ℕ => v (coeff m (flowComap σ θ' g)) * Λ ^ m) atTop (𝓝 0)
    simpa only [coeff_flowComap, hv] using ht (σ g)
  · obtain ⟨P, hP⟩ := hP b hb
    refine ⟨P.map (σ.symm : K' →+* K), ?_⟩
    show map (σ.symm : K' →+* K) (θ' (σ b)) = _
    rw [hP, Polynomial.polynomial_map_coe]

end Singularity
