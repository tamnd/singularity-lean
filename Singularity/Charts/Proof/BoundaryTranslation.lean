/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.BoundaryModel
import Singularity.Charts.Proof.DatumPolynomialModel
import Singularity.Charts.Proof.TranslationPoint

/-!
# The flow at the boundary of a coordinate translation

Item RT-2 of the proof of Statement C (Volume 10, Section 21.3, Part 7). Let `α` be a coordinate translation along a coordinate of a regular local chart `σ` of `L`, over an F-finite field, with cap `cap`, norm-nonincreasing at `ρ_{l₀} ≤ cap`, and let `(z, a)` be a finite Gauss tuple over `L` of radii `(ρ, 1)` with `ρ > 0`. Then for every class `G` of automorphisms of `Ω` that holds the identity and is closed under composing with isometric automorphisms fixing `k`, there is an automorphism `Φ` of `Ω` that is a generic flow over `(L(z), a)`, has a group law over `(L(z), a)`, fixes every `z_l`, and on the ring of `σ` is the sum `Φ(f) = Σ_e coeff_e α(f) (z_{l₀} a_{i₀})^e`, an axis family in the sense of `Charts.IsAxisFamily` (`Charts.IsCoordinateTranslation.exists_boundaryFlow`). The parameter `z_{l₀} a_{i₀}` lies on the boundary `|z_{l₀} a_{i₀}| = ρ_{l₀}`, which may equal the radius of `α`.

**The proof.** The monomial `u = z_{l₀} a_{i₀}` of the Gauss tuple `(z, a)` is a Gauss element of radius `ρ_{l₀}` over `L` (`Charts.isGaussTuple_aeval_monomial`). The translation is a formal flow of radius at least `ρ_{l₀}` and has a polynomial model (`Charts.IsRegularLocalChart.hasPolynomialModel_of_coord`), so the flow at the boundary of the model (`Charts.FormalFlow.IsPolynomialModel.exists_axisFlow`) gives `Φ`, a generic flow with a group law that fixes `z` and is the realization `Q_u` wherever the coefficients of `α` lie in the unit ball. On the ring of `σ` the coefficients of `α` stay in the ring (`Charts.IsCoordinateTranslation.seriesCoeff_mem_ring`), so they lie in the unit ball, the realization converges there, and the push agrees with it (`Charts.FormalFlow.eq_realize_of_isFractionRing`).

## Main results

* `Charts.IsCoordinateTranslation.exists_boundaryFlow_of_formalFlow`: the flow at the boundary of a formal flow that is a coordinate translation, equal to the realization on the ring of the chart.
* `Charts.IsCoordinateTranslation.exists_boundaryFlow`: the flow at the boundary of a coordinate translation.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal Cardinal

universe u

namespace Singularity.Charts

open Monomialization

noncomputable section

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {L : IntermediateField k (HahnSeries ℝ κ)}

local notation "Ω" => HahnSeries ℝ κ

namespace IsCoordinateTranslation

variable {C : Chart k κ} {l : C.Idx} {α : L →ₐ[k] PowerSeries L}

/-- **The flow at the boundary of a coordinate translation, for a given formal flow.** Let `k` have
characteristic `p` and `κ ⊇ k` be algebraically closed with transcendence degree over `k` larger
than `ℵ₀` and than `#k`, with `trdeg_k L ≤ ℵ₀`. Let `F` be a formal flow of `L` that is a coordinate
translation along a coordinate of a regular local chart `σ` of `L`, norm-nonincreasing at
`ρ_{l₀} ≤ cap`, and `(z, a)` a finite Gauss tuple over `L` of radii `(ρ, 1)` with `ρ > 0`. Then there
is an isometric automorphism `Φ` of `Ω` fixing `k` that is a generic flow over `(L(z), a)` for every
class `G` holding the identity and closed under composing with isometric automorphisms fixing `k`,
has a group law over `(L(z), a)`, is the realization `Q_{z_{l₀} a_{i₀}}` of `F` on the ring of `σ`,
and fixes every `z_l`. No hypothesis on `k` is needed beyond its characteristic: F-finiteness only
serves to build a formal flow from a coordinate translation. -/
theorem exists_boundaryFlow_of_formalFlow {p : ℕ} [Fact p.Prime] [CharP k p] [IsAlgClosed κ]
    (h0 : ℵ₀ < Algebra.trdeg k κ) (h1 : #k < Algebra.trdeg k κ)
    (hL : Algebra.trdeg k L ≤ ℵ₀) {G : (Ω ≃+* Ω) → Prop}
    (hG : ∀ g τ, G g → IsIsometric τ → FixesGround k τ → G (τ.trans g))
    (hG1 : G (RingEquiv.refl _)) (hC : IsRegularLocalChart L C) (F : FormalFlow L)
    (h : IsCoordinateTranslation L C l F.toAlgHom)
    {ι : Type*} [Finite ι] {z : ι → Ω} {ρ : ι → ℝ≥0} {N : ℕ} {a : Fin N → Ω}
    (hw : IsGaussTuple L (Sum.elim z a) (Sum.elim ρ 1)) (hρ : ∀ i, 0 < ρ i) (l₀ : ι)
    (i₀ : Fin N) (hcap : ρ l₀ ≤ F.cap) (hnni : IsNormNonincreasingAt L F.toAlgHom (ρ l₀)) :
    ∃ Φ : Ω ≃+* Ω, IsIsometric Φ ∧ FixesGround k Φ ∧ IsGenericFlow G (adjoinTuple L z) a Φ ∧
      HasGroupLaw (adjoinTuple L z) a Φ ∧ IsAxisFamily L F.toAlgHom C.ring (z l₀) a i₀ Φ ∧
      (∀ f ∈ C.ring, Φ f = F.realize (z l₀ * a i₀) (ofAmbient L f)) ∧ ∀ i, Φ (z i) = z i := by
  obtain ⟨D, t, θ, P, hF⟩ :=
    hC.hasPolynomialModel_of_coord F fun m => h.seriesCoeff_coord_mem hC m
  have hRL : (C.ring : Set Ω) ⊆ L := hC.model.localRing_subset
  have hx1 : ∀ f (hf : f ∈ C.ring) e,
      absVal ((PowerSeries.coeff e (F.toAlgHom ⟨f, hRL hf⟩) : L) : Ω) ≤ 1 := fun f hf e => by
    have h' := hC.model.absVal_le_one (seriesCoeff_mem_ring hC h hf e)
    rw [seriesCoeff, ofAmbient_of_mem (hRL hf)] at h'
    exact h'
  obtain ⟨Φ, hΦ, hΦk, hgen, hlaw, hax, hreal, hΦz⟩ :=
    hF.exists_axisFlow h0 h1 hL hG hG1 hw hρ l₀ i₀ hcap hnni
  refine ⟨Φ, hΦ, hΦk, hgen, hlaw, hax _ hRL hx1, fun f hf => ?_, hΦz⟩
  rw [ofAmbient_of_mem (hRL hf)]
  exact hreal _ (hx1 f hf)

/-- **The flow at the boundary of a coordinate translation.** Let `k` be F-finite of
characteristic `p` and `κ ⊇ k` algebraically closed with transcendence degree over `k` larger than
`ℵ₀` and than `#k`, with `trdeg_k L ≤ ℵ₀`. Let `α` be a coordinate translation along a coordinate
of a regular local chart `σ` of `L`, with cap `cap`, norm-nonincreasing at `ρ_{l₀} ≤ cap`, and
`(z, a)` a finite Gauss tuple over `L` of radii `(ρ, 1)` with `ρ > 0`. Then there is an isometric
automorphism `Φ` of `Ω` fixing `k` that is a generic flow over `(L(z), a)` for every class `G`
holding the identity and closed under composing with isometric automorphisms fixing `k`, has a
group law over `(L(z), a)`, is the sum `Σ_e coeff_e α(f) (z_{l₀} a_{i₀})^e` on the ring of `σ`,
and fixes every `z_l`. -/
theorem exists_boundaryFlow {p : ℕ} [Fact p.Prime] [CharP k p] [IsAlgClosed κ]
    (hk : IsFFiniteField k p) (h0 : ℵ₀ < Algebra.trdeg k κ) (h1 : #k < Algebra.trdeg k κ)
    (hL : Algebra.trdeg k L ≤ ℵ₀) {G : (Ω ≃+* Ω) → Prop}
    (hG : ∀ g τ, G g → IsIsometric τ → FixesGround k τ → G (τ.trans g))
    (hG1 : G (RingEquiv.refl _)) (hC : IsRegularLocalChart L C)
    (h : IsCoordinateTranslation L C l α) {cap : ℝ≥0} (cap_pos : 0 < cap) (cap_lt_one : cap < 1)
    {ι : Type*} [Finite ι] {z : ι → Ω} {ρ : ι → ℝ≥0} {N : ℕ} {a : Fin N → Ω}
    (hw : IsGaussTuple L (Sum.elim z a) (Sum.elim ρ 1)) (hρ : ∀ i, 0 < ρ i) (l₀ : ι)
    (i₀ : Fin N) (hcap : ρ l₀ ≤ cap) (hnni : IsNormNonincreasingAt L α (ρ l₀)) :
    ∃ Φ : Ω ≃+* Ω, IsIsometric Φ ∧ FixesGround k Φ ∧ IsGenericFlow G (adjoinTuple L z) a Φ ∧
      HasGroupLaw (adjoinTuple L z) a Φ ∧ IsAxisFamily L α C.ring (z l₀) a i₀ Φ ∧
      ∀ i, Φ (z i) = z i := by
  obtain ⟨Φ, hΦ, hΦk, hgen, hlaw, hax, -, hΦz⟩ :=
    exists_boundaryFlow_of_formalFlow h0 h1 hL hG hG1 hC
      (h.toFormalFlow hk hC cap cap_pos cap_lt_one) h hw hρ l₀ i₀ hcap hnni
  exact ⟨Φ, hΦ, hΦk, hgen, hlaw, hax, hΦz⟩

end IsCoordinateTranslation

end

end Singularity.Charts
