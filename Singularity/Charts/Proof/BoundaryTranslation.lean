/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.AxisLetter
import Singularity.Charts.Proof.BoundaryFlow
import Singularity.Charts.Proof.BoundaryFlowLaw
import Singularity.Charts.Proof.DatumPolynomialModel
import Singularity.Charts.Proof.TranslationPoint

/-!
# The flow at the boundary of a coordinate translation

Item RT-2 of the proof of Statement C (Volume 10, Section 21.3, Part 7). Let `α` be a coordinate translation along a coordinate of a regular local chart `σ` of `L`, over an F-finite field, with cap `cap`, norm-nonincreasing at `ρ_{l₀} ≤ cap`, and let `(z, a)` be a finite Gauss tuple over `L` of radii `(ρ, 1)` with `ρ > 0`. Then for every class `G` of automorphisms of `Ω` that holds the identity and is closed under composing with isometric automorphisms fixing `k`, there is an automorphism `Φ` of `Ω` that is a generic flow over `(L(z), a)`, has a group law over `(L(z), a)`, fixes every `z_l`, and on the ring of `σ` is the sum `Φ(f) = Σ_e coeff_e α(f) (z_{l₀} a_{i₀})^e`, an axis family in the sense of `Charts.IsAxisFamily` (`Charts.IsCoordinateTranslation.exists_boundaryFlow`). The parameter `z_{l₀} a_{i₀}` lies on the boundary `|z_{l₀} a_{i₀}| = ρ_{l₀}`, which may equal the radius of `α`.

**The proof.** The monomial `u = z_{l₀} a_{i₀}` of the Gauss tuple `(z, a)` is a Gauss element of radius `ρ_{l₀}` over `L` (`Charts.isGaussTuple_aeval_monomial`). The translation is a formal flow of radius at least `ρ_{l₀}` and has a polynomial model (`Charts.IsRegularLocalChart.hasPolynomialModel_of_coord`), so the flow at the boundary of `Charts.FormalFlow.IsPolynomialModel.exists_boundaryFlow_isGenericFlow` gives `Φ`, a generic flow equal to the push at the boundary `Q_u` on `L` and fixing `(z, a)`. The push is the realization `Q_u` on the local ring of the model, so `Φ` has a group law (`Charts.FormalFlow.hasGroupLaw_of_eq_realize`). On the ring of `σ` the coefficients of `α` stay in the ring (`Charts.IsCoordinateTranslation.seriesCoeff_mem_ring`), so they lie in the unit ball, the realization converges there, and the push agrees with it (`Charts.FormalFlow.eq_realize_of_isFractionRing`).

## Main results

* `Charts.IsCoordinateTranslation.exists_boundaryFlow_of_formalFlow`: the flow at the boundary of a formal flow that is a coordinate translation, equal to the realization on the ring of the chart.
* `Charts.IsCoordinateTranslation.exists_boundaryFlow`: the flow at the boundary of a coordinate translation.
-/

open NNReal Cardinal

universe u

namespace Singularity.Charts

open Monomialization

noncomputable section

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {L : IntermediateField k (HahnSeries ℝ κ)}

local notation "Ω" => HahnSeries ℝ κ

/-- `f^{e_a + e_b} = f_a f_b` for the product `μ^f = ∏_i f_i^{μ_i}`. -/
theorem prod_single_add_single_pow_eq {M : Type*} [CommMonoid M] {ι : Type*} (f : ι → M)
    (a b : ι) :
    (Finsupp.single a 1 + Finsupp.single b 1).prod (fun i e => f i ^ e) = f a * f b := by
  classical
  rw [Finsupp.prod_add_index' (h := fun i e => f i ^ e) (fun _ => pow_zero _)
      (fun _ _ _ => pow_add _ _ _),
    Finsupp.prod_single_index (h := fun i e => f i ^ e) (pow_zero _),
    Finsupp.prod_single_index (h := fun i e => f i ^ e) (pow_zero _), pow_one, pow_one]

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
  classical
  obtain ⟨D, t, θ, P, hF⟩ :=
    hC.hasPolynomialModel_of_coord F fun m => h.seriesCoeff_coord_mem hC m
  have hc : ρ l₀ < 1 := hcap.trans_lt F.cap_lt_one
  have hcr : ρ l₀ ≤ F.radius := (F.isNormNonincreasingAt_iff hcap).1 hnni
  set μ : ι ⊕ Fin N →₀ ℕ := Finsupp.single (Sum.inl l₀) 1 + Finsupp.single (Sum.inr i₀) 1
    with hμdef
  have hμ : μ ≠ 0 := fun hμ0 => by
    have h' := DFunLike.congr_fun hμ0 (Sum.inl l₀)
    simp [hμdef] at h'
  have huw : MvPolynomial.aeval (Sum.elim z a) (MvPolynomial.monomial μ (1 : L)) =
      z l₀ * a i₀ := by
    rw [MvPolynomial.aeval_monomial, map_one, one_mul, hμdef, prod_single_add_single_pow_eq,
      Sum.elim_inl, Sum.elim_inr]
  have hu : IsGaussTuple L (fun _ : Fin 1 => z l₀ * a i₀) fun _ => ρ l₀ := by
    have h' := isGaussTuple_aeval_monomial hw hμ
    rwa [huw, hμdef, prod_single_add_single_pow_eq, Sum.elim_inl, Sum.elim_inr, Pi.one_apply,
      mul_one] at h'
  have hr : ∀ i, 0 < Sum.elim ρ (1 : Fin N → ℝ≥0) i := by
    rintro (i | i)
    exacts [hρ i, one_pos]
  obtain ⟨Φ, hΦ, hΦk, hgen, hΦL, hΦz⟩ :=
    hF.exists_boundaryFlow_isGenericFlow h0 h1 hL hG hG1 hc hu hcr hw hr hμ huw
  have := hF.isFractionRing
  have hR : ∀ f ∈ (localRing (Algebra.adjoin k (insert θ (Set.range t)))).comap L.val, ∀ e,
      absVal ((PowerSeries.coeff e (F.toAlgHom f) : L) : Ω) ≤ 1 := fun f hf e =>
    hF.absVal_coeff_le_one hf e
  have hΦR : ∀ f ∈ (localRing (Algebra.adjoin k (insert θ (Set.range t)))).comap L.val,
      Φ f = F.realize (z l₀ * a i₀) f := fun f hf =>
    (hΦL f).trans (hF.boundaryPush_eq_realize hc hu hf)
  have hz : absVal (z l₀) ≤ ρ l₀ := by simpa using (hw.absVal_eq (Sum.inl l₀)).le
  have ha : absVal (a i₀) ≤ 1 := by simpa using (hw.absVal_eq (Sum.inr i₀)).le
  have hb : absVal (z l₀ * a i₀) ≤ ρ l₀ := by
    rw [map_mul]
    exact (mul_le_mul' hz ha).trans_eq (mul_one _)
  have hRL : (C.ring : Set Ω) ⊆ L := hC.model.localRing_subset
  have hx1 : ∀ f (hf : f ∈ C.ring) e,
      absVal ((PowerSeries.coeff e (F.toAlgHom ⟨f, hRL hf⟩) : L) : Ω) ≤ 1 := fun f hf e => by
    have h' := hC.model.absVal_le_one (seriesCoeff_mem_ring hC h hf e)
    rw [seriesCoeff, ofAmbient_of_mem (hRL hf)] at h'
    exact h'
  have hreal : ∀ f ∈ C.ring, Φ f = F.realize (z l₀ * a i₀) (ofAmbient L f) := fun f hf => by
    rw [ofAmbient_of_mem (hRL hf)]
    exact FormalFlow.eq_realize_of_isFractionRing hR hb hc
      (((Φ : Ω ≃+* Ω) : Ω →+* Ω).comp (algebraMap L Ω)) hΦR
      (F.absValTendsToZero_realizeTerm_of_le_one hb hc (hx1 f hf))
  refine ⟨Φ, hΦ, hΦk, hgen, FormalFlow.hasGroupLaw_of_eq_realize hR l₀ hz hc i₀ ha hΦR hΦz,
    ?_, hreal, hΦz⟩
  unfold IsAxisFamily
  refine ⟨fun f hf => ?_, hΦz l₀⟩
  set x : L := ⟨f, hRL hf⟩
  have hconv := F.absValTendsToZero_realizeTerm_of_le_one hb hc (hx1 f hf)
  have hterm : axisTerm L F.toAlgHom (z l₀ * a i₀) f = F.realizeTerm (z l₀ * a i₀) x := by
    funext e
    show seriesCoeff L F.toAlgHom e (x : Ω) * _ =
      ((PowerSeries.coeff e (F.toAlgHom x) : L) : Ω) * _
    rw [seriesCoeff, ofAmbient_coe]
  have hsmall : IsSmall (axisTerm L F.toAlgHom (z l₀ * a i₀) f) := hterm ▸ hconv.isSmall
  refine ⟨hsmall, ?_⟩
  rw [hreal f hf, ofAmbient_of_mem (hRL hf), FormalFlow.realize_eq hconv]
  exact hsmall.hsum_congr fun e => by
    rw [AbsValTendsToZero.family_apply, hterm]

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
