/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.AxisLetter
import Singularity.Charts.Proof.BoundaryFlow
import Singularity.Charts.Proof.BoundaryFlowLaw

/-!
# The flow at the boundary of a polynomial model

Item SC14 of the proof of Statement C (Volume 10, Section 21.3). Let `α` be a formal flow of `L`
with a polynomial model `L = k(t, θ)` (`Charts.FormalFlow.IsPolynomialModel`), norm-nonincreasing
at `ρ_{l₀} ≤ cap`, and let `(z, a)` be a finite Gauss tuple over `L` of radii `(ρ, 1)` with `ρ > 0`.
Then for every class `G` of automorphisms of `Ω` that holds the identity and is closed under
composing with isometric automorphisms fixing `k`, there is an automorphism `Φ` of `Ω` that is a
generic flow over `(L(z), a)`, has a group law over `(L(z), a)`, fixes every `z_l`, and is the
realization `Σ_e coeff_e α(f) (z_{l₀} a_{i₀})^e` at every `f ∈ L` whose coefficients lie in the
unit ball. On every such subset `R` of `L` it is an axis family (`Charts.IsAxisFamily`).

This is the part of `Charts.IsCoordinateTranslation.exists_boundaryFlow_of_formalFlow` that only
reads the polynomial model. The enrichment of a configuration by axis variables applies it to the
formal flows of the configuration, which have polynomial models but need not be coordinate
translations of a chart.

**The proof.** The monomial `u = z_{l₀} a_{i₀}` is a Gauss element of radius `ρ_{l₀}` over `L`
(`Charts.isGaussTuple_aeval_monomial`), so the generic flow at the boundary
(`Charts.FormalFlow.IsPolynomialModel.exists_boundaryFlow_isGenericFlow`) gives `Φ`, equal to the
push at the boundary `Q_u` on `L`. The push is the realization on the
local ring of `k[t, θ]`, which has fraction field `L`, so `Φ` has a group law
(`Charts.FormalFlow.hasGroupLaw_of_eq_realize`) and agrees with the realization wherever it
converges (`Charts.FormalFlow.eq_realize_of_isFractionRing`).

## Main results

* `Charts.FormalFlow.IsPolynomialModel.isAffineModelIn`: `k[t, θ]` is an affine model of `L`.
* `Charts.FormalFlow.IsPolynomialModel.exists_axisFlow`: the flow at the boundary of a polynomial
  model, an axis family on every subset of `L` where the coefficients lie in the unit ball.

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

/-- `f^{e_a + e_b} = f_a f_b` for the product `μ^f = ∏_i f_i^{μ_i}`. -/
theorem prod_single_add_single_pow_eq {M : Type*} [CommMonoid M] {ι : Type*} (f : ι → M)
    (a b : ι) :
    (Finsupp.single a 1 + Finsupp.single b 1).prod (fun i e => f i ^ e) = f a * f b := by
  classical
  rw [Finsupp.prod_add_index' (h := fun i e => f i ^ e) (fun _ => pow_zero _)
      (fun _ _ _ => pow_add _ _ _),
    Finsupp.prod_single_index (h := fun i e => f i ^ e) (pow_zero _),
    Finsupp.prod_single_index (h := fun i e => f i ^ e) (pow_zero _), pow_one, pow_one]

namespace FormalFlow.IsPolynomialModel

variable {F : FormalFlow L} {D : ℕ} {t : Fin D → HahnSeries ℝ κ} {θ : HahnSeries ℝ κ}
  {P : Polynomial (MvPolynomial (Fin D) k)}

/-- The algebra `k[t, θ]` of a polynomial model `L = k(t, θ)` is an affine model of `L`. -/
theorem isAffineModelIn (hF : F.IsPolynomialModel t θ P) :
    IsAffineModelIn L (Algebra.adjoin k (insert θ (Set.range t))) := by
  classical
  have hAL : ∀ a ∈ Algebra.adjoin k (insert θ (Set.range t)), a ∈ L := fun a ha => by
    rw [hF.2.1]
    exact IntermediateField.algebra_adjoin_le_adjoin k _ ha
  refine ⟨⟨insert θ (Finset.univ.image t), ?_⟩, hAL, fun f hf => ?_, fun a ha =>
    hF.absVal_le_one_of_mem (mem_localRing_of_mem ha)⟩
  · rw [Finset.coe_insert, Finset.coe_image, Finset.coe_univ, Set.image_univ]
  · obtain ⟨a, b, ha, hb, hb0, hab⟩ := hF.exists_div ⟨f, hf⟩
    refine ⟨a, ha, b, hb, fun h => hb0 (Subtype.ext h), ?_⟩
    have h := congrArg Subtype.val hab
    rwa [IntermediateField.coe_div] at h

/-- **The flow at the boundary of a polynomial model.** Let `k` have characteristic `p` and
`κ ⊇ k` be algebraically closed with transcendence degree over `k` larger than `ℵ₀` and than
`#k`, with `trdeg_k L ≤ ℵ₀`. Let `F` be a formal flow of `L` with a polynomial model,
norm-nonincreasing at `ρ_{l₀} ≤ cap`, and `(z, a)` a finite Gauss tuple over `L` of radii `(ρ, 1)`
with `ρ > 0`. Then there is an isometric automorphism `Φ` of `Ω` fixing `k` that is a generic flow
over `(L(z), a)` for every class `G` holding the identity and closed under composing with
isometric automorphisms fixing `k`, has a group law over `(L(z), a)`, is an axis family of `F` on
every subset of `L` on which the coefficients of `F` lie in the unit ball, is the realization
`Q_{z_{l₀} a_{i₀}}` of `F` at every element of `L` whose coefficients lie in the unit ball, and
fixes every `z_l`. -/
theorem exists_axisFlow {p : ℕ} [Fact p.Prime] [CharP k p] [IsAlgClosed κ]
    (hF : F.IsPolynomialModel t θ P) (h0 : ℵ₀ < Algebra.trdeg k κ)
    (h1 : #k < Algebra.trdeg k κ) (hL : Algebra.trdeg k L ≤ ℵ₀) {G : (Ω ≃+* Ω) → Prop}
    (hG : ∀ g τ, G g → IsIsometric τ → FixesGround k τ → G (τ.trans g))
    (hG1 : G (RingEquiv.refl _)) {ι : Type*} [Finite ι] {z : ι → Ω} {ρ : ι → ℝ≥0} {N : ℕ}
    {a : Fin N → Ω} (hw : IsGaussTuple L (Sum.elim z a) (Sum.elim ρ 1)) (hρ : ∀ i, 0 < ρ i)
    (l₀ : ι) (i₀ : Fin N) (hcap : ρ l₀ ≤ F.cap)
    (hnni : IsNormNonincreasingAt L F.toAlgHom (ρ l₀)) :
    ∃ Φ : Ω ≃+* Ω, IsIsometric Φ ∧ FixesGround k Φ ∧
      IsGenericFlow G (Charts.adjoinTuple L z) a Φ ∧ HasGroupLaw (Charts.adjoinTuple L z) a Φ ∧
      (∀ (R : Set Ω) (hRL : R ⊆ L), (∀ f (hf : f ∈ R) e,
          absVal ((PowerSeries.coeff e (F.toAlgHom ⟨f, hRL hf⟩) : L) : Ω) ≤ 1) →
        IsAxisFamily L F.toAlgHom R (z l₀) a i₀ Φ) ∧
      (∀ x : L, (∀ e, absVal ((PowerSeries.coeff e (F.toAlgHom x) : L) : Ω) ≤ 1) →
        Φ x = F.realize (z l₀ * a i₀) x) ∧ ∀ i, Φ (z i) = z i := by
  classical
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
  have hreal : ∀ x : L, (∀ e, absVal ((PowerSeries.coeff e (F.toAlgHom x) : L) : Ω) ≤ 1) →
      Φ x = F.realize (z l₀ * a i₀) x := fun x hx =>
    FormalFlow.eq_realize_of_isFractionRing hR hb hc
      (((Φ : Ω ≃+* Ω) : Ω →+* Ω).comp (algebraMap L Ω)) hΦR
      (F.absValTendsToZero_realizeTerm_of_le_one hb hc hx)
  refine ⟨Φ, hΦ, hΦk, hgen, FormalFlow.hasGroupLaw_of_eq_realize hR l₀ hz hc i₀ ha hΦR hΦz,
    fun R hRL hx1 => ?_, hreal, hΦz⟩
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
  rw [show Φ f = F.realize (z l₀ * a i₀) x from hreal x (hx1 f hf), FormalFlow.realize_eq hconv]
  exact hsmall.hsum_congr fun e => by
    rw [AbsValTendsToZero.family_apply, hterm]

end FormalFlow.IsPolynomialModel

end

end Singularity.Charts
