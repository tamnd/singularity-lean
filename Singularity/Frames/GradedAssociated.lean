/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.GradedIntegralClosure
import Singularity.Frames.WallHomChart

/-!
# Homogeneous associates in a `ℤ^r` graded domain

Generic graded algebra for Theorem 7.12 Step 4 of Statement P (item 7d.2a3 of issue #1432), the
step towards homogeneous log charts at points where the chart need not be free. Let `B` be a
Noetherian domain graded by `ℤ^r`, `L` its localization at a prime `y` with `L` integrally closed,
`J ≠ 0` a homogeneous ideal and `b ≠ 0` in `L` such that every prime of `L` containing `b` contains
`J`. Then `b` is associated in `L` to a homogeneous element of `B`.

**Proof.** Write `b = f / s` with `s ∉ y`. Choose `ρ : ℤ^r → ℤ` injective on the support of `f`,
and coarsen the grading along `ρ`. The coarse grading embeds `B` in a Laurent ring
(`Singularity.Algebra.coarseLaurent`), and `J` stays homogeneous for it. The one variable
result `Singularity.WallQuotient.component_mem_span` says that every coarse component of `f` lies
in `b L`. Since `ρ` is injective on the support of `f`, these are the components `f_ℓ` of `f`. So
`f_ℓ = u_ℓ b` for each `ℓ`, and `∑ u_ℓ = s` is a unit of the local ring `L`. Hence some `u_ℓ` is a
unit, and `f_ℓ` is associated to `b`.

## Main results

* `Singularity.Algebra.exists_associated_isHomogeneousElem`: the homogeneous associate.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open LaurentPolynomial DirectSum
open scoped Polynomial

namespace Singularity.Algebra

open WallQuotient

variable {B : Type*} [CommRing B] [IsDomain B] {r : ℕ}
  (𝒜 : (Fin r → ℤ) → AddSubgroup B) [GradedRing 𝒜] (ρ : (Fin r → ℤ) →+ ℤ)

omit [IsDomain B] in
private theorem coarseLaurent_coarseProj (k : ℤ) (x : B) :
    coarseLaurent 𝒜 ρ (coarseProj 𝒜 ρ k x) = C ((coarseLaurent 𝒜 ρ x).coeff k) * T k := by
  have h := C_coeff_coarseRees_monomial_mul_T 𝒜 ρ 0 k x
  simp only [Polynomial.monomial_zero_left, coarseRees, Polynomial.coe_eval₂RingHom,
    Polynomial.eval₂_C] at h
  exact h.symm

omit [IsDomain B] in
private theorem coarseLaurent_injective : Function.Injective (coarseLaurent 𝒜 ρ) := fun a c h => by
  have hC : ∀ a, coarseRees 𝒜 ρ (Polynomial.C a) = coarseLaurent 𝒜 ρ a := fun a => by
    simp [coarseRees]
  have h1 := evalOne_coarseRees 𝒜 ρ (Polynomial.C a)
  have h2 := evalOne_coarseRees 𝒜 ρ (Polynomial.C c)
  rw [hC, h] at h1
  rw [hC, h1] at h2
  exact Polynomial.C_injective (IsFractionRing.injective B[X] (FractionRing B[X]) h2)

/-- The coarse components of `f ∈ b L` lie in `b L`: transport to the coarse Laurent model and
apply the one variable result there. -/
private theorem coarseProj_mem_span [IsNoetherianRing B] {y : Ideal B} [y.IsPrime] {L : Type*}
    [CommRing L] [Algebra B L] [IsLocalization.AtPrime L y] [IsIntegrallyClosed L]
    {J : Ideal B} (hJ : J.IsHomogeneous 𝒜) (hJ0 : J ≠ ⊥) {b : L} (hb : b ≠ 0)
    (hbJ : ∀ P : Ideal L, P.IsPrime → b ∈ P → J ≤ P.comap (algebraMap B L))
    {f : B} (hf : algebraMap B L f ∈ Ideal.span {b}) (n : ℤ) :
    algebraMap B L (coarseProj 𝒜 ρ n f) ∈ Ideal.span {b} := by
  classical
  -- the coarse model `D` and the isomorphism `e`
  obtain ⟨e, he⟩ : ∃ e : B ≃+* (coarseLaurent 𝒜 ρ).range,
      ∀ a, (e a : _) = coarseLaurent 𝒜 ρ a :=
    ⟨RingEquiv.ofBijective (coarseLaurent 𝒜 ρ).rangeRestrict
      ⟨fun a c h => coarseLaurent_injective 𝒜 ρ (congrArg Subtype.val h),
        (coarseLaurent 𝒜 ρ).rangeRestrict_surjective⟩, fun _ => rfl⟩
  have hes : ∀ x, coarseLaurent 𝒜 ρ (e.symm x) = x := fun x => by rw [← he, e.apply_symm_apply]
  have hD : IsGraded (coarseLaurent 𝒜 ρ).range := by
    rintro _ ⟨x, rfl⟩ k
    exact ⟨coarseProj 𝒜 ρ k x, coarseLaurent_coarseProj 𝒜 ρ k x⟩
  have hcomp : ∀ a k, hD.component (e a) k = e (coarseProj 𝒜 ρ k a) := fun a k =>
    Subtype.ext (by rw [IsGraded.coe_component, he, he, coarseLaurent_coarseProj])
  -- transport of the hypotheses to `D`
  have : IsNoetherianRing (coarseLaurent 𝒜 ρ).range := isNoetherianRing_of_ringEquiv B e
  set yD : Ideal (coarseLaurent 𝒜 ρ).range := y.comap e.symm.toRingHom
  have hM : y.primeCompl.map e.toMonoidHom = yD.primeCompl := by
    ext z
    refine ⟨?_, fun hz => ⟨e.symm z, hz, e.apply_symm_apply z⟩⟩
    rintro ⟨x, hx, rfl⟩
    change e.symm (e x) ∉ y
    rwa [e.symm_apply_apply]
  obtain ⟨φ, hφ⟩ : ∃ φ : L ≃+* Localization.AtPrime yD,
      ∀ x, φ (algebraMap B L x) = algebraMap _ _ (e x) :=
    ⟨IsLocalization.ringEquivOfRingEquiv L _ e hM, IsLocalization.ringEquivOfRingEquiv_eq hM⟩
  have : IsIntegrallyClosed (Localization.AtPrime yD) := IsIntegrallyClosed.of_equiv φ
  have hJD : IsHomogeneousPrime _ (J.comap e.symm.toRingHom) := by
    intro x hx k hk
    change e.symm _ ∈ J
    have : (⟨_, hk⟩ : (coarseLaurent 𝒜 ρ).range) = e (coarseProj 𝒜 ρ k (e.symm x)) :=
      Subtype.ext (by rw [he, coarseLaurent_coarseProj, hes])
    rw [this, e.symm_apply_apply]
    exact coarseProj_mem ρ hJ k hx
  have hJD0 : J.comap e.symm.toRingHom ≠ ⊥ := by
    obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJ0
    refine fun h => ha0 (e.injective ?_)
    have : e a ∈ J.comap e.symm.toRingHom := by
      change e.symm (e a) ∈ J; rwa [e.symm_apply_apply]
    rw [h, Ideal.mem_bot] at this
    rw [this, map_zero]
  have hbJD : ∀ P : Ideal (Localization.AtPrime yD), P.IsPrime → φ b ∈ P →
      J.comap e.symm.toRingHom ≤ P.comap (algebraMap _ _) := fun P hP hbP x hx => by
    have := hbJ (P.comap φ) (Ideal.comap_isPrime _ _) hbP hx
    change φ (algebraMap B L (e.symm x)) ∈ P at this
    rwa [hφ, e.apply_symm_apply] at this
  -- the one variable result
  have hmap : ∀ a : L, a ∈ Ideal.span {b} ↔ φ a ∈ Ideal.span {φ b} := fun a => by
    simp only [Ideal.mem_span_singleton, map_dvd_iff]
  have hfD : algebraMap _ (Localization.AtPrime yD) (e f) ∈ Ideal.span {φ b} := by
    rw [← hφ]; exact (hmap _).1 hf
  have key := component_mem_span hD hJD hJD0 ((map_ne_zero_iff φ φ.injective).2 hb) hbJD hfD n
  rw [hcomp, ← hφ] at key
  exact (hmap _).2 key

/-- **Homogeneous associates.** Let `B` be a Noetherian domain graded by `ℤ^r`, `L` its
localization at a prime `y` with `L` integrally closed, `J ≠ 0` a homogeneous ideal of `B`, and
`b ≠ 0` in `L` such that every prime of `L` containing `b` contains `J`. Then some homogeneous
`z ∈ B` is associated to `b` in `L`. -/
theorem exists_associated_isHomogeneousElem [IsNoetherianRing B] {y : Ideal B} [y.IsPrime]
    {L : Type*} [CommRing L] [Algebra B L] [IsLocalization.AtPrime L y] [IsIntegrallyClosed L]
    {J : Ideal B} (hJ : J.IsHomogeneous 𝒜) (hJ0 : J ≠ ⊥) {b : L} (hb : b ≠ 0)
    (hbJ : ∀ P : Ideal L, P.IsPrime → b ∈ P → J ≤ P.comap (algebraMap B L)) :
    ∃ z : B, SetLike.IsHomogeneousElem 𝒜 z ∧ Associated (algebraMap B L z) b := by
  classical
  have := IsLocalization.isDomain_of_atPrime L y
  have := IsLocalization.AtPrime.isLocalRing L y
  obtain ⟨⟨f, s⟩, hfs⟩ := IsLocalization.mk'_surjective y.primeCompl b
  have hf : algebraMap B L f = b * algebraMap B L (s : B) := by
    rw [← hfs, IsLocalization.mk'_spec]
  have hfb : algebraMap B L f ∈ Ideal.span {b} :=
    Ideal.mem_span_singleton'.2 ⟨_, (hf.trans (mul_comm _ _)).symm⟩
  obtain ⟨ρ, hρ⟩ := exists_addMonoidHom_injOn (decompose 𝒜 f).support
  have hcomp : ∀ ℓ ∈ (decompose 𝒜 f).support,
      coarseProj 𝒜 ρ (ρ ℓ) f = (decompose 𝒜 f ℓ : B) := fun ℓ hℓ => by
    rw [coarseProj_eq_sum, Finset.sum_eq_single ℓ (fun ℓ' h' hne => ite_eq_right fun h => hne
      (hρ h' hℓ h)) (fun h => absurd hℓ h), ite_eq_left rfl]
  choose u hu using fun ℓ => Ideal.mem_span_singleton'.1
    (coarseProj_mem_span 𝒜 ρ (y := y) hJ hJ0 hb hbJ hfb (ρ ℓ))
  have h1 : ∀ ℓ ∈ (decompose 𝒜 f).support, u ℓ * b = algebraMap B L (decompose 𝒜 f ℓ : B) :=
    fun ℓ hℓ => by rw [hu, hcomp ℓ hℓ]
  have hsum : ∑ ℓ ∈ (decompose 𝒜 f).support, u ℓ = algebraMap B L (s : B) := by
    refine mul_right_cancel₀ hb ?_
    rw [Finset.sum_mul, Finset.sum_congr rfl h1, ← map_sum, sum_support_decompose, hf, mul_comm]
  obtain ⟨ℓ, hℓ, hu1⟩ : ∃ ℓ ∈ (decompose 𝒜 f).support, IsUnit (u ℓ) := by
    by_contra! hall
    have hmem : ∑ ℓ ∈ (decompose 𝒜 f).support, u ℓ ∈ IsLocalRing.maximalIdeal L :=
      Ideal.sum_mem _ fun ℓ hℓ => (IsLocalRing.mem_maximalIdeal _).2 (hall ℓ hℓ)
    rw [hsum] at hmem
    exact (IsLocalRing.mem_maximalIdeal _).1 hmem (IsLocalization.map_units L s)
  refine ⟨decompose 𝒜 f ℓ, ⟨ℓ, SetLike.coe_mem _⟩, ?_⟩
  rw [← h1 ℓ hℓ]
  exact associated_unit_mul_left b (u ℓ) hu1

end Singularity.Algebra
