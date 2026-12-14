/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.LocalRing.RingHom.Basic
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Localization.FractionRing

/-!
# A local ring of a normalized chart

This is the ring part of Step 4 of the proof of Proposition 9.1.2(c) of Volume 10 of the handbook (node SG0V100902). Let `R` be a domain, `M` a submonoid of nonzerodivisors and `A = M⁻¹ R`. Let `T = R[t_1, ..., t_n] ⊆ A` and let `B ⊆ A` be an `R`-subalgebra that contains `T` and is integral over it. In the proof, `T` is the chart `R[I/e^{q_j}]` of the blowup along a monomial ideal and `B` is the chart `R[e^c : c ∈ P_j]` of the log blowup.

Let `S` be an integrally closed local domain over `R`, with `R → S` injective, such that

* each `t_i = r_i/m_i` is an element `w_i` of `S`: `m_i w_i = r_i` in `S`;
* `S` is birational over `R`: every `s ∈ S` has `b s = a` for some `a, b ∈ R` with `b ≠ 0`;
* every `s ∈ S` is a quotient `e/u` with `u` a unit, and `e`, `u` integral over `R[w_1, ..., w_n]`.

This is what a local ring `S` of the normalized blowup gives, with `T` the chart of the blowup through which it factors. If the localizations of `B` at the primes over the maximal ideal of `R` are integrally closed and `R → S` is local, then `S` is the localization of `B` at a prime, by an injective map `B → S` over `R` (`exists_isLocalization_atPrime_of_isIntegral`).

## The proof

Let `K` be the fraction field of `S`. The map `R → K` is injective and sends `M` to units, so it extends to `θ : A → K`, which is injective, and `θ(t_i)` is the image of `w_i`. So `θ(T)` lies in `S`, and `θ(B)` is integral over `S`, hence lies in `S` since `S` is integrally closed. This gives `ι : B → S`. Let `𝔮` be the prime of `B` under the maximal ideal of `S`. It lies over the maximal ideal of `R`, so `B_𝔮` is integrally closed, and `K` is a fraction field of `B_𝔮` since `S` is birational over `R`. An element `e ∈ S` integral over `R[w] = ι(T)` is integral over `B_𝔮` in `K`, so it lies in `B_𝔮`: `e ι(d) = ι(c)` with `d ∉ 𝔮`. Writing `s = e/u` this way shows that every element of `S` is a quotient of elements of `ι(B)` by an element of `ι(B ∖ 𝔮)`.

## Main results

* `Singularity.exists_isLocalization_atPrime_of_isIntegral`: `S` is the localization of `B` at a prime over the maximal ideal of `R`.
-/

open IsLocalRing
open scoped nonZeroDivisors

namespace Singularity

variable {R S : Type*} [CommRing R] [CommRing S] [IsDomain S] [Algebra R S]
  {M : Submonoid R}

omit [IsDomain S] in
/-- An `R`-subalgebra `U` of `M⁻¹ R` whose image under an `R`-algebra map `θ` to the fraction field `K` of `S` lies in `S` maps to `S`, compatibly with `θ`. -/
theorem exists_algHom_of_le_comap_range {K : Type*} [Field K] [Algebra R K] [Algebra S K]
    [IsScalarTower R S K] [IsFractionRing S K] (θ : Localization M →ₐ[R] K)
    (U : Subalgebra R (Localization M))
    (hU : U ≤ (IsScalarTower.toAlgHom R S K).range.comap θ) :
    ∃ κ : U →ₐ[R] S, ∀ y : U, algebraMap S K (κ y) = θ y := by
  let e := AlgEquiv.ofInjective (IsScalarTower.toAlgHom R S K) (IsFractionRing.injective S K)
  refine ⟨e.symm.toAlgHom.comp ((θ.comp U.val).codRestrict _ fun y => hU y.2), fun y => ?_⟩
  have h := congrArg Subtype.val (e.apply_symm_apply ((θ.comp U.val).codRestrict _
    (fun y => hU y.2) y))
  exact h

/-- **A local ring of a normalized chart.** Let `R` be a local ring, `M` a submonoid of nonzerodivisors, `T = R[t_i] ⊆ M⁻¹ R` and `B` an `R`-subalgebra of `M⁻¹ R` that contains `T` and is integral over it. Let `S` be an integrally closed local domain over `R`, with `R → S` injective and local, such that `t_i = r_i/m_i` with `m_i w_i = r_i` in `S`, `S` is birational over `R`, and every element of `S` is `e/u` with `u` a unit and `e`, `u` integral over `R[w_i]`. If the localizations of `B` at the primes over the maximal ideal of `R` are integrally closed, then there is an injective map `ι : B → S` over `R` that makes `S` the localization of `B` at the prime `ι⁻¹(m_S)`, and this prime lies over the maximal ideal of `R`. -/
theorem exists_isLocalization_atPrime_of_isIntegral [IsLocalRing R] [IsLocalRing S]
    [IsIntegrallyClosed S] [IsLocalHom (algebraMap R S)] (hM : M ≤ R⁰)
    (hRS : Function.Injective (algebraMap R S)) {ι : Type*} (t : ι → Localization M)
    (w : ι → S) (m r : ι → R) (hm : ∀ i, m i ∈ M)
    (ht : ∀ i, t i * algebraMap R _ (m i) = algebraMap R _ (r i))
    (hw : ∀ i, algebraMap R S (m i) * w i = algebraMap R S (r i))
    (B : Subalgebra R (Localization M)) (hTB : Algebra.adjoin R (Set.range t) ≤ B)
    (hB : ∀ b ∈ B, IsIntegral (Algebra.adjoin R (Set.range t)) b)
    (hbir : ∀ s : S, ∃ a b : R, b ≠ 0 ∧ algebraMap R S b * s = algebraMap R S a)
    (hloc : ∀ s : S, ∃ e u : S, IsUnit u ∧ s * u = e ∧
      IsIntegral (Algebra.adjoin R (Set.range w)) e ∧ IsIntegral (Algebra.adjoin R (Set.range w)) u)
    (hnorm : ∀ (Q : Ideal B) [Q.IsPrime], Q.comap (algebraMap R B) = maximalIdeal R →
      IsIntegrallyClosed (Localization.AtPrime Q)) :
    ∃ f : B →ₐ[R] S, Function.Injective f ∧
      ((maximalIdeal S).comap f).comap (algebraMap R B) = maximalIdeal R ∧
      (letI := f.toRingHom.toAlgebra; IsLocalization.AtPrime S ((maximalIdeal S).comap f)) := by
  classical
  let K := FractionRing S
  have hSK : Function.Injective (algebraMap S K) := IsFractionRing.injective S K
  have hRK : Function.Injective (algebraMap R K) := by
    rw [IsScalarTower.algebraMap_eq R S K]
    exact hSK.comp hRS
  have hRK' : ∀ x : R, algebraMap S K (algebraMap R S x) = algebraMap R K x := fun x =>
    (IsScalarTower.algebraMap_apply R S K x).symm
  have hMu : ∀ y : M, IsUnit (Algebra.ofId R K y) := fun y =>
    ((map_ne_zero_iff _ hRK).mpr (nonZeroDivisors.ne_zero (hM y.2))).isUnit
  -- The map `θ : M⁻¹ R → K`.
  let θ : Localization M →ₐ[R] K := IsLocalization.liftAlgHom hMu
  have hθR : ∀ x : R, θ (algebraMap R _ x) = algebraMap R K x := θ.commutes
  have hθinj : Function.Injective θ := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨⟨x, y⟩, rfl⟩ := IsLocalization.mk'_surjective M z
    dsimp only at hz ⊢
    have h := congrArg θ (IsLocalization.mk'_spec (Localization M) x y)
    rw [map_mul, hz, zero_mul, hθR, eq_comm, map_eq_zero_iff _ hRK] at h
    rw [h, IsLocalization.mk'_zero]
  have hθt : ∀ i, θ (t i) = algebraMap S K (w i) := fun i => by
    have h1 := congrArg θ (ht i)
    have h2 := congrArg (algebraMap S K) (hw i)
    rw [map_mul, hθR, hθR] at h1
    rw [map_mul, hRK', hRK', ← h1, mul_comm] at h2
    exact mul_right_cancel₀ ((map_ne_zero_iff _ hRK).mpr (nonZeroDivisors.ne_zero (hM (hm i))))
      h2.symm
  -- `θ(T)` lies in `S`.
  set SK := (IsScalarTower.toAlgHom R S K).range
  have hT : Algebra.adjoin R (Set.range t) ≤ SK.comap θ :=
    Algebra.adjoin_le (Set.range_subset_iff.mpr fun i => ⟨w i, (hθt i).symm⟩)
  obtain ⟨κ, hκ⟩ := exists_algHom_of_le_comap_range θ _ hT
  -- `θ(B)` lies in `S`, since it is integral over `S`.
  have hBle : B ≤ SK.comap θ := fun b hb => by
    have h := IsIntegral.map_of_comp_eq (κ : Algebra.adjoin R (Set.range t) →+* S)
      (θ : Localization M →+* K) (RingHom.ext fun y => hκ y) (hB b hb)
    obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp h
    exact ⟨y, hy⟩
  obtain ⟨f, hf⟩ := exists_algHom_of_le_comap_range θ B hBle
  have hfinj : Function.Injective f := fun a b hab => Subtype.val_injective <| hθinj <| by
    rw [← hf, ← hf, hab]
  refine ⟨f, hfinj, ?_⟩
  set Q := (maximalIdeal S).comap f
  have hQR : Q.comap (algebraMap R B) = maximalIdeal R := by
    ext x
    rw [Ideal.mem_comap, Ideal.mem_comap, AlgHom.commutes]
    exact Ideal.ext_iff.mp (IsLocalRing.maximalIdeal_comap (algebraMap R S)) x
  refine ⟨hQR, ?_⟩
  let _ := f.toRingHom.toAlgebra
  have hQ : Q.IsPrime := Ideal.comap_isPrime _ _
  -- The map `B_𝔮 → K`, which makes `K` a fraction field of `B_𝔮`.
  have hunits : ∀ c : Q.primeCompl, IsUnit ((algebraMap S K).comp (f : B →+* S) c) := fun c =>
    (IsLocalRing.notMem_maximalIdeal.mp c.2).map (algebraMap S K)
  let lam : Localization.AtPrime Q →+* K := IsLocalization.lift hunits
  let _ : Algebra (Localization.AtPrime Q) K := lam.toAlgebra
  have hlam : ∀ c : B, algebraMap (Localization.AtPrime Q) K (algebraMap B _ c) =
      algebraMap S K (f c) := fun c => IsLocalization.lift_eq hunits c
  have hlam_mk : ∀ (c : B) (d : Q.primeCompl),
      algebraMap (Localization.AtPrime Q) K (IsLocalization.mk' _ c d) * algebraMap S K (f d) =
        algebraMap S K (f c) := fun c d => by
    rw [← hlam, ← hlam, ← map_mul, IsLocalization.mk'_spec]
  have hlamR : ∀ x : R, algebraMap (Localization.AtPrime Q) K
      (algebraMap B _ (algebraMap R B x)) = algebraMap R K x := fun x => by
    rw [hlam, f.commutes, hRK']
  have hlaminj : Function.Injective (algebraMap (Localization.AtPrime Q) K) := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨⟨c, d⟩, rfl⟩ := IsLocalization.mk'_surjective Q.primeCompl z
    dsimp only
    have h := hlam_mk c d
    rw [hz, zero_mul, eq_comm, map_eq_zero_iff _ hSK, map_eq_zero_iff _ hfinj] at h
    rw [h, IsLocalization.mk'_zero]
  have : FaithfulSMul (Localization.AtPrime Q) K :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr hlaminj
  have hfrac : ∀ s : S, ∃ a b : R, algebraMap S K s = algebraMap R K a / algebraMap R K b :=
    fun s => by
      obtain ⟨a, b, hb, h⟩ := hbir s
      refine ⟨a, b, eq_div_of_mul_eq ((map_ne_zero_iff _ hRK).mpr hb) ?_⟩
      rw [← hRK', ← hRK', ← map_mul, mul_comm, h]
  have : IsFractionRing (Localization.AtPrime Q) K := IsFractionRing.of_field (Localization.AtPrime Q) K fun z => by
    obtain ⟨x, y, -, rfl⟩ := IsFractionRing.div_surjective (A := S) z
    obtain ⟨a₁, b₁, h₁⟩ := hfrac x
    obtain ⟨a₂, b₂, h₂⟩ := hfrac y
    refine ⟨algebraMap B _ (algebraMap R B (a₁ * b₂)),
      algebraMap B _ (algebraMap R B (b₁ * a₂)), ?_⟩
    rw [hlamR, hlamR, h₁, h₂, map_mul, map_mul, div_div_div_eq]
  have : IsIntegrallyClosed (Localization.AtPrime Q) := hnorm Q hQR
  -- An element of `S` integral over `R[w]` is a quotient `ι(c)/ι(d)` with `d ∉ 𝔮`.
  have hwf : Algebra.adjoin R (Set.range w) ≤ f.range := Algebra.adjoin_le
    (Set.range_subset_iff.mpr fun i => ⟨⟨t i, hTB (Algebra.subset_adjoin ⟨i, rfl⟩)⟩,
      hSK ((hf _).trans (hθt i))⟩)
  let e := AlgEquiv.ofInjective f hfinj
  let κw : Algebra.adjoin R (Set.range w) →+* Localization.AtPrime Q :=
    (algebraMap B _).comp (e.symm.toAlgHom.comp (Subalgebra.inclusion hwf) :
      Algebra.adjoin R (Set.range w) →+* B)
  have hκw : ∀ y : Algebra.adjoin R (Set.range w),
      algebraMap (Localization.AtPrime Q) K (κw y) = algebraMap S K y := fun y => by
    change algebraMap (Localization.AtPrime Q) K (algebraMap B _ (e.symm _)) = _
    rw [hlam]
    have h := congrArg Subtype.val (e.apply_symm_apply (Subalgebra.inclusion hwf y))
    rw [AlgEquiv.ofInjective_apply] at h
    exact congrArg (algebraMap S K) h
  have hquot : ∀ x : S, IsIntegral (Algebra.adjoin R (Set.range w)) x →
      ∃ (c : B) (d : Q.primeCompl), x * f d = f c := fun x hx => by
    have hcomp : (algebraMap (Localization.AtPrime Q) K).comp κw =
        (algebraMap S K).comp (algebraMap (Algebra.adjoin R (Set.range w)) S) :=
      RingHom.ext fun y => hκw y
    have h : IsIntegral (Localization.AtPrime Q) (algebraMap S K x) :=
      IsIntegral.map_of_comp_eq (T := Localization.AtPrime Q) (U := K) κw (algebraMap S K) hcomp hx
    obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp h
    obtain ⟨⟨c, d⟩, rfl⟩ := IsLocalization.mk'_surjective Q.primeCompl y
    refine ⟨c, d, hSK ?_⟩
    rw [map_mul, ← hy, hlam_mk]
  refine (isLocalization_iff (M := Q.primeCompl) (S := S)).mpr ⟨fun c => IsLocalRing.notMem_maximalIdeal.mp c.2, fun s => ?_, fun {a b} h =>
    ⟨1, by rw [hfinj h]⟩⟩
  obtain ⟨e', u, hu, hs, he, hu'⟩ := hloc s
  obtain ⟨c₁, d₁, h₁⟩ := hquot e' he
  obtain ⟨c₂, d₂, h₂⟩ := hquot u hu'
  have hc₂ : c₂ ∈ Q.primeCompl := fun hc => by
    have : IsUnit (f c₂) := by
      rw [← h₂]
      exact hu.mul (IsLocalRing.notMem_maximalIdeal.mp d₂.2)
    exact (IsLocalRing.mem_maximalIdeal _).mp hc this
  refine ⟨(c₁ * d₂, ⟨c₂, hc₂⟩ * d₁), ?_⟩
  change s * f (c₂ * d₁) = f (c₁ * d₂)
  rw [map_mul, map_mul, ← h₁, ← h₂, ← hs]
  ring

end Singularity
