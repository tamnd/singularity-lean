/-
Copyright (c) 2026 Duc Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

/-!
# Principal ideals of a Noetherian normal domain

In the proof of Theorem 6.2.8 of Volume 10 the book cites [Mat, Theorem 11.5]: in a Noetherian
integrally closed domain `R` a principal ideal `b R` is the intersection of its localizations at
the height one primes containing `b`. This file proves the form used there.

* `Singularity.isPrincipal_maximalIdeal_of_forall_mem_iff`: let `S` be a Noetherian local
  integrally closed domain and `B ≠ 0`, `C` in `S` with `z ∈ 𝔪` if and only if `z C ∈ B S`.
  Then `𝔪` is principal. Either some `z ∈ 𝔪` has `z C = B t` with `t` a unit, and then
  `𝔪 = z S`, or `C / B` maps `𝔪` into itself, so it is integral over `S`, hence lies in `S`,
  and then `1 ∈ 𝔪`.
* `Singularity.exists_height_one_of_notMem_span_singleton`: if `R` is a Noetherian integrally
  closed domain, `b ≠ 0` and `a ∉ b R`, then there is a prime `𝔭` of height one, minimal over
  `b`, with `s a ∉ b R` for all `s ∉ 𝔭`. Take an associated prime `𝔭 = (b R : c)` of `R / b R`
  containing `(b R : a)`, and apply the local statement to `R_𝔭`, which is then a discrete
  valuation ring.
-/

namespace Singularity

open IsLocalRing

/-- Let `S` be a Noetherian local integrally closed domain and `B ≠ 0`, `C` in `S` such that
`z` lies in the maximal ideal exactly when `z C ∈ B S`. Then the maximal ideal is principal.
This is the local step of [Mat, Theorem 11.5], used in Theorem 6.2.8 of Volume 10. -/
theorem isPrincipal_maximalIdeal_of_forall_mem_iff {S : Type*} [CommRing S] [IsDomain S]
    [IsLocalRing S] [IsNoetherianRing S] [IsIntegrallyClosed S] {B C : S} (hB : B ≠ 0)
    (h : ∀ z, z ∈ maximalIdeal S ↔ ∃ t, z * C = B * t) :
    (maximalIdeal S).IsPrincipal := by
  by_cases hbot : maximalIdeal S = ⊥
  · rw [hbot]
    exact ⟨⟨0, by simp⟩⟩
  by_cases hcase : ∃ z ∈ maximalIdeal S, ∃ t, z * C = B * t ∧ IsUnit t
  · obtain ⟨z, hzm, t, hz, ht⟩ := hcase
    refine ⟨⟨z, ?_⟩⟩
    show maximalIdeal S = Ideal.span {z}
    refine le_antisymm (fun z' hz' => ?_) ((Ideal.span_singleton_le_iff_mem _).2 hzm)
    obtain ⟨t', hz'⟩ := (h z').1 hz'
    have key : B * (z' * t) = B * (z * t') := by linear_combination (-z') * hz + z * hz'
    have key' := mul_left_cancel₀ hB key
    rw [Ideal.mem_span_singleton]
    refine ⟨t' * ↑ht.unit⁻¹, ?_⟩
    calc z' = z' * t * ↑ht.unit⁻¹ := by rw [mul_assoc, ht.mul_val_inv, mul_one]
      _ = z * (t' * ↑ht.unit⁻¹) := by rw [key', mul_assoc]
  push Not at hcase
  exfalso
  let K := FractionRing S
  have hinj := IsFractionRing.injective S K
  have hB' : algebraMap S K B ≠ 0 := (map_ne_zero_iff _ hinj).2 hB
  let y : K := algebraMap S K C / algebraMap S K B
  let N : Submodule S K := Submodule.map (Algebra.linearMap S K) (maximalIdeal S)
  have hN : N ≠ ⊥ := by
    obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    intro hN
    have hmem : Algebra.linearMap S K z ∈ N := Submodule.mem_map_of_mem hz
    rw [hN, Submodule.mem_bot, Algebra.linearMap_apply, map_eq_zero_iff _ hinj] at hmem
    exact hz0 hmem
  have hN' : N.FG := (IsNoetherian.noetherian _).map _
  have hy : ∀ n ∈ N, y • n ∈ N := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨t, ht⟩ := (h z).1 hz
    have htm : t ∈ maximalIdeal S := (IsLocalRing.mem_maximalIdeal t).2 (hcase z hz t ht)
    refine ⟨t, htm, ?_⟩
    have ht' := congrArg (algebraMap S K) ht
    simp only [map_mul] at ht'
    show algebraMap S K t = y * algebraMap S K z
    rw [eq_comm, div_mul_eq_mul_div, div_eq_iff hB']
    linear_combination ht'
  obtain ⟨s, hs⟩ := IsIntegrallyClosed.isIntegral_iff.1
    (isIntegral_of_smul_mem_submodule N hN hN' y hy)
  rw [eq_div_iff hB'] at hs
  have hCs : C = B * s := by
    apply hinj
    rw [map_mul]
    linear_combination -hs
  have h1 : (1 : S) ∈ maximalIdeal S := (h 1).2 ⟨s, by rw [one_mul]; exact hCs⟩
  exact (IsLocalRing.mem_maximalIdeal 1).1 h1 isUnit_one

/-- Let `R` be a Noetherian integrally closed domain, `b ≠ 0` and `a ∉ b R`. Then there is a
prime `𝔭` of height one, minimal over `b`, such that `s a ∉ b R` for every `s ∉ 𝔭`. This is the
form of [Mat, Theorem 11.5] used in the proof of Theorem 6.2.8 of Volume 10. -/
theorem exists_height_one_of_notMem_span_singleton {R : Type*} [CommRing R] [IsDomain R]
    [IsNoetherianRing R] [IsIntegrallyClosed R] {a b : R} (hb : b ≠ 0)
    (hab : a ∉ Ideal.span {b}) :
    ∃ p : Ideal R, p.IsPrime ∧ p.height = 1 ∧ p ∈ (Ideal.span {b}).minimalPrimes ∧
      ∀ s ∉ p, s * a ∉ Ideal.span {b} := by
  have hcol : ∀ r u : R, r ∈ (⊥ : Submodule R (R ⧸ Ideal.span {b})).colon
      {Ideal.Quotient.mk _ u} ↔ r * u ∈ Ideal.span {b} := by
    intro r u
    rw [Submodule.mem_colon_singleton, Submodule.mem_bot, Algebra.smul_def,
      Ideal.Quotient.algebraMap_eq, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
  have ha : Ideal.Quotient.mk (Ideal.span {b}) a ≠ 0 := by
    rwa [Ne, Ideal.Quotient.eq_zero_iff_mem]
  obtain ⟨P, hP, hle⟩ := exists_le_isAssociatedPrime_of_isNoetherianRing R _ ha
  rw [isAssociatedPrime_iff] at hP
  obtain ⟨hPprime, c, hc⟩ := hP
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c
  have hPc : ∀ r, r ∈ P ↔ r * c ∈ Ideal.span {b} := fun r => by rw [hc, hcol]
  have hbP : b ∈ P := (hPc b).2 (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self b))
  have hsa : ∀ s ∉ P, s * a ∉ Ideal.span {b} := fun s hs hsa => hs (hle ((hcol s a).2 hsa))
  let S := Localization.AtPrime P
  have hPle : P.primeCompl ≤ nonZeroDivisors R := P.primeCompl_le_nonZeroDivisors
  have : IsDomain S := IsLocalization.isDomain_localization hPle
  have : IsIntegrallyClosed S := isIntegrallyClosed_of_isLocalization S P.primeCompl hPle
  have hinj : Function.Injective (algebraMap R S) := IsLocalization.injective S hPle
  have hunit : ∀ s ∉ P, IsUnit (algebraMap R S s) := fun s hs =>
    IsLocalization.map_units S (⟨s, hs⟩ : P.primeCompl)
  have hloc : ∀ z : S, z ∈ maximalIdeal S ↔
      ∃ t, z * algebraMap R S c = algebraMap R S b * t := by
    intro z
    obtain ⟨⟨r, s, hs⟩, h1⟩ := IsLocalization.surj P.primeCompl z
    simp only at h1
    constructor
    · intro hz
      have hr : r ∈ P := by
        rw [← IsLocalization.AtPrime.to_map_mem_maximal_iff S P, ← h1]
        exact Ideal.mul_mem_right _ _ hz
      obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.1 ((hPc r).1 hr)
      have h2 := congrArg (algebraMap R S) hu
      simp only [map_mul] at h2
      refine ⟨algebraMap R S u * ↑(hunit s hs).unit⁻¹, ?_⟩
      linear_combination (-z * algebraMap R S c) * (hunit s hs).mul_val_inv +
        ↑(hunit s hs).unit⁻¹ * algebraMap R S c * h1 - ↑(hunit s hs).unit⁻¹ * h2
    · rintro ⟨t, h3⟩
      obtain ⟨⟨u, v, hv⟩, h4⟩ := IsLocalization.surj P.primeCompl t
      simp only at h4
      have h5 : r * v * c = b * (u * s) := by
        apply hinj
        simp only [map_mul]
        linear_combination (-(algebraMap R S c * algebraMap R S v)) * h1 +
          (algebraMap R S s * algebraMap R S v) * h3 +
          (algebraMap R S s * algebraMap R S b) * h4
      have hrv : r * v ∈ P := (hPc _).2 (Ideal.mem_span_singleton'.2 ⟨u * s, by rw [h5, mul_comm]⟩)
      have hr : r ∈ P := (hPprime.mem_or_mem hrv).resolve_right hv
      have hrm : algebraMap R S r ∈ maximalIdeal S :=
        (IsLocalization.AtPrime.to_map_mem_maximal_iff S P r).2 hr
      rw [← h1] at hrm
      refine ((IsLocalRing.maximalIdeal.isMaximal S).isPrime.mem_or_mem hrm).resolve_right ?_
      rw [IsLocalization.AtPrime.to_map_mem_maximal_iff S P]
      exact hs
  have hb' : algebraMap R S b ≠ 0 := (map_ne_zero_iff _ hinj).2 hb
  have hm : maximalIdeal S ≠ ⊥ := fun hm => by
    have := (IsLocalization.AtPrime.to_map_mem_maximal_iff S P b).2 hbP
    rw [hm, Ideal.mem_bot] at this
    exact hb' this
  have hnf : ¬ IsField S := fun hf => hm (IsLocalRing.isField_iff_maximalIdeal_eq.1 hf)
  have : IsDiscreteValuationRing S := ((IsDiscreteValuationRing.TFAE S hnf).out 1 5).2
    (isPrincipal_maximalIdeal_of_forall_mem_iff hb' hloc)
  have hP1 : P.height = 1 := by
    have := IsLocalization.AtPrime.ringKrullDim_eq_height P S
    rw [IsDiscreteValuationRing.ringKrullDim_eq_one] at this
    exact_mod_cast this.symm
  refine ⟨P, hPprime, hP1, ⟨⟨hPprime, (Ideal.span_singleton_le_iff_mem _).2 hbP⟩,
    fun q ⟨hq, hbq⟩ hqP => ?_⟩, hsa⟩
  have hq0 : q ≠ ⊥ := fun hq0 => hb (by
    rw [hq0] at hbq
    exact (Ideal.span_singleton_eq_bot.1 (le_bot_iff.1 hbq)))
  have hq1 : 1 ≤ q.height := by
    rw [Order.one_le_iff_ne_zero, Ne, Ideal.height_eq_zero_iff_eq_bot]
    exact hq0
  exact (Ideal.eq_of_le_of_height_le q hqP (hP1 ▸ hq1)).ge

end Singularity
