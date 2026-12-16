/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.RadiusPos
import Singularity.Frames.OneBlowupMain
import Singularity.Monomialization.Chart.Monomial
import Singularity.Monomialization.Chart.Regular

/-!
# Divisors of monomials

Lemma 13.1.8(c) and (d) of Volume 10 of the handbook: let `C` be a monomial chart with monomial coordinates `z_1, ..., z_r`. The `z_i` are pairwise non-associate prime elements of `R_C`, and an element of `R_C` that divides a monomial of `C` in `R_C` is a monomial.

The proof follows the book. By Lemma 13.1.8(a) the ring `R_C` is a regular local ring with regular system of parameters `z, y`, so it is factorial (the theorem of Auslander and Buchsbaum, `Singularity.Algebra.uniqueFactorizationMonoid_of_isRegularLocalRing`) and the members `z_i` of the regular system of parameters are prime (`Singularity.IsRegularSystemOfParameters.prime`). If `f g = e z^m` with `f, g ∈ R_C`, write `m = m⁺ - m⁻`; then `f` divides `e z^{m⁺}` in `R_C`, and a divisor of a product of primes in a factorial ring is a unit times a product of these primes (`Singularity.OneBlowup.associated_prod_pow_of_dvd`).

## Main results

* `IsRegularLocalChart.prime_z`: Lemma 13.1.8(c), the monomial coordinates are prime elements of `R_C`.
* `IsMonomialChart.not_associated_z`: Lemma 13.1.8(c), distinct monomial coordinates are not associate.
* `isMonomial_of_mul_isMonomial`: Lemma 13.1.8(d), with (e): if `f, g ∈ R_C` and `f g` is a monomial, then `f` is a monomial.

## Choices

The book states (d) for a monomial `e z^a` with `a ≥ 0` and also bounds the exponents of the divisor. The form proved here is the one that Theorem 17.4.1 uses: the product `f g` is any monomial lying in `R_C`, with exponents in `ℤ`, and the conclusion is that `f` is a monomial.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

universe u

namespace Singularity.Monomialization

open Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {L : IntermediateField k (HahnSeries ℝ κ)} {C : Chart k κ}

/-- **Lemma 13.1.8(c).** The monomial coordinates `z_i` of a regular local chart are prime elements of its ring `R`, since they are members of the regular system of parameters `z, y` of the regular local ring `R` (Lemma 13.1.8(a)). -/
theorem IsRegularLocalChart.prime_z (hC : IsRegularLocalChart L C) (i : Fin C.r) :
    Prime (IsRegularLocalChart.coords hC (Sum.inl i)) := by
  classical
  have := IsRegularLocalChart.isRegularLocalRing hC
  exact (IsRegularLocalChart.isRegularSystemOfParameters hC).prime
    (Finset.mem_image_of_mem _ (Finset.mem_univ _))

/-- **Lemma 13.1.8(c)**, second part. Distinct monomial coordinates `z_i`, `z_j` of a monomial chart are not associate in `R_C`: if `z_j = z_i u` with `u` a unit of `R_C`, then `|u| = 1` by Lemma 13.1.8(b), so `ord z_i = ord z_j`, against the independence (C2) of the values of the `z_i`. -/
theorem IsMonomialChart.not_associated_z (hC : IsMonomialChart L C) {i j : Fin C.r}
    (hij : i ≠ j) :
    ¬Associated (IsRegularLocalChart.coords hC.toIsRegularLocalChart (Sum.inl i))
      (IsRegularLocalChart.coords hC.toIsRegularLocalChart (Sum.inl j)) := by
  rintro ⟨u, hu⟩
  have hu0 : ((u : C.ring) : HahnSeries ℝ κ) ≠ 0 := fun h => u.ne_zero (Subtype.ext h)
  have hu1 := (isUnit_localRing_iff hC.model.2.2.2).1 u.isUnit
  rw [absVal_of_ne_zero hu0, Real.toNNReal_eq_one, Real.exp_eq_one_iff, neg_eq_zero] at hu1
  have h := congrArg (fun x : C.ring => (x : HahnSeries ℝ κ).order) hu
  simp only [MulMemClass.coe_mul, IsRegularLocalChart.coords, Sum.elim_inl] at h
  rw [HahnSeries.order_mul (hC.z_ne_zero i) hu0, hu1, add_zero] at h
  exact hij (hC.order_linearIndependent.injective h)

/-- A unit of a subalgebra `R` of `Ω` is a unit of `R` in the sense of `IsUnitIn`. -/
theorem isUnitIn_of_isUnit {R : Subalgebra k (HahnSeries ℝ κ)} (u : Rˣ) :
    IsUnitIn R ((u : R) : HahnSeries ℝ κ) := by
  have h : ((u : R) : HahnSeries ℝ κ) * ((u⁻¹ : Rˣ) : R) = 1 :=
    congrArg Subtype.val u.mul_inv
  refine ⟨(u : R).2, fun h0 => u.ne_zero (Subtype.ext h0), ?_⟩
  rw [inv_eq_of_mul_eq_one_right h]
  exact ((u⁻¹ : Rˣ) : R).2

/-- **Lemma 13.1.8(d)**, with (e). Let `C` be a monomial chart. If `f` and `g` lie in `R_C` and `f g` is a monomial of `C`, then `f` is a monomial of `C`. Write `f g = e z^m` and `m = m⁺ - m⁻` with `m⁺, m⁻ ≥ 0`. Then `f (g z^{m⁻}) = e z^{m⁺}` in `R_C`, so `f` divides the product `z^{m⁺}` of the prime elements `z_i` (Lemma 13.1.8(c)) in the factorial ring `R_C` (Lemma 13.1.8(a)), and is a unit times a product of the `z_i`. -/
theorem isMonomial_of_mul_isMonomial (hC : IsMonomialChart L C) {f g : HahnSeries ℝ κ}
    (hf : f ∈ C.ring) (hg : g ∈ C.ring) (hfg : IsMonomial C (f * g)) : IsMonomial C f := by
  classical
  have hC' := hC.toIsRegularLocalChart
  have := IsRegularLocalChart.isRegularLocalRing hC'
  have := Algebra.isDomain_of_isRegularLocalRing C.ring
  have := Algebra.uniqueFactorizationMonoid_of_isRegularLocalRing C.ring
  let z : Fin C.r → C.ring := fun i => IsRegularLocalChart.coords hC' (Sum.inl i)
  have hzc : ∀ i, (z i : HahnSeries ℝ κ) = C.z i := fun _ => rfl
  have hzinj : Function.Injective z :=
    (IsRegularLocalChart.coords_injective hC').comp Sum.inl_injective
  have hz0 : ∀ i, C.z i ≠ 0 := fun i h =>
    (IsRegularLocalChart.prime_z hC' i).ne_zero (Subtype.ext h)
  obtain ⟨e, he, m, hm⟩ := hfg
  let e' : C.ring := ⟨e, he.1⟩
  have he' : IsUnit e' :=
    isUnit_iff_exists_inv.2 ⟨⟨e⁻¹, he.2.2⟩, Subtype.ext (mul_inv_cancel₀ he.2.1)⟩
  let n : Fin C.r → ℕ := fun i => (-m i).toNat
  let p : Fin C.r → ℕ := fun i => (m i).toNat
  have hkey :
      (⟨f, hf⟩ : C.ring) * (⟨g, hg⟩ * ∏ i, z i ^ n i) = e' * ∏ i, z i ^ p i := by
    apply Subtype.ext
    simp only [MulMemClass.coe_mul, SubmonoidClass.coe_finsetProd, SubmonoidClass.coe_pow, hzc]
    rw [← mul_assoc, hm, mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (hz0 i)]
    congr 1
    simp only [n, p]
    omega
  have hf0 : (⟨f, hf⟩ : C.ring) ≠ 0 := fun h0 => by
    have h := congrArg Subtype.val hkey
    rw [h0, zero_mul] at h
    simp only [MulMemClass.coe_mul, SubmonoidClass.coe_finsetProd, SubmonoidClass.coe_pow, hzc,
      ZeroMemClass.coe_zero] at h
    exact mul_ne_zero he.2.1 (Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hz0 i)) h.symm
  let t : Finset C.ring := Finset.univ.image z
  have ht : ∀ x ∈ t, Prime x := by
    simp only [t, Finset.mem_image, Finset.mem_univ, true_and]
    rintro _ ⟨i, rfl⟩
    exact IsRegularLocalChart.prime_z hC' i
  have hprod : ∀ a : C.ring → ℕ, ∏ x ∈ t, x ^ a x = ∏ i, z i ^ a (z i) := fun a =>
    Finset.prod_image fun i _ j _ h => hzinj h
  have hdvd : (⟨f, hf⟩ : C.ring) ∣ (∏ x ∈ t, x) ^ (∑ i, p i) := by
    have h1 : (⟨f, hf⟩ : C.ring) ∣ ∏ i, z i ^ p i :=
      (he'.dvd_mul_left).1 (Dvd.intro _ hkey)
    refine h1.trans ?_
    rw [← Finset.prod_pow, hprod fun _ => ∑ i, p i]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun i _ =>
      pow_dvd_pow _ (Finset.single_le_sum (fun j _ => Nat.zero_le (p j)) (Finset.mem_univ i))
  obtain ⟨a, u, hu⟩ := OneBlowup.associated_prod_pow_of_dvd ht hf0 hdvd
  have hfu : f = ((u⁻¹ : C.ringˣ) : C.ring) * ∏ i, C.z i ^ a (z i) := by
    have h := congrArg Subtype.val ((Units.eq_mul_inv_iff_mul_eq u).2 hu)
    rw [hprod a] at h
    simpa [hzc, mul_comm] using h
  rw [hfu]
  exact isMonomial_mul hz0 (isMonomial_of_isUnitIn (isUnitIn_of_isUnit _))
    (isMonomial_prod hz0 _ fun i _ => isMonomial_pow hz0 (isMonomial_z i) _)

end Singularity.Monomialization
