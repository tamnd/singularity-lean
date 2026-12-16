/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Statements.StableChart

/-!
# Local rings at the centre and monomials

Definitions 13.1.3 and 13.1.5 and Lemma 13.1.8(b) of Volume 10 of the handbook, for the charts `Singularity.Charts.Chart` of `Singularity/Statements/StableChart.lean`.

The local ring of an affine model `B` at its centre is `R_B = {g / h : g, h ∈ B, |h| = 1}` (`Singularity.Charts.localRing`), a `k`-subalgebra of `Ω` containing `B`, and if `|b| ≤ 1` on `B` then `|f| ≤ 1` on `R_B`. Lemma 13.1.8(b) says that the units of `R_B` are its elements of absolute value `1`. The monomials `e x^a` of a chart, with `e` a unit and `a ∈ ℤ^r`, are closed under products, inverses and integral powers once the monomial coordinates are non-zero.

## Main results

* `isUnitIn_localRing_iff`: Lemma 13.1.8(b), `R_B^× = {f ∈ R_B : |f| = 1}`.
* `not_isUnitIn_localRing_iff`: Lemma 13.1.8(b), the non-units of `R_B` are its elements with `|f| < 1`.
* `isMonomial_mul`, `isMonomial_inv`, `isMonomial_zpow`, `isMonomial_prod`: products, inverses, integral powers and finite products of monomials are monomials.
* `isMonomial_z`: the monomial coordinates are monomials.

## Choices

The lemmas about `R_B` ask only `|b| ≤ 1` on `B`, which every affine model satisfies (`IsAffineModelIn`). Part (a) of Lemma 13.1.8 is `IsRegularLocalChart.isRegularLocalRing` of `Chart/Regular.lean`. Parts (c) and (d) are in `Chart/Divisors.lean` (`IsRegularLocalChart.prime_z`, `IsMonomialChart.not_associated_z`, `isMonomial_of_mul_isMonomial`). Part (e) is in `Chart/MonomialExponents.lean` (`IsMonomialChart.mul_prod_zpow_mem_ring_iff`, `IsMonomialChart.isAdapted_mul_prod_zpow_iff`).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

universe u

namespace Singularity.Monomialization

open Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

section LocalRing

variable {A : Subalgebra k (HahnSeries ℝ κ)}

/-- The model `B` lies in its local ring `R_B` (Definition 13.1.3). -/
theorem mem_localRing_of_mem {a : HahnSeries ℝ κ} (ha : a ∈ A) : a ∈ localRing A :=
  ⟨a, ha, 1, A.one_mem, map_one _, (div_one a).symm⟩

/-- If `|b| ≤ 1` on `B`, then `|f| ≤ 1` on `R_B`: the local ring is dominated by the valuation ring (Definition 13.1.3). -/
theorem absVal_le_one_of_mem_localRing (hA : ∀ a ∈ A, absVal a ≤ 1) {f : HahnSeries ℝ κ}
    (hf : f ∈ localRing A) : absVal f ≤ 1 := by
  obtain ⟨a, ha, s, hs, hs1, rfl⟩ := hf
  rw [map_div₀, hs1, div_one]
  exact hA a ha

/-- An element of `R_B` of absolute value `1` has its inverse in `R_B` (Lemma 13.1.8(b)). -/
theorem inv_mem_localRing {f : HahnSeries ℝ κ} (hf : f ∈ localRing A) (h1 : absVal f = 1) : f⁻¹ ∈ localRing A := by
  obtain ⟨a, ha, s, hs, hs1, rfl⟩ := hf
  have ha1 : absVal a = 1 := by rwa [map_div₀, hs1, div_one] at h1
  exact ⟨s, hs, a, ha, ha1, inv_div a s⟩

/-- If `A ⊆ R_T`, then `R_A ⊆ R_T`: the elements of `A` of absolute value `1` are units of `R_T` (Lemma 13.1.8(b)). -/
theorem localRing_le_localRing {T : Subalgebra k (HahnSeries ℝ κ)} (h : A ≤ localRing T) :
    localRing A ≤ localRing T := by
  rintro _ ⟨a, ha, s, hs, hs1, rfl⟩
  rw [div_eq_mul_inv]
  exact mul_mem (h ha) (inv_mem_localRing (h hs) hs1)

/-- The local ring at the centre is monotone: `A ⊆ T` gives `R_A ⊆ R_T` (Definition 13.1.3). -/
theorem localRing_mono {T : Subalgebra k (HahnSeries ℝ κ)} (h : A ≤ T) :
    localRing A ≤ localRing T :=
  localRing_le_localRing fun _ ha => mem_localRing_of_mem (h ha)

/-- Lemma 13.1.8(b), the units of `R_B` are its elements of absolute value `1`: `R_B^× = {f ∈ R_B : |f| = 1}`. -/
theorem isUnitIn_localRing_iff (hA : ∀ a ∈ A, absVal a ≤ 1) {f : HahnSeries ℝ κ} :
    IsUnitIn (localRing A) f ↔ f ∈ localRing A ∧ absVal f = 1 := by
  constructor
  · rintro ⟨hf, hf0, hfi⟩
    refine ⟨hf, le_antisymm (absVal_le_one_of_mem_localRing hA hf) ?_⟩
    have h1 := absVal_le_one_of_mem_localRing hA hfi
    have hmul : absVal f * absVal f⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hf0, map_one]
    calc (1 : ℝ≥0) = absVal f * absVal f⁻¹ := hmul.symm
      _ ≤ absVal f := mul_le_of_le_one_right zero_le h1
  · rintro ⟨hf, h1⟩
    refine ⟨hf, fun h0 => ?_, inv_mem_localRing hf h1⟩
    rw [h0, map_zero] at h1
    exact zero_ne_one h1

/-- Lemma 13.1.8(b), the maximal ideal of `R_B` is `{f ∈ R_B : |f| < 1}`: an element of `R_B` is not a unit exactly when `|f| < 1`. -/
theorem not_isUnitIn_localRing_iff (hA : ∀ a ∈ A, absVal a ≤ 1) {f : HahnSeries ℝ κ}
    (hf : f ∈ localRing A) : ¬ IsUnitIn (localRing A) f ↔ absVal f < 1 := by
  rw [isUnitIn_localRing_iff hA, lt_iff_le_and_ne]
  exact ⟨fun h => ⟨absVal_le_one_of_mem_localRing hA hf, fun h1 => h ⟨hf, h1⟩⟩,
    fun h h' => h.2 h'.2⟩

/-- Units of `R_B` are closed under products. -/
theorem isUnitIn_mul {e e' : HahnSeries ℝ κ} (he : IsUnitIn (localRing A) e)
    (he' : IsUnitIn (localRing A) e') : IsUnitIn (localRing A) (e * e') :=
  ⟨mul_mem he.1 he'.1, mul_ne_zero he.2.1 he'.2.1, by
    rw [mul_inv]; exact mul_mem he.2.2 he'.2.2⟩

/-- Units of `R_B` are closed under inverses. -/
theorem isUnitIn_inv {e : HahnSeries ℝ κ} (he : IsUnitIn (localRing A) e) :
    IsUnitIn (localRing A) e⁻¹ :=
  ⟨he.2.2, inv_ne_zero he.2.1, by rw [inv_inv]; exact he.1⟩

theorem isUnitIn_one : IsUnitIn (localRing A) (1 : HahnSeries ℝ κ) :=
  ⟨one_mem _, one_ne_zero, by rw [inv_one]; exact one_mem _⟩

end LocalRing

section Monomial

variable {C : Chart k κ}

/-- A unit of `R_C` is a monomial of `C`, with exponent `0` (Definition 13.1.5). -/
theorem isMonomial_of_isUnitIn {e : HahnSeries ℝ κ} (he : IsUnitIn C.ring e) : IsMonomial C e :=
  ⟨e, he, 0, by simp⟩

theorem isMonomial_one : IsMonomial C 1 :=
  isMonomial_of_isUnitIn isUnitIn_one

/-- The monomial coordinates of a chart are monomials (Definition 13.1.5). -/
theorem isMonomial_z (i : Fin C.r) : IsMonomial C (C.z i) := by
  classical
  refine ⟨1, isUnitIn_one, Pi.single i 1, ?_⟩
  rw [one_mul, Finset.prod_eq_single i (fun j _ hj => by simp [hj])
    (fun h => absurd (Finset.mem_univ i) h)]
  simp

/-- Definition 13.1.5, the product of two monomials is a monomial, when the monomial coordinates are non-zero: `e x^a e' x^{a'} = (e e') x^{a + a'}`. -/
theorem isMonomial_mul (hz : ∀ i, C.z i ≠ 0) {f g : HahnSeries ℝ κ} (hf : IsMonomial C f)
    (hg : IsMonomial C g) : IsMonomial C (f * g) := by
  obtain ⟨e, he, m, rfl⟩ := hf
  obtain ⟨e', he', m', rfl⟩ := hg
  refine ⟨e * e', isUnitIn_mul he he', m + m', ?_⟩
  simp only [Pi.add_apply, zpow_add₀ (hz _), Finset.prod_mul_distrib]
  ring

/-- Definition 13.1.5, the inverse of a monomial is a monomial: `(e x^a)⁻¹ = e⁻¹ x^{-a}`. -/
theorem isMonomial_inv {f : HahnSeries ℝ κ} (hf : IsMonomial C f) : IsMonomial C f⁻¹ := by
  obtain ⟨e, he, m, rfl⟩ := hf
  refine ⟨e⁻¹, isUnitIn_inv he, -m, ?_⟩
  simp only [Pi.neg_apply, zpow_neg, mul_inv, Finset.prod_inv_distrib]

theorem isMonomial_pow (hz : ∀ i, C.z i ≠ 0) {f : HahnSeries ℝ κ} (hf : IsMonomial C f) (n : ℕ) :
    IsMonomial C (f ^ n) := by
  induction n with
  | zero => simpa using isMonomial_one
  | succ n ih => rw [pow_succ]; exact isMonomial_mul hz ih hf

/-- Integral powers of a monomial are monomials. -/
theorem isMonomial_zpow (hz : ∀ i, C.z i ≠ 0) {f : HahnSeries ℝ κ} (hf : IsMonomial C f) (n : ℤ) :
    IsMonomial C (f ^ n) := by
  cases n with
  | ofNat n => simpa using isMonomial_pow hz hf n
  | negSucc n => rw [zpow_negSucc]; exact isMonomial_inv (isMonomial_pow hz hf _)

/-- Finite products of monomials are monomials. -/
theorem isMonomial_prod (hz : ∀ i, C.z i ≠ 0) {ι : Type*} (s : Finset ι) {f : ι → HahnSeries ℝ κ}
    (hf : ∀ i ∈ s, IsMonomial C (f i)) : IsMonomial C (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isMonomial_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact isMonomial_mul hz (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

end Monomial

end Singularity.Monomialization
