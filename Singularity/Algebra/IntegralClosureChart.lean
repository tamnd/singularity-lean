/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Algebra.IntegralClosurePow
import Singularity.Surface.Blowup.IdealChart

/-!
# The charts of the blowup of an ideal with integrally closed powers are normal

Handbook: Volume 10, Proposition 6.2.9, Step 4 of the proof.

Let `A` be an integrally closed domain and let `L` be an ideal of `A` all of whose powers are integrally closed: the integral closure of `L ^ k` is `L ^ k` for each `k`. For `f ∈ L` with `f ≠ 0`, the chart `A[L/f]` of the blowup of `Spec A` along `L` is integrally closed (`isIntegrallyClosed_idealChart`).

The proof is the following. The elements of `A[L/f]` are the fractions `c / f ^ k` with `c ∈ L ^ k` (`exists_mul_pow_eq_of_mem_idealChart`, `mem_idealChart_of_mem_pow`). Let `x` in `A_f` be integral over `A[L/f]`, with an equation `x ^ N + b_(N-1) x ^ (N-1) + ... + b_0 = 0`. For `r` large, `y = f ^ r x` lies in `A`, and multiplying the equation by `f ^ (r N)` shows that `y` is integral over `L ^ r`. Hence `y ∈ L ^ r` and `x = y / f ^ r` is in `A[L/f]`. Since `A_f` is integrally closed and has the same fraction field as `A[L/f]`, the chart is integrally closed.

## Main results

* `Singularity.Algebra.isIntegrallyClosed_of_subalgebra`: a subalgebra `B` of an integrally closed domain `T` is integrally closed if each element of `T` is a fraction of `B` and each element of `T` integral over `B` is in `B`.
* `Singularity.Algebra.exists_mem_integralClosurePow_of_isIntegral`: an element of `A_f` integral over `A[L/f]` is `y / f ^ r` with `y` integral over `L ^ r`.
* `Singularity.Algebra.mem_idealChart_of_isIntegral`: an element of `A_f` integral over `A[L/f]` is in `A[L/f]`.
* `Singularity.Algebra.isIntegrallyClosed_idealChart`: the chart `A[L/f]` is integrally closed.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open Polynomial

namespace Singularity.Algebra

/-- Let `z` be integral over `R`. Then `z ^ N + d_(N-1) z ^ (N-1) + ... + d_0 = 0` for some `N` and some `d_j ∈ R`. -/
theorem exists_pow_add_sum_eq_zero_of_isIntegral {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] {z : S} (hz : IsIntegral R z) :
    ∃ (N : ℕ) (d : ℕ → R), z ^ N + ∑ j ∈ Finset.range N, algebraMap R S (d j) * z ^ j = 0 := by
  obtain ⟨p, hp, hpz⟩ := hz
  refine ⟨p.natDegree, p.coeff, ?_⟩
  rw [eval₂_eq_sum_range, Finset.sum_range_succ, hp.coeff_natDegree, map_one, one_mul,
    add_comm] at hpz
  exact hpz

/-- Let `T` be an integrally closed domain and `B` a subalgebra of `T`. If each element of `T` is a fraction of elements of `B` and each element of `T` integral over `B` lies in `B`, then `B` is integrally closed. -/
theorem isIntegrallyClosed_of_subalgebra {R T : Type*} [CommRing R] [CommRing T] [IsDomain T]
    [Algebra R T] [IsIntegrallyClosed T] (B : Subalgebra R T)
    (hfrac : ∀ t : T, ∃ b c : B, c ≠ 0 ∧ t * c = b)
    (hint : ∀ t : T, IsIntegral B t → t ∈ B) : IsIntegrallyClosed B := by
  let K := FractionRing T
  have hTK := IsFractionRing.injective T K
  have hinj : Function.Injective (algebraMap B K) := by
    rw [Subalgebra.algebraMap_eq, RingHom.coe_comp]
    exact hTK.comp Subtype.val_injective
  have : IsFractionRing B K :=
    { map_units := fun y => IsUnit.mk0 _ fun h =>
        nonZeroDivisors.coe_ne_zero y (hinj (h.trans (map_zero _).symm))
      surj := fun z => by
        obtain ⟨⟨p, q⟩, hz⟩ := IsLocalization.surj (nonZeroDivisors T) z
        obtain ⟨b₁, c₁, hc₁, hpc⟩ := hfrac p
        obtain ⟨b₂, c₂, hc₂, hqc⟩ := hfrac (q : T)
        have hq0 : (q : T) ≠ 0 := nonZeroDivisors.coe_ne_zero q
        have hb₂ : b₂ ≠ 0 := fun h => by
          have := congrArg Subtype.val h
          rw [← hqc] at this
          exact mul_ne_zero hq0 (fun h' => hc₂ (Subtype.val_injective h')) this
        refine ⟨⟨b₁ * c₂, ⟨b₂ * c₁, mem_nonZeroDivisors_of_ne_zero (mul_ne_zero hb₂ hc₁)⟩⟩, ?_⟩
        change z * algebraMap T K ((b₂ : T) * c₁) = algebraMap T K ((b₁ : T) * c₂)
        dsimp only at hz
        rw [← hpc, ← hqc, map_mul, map_mul, map_mul, map_mul]
        linear_combination (algebraMap T K c₁ * algebraMap T K c₂) * hz
      exists_of_eq := fun {x y} hxy => ⟨1, by rw [hinj hxy]⟩ }
  refine (isIntegrallyClosed_iff K).mpr fun {x} hx => ?_
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp (hx.tower_top (A := T))
  have hy : IsIntegral B y :=
    (isIntegral_algHom_iff (IsScalarTower.toAlgHom B T K) hTK).mp hx
  exact ⟨⟨y, hint y hy⟩, rfl⟩

variable {A : Type*} [CommRing A] {L : Ideal A} {f : A}

/-- For `c ∈ L ^ k`, the fraction `c / f ^ k` lies in the chart `A[L/f]`. -/
theorem mem_idealChart_of_mem_pow {k : ℕ} {c : A} (hc : c ∈ L ^ k) :
    algebraMap A (Localization.Away f) c * IsLocalization.Away.invSelf f ^ k ∈ idealChart L f := by
  induction k generalizing c with
  | zero => simp
  | succ k ih =>
    rw [pow_succ'] at hc
    refine Submodule.mul_induction_on hc (fun a ha b hb => ?_) (fun x y hx hy => ?_)
    · rw [map_mul, pow_succ', mul_mul_mul_comm]
      exact mul_mem (div_mem_idealChart ha) (ih hb)
    · rw [map_add, add_mul]
      exact add_mem hx hy

/-- If `f ∈ L`, each element `b` of the chart `A[L/f]` is a fraction `c / f ^ k` with `c ∈ L ^ k`. -/
theorem exists_mul_pow_eq_of_mem_idealChart (hf : f ∈ L) {b : Localization.Away f}
    (hb : b ∈ idealChart L f) :
    ∃ k : ℕ, ∃ c ∈ L ^ k, b * algebraMap A (Localization.Away f) f ^ k =
      algebraMap A (Localization.Away f) c := by
  have hF : algebraMap A (Localization.Away f) f * IsLocalization.Away.invSelf f = 1 :=
    IsLocalization.Away.mul_invSelf f
  unfold idealChart at hb
  induction hb using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    refine ⟨1, a, by rwa [pow_one], ?_⟩
    change algebraMap A (Localization.Away f) a * IsLocalization.Away.invSelf f *
      algebraMap A (Localization.Away f) f ^ 1 = algebraMap A (Localization.Away f) a
    rw [pow_one, mul_assoc, mul_comm (IsLocalization.Away.invSelf f), hF, mul_one]
  | algebraMap r => exact ⟨0, r, by simp, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨k₁, c₁, hc₁, h₁⟩ := hx
    obtain ⟨k₂, c₂, hc₂, h₂⟩ := hy
    have h₁' : c₁ * f ^ k₂ ∈ L ^ (k₁ + k₂) := by
      rw [pow_add]
      exact Ideal.mul_mem_mul hc₁ (Ideal.pow_mem_pow hf k₂)
    have h₂' : c₂ * f ^ k₁ ∈ L ^ (k₁ + k₂) := by
      rw [Nat.add_comm, pow_add]
      exact Ideal.mul_mem_mul hc₂ (Ideal.pow_mem_pow hf k₁)
    refine ⟨k₁ + k₂, c₁ * f ^ k₂ + c₂ * f ^ k₁, add_mem h₁' h₂', ?_⟩
    rw [map_add, map_mul, map_mul, map_pow, map_pow, ← h₁, ← h₂, pow_add]
    ring
  | mul x y _ _ hx hy =>
    obtain ⟨k₁, c₁, hc₁, h₁⟩ := hx
    obtain ⟨k₂, c₂, hc₂, h₂⟩ := hy
    have h' : c₁ * c₂ ∈ L ^ (k₁ + k₂) := by
      rw [pow_add]
      exact Ideal.mul_mem_mul hc₁ hc₂
    refine ⟨k₁ + k₂, c₁ * c₂, h', ?_⟩
    rw [map_mul, ← h₁, ← h₂, pow_add]
    ring

/-- Let `A` be a domain and `f ∈ L` nonzero. An element `x` of `A_f` integral over the chart
`A[L/f]` is `y / f ^ r` for some `r` and some `y` integral over `L ^ r` (Volume 10, Proposition
6.2.9, Step 1 of the handbook). For `r` large, `y = f ^ r x` lies in `A`, and multiplying the
equation of `x` by `f ^ (r N)` gives an equation of `y` over the powers of `L`. -/
theorem exists_mem_integralClosurePow_of_isIntegral [IsDomain A] (hf : f ∈ L) (hf0 : f ≠ 0)
    {x : Localization.Away f} (hx : IsIntegral (idealChart L f) x) :
    ∃ r : ℕ, ∃ y ∈ integralClosurePow L r,
      x = algebraMap A (Localization.Away f) y * IsLocalization.Away.invSelf f ^ r := by
  have hinj : Function.Injective (algebraMap A (Localization.Away f)) :=
    IsLocalization.injective (Localization.Away f)
      (powers_le_nonZeroDivisors_of_noZeroDivisors hf0)
  obtain ⟨N, d, hd⟩ := exists_pow_add_sum_eq_zero_of_isIntegral hx
  have hd' : ∀ j, ∃ k : ℕ, ∃ c ∈ L ^ k, (d j : Localization.Away f) * algebraMap A (Localization.Away f) f ^ k =
      algebraMap A (Localization.Away f) c := fun j =>
    exists_mul_pow_eq_of_mem_idealChart hf (d j).2
  choose k c hc hkc using hd'
  obtain ⟨⟨a, ⟨_, m, rfl⟩⟩, ha⟩ := IsLocalization.surj (Submonoid.powers f) x
  dsimp only at ha
  rw [map_pow] at ha
  obtain ⟨r, hr⟩ : ∃ r, r = m + ∑ j ∈ Finset.range N, k j := ⟨_, rfl⟩
  have hkr : ∀ j < N, k j ≤ r := fun j hj => by
    have := Finset.single_le_sum (f := k) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hj)
    omega
  obtain ⟨y, hyd⟩ : ∃ y, y = a * f ^ (r - m) := ⟨_, rfl⟩
  have hy : algebraMap A (Localization.Away f) y = x * algebraMap A (Localization.Away f) f ^ r := by
    rw [hyd, map_mul, map_pow, ← ha, mul_assoc, ← pow_add, Nat.add_sub_cancel' (show m ≤ r by omega)]
  -- `y` is integral over `L ^ r`
  have hyr : y ∈ integralClosurePow L r := by
    refine mem_integralClosurePow_of_eq_zero N (fun j => c j * f ^ (r * (N - j) - k j))
      (fun j hj => pow_le_integralClosurePow L _ ?_) ?_
    · have hle : k j ≤ r * (N - j) :=
        (hkr j hj).trans (Nat.le_mul_of_pos_right r (by omega : 0 < N - j))
      have := Ideal.mul_mem_mul (hc j) (Ideal.pow_mem_pow hf (r * (N - j) - k j))
      rwa [← pow_add, Nat.add_sub_cancel' hle] at this
    · apply hinj
      rw [map_zero, map_add, map_sum, map_pow, hy]
      have hsum : ∀ j ∈ Finset.range N, algebraMap A (Localization.Away f)
          (c j * f ^ (r * (N - j) - k j) * y ^ j) =
          algebraMap A (Localization.Away f) f ^ (r * N) * (algebraMap (idealChart L f) (Localization.Away f) (d j) * x ^ j) := by
        intro j hj
        have hjN := Finset.mem_range.mp hj
        have hle : k j ≤ r * (N - j) :=
          (hkr j hjN).trans (Nat.le_mul_of_pos_right r (by omega : 0 < N - j))
        rw [map_mul, map_mul, map_pow, map_pow, hy, ← hkc j]
        change (d j : Localization.Away f) * algebraMap A (Localization.Away f) f ^ k j * algebraMap A (Localization.Away f) f ^ (r * (N - j) - k j) * (x * algebraMap A (Localization.Away f) f ^ r) ^ j =
          algebraMap A (Localization.Away f) f ^ (r * N) * ((d j : Localization.Away f) * x ^ j)
        rw [mul_pow, show algebraMap A (Localization.Away f) f ^ (r * N) = algebraMap A (Localization.Away f) f ^ k j * algebraMap A (Localization.Away f) f ^ (r * (N - j) - k j) * (algebraMap A (Localization.Away f) f ^ r) ^ j by
          rw [← pow_mul, ← pow_add, ← pow_add, Nat.add_sub_cancel' hle, ← Nat.mul_add,
            Nat.sub_add_cancel hjN.le]]
        ring
      rw [Finset.sum_congr rfl hsum, ← Finset.mul_sum, mul_pow, ← pow_mul, mul_comm (x ^ N),
        ← mul_add, hd, mul_zero]
  refine ⟨r, y, hyr, ?_⟩
  rw [hy, mul_assoc, ← mul_pow, IsLocalization.Away.mul_invSelf, one_pow, mul_one]

/-- Let `A` be a domain, `L` an ideal whose powers are integrally closed and `f ∈ L` nonzero. An element of `A_f` integral over the chart `A[L/f]` lies in the chart (Volume 10, Proposition 6.2.9, Step 4 of the handbook). -/
theorem mem_idealChart_of_isIntegral [IsDomain A]
    (hL : ∀ k, integralClosurePow L k ≤ L ^ k) (hf : f ∈ L) (hf0 : f ≠ 0)
    {x : Localization.Away f} (hx : IsIntegral (idealChart L f) x) : x ∈ idealChart L f := by
  obtain ⟨r, y, hyr, rfl⟩ := exists_mem_integralClosurePow_of_isIntegral hf hf0 hx
  exact mem_idealChart_of_mem_pow (hL r hyr)

/-- **Normality of the charts** (Volume 10, Proposition 6.2.9, Step 4 of the handbook). Let `A` be an integrally closed domain and let `L` be an ideal of `A` whose powers are integrally closed: the integral closure of `L ^ k` is contained in `L ^ k` for each `k`. For `f ∈ L` with `f ≠ 0`, the chart `A[L/f]` of the blowup along `L` is integrally closed. -/
theorem isIntegrallyClosed_idealChart [IsDomain A] [IsIntegrallyClosed A]
    (hL : ∀ k, integralClosurePow L k ≤ L ^ k) (hf : f ∈ L) (hf0 : f ≠ 0) :
    IsIntegrallyClosed (idealChart L f) := by
  have hM : Submonoid.powers f ≤ nonZeroDivisors A :=
    powers_le_nonZeroDivisors_of_noZeroDivisors hf0
  have : IsDomain (Localization.Away f) := IsLocalization.isDomain_localization hM
  have : IsIntegrallyClosed (Localization.Away f) :=
    isIntegrallyClosed_of_isLocalization _ _ hM
  refine isIntegrallyClosed_of_subalgebra (idealChart L f) (fun t => ?_)
    (fun t ht => mem_idealChart_of_isIntegral hL hf hf0 ht)
  obtain ⟨⟨a, ⟨_, m, rfl⟩⟩, ha⟩ := IsLocalization.surj (Submonoid.powers f) t
  refine ⟨algebraMap A _ a, algebraMap A _ (f ^ m), fun h => ?_, ?_⟩
  · have := congrArg Subtype.val h
    rw [Subalgebra.coe_algebraMap, ZeroMemClass.coe_zero] at this
    exact (IsLocalization.map_units (Localization.Away f)
      (⟨f ^ m, m, rfl⟩ : Submonoid.powers f)).ne_zero this
  · rw [Subalgebra.coe_algebraMap, Subalgebra.coe_algebraMap]
    exact ha

end Singularity.Algebra
