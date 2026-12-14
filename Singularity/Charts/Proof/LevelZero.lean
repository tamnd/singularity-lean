/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.KeyChainDigits

/-!
# The least relation at the first level of a key chain

Part (b) of item LC4b-iii of the proof of Statement C, first half. Let `C` be a monomial chart of `L` and `Q_0, …, Q_{n+1}` a key chain of `x` over `L`, with `u = Q_0(x)`. The least relation `N ord u = Σ ν_i ord z_i` gives the unit `ϖ = u^N / z^ν`. Dominance for `Q_0` shows that a polynomial `q` over `R` of degree below `deg Q_1 / N` with `|q(ϖ)| < 1` has all coefficients of absolute value below `1`; this is the minimality of the residue polynomial built in `LevelZeroExpansion`.

## Main results

* `Charts.IsMonomialChart.exists_exchangeRelation`: the least relation `N ord u = Σ ν_i ord z_i`, with `gcd(N, ν) = 1` and `|ϖ| = 1`; every `t ≥ 0` and `β` with `|u|^t = |z^β|` are a multiple of it.
* `Charts.IsKeyChain.absVal_coeff_lt_one`: a polynomial `q` over `R` of degree below `deg Q_1 / N` with `|q(ϖ)| < 1` has all coefficients of absolute value below `1`.
-/

universe u

open scoped NNReal

namespace Singularity.Charts

open Monomialization Polynomial

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- Summing `g (t / N)` over the multiples `t` of `N` below `M N` is summing `g` below `M`. -/
theorem sum_range_mul_ite_dvd {R : Type*} [AddCommMonoid R] {N : ℕ} (hN : 0 < N) (M : ℕ)
    (g : ℕ → R) :
    ∑ t ∈ Finset.range (M * N), (if N ∣ t then g (t / N) else 0) = ∑ s ∈ Finset.range M, g s := by
  rw [← Finset.sum_filter]
  have h : (Finset.range (M * N)).filter (N ∣ ·) = (Finset.range M).image (· * N) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨ht, s, rfl⟩
      exact ⟨s, by nlinarith, mul_comm s N⟩
    · rintro ⟨s, hs, rfl⟩
      exact ⟨by nlinarith, dvd_mul_left N s⟩
  rw [h, Finset.sum_image fun a _ b _ hab => Nat.eq_of_mul_eq_mul_right hN hab]
  exact Finset.sum_congr rfl fun s _ => by rw [Nat.mul_div_cancel s hN]

/-- `z^{(M - s) ν} u^{s N} = z^{M ν} ϖ^s` for `ϖ = u^N / z^ν`. -/
theorem zMonomial_mul_pow_eq_mul_exchangeUnit {C : Chart k κ} (hz : ∀ i, C.z i ≠ 0)
    (u : HahnSeries ℝ κ) (N M s : ℕ) (ν : Fin C.r → ℤ) :
    zMonomial C (((M : ℤ) - s) • ν) * u ^ (s * N) =
      zMonomial C ((M : ℤ) • ν) * exchangeUnit C u N ν ^ s := by
  rw [zMonomial_zsmul, zMonomial_zsmul, zpow_sub₀ (zMonomial_ne_zero hz ν), zpow_natCast,
    zpow_natCast, exchangeUnit, div_pow, mul_comm s N, pow_mul, div_mul_eq_mul_div, mul_div_assoc]

/-- Division with remainder by a monic polynomial over a subalgebra `R` stays over `R`. -/
theorem coeff_divByMonic_modByMonic_mem {R : Subalgebra k (HahnSeries ℝ κ)}
    {A B : Polynomial (HahnSeries ℝ κ)} (hA : A.Monic) (hAR : ∀ j, A.coeff j ∈ R)
    (hBR : ∀ j, B.coeff j ∈ R) (j : ℕ) : (B /ₘ A).coeff j ∈ R ∧ (B %ₘ A).coeff j ∈ R := by
  have hl : ∀ P : Polynomial (HahnSeries ℝ κ), (∀ j, P.coeff j ∈ R) →
      P ∈ lifts (algebraMap R (HahnSeries ℝ κ)) := fun P hP =>
    (lifts_iff_coeff_lifts P).2 fun j => ⟨⟨_, hP j⟩, rfl⟩
  obtain ⟨a, rfl⟩ := (mem_lifts _).1 (hl A hAR)
  obtain ⟨b, rfl⟩ := (mem_lifts _).1 (hl B hBR)
  have ha : a.Monic := monic_of_injective (by exact Subtype.val_injective) hA
  rw [← map_divByMonic _ ha, ← map_modByMonic _ ha, coeff_map, coeff_map]
  exact ⟨((b /ₘ a).coeff j).2, ((b %ₘ a).coeff j).2⟩

/-- `|f(ϖ)| ≤ 1` for a polynomial `f` over `R_A` and `|ϖ| ≤ 1`. -/
theorem absVal_eval_le_one_of_coeff_mem {A : Subalgebra k (HahnSeries ℝ κ)}
    (hA : ∀ a ∈ A, absVal a ≤ 1) {f : Polynomial (HahnSeries ℝ κ)}
    (hf : ∀ i, f.coeff i ∈ localRing A) {ϖ : HahnSeries ℝ κ} (hϖ : absVal ϖ ≤ 1) :
    absVal (f.eval ϖ) ≤ 1 := by
  rw [eval_eq_sum_range]
  refine absVal.map_sum_le fun i _ => ?_
  rw [map_mul, map_pow]
  exact mul_le_one' (absVal_le_one_of_mem_localRing hA (hf i)) (pow_le_one' hϖ i)

/-- **The least relation** `N ord u = Σ ν_i ord z_i`. Let `C` be a monomial chart of `L`, `L ≤ L′` with `rr(L′) = rr(L)` and `u ≠ 0` in `L′`. Then there are `N ≥ 1` and `ν` with `gcd(N, ν) = 1` and `|u^N / z^ν| = 1`, and every `t ≥ 0` and `β` with `|u|^t = |z^β|` have `t = m N` and `β = m ν` for some `m ≥ 0`. -/
theorem IsMonomialChart.exists_exchangeRelation {L L' : IntermediateField k (HahnSeries ℝ κ)}
    {C : Chart k κ} (hC : IsMonomialChart L C) (hLL' : L ≤ L') (hrr : ratRank L' = ratRank L)
    {u : HahnSeries ℝ κ} (huL : u ∈ L') (hu : u ≠ 0) :
    ∃ (N : ℕ) (ν : Fin C.r → ℤ), 0 < N ∧ (∀ d : ℤ, d ∣ (N : ℤ) → (∀ i, d ∣ ν i) → IsUnit d) ∧
      absVal (exchangeUnit C u N ν) = 1 ∧ ∀ (t : ℕ) (β : Fin C.r → ℤ),
        absVal u ^ t = absVal (zMonomial C β) → ∃ m : ℕ, t = m * N ∧ β = (m : ℤ) • ν := by
  have hz := hC.z_ne_zero
  obtain ⟨N₀, hN₀, γ₀, hγ₀⟩ := exists_zsmul_order_eq_of_mem hC hLL' hrr huL hu
  obtain ⟨⟨N₁, ν₁⟩, hN₁, hker⟩ := exists_ker_adjOrder_of_zsmul_order_eq hC hN₀ hγ₀
  have hN₁' : 0 < N₁ := hN₁
  have hzν : ∀ β, absVal (zMonomial C β) ≠ 0 := fun β =>
    (Valuation.ne_zero_iff _).2 (zMonomial_ne_zero hz β)
  have hiff : ∀ (t : ℤ) (β : Fin C.r → ℤ),
      absVal (u ^ t) = absVal (zMonomial C β) ↔ adjOrder C u (t, -β) = 0 := fun t β => by
    rw [← absVal_adjMonomial_eq_one_iff hu hz]
    show _ ↔ absVal (u ^ t * zMonomial C (-β)) = 1
    rw [← neg_one_smul ℤ β, zMonomial_zsmul, zpow_neg_one, map_mul, map_inv₀,
      mul_inv_eq_one₀ (hzν β)]
  have hNz : ((N₁.toNat : ℕ) : ℤ) = N₁ := Int.toNat_of_nonneg hN₁'.le
  have hker0 : adjOrder C u ((N₁.toNat : ℤ), - -ν₁) = 0 := by
    rw [hNz, neg_neg]
    exact (hker _).2 ⟨1, (one_smul ℤ _).symm⟩
  refine ⟨N₁.toNat, -ν₁, by omega, fun d ⟨N', hN'⟩ hd => ?_, ?_, fun t β h => ?_⟩
  · choose ν'' hν'' using hd
    have hd0 : d ≠ 0 := by
      rintro rfl
      rw [zero_mul] at hN'
      omega
    have he : ((N₁.toNat : ℤ), - -ν₁) = d • (N', -ν'') := by
      refine Prod.ext (by rw [hN']; rfl) (funext fun i => ?_)
      have h := hν'' i
      simp only [Prod.smul_snd, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, neg_neg, mul_neg] at h ⊢
      linarith
    have h0 : adjOrder C u (N', -ν'') = 0 := by
      have h := hker0
      rw [he, map_zsmul, smul_eq_zero] at h
      exact h.resolve_left hd0
    obtain ⟨m, hm⟩ := (hker _).1 h0
    have h1 : N' = m * N₁ := by simpa using congrArg Prod.fst hm
    refine IsUnit.of_mul_eq_one m (mul_right_cancel₀ hN₁'.ne' ?_)
    rw [one_mul, mul_assoc, ← h1, ← hN', hNz]
  · rw [exchangeUnit, map_div₀, div_eq_one_iff_eq (hzν _), ← zpow_natCast, hiff]
    exact hker0
  · obtain ⟨m, hm⟩ := (hker _).1 ((hiff t β).1 (by rwa [zpow_natCast, map_pow]))
    have h1 : (t : ℤ) = m * N₁ := by simpa using congrArg Prod.fst hm
    have h2 : -β = m • ν₁ := congrArg Prod.snd hm
    have hm0 : 0 ≤ m := by
      have := Int.natCast_nonneg t
      nlinarith
    refine ⟨m.toNat, ?_, ?_⟩
    · have h3 : ((t : ℕ) : ℤ) = ((m.toNat * N₁.toNat : ℕ) : ℤ) := by
        rw [Nat.cast_mul, Int.toNat_of_nonneg hm0, hNz, h1]
      exact_mod_cast h3
    · rw [Int.toNat_of_nonneg hm0, smul_neg, ← h2, neg_neg]

namespace IsKeyChain

variable {L : IntermediateField k (HahnSeries ℝ κ)} {C : Chart k κ} {x : HahnSeries ℝ κ} {n : ℕ}
  {Q : Fin (n + 2) → Polynomial (HahnSeries ℝ κ)}

/-- **Minimality of the dominant part.** Let `deg Q_1 = M N` and `|ϖ| = 1` for `ϖ = u^N / z^ν`, `u = Q_0(x)`. A polynomial `q` over `R` of degree below `M` with `|q(ϖ)| < 1` has all coefficients of absolute value below `1`. Otherwise `P = Σ_{s < M} q_s z^{(M - s) ν} Q_0^{s N}` has `P(x) = z^{M ν} q(ϖ)` and degree below `deg Q_1`, and dominance for `Q_0` bounds `|q_s| |z^{M ν}|` by `|P(x)|`. -/
theorem absVal_coeff_lt_one (hC : IsMonomialChart L C) (hQ : IsKeyChain L x (n + 1) Q)
    {N M : ℕ} (hN : 0 < N) (hDM : (Q 1).natDegree = M * N) {u : HahnSeries ℝ κ}
    (hu : (Q 0).eval x = u) {ν : Fin C.r → ℤ} (h1 : absVal (exchangeUnit C u N ν) = 1)
    {q : Polynomial (HahnSeries ℝ κ)} (hq : ∀ i, q.coeff i ∈ C.ring) (hqM : q.natDegree < M)
    (hq1 : absVal (q.eval (exchangeUnit C u N ν)) < 1) (i : ℕ) : absVal (q.coeff i) < 1 := by
  rcases le_or_gt M i with hi | hi
  · rw [coeff_eq_zero_of_natDegree_lt (hqM.trans_le hi), map_zero]
    exact zero_lt_one
  have hz := hC.z_ne_zero
  have hQ0 : (Q 0).Monic := hQ.monic 0
  have hQ01 : (Q 0).natDegree = 1 := hQ.natDegree_zero
  have hdom := hQ.absVal_eval_eq 0
  simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one] at hdom
  have hzL : ∀ a, zMonomial C a ∈ L := fun a =>
    prod_mem fun j _ => zpow_mem (hC.model.localRing_subset (hC.z_mem j)) _
  obtain ⟨d, hd⟩ : ∃ d : ℕ → Polynomial (HahnSeries ℝ κ), d = fun t => if N ∣ t then
      Polynomial.C (q.coeff (t / N) * zMonomial C (((M : ℤ) - ((t / N : ℕ) : ℤ)) • ν)) else 0 :=
    ⟨_, rfl⟩
  have hd0 : ∀ t, (d t).natDegree = 0 := fun t => by
    simp only [hd]
    split_ifs
    · exact natDegree_C _
    · exact Polynomial.natDegree_zero
  obtain ⟨P, hP⟩ : ∃ P, P = ∑ t ∈ Finset.range (M * N), d t * Q 0 ^ t := ⟨_, rfl⟩
  have hPL : ∀ j, P.coeff j ∈ L := coeff_mem_of_lifts_algebraMap (by
    rw [hP]
    refine sum_mem fun t _ => mul_mem (lifts_algebraMap_of_coeff_mem fun j => ?_)
      (pow_mem (lifts_algebraMap_of_coeff_mem (hQ.coeff_mem 0)) t)
    simp only [hd]
    split_ifs
    · rw [coeff_C]
      split_ifs
      · exact mul_mem (hC.model.localRing_subset (hq _)) (hzL _)
      · exact zero_mem _
    · rw [coeff_zero]
      exact zero_mem _)
  have hPdeg : P.natDegree < (Q 1).natDegree := by
    rw [hP]
    refine (natDegree_sum_le_of_forall_le _ _ (n := M * N - 1) fun t ht => ?_).trans_lt ?_
    · refine natDegree_mul_le.trans ?_
      rw [hd0, hQ0.natDegree_pow, hQ01]
      have := Finset.mem_range.1 ht
      omega
    · rw [hDM]
      have : 0 < M * N := Nat.mul_pos (by omega) hN
      omega
  have hdeg : ∀ t < M * N, (d t).degree < (Q 0).degree := fun t _ =>
    degree_lt_degree (by rw [hd0, hQ01]; exact Nat.zero_lt_one)
  have hiN : i * N < M * N := by nlinarith
  have hdig : qAdicDigit (Q 0) P (i * N) =
      Polynomial.C (q.coeff i * zMonomial C (((M : ℤ) - i) • ν)) := by
    rw [hP, qAdicDigit_sum_mul_pow hQ0 hdeg]
    simp only [hiN, hd, dvd_mul_left, Nat.mul_div_cancel _ hN, ↓reduceIte]
  have hPeval : P.eval x = zMonomial C ((M : ℤ) • ν) * q.eval (exchangeUnit C u N ν) := by
    have ht : ∀ t, (d t * Q 0 ^ t).eval x = if N ∣ t then q.coeff (t / N) *
        zMonomial C (((M : ℤ) - ((t / N : ℕ) : ℤ)) • ν) * u ^ (t / N * N) else 0 := fun t => by
      simp only [hd]
      split_ifs with h
      · rw [eval_mul, eval_C, eval_pow, hu, Nat.div_mul_cancel h]
      · rw [zero_mul, eval_zero]
    rw [hP, eval_finsetSum, Finset.sum_congr rfl fun t _ => ht t,
      sum_range_mul_ite_dvd hN M fun s => q.coeff s * zMonomial C (((M : ℤ) - s) • ν) * u ^ (s * N),
      eval_eq_sum_range' hqM, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    linear_combination q.coeff s * zMonomial_mul_pow_eq_mul_exchangeUnit hz u N M s ν
  have hle := absVal_digit_mul_le_qAdicAbs (x := x) hQ0 (by omega) P (i * N)
  rw [hdig, eval_C, hu, ← map_pow, ← map_mul, mul_assoc, zMonomial_mul_pow_eq_mul_exchangeUnit hz,
    ← hdom P hPL hPdeg, hPeval, map_mul, map_mul, map_mul, map_pow, h1, one_pow, mul_one] at hle
  have hZ : 0 < absVal (zMonomial C ((M : ℤ) • ν)) :=
    pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 (zMonomial_ne_zero hz _))
  exact lt_of_mul_lt_mul_right
    (hle.trans_lt (by rw [one_mul]; exact mul_lt_of_lt_one_right hZ hq1)) zero_le

end IsKeyChain

end Singularity.Charts
