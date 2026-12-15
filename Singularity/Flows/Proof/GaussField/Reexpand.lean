/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Analysis.Normed.Ring.Ultra
import Singularity.Flows.Proof.GaussField.PowerSums

/-!
# Re-expanding powers of shifted variables in characteristic `p`

This file holds the algebra behind the weighted Gauss field of the power-series layer of
Statement F (issue #1434). It names constants, variables and digit monomials `X^J` as bounded
series, and re-expands a product `∏_s (u_s + β_s^p)^(I_s)` with digits `I_s < p` in the monomials
`u^K`. The coefficients of the re-expansion are `p`-th powers of `C_{I,K} = binomialShift β I K`,
and for `‖β_s‖ ≤ 1` the matrix `C` can be inverted without losing norm.

## Main definitions

* `Singularity.GaussField.boundedC`, `Singularity.GaussField.boundedX`,
  `Singularity.GaussField.digitMonomial`: constants, variables and the monomials `X^J` with digits
  `J_s < p` as bounded series.
* `Singularity.GaussField.binomialShift β I K`: the coefficient `∏_s C(I_s, K_s) β_s^(I_s - K_s)`.

## Main results

* `Singularity.GaussField.sum_pow_mul_prod_add_pow`: in characteristic `p`,
  `∑_I a_I^p (u + β^p)^I = ∑_K (∑_I C_{I,K} a_I)^p u^K`.
* `Singularity.GaussField.exists_norm_le_norm_sum_binomialShift`: for `‖β_s‖ ≤ 1` some `K` has
  `‖a_J‖ ≤ ‖∑_I C_{I,K} a_I‖` for every `J`.

## Proof

For a digit `i < p` the binomial theorem gives `(x + y^p)^i = ∑_k C(i,k) x^k (y^(i-k))^p`, and the
natural numbers are fixed by Frobenius, so a product of such powers is `∑_K C_{I,K}^p u^K`. The
matrix `C` is unitriangular for the digitwise order. Take the largest `‖a_J‖`, and among the `J`
that reach it one with the largest digit sum, `K`. Every other term `C_{I,K} a_I` is zero or has
`I > K` digitwise, so `‖a_I‖ < ‖a_K‖`; hence `‖a_K‖ ≤ ‖∑_I C_{I,K} a_I‖`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal

namespace Singularity.GaussField

open Polydisc

section Elements

variable {K σ : Type*} [NormedField K] [IsUltrametricDist K]

/-- An element of the ring of bounded series has bounded coefficients. -/
theorem isBoundedSeries_val (f : boundedSeries K σ) : IsBoundedSeries (f : MvPowerSeries σ K) := f.2

/-- The constant series `a` as a bounded series. -/
noncomputable def boundedC (a : K) : boundedSeries K σ := ⟨C a, isBoundedSeries_C a⟩

/-- The variable `X s` as a bounded series. -/
noncomputable def boundedX (s : σ) : boundedSeries K σ := ⟨X s, isBoundedSeries_X s⟩

/-- The underlying series of `boundedC a` is `C a`. -/
@[simp]
theorem coe_boundedC (a : K) :
    ((boundedC a : boundedSeries K σ) : MvPowerSeries σ K) = C a := rfl

/-- The underlying series of `boundedX s` is `X s`. -/
@[simp]
theorem coe_boundedX (s : σ) : ((boundedX s : boundedSeries K σ) : MvPowerSeries σ K) = X s :=
  rfl

/-- A power of a constant is the constant of the power. -/
theorem boundedC_pow (a : K) (k : ℕ) :
    (boundedC a : boundedSeries K σ) ^ k = boundedC (a ^ k) := Subtype.ext (by simp [map_pow])

variable [Fintype σ] {p : ℕ}

/-- The monomial `X^J = ∏_s X_s^(J_s)` with digits `J_s < p`, as a bounded series. -/
noncomputable def digitMonomial (J : σ → Fin p) : boundedSeries K σ := ∏ s, boundedX s ^ (J s : ℕ)

/-- The underlying series of `digitMonomial J` is the monomial at `digitExponent J`. -/
theorem coe_digitMonomial (J : σ → Fin p) :
    ((digitMonomial J : boundedSeries K σ) : MvPowerSeries σ K) =
      monomial (digitExponent J) 1 := by
  classical
  have h : ∑ s, Finsupp.single s (J s : ℕ) = digitExponent J := by
    ext m; simp [Finsupp.finset_sum_apply, Finsupp.single_apply]
  rw [digitMonomial]; push_cast
  simp_rw [coe_boundedX, X_pow_eq]; rw [prod_monomial, Finset.prod_const_one, h]

end Elements

section Binomial

variable {R : Type*} [CommRing R] {p : ℕ} {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- The coefficient `∏_s C(I_s, K_s) β_s^(I_s - K_s)`: by `prod_add_pow_pow`, the product
`∏_s (u_s + β_s^p)^(I_s)` is `∑_K (binomialShift β I K)^p u^K` in characteristic `p`. -/
def binomialShift (β : σ → R) (I K : σ → Fin p) : R :=
  ∏ s, (((I s : ℕ).choose (K s) : ℕ) : R) * β s ^ ((I s : ℕ) - K s)

/-- The diagonal coefficients are `1`. -/
theorem binomialShift_self (β : σ → R) (K : σ → Fin p) : binomialShift β K K = 1 := by
  simp [binomialShift]

/-- The coefficient vanishes when some digit of `I` is below the digit of `K`. -/
theorem binomialShift_eq_zero_of_lt (β : σ → R) {I K : σ → Fin p} {s : σ}
    (h : (I s : ℕ) < K s) : binomialShift β I K = 0 :=
  Finset.prod_eq_zero (Finset.mem_univ s) (by rw [Nat.choose_eq_zero_of_lt h, Nat.cast_zero,
    zero_mul])

variable [hp : Fact p.Prime] [CharP R p]

/-- **Binomial theorem for one digit.** In characteristic `p`, for a digit `i < p`,
`(x + y^p)^i = ∑_{k<p} x^k (C(i,k) y^(i-k))^p`. -/
theorem add_pow_pow_digit (x y : R) (i : Fin p) :
    (x + y ^ p) ^ (i : ℕ) =
      ∑ k : Fin p, x ^ (k : ℕ) * ((((i : ℕ).choose k : ℕ) : R) * y ^ ((i : ℕ) - k)) ^ p := by
  haveI : ExpChar R p := ExpChar.prime hp.out
  have hcast : ∀ c : ℕ, (c : R) ^ p = c := fun c => by rw [← frobenius_def, map_natCast]
  rw [add_pow, Fin.sum_univ_eq_sum_range
    (fun k => x ^ k * ((((i : ℕ).choose k : ℕ) : R) * y ^ ((i : ℕ) - k)) ^ p) p]
  have hsub := Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt i.2))
    (f := fun k => x ^ k * ((((i : ℕ).choose k : ℕ) : R) * y ^ ((i : ℕ) - k)) ^ p)
    fun k _ hk => by
      rw [Finset.mem_range, not_lt] at hk
      rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul,
        zero_pow hp.out.ne_zero, mul_zero]
  rw [← hsub]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_pow, hcast, ← pow_mul, ← pow_mul, Nat.mul_comm p]; ring

/-- **Re-expansion of a monomial.** In characteristic `p`,
`∏_s (u_s + β_s^p)^(I_s) = ∑_K (binomialShift β I K)^p u^K`. -/
theorem prod_add_pow_pow (u β : σ → R) (I : σ → Fin p) :
    ∏ s, (u s + β s ^ p) ^ (I s : ℕ) =
      ∑ K : σ → Fin p, binomialShift β I K ^ p * ∏ s, u s ^ (K s : ℕ) := by
  classical
  simp_rw [add_pow_pow_digit]; rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun K _ => ?_
  rw [binomialShift, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun s _ => mul_comm _ _

/-- **Re-expansion of a sum.** In characteristic `p`,
`∑_I a_I^p ∏_s (u_s + β_s^p)^(I_s) = ∑_K (∑_I C_{I,K} a_I)^p u^K` with `C = binomialShift β`. -/
theorem sum_pow_mul_prod_add_pow (u β : σ → R) (a : (σ → Fin p) → R) :
    ∑ I, a I ^ p * ∏ s, (u s + β s ^ p) ^ (I s : ℕ) =
      ∑ K, (∑ I, binomialShift β I K * a I) ^ p * ∏ s, u s ^ (K s : ℕ) := by
  haveI : ExpChar R p := ExpChar.prime hp.out
  simp_rw [prod_add_pow_pow, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun K _ => ?_
  rw [sum_pow_char p, Finset.sum_mul]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [mul_pow]; ring

end Binomial

section InverseBound

variable {H : Type*} [NormedField H] [IsUltrametricDist H] {p : ℕ} {σ : Type*} [Fintype σ]
  [DecidableEq σ]

/-- For `‖β_s‖ ≤ 1` the coefficients `binomialShift β I K` have norm at most `1`. -/
theorem norm_binomialShift_le_one {β : σ → H} (hβ : ∀ s, ‖β s‖ ≤ 1) (I K : σ → Fin p) :
    ‖binomialShift β I K‖ ≤ 1 := by
  rw [binomialShift, norm_prod]
  refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun s _ => ?_
  rw [norm_mul, norm_pow]
  exact (mul_le_mul (IsUltrametricDist.norm_natCast_le_one H _) (pow_le_one₀ (norm_nonneg _) (hβ s))
    (pow_nonneg (norm_nonneg _) _) zero_le_one).trans_eq (one_mul 1)

/-- **Norm bound for the inverse re-expansion.** For `‖β_s‖ ≤ 1` there is a digit vector `K` with
`‖a_J‖ ≤ ‖∑_I C_{I,K} a_I‖` for every `J`, where `C = binomialShift β`. -/
theorem exists_norm_le_norm_sum_binomialShift [NeZero p] {β : σ → H} (hβ : ∀ s, ‖β s‖ ≤ 1)
    (a : (σ → Fin p) → H) : ∃ K, ∀ J, ‖a J‖ ≤ ‖∑ I, binomialShift β I K * a I‖ := by
  classical
  obtain ⟨J₀, hJ₀⟩ := Finite.exists_max fun J => ‖a J‖
  obtain ⟨K, hKS, hKmax⟩ := Finset.exists_max_image
    (Finset.univ.filter fun J => ‖a J‖ = ‖a J₀‖) (fun J => ∑ s, (J s : ℕ))
    ⟨J₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩⟩
  have hKA : ‖a K‖ = ‖a J₀‖ := (Finset.mem_filter.1 hKS).2
  refine ⟨K, fun J => (hJ₀ J).trans ?_⟩
  rw [← hKA]
  rcases (norm_nonneg (a K)).eq_or_lt with h0 | hpos
  · rw [← h0]; exact norm_nonneg _
  set R := ∑ I ∈ Finset.univ.erase K, binomialShift β I K * a I with hR
  have hsplit : ∑ I, binomialShift β I K * a I = a K + R := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ K), binomialShift_self, one_mul]
  have hterm : ∀ I ∈ Finset.univ.erase K, ‖binomialShift β I K * a I‖ < ‖a K‖ := by
    intro I hI
    have hIK : I ≠ K := Finset.ne_of_mem_erase hI
    by_cases hle : ∀ s, (K s : ℕ) ≤ I s
    · obtain ⟨s, hs⟩ := Function.ne_iff.1 hIK
      have hsum : ∑ s, (K s : ℕ) < ∑ s, (I s : ℕ) :=
        Finset.sum_lt_sum (fun s _ => hle s)
          ⟨s, Finset.mem_univ _, lt_of_le_of_ne (hle s) fun h => hs (Fin.ext h.symm)⟩
      have hlt : ‖a I‖ < ‖a K‖ := by
        rw [hKA]; refine lt_of_le_of_ne (hJ₀ I) fun hIA => ?_
        exact absurd (hKmax I (Finset.mem_filter.2 ⟨Finset.mem_univ _, hIA⟩)) (not_le.2 hsum)
      rw [norm_mul]
      calc ‖binomialShift β I K‖ * ‖a I‖ ≤ 1 * ‖a I‖ :=
            mul_le_mul_of_nonneg_right (norm_binomialShift_le_one hβ I K) (norm_nonneg _)
        _ < ‖a K‖ := by rwa [one_mul]
    · push_neg at hle; obtain ⟨s, hs⟩ := hle
      rw [binomialShift_eq_zero_of_lt β hs, zero_mul, norm_zero]; exact hpos
  have hRlt : ‖R‖ < ‖a K‖ := by
    rcases (Finset.univ.erase K).eq_empty_or_nonempty with he | hne
    · rw [hR, he, Finset.sum_empty, norm_zero]; exact hpos
    · obtain ⟨I, hI, hRI⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty hne
        (fun I => binomialShift β I K * a I)
      exact hRI.trans_lt (hterm I hI)
  have hK : a K = (∑ I, binomialShift β I K * a I) + -R := by
    rw [hsplit]; ring
  have hmax := IsUltrametricDist.norm_add_le_max (∑ I, binomialShift β I K * a I) (-R)
  rw [← hK, norm_neg] at hmax
  rcases le_max_iff.1 hmax with h | h
  · exact h
  · exact absurd h (not_le.2 hRlt)

end InverseBound

end Singularity.GaussField
