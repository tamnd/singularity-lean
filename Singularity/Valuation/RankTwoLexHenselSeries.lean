/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Combinatorics.Enumerative.Catalan.Basic
import Mathlib.RingTheory.HahnSeries.PowerSeries
import Singularity.Valuation.RankTwoLexHensel

/-!
# Example 13.4.7, step (2): the binomial series for `θ`

Step (2) of Example 13.4.7 of Volume 10 of the handbook writes the Hensel root `θ` of `X^2 - w`
near `z`, for `w = z^2 - x`, as the binomial series
`θ = z (1 - x/z^2)^{1/2} = z - x/(2z) - x^2/(8z^3) - x^3/(16z^5) - ⋯`.
This file proves that statement inside `Ω = κ((t^ℝ))`, with `x = t` and `z = ζ` as in
`Singularity.Valuation.RankTwoLexHensel`, when `2 ≠ 0` in `k`.

Over a field `k` with `2 ≠ 0`, the binomial series of `(1 - y)^{1/2}` is
`1 - ∑_{n ≥ 0} C_n y^{n+1} / 2^{2n+1}`, where `C_n` is the `n`-th Catalan number. Its square is
`1 - y` because the generating series `c(y) = ∑ C_n y^n` satisfies `c = 1 + y c^2`. Substituting
`y = x/z^2` and multiplying by `z` gives a series `θ` in `Ω` with `θ^2 = z^2 - x`, whose
coefficient of `x^n` is the `n`-th coefficient of `(1 - y)^{1/2}` times `z^{1 - 2n}`. Its
constant term is `z`, so `|θ - z| < 1`. A square root of `z^2 - x` near `z` is unique, since the
other root `-θ` has `|-θ - z| = |2z| = 1`. So `θ` is the Hensel root of step (2), and it lies in
the henselization `K^h` of `K = k(x, z)`.

## Main definitions

* `Singularity.Monomialization.SquareRootExample.catalanSeries`: the series `∑ C_n y^n`.
* `Singularity.Monomialization.SquareRootExample.sqrtOneSub`: the binomial series of
  `(1 - y)^{1/2}`.
* `Singularity.Monomialization.SquareRootExample.binomialTheta`: the series
  `z (1 - x/z^2)^{1/2}` in `Ω`.

## Main results

* `Singularity.Monomialization.SquareRootExample.sqrtOneSub_sq`: `((1 - y)^{1/2})^2 = 1 - y`.
* `Singularity.Monomialization.SquareRootExample.coeff_binomialTheta_first`: the expansion
  `θ = z - x/(2z) - x^2/(8z^3) - x^3/(16z^5) - ⋯` of the book.
* `Singularity.Monomialization.SquareRootExample.binomialTheta_sq`: `θ^2 = z^2 - x`.
* `Singularity.Monomialization.SquareRootExample.absVal_binomialTheta_sub_lt_one`:
  `|θ - z| < 1`.
* `Singularity.Monomialization.SquareRootExample.eq_binomialTheta`: every square root of
  `z^2 - x` near `z` is the binomial series.
* `Singularity.Monomialization.SquareRootExample.binomialTheta_example_steps`: Example 13.4.7,
  steps (2) to (4), for the binomial series `θ`.
-/

open PowerSeries Singularity.Charts
open scoped IntermediateField

universe u

namespace Singularity.Monomialization.SquareRootExample

/-! ### The binomial series of `(1 - y)^{1/2}` -/

section Series

variable (k : Type*) [Field k]

/-- The generating series `∑ C_n y^n` of the Catalan numbers. -/
noncomputable def catalanSeries : PowerSeries k :=
  PowerSeries.mk fun n => (catalan n : k)

/-- The Catalan series satisfies `c = 1 + y c^2`. -/
theorem catalanSeries_eq : catalanSeries k = 1 + X * catalanSeries k ^ 2 := by
  ext n
  rcases n with _ | n
  · simp [catalanSeries]
  · rw [map_add, coeff_succ_X_mul, pow_two, coeff_mul]
    simp [catalanSeries, catalan_succ', coeff_one]

/-- The binomial series of `(1 - y)^{1/2}`, written as `1 - (y/2) c(y/4)` with the Catalan
series `c`. -/
noncomputable def sqrtOneSub : PowerSeries k :=
  1 - C (2⁻¹ : k) * X * rescale (4⁻¹ : k) (catalanSeries k)

/-- **The binomial series squares to `1 - y`.** Over a field with `2 ≠ 0`, the series
`(1 - y)^{1/2} = 1 - (y/2) c(y/4)` satisfies `((1 - y)^{1/2})^2 = 1 - y`, since
`c(y/4) = 1 + (y/4) c(y/4)^2`. -/
theorem sqrtOneSub_sq {k : Type*} [Field k] (h2 : (2 : k) ≠ 0) :
    sqrtOneSub k ^ 2 = 1 - X := by
  have hR : rescale (4⁻¹ : k) (catalanSeries k) =
      1 + C (4⁻¹ : k) * X * rescale (4⁻¹ : k) (catalanSeries k) ^ 2 := by
    conv_lhs => rw [catalanSeries_eq]
    rw [map_add, map_one, map_mul, map_pow, rescale_X]
  have h4 : C (2⁻¹ : k) * C (2⁻¹ : k) = C (4⁻¹ : k) := by
    rw [← map_mul, ← mul_inv]
    norm_num
  have h1 : C (2⁻¹ : k) * 2 = 1 := by
    rw [← map_ofNat (C (R := k)) 2, ← map_mul, inv_mul_cancel₀ h2, map_one]
  rw [sqrtOneSub]
  linear_combination (-X) * hR + (X ^ 2 * rescale (4⁻¹ : k) (catalanSeries k) ^ 2) * h4 +
    (-(X * rescale (4⁻¹ : k) (catalanSeries k))) * h1

theorem coeff_zero_sqrtOneSub : coeff 0 (sqrtOneSub k) = 1 := by
  simp [sqrtOneSub, mul_assoc]

/-- The coefficients of `(1 - y)^{1/2}`: the coefficient of `y^{n+1}` is
`-C_n / 2^{2n+1}`, which is the binomial coefficient `(1/2 choose n + 1) (-1)^{n+1}`. -/
theorem coeff_succ_sqrtOneSub (n : ℕ) :
    coeff (n + 1) (sqrtOneSub k) = -(catalan n : k) / 2 ^ (2 * n + 1) := by
  rw [sqrtOneSub, mul_assoc, map_sub, coeff_one, coeff_C_mul, coeff_succ_X_mul, coeff_rescale]
  simp only [catalanSeries, coeff_mk, Nat.add_one_ne_zero, ↓reduceIte, zero_sub]
  rw [pow_succ, pow_mul, div_eq_mul_inv, mul_inv, inv_pow]
  norm_num
  ring

/-- The first terms `(1 - y)^{1/2} = 1 - y/2 - y^2/8 - y^3/16 - ⋯`. -/
theorem coeff_sqrtOneSub_first {k : Type*} [Field k] (h2 : (2 : k) ≠ 0) :
    coeff 1 (sqrtOneSub k) = -1 / 2 ∧ coeff 2 (sqrtOneSub k) = -1 / 8 ∧
      coeff 3 (sqrtOneSub k) = -1 / 16 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [coeff_succ_sqrtOneSub k 0]
    norm_num
  · rw [coeff_succ_sqrtOneSub k 1]
    norm_num
  · rw [coeff_succ_sqrtOneSub k 2, catalan_two]
    have h8 : (2 : k) ^ (2 * 2 + 1) = 2 * 16 := by norm_num
    rw [h8, Nat.cast_ofNat, neg_div, neg_div, ← div_div, div_self h2]

end Series

/-! ### The series `θ` in `Ω` -/

section Theta

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/- The algebra structure on `Ω` over `k` is the one of `Singularity.Valuation.RankTwoLexHensel`,
not the one induced by `κ⟦X⟧`. -/
attribute [-instance] HahnSeries.powerSeriesAlgebra

variable (k) in
/-- The series `θ = z (1 - x/z^2)^{1/2}` in `Ω = κ((t^ℝ))`, for `x = t` and `z = ζ`: the
coefficient of `x^n` is the `n`-th coefficient of `(1 - y)^{1/2}` times `ζ^{1 - 2n}`. -/
noncomputable def binomialTheta (ζ : κ) : HahnSeries ℝ κ :=
  HahnSeries.ofPowerSeries ℝ κ
    (C ζ * rescale (ζ⁻¹ ^ 2) (map (algebraMap k κ) (sqrtOneSub k)))

/-- The coefficient of `x^n = t^n` in `θ` is the `n`-th coefficient of `(1 - y)^{1/2}` times
`ζ^{1 - 2n}`. -/
theorem coeff_binomialTheta (ζ : κ) (n : ℕ) :
    (binomialTheta k ζ).coeff (n : ℝ) =
      algebraMap k κ (coeff n (sqrtOneSub k)) * ζ⁻¹ ^ (2 * n) * ζ := by
  rw [binomialTheta, HahnSeries.ofPowerSeries_apply_coeff, coeff_C_mul, coeff_rescale, coeff_map,
    pow_mul]
  ring

/-- **Example 13.4.7, step (2): the binomial series.** The first terms of `θ` are
`θ = z - x/(2z) - x^2/(8z^3) - x^3/(16z^5) - ⋯`. -/
theorem coeff_binomialTheta_first (h2 : (2 : k) ≠ 0) {ζ : κ} (hζ : ζ ≠ 0) :
    (binomialTheta k ζ).coeff 0 = ζ ∧ (binomialTheta k ζ).coeff 1 = -(2 * ζ)⁻¹ ∧
      (binomialTheta k ζ).coeff 2 = -(8 * ζ ^ 3)⁻¹ ∧
      (binomialTheta k ζ).coeff 3 = -(16 * ζ ^ 5)⁻¹ := by
  obtain ⟨h1, h2', h3⟩ := coeff_sqrtOneSub_first h2
  have h2κ : (2 : κ) ≠ 0 := by
    rw [← map_ofNat (algebraMap k κ) 2]
    exact (map_ne_zero _).2 h2
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := coeff_binomialTheta (k := k) ζ 0
    rw [Nat.cast_zero, coeff_zero_sqrtOneSub, map_one] at h
    rw [h]
    ring
  · have h := coeff_binomialTheta (k := k) ζ 1
    rw [Nat.cast_one, h1] at h
    rw [h]
    simp only [map_div₀, map_neg, map_one, map_ofNat, inv_pow]
    field_simp
  · have h := coeff_binomialTheta (k := k) ζ 2
    rw [Nat.cast_ofNat, h2'] at h
    rw [h]
    simp only [map_div₀, map_neg, map_one, map_ofNat, inv_pow]
    field_simp
  · have h := coeff_binomialTheta (k := k) ζ 3
    rw [Nat.cast_ofNat, h3] at h
    rw [h]
    simp only [map_div₀, map_neg, map_one, map_ofNat, inv_pow]
    field_simp

/-- **Example 13.4.7, step (2): `θ^2 = z^2 - x`.** Since `((1 - y)^{1/2})^2 = 1 - y`, the square
of `z (1 - x/z^2)^{1/2}` is `z^2 (1 - x/z^2) = z^2 - x`. -/
theorem binomialTheta_sq (h2 : (2 : k) ≠ 0) {ζ : κ} (hζ : ζ ≠ 0) :
    binomialTheta k ζ ^ 2 = ez ζ ^ 2 - ex κ := by
  have h : (C ζ * rescale (ζ⁻¹ ^ 2) (map (algebraMap k κ) (sqrtOneSub k))) ^ 2 =
      C ζ ^ 2 - X := by
    rw [mul_pow, ← map_pow (rescale _), ← map_pow (PowerSeries.map _), sqrtOneSub_sq h2]
    simp only [map_sub, map_one, PowerSeries.map_X, rescale_X]
    rw [mul_sub, mul_one, ← mul_assoc, ← map_pow, ← map_mul, ← mul_pow,
      mul_inv_cancel₀ hζ, one_pow, map_one, one_mul]
  rw [binomialTheta, ← map_pow, h, map_sub, map_pow, HahnSeries.ofPowerSeries_C,
    HahnSeries.ofPowerSeries_X]
  rfl

/-- A non-zero series of the form `ofPowerSeries D` has order `n` for some `n ∈ ℕ` with
`D_n ≠ 0`. -/
theorem exists_order_ofPowerSeries {D : PowerSeries κ}
    (hD : HahnSeries.ofPowerSeries ℝ κ D ≠ 0) :
    ∃ n : ℕ, (HahnSeries.ofPowerSeries ℝ κ D).order = n ∧ coeff n D ≠ 0 := by
  have key : ∀ r : ℝ, (∀ n : ℕ, (n : ℝ) = r → coeff n D = 0) →
      (HahnSeries.ofPowerSeries ℝ κ D).coeff r = 0 := fun r h => by
    rw [HahnSeries.ofPowerSeries_apply]
    refine HahnSeries.embDomain_notin_image_support ?_
    rintro ⟨n, hn, hnr⟩
    exact (HahnSeries.mem_support _ _).mp hn
      (by rw [HahnSeries.coeff_toPowerSeries_symm]; exact h n hnr)
  by_contra hcon
  push Not at hcon
  exact HahnSeries.coeff_orderTop_ne (HahnSeries.order_eq_orderTop_of_ne_zero hD).symm
    (key _ fun n hn => hcon n hn.symm)

/-- A series `ofPowerSeries D` with `D_0 = 0` has absolute value less than `1`. -/
theorem absVal_ofPowerSeries_lt_one {D : PowerSeries κ} (hD : coeff 0 D = 0) :
    absVal (HahnSeries.ofPowerSeries ℝ κ D) < 1 := by
  by_cases h0 : HahnSeries.ofPowerSeries ℝ κ D = 0
  · rw [h0, map_zero]
    exact zero_lt_one
  obtain ⟨n, hn, hDn⟩ := exists_order_ofPowerSeries h0
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact hDn hD
  apply absVal_lt_one_of_order_pos
  rw [hn]
  exact_mod_cast Nat.pos_of_ne_zero hn0

/-- **Example 13.4.7, step (2): `|θ - z| < 1`.** The constant term of `θ` is `z`. -/
theorem absVal_binomialTheta_sub_lt_one (ζ : κ) : absVal (binomialTheta k ζ - ez ζ) < 1 := by
  rw [binomialTheta, ez, ← HahnSeries.ofPowerSeries_C, ← map_sub]
  refine absVal_ofPowerSeries_lt_one ?_
  rw [map_sub, coeff_C_mul, coeff_rescale, coeff_map, coeff_zero_sqrtOneSub, coeff_zero_C]
  simp

/-- **Uniqueness of the Hensel root.** A square root `θ'` of `z^2 - x` with `|θ' - z| < 1` is the
binomial series `θ`: otherwise `θ' = -θ` and `|θ' - z| = |2z + (θ - z)| = 1`. -/
theorem eq_binomialTheta (h2 : (2 : k) ≠ 0) {ζ : κ} (hζ : ζ ≠ 0) {θ' : HahnSeries ℝ κ}
    (hθ' : θ' ^ 2 = ez ζ ^ 2 - ex κ) (hθ'z : absVal (θ' - ez ζ) < 1) :
    θ' = binomialTheta k ζ := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 (hθ'.trans (binomialTheta_sq h2 hζ).symm) with h | h
  · exact h
  · exfalso
    have h2z : absVal (2 * ez ζ) = 1 := by
      rw [map_mul, absVal_two h2, absVal_ez hζ, one_mul]
    rw [h, show -binomialTheta k ζ - ez ζ = -(2 * ez ζ + (binomialTheta k ζ - ez ζ)) by ring,
      Valuation.map_neg, absVal.map_add_eq_of_lt_left
        (by rw [h2z]; exact absVal_binomialTheta_sub_lt_one ζ), h2z] at hθ'z
    exact lt_irrefl _ hθ'z

/-- **Example 13.4.7, step (2): `θ ∈ K^h`.** The binomial series `θ` is the Hensel root of
`X^2 - w` near `z` given by `exists_henselRoot`, so it lies in the henselization of
`K = k(x, z)`. -/
theorem binomialTheta_mem_henselizationIn [IsAlgClosed (HahnSeries ℝ κ)] (h2 : (2 : k) ≠ 0)
    {ζ : κ} (hζ : ζ ≠ 0) : binomialTheta k ζ ∈ henselizationIn (fieldK k ζ) := by
  obtain ⟨θ', hθ'K, hθ', hθ'z⟩ := exists_henselRoot h2 hζ
  rw [← eq_binomialTheta h2 hζ hθ' hθ'z]
  exact hθ'K

/-- **Example 13.4.7, steps (2) to (4), for the binomial series.** Let `ζ ∈ κ` be transcendental
over `k` and `2 ≠ 0` in `k`. The binomial series `θ = z (1 - x/z^2)^{1/2}` lies in `K^h`, has
`θ^2 = z^2 - x` and `|θ - z| < 1`, does not lie in `K`, the field `k(θ)` is trivially valued,
`z ∈ K_0^h` and `K^h = K_0^h`. -/
theorem binomialTheta_example_steps [IsAlgClosed (HahnSeries ℝ κ)] (h2 : (2 : k) ≠ 0) {ζ : κ}
    (hζ : Transcendental k ζ) :
    binomialTheta k ζ ∈ henselizationIn (fieldK k ζ) ∧
      binomialTheta k ζ ^ 2 = ez ζ ^ 2 - ex κ ∧ absVal (binomialTheta k ζ - ez ζ) < 1 ∧
      binomialTheta k ζ ∉ fieldK k ζ ∧
      (∀ c ∈ k⟮binomialTheta k ζ⟯, c ≠ 0 → absVal c = 1) ∧
      ez ζ ∈ henselizationIn (fieldK0 k (binomialTheta k ζ)) ∧
      henselizationIn (fieldK k ζ) = henselizationIn (fieldK0 k (binomialTheta k ζ)) := by
  have hζ0 := ne_zero_of_transcendental hζ
  have hK := binomialTheta_mem_henselizationIn h2 hζ0
  have hsq := binomialTheta_sq h2 hζ0
  have hz := absVal_binomialTheta_sub_lt_one (k := k) ζ
  exact ⟨hK, hsq, hz, not_mem_fieldK hζ hsq,
    fun c hc hc0 => absVal_eq_one_of_mem_adjoin_theta hζ hz hc hc0,
    ez_mem_henselizationIn h2 hζ0 hsq hz, henselizationIn_fieldK_eq h2 hζ0 hK hsq hz⟩

end Theta

end Singularity.Monomialization.SquareRootExample
