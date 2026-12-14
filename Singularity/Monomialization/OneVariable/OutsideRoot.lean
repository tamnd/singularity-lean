/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.OneVariable.Outside

/-!
# The `p`-th root example of the outside case

Example 16.5.4 of Volume 10 of the handbook. Let `κ` have characteristic `p`, `x = t` in `Ω = κ((t^ℝ))`, `f ∈ Ω` of order `m ≥ 1` with leading coefficient `f_m`, and `U = x^{1/p}(1 + f)`, with `ψ = Y^p - x`. The outside step at `a = x` is carried out by hand:

* `U^p = x(1 + f^p)`, so `|U|^p = |x|` and the unit monomial is `ζ = U^p / x = 1 + f^p`, with residue `1`;
* `ψ(U) = U^p - x = x(ζ - 1)`, and `|ζ - 1| = |f|^p = |U|^{p^2 m}`;
* for `ζ_2 = (ζ - 1) / U^{p^2 m}`, `|ζ_2| = 1` and the residue of `ζ_2` is `f_m^p`;
* `x = U^p (1 + U^{p^2 m} ζ_2)^{-1}`, `ψ(U) = U^{p + p^2 m} ζ_2 / (1 + U^{p^2 m} ζ_2)` and `ζ_2 = (U^p - x) / (x U^{p^2 m})`.

## Main results

* `pow_eq_mul_one_add_pow`: `U^p = x(1 + f^p)`.
* `absVal_pow_eq_absVal`: `|U|^p = |x|`.
* `div_eq_one_add_pow` and `residue_div_eq_one`: `ζ = 1 + f^p` and `ζ̄ = 1`.
* `pow_sub_eq_mul_sub_one`: `ψ(U) = x(ζ - 1)`.
* `absVal_div_sub_one_eq_pow` and `absVal_div_sub_one`: `|ζ - 1| = |f|^p = |U|^{p^2 m}`.
* `absVal_secondCoord` and `residue_secondCoord`: `|ζ_2| = 1` and `ζ̄_2 = f_m^p`.
* `eq_pow_mul_inv_of_secondCoord`: the three identities of the chart, in any field.

## Choices

The book takes `k` algebraically closed, `l = k(x)` and `f ∈ x k[[x]]` transcendental over `k(x)`. The computations here hold for any `f` of positive integer order, and the identities of the chart hold in any field. The residue of `ζ` is taken in `κ` by `residue`, as in `OneVariable/Outside.lean`.

## What is not proved

The facts that come from earlier results are not restated for this example: `δ = |x|^{1/p}` and the minimal power approximation `(x, 1)` are Example 15.3.8, in `OneVariable/RootExample.lean`. The residual polynomial `ψ̄'(Z) = 1 - Z` and the residual count are in `OneVariable/OutsideRootCount.lean`. The state `(l', ζ - 1)` with `pot' = 0` is in `OneVariable/OutsideRootState.lean`. The ring `R = k[U, ζ_2]_{(U, ζ_2 - f_m^p)}` with its monomial chart is in `OneVariable/OutsideRootChart.lean`. The resolving chart, with its monomial denominators, condition (iv) of Definition 15.2.1 and the factorization of `U^p - x`, is in `OneVariable/OutsideRootResolving.lean`.
-/

open NNReal

universe u

namespace Singularity.Monomialization

open Charts HahnSeries

section Chart

variable {K : Type*} [Field K] {p N : ℕ} {x U ζ₂ : K}

/-- Example 16.5.4 of Volume 10, the chart: for `ζ = U^p / x` and `ζ_2 = (ζ - 1) / U^N`, `x = U^p (1 + U^N ζ_2)^{-1}`, `U^p - x = U^{p + N} ζ_2 / (1 + U^N ζ_2)` and `ζ_2 = (U^p - x) / (x U^N)`. -/
theorem eq_pow_mul_inv_of_secondCoord (hx : x ≠ 0) (hU : U ≠ 0)
    (hζ₂ : ζ₂ = (U ^ p / x - 1) / U ^ N) :
    x = U ^ p * (1 + U ^ N * ζ₂)⁻¹ ∧ U ^ p - x = U ^ (p + N) * ζ₂ / (1 + U ^ N * ζ₂) ∧
      ζ₂ = (U ^ p - x) / (x * U ^ N) := by
  have hN : U ^ N ≠ 0 := pow_ne_zero _ hU
  have hp : U ^ p ≠ 0 := pow_ne_zero _ hU
  have h1' : U ^ N * ζ₂ = U ^ p / x - 1 := by rw [hζ₂, mul_div_cancel₀ _ hN]
  have h1 : 1 + U ^ N * ζ₂ = U ^ p / x := by
    rw [h1']
    ring
  have hxx : x * (U ^ p / x) = U ^ p := mul_div_cancel₀ _ hx
  refine ⟨?_, ?_, ?_⟩
  · rw [h1, inv_div, mul_div, mul_div_cancel_left₀ _ hp]
  · rw [h1, eq_div_iff (div_ne_zero hp hx), pow_add]
    linear_combination (-U ^ p) * h1' + (-1 : K) * hxx
  · rw [hζ₂, div_eq_div_iff hN (mul_ne_zero hx hN)]
    linear_combination U ^ N * hxx

/-- Example 16.5.4 of Volume 10: `ψ(U) = U^p - x = x(ζ - 1)` for `ζ = U^p / x`. -/
theorem pow_sub_eq_mul_sub_one (hx : x ≠ 0) : U ^ p - x = x * (U ^ p / x - 1) := by
  rw [mul_sub, mul_div_cancel₀ _ hx, mul_one]

end Chart

variable {κ : Type u} [Field κ] {p : ℕ} [hp : Fact p.Prime] [CharP κ p] {x U f : HahnSeries ℝ κ}

/-- Example 16.5.4 of Volume 10: for `x = t` and `U = x^{1/p}(1 + f)`, `U^p = x(1 + f^p)`. -/
theorem pow_eq_mul_one_add_pow (hx : x = single 1 1)
    (hU : U = single ((p : ℝ)⁻¹) 1 * (1 + f)) : U ^ p = x * (1 + f ^ p) := by
  have : CharP (HahnSeries ℝ κ) p :=
    charP_of_injective_algebraMap (algebraMap κ (HahnSeries ℝ κ)).injective p
  rw [hU, hx, mul_pow, single_pow, add_pow_char, one_pow, one_pow, nsmul_eq_mul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.2 hp.out.ne_zero)]

/-- An element `1 + g` with `|g| < 1` has absolute value `1`. -/
theorem absVal_one_add_of_absVal_lt_one {g : HahnSeries ℝ κ} (hg : absVal g < 1) :
    absVal (1 + g) = 1 := by
  rw [add_comm, (absVal (κ := κ)).map_add_eq_of_lt_right (x := g) (y := 1) (by rwa [map_one]),
    map_one]

/-- An element `g` with `|g| = 1` is non-zero. -/
theorem ne_zero_of_absVal_eq_one {g : HahnSeries ℝ κ} (hg : absVal g = 1) : g ≠ 0 := by
  rintro rfl
  simp at hg

/-- Example 16.5.4 of Volume 10: `|U|^p = |x|`. -/
theorem absVal_pow_eq_absVal (hx : x = single 1 1) (hU : U = single ((p : ℝ)⁻¹) 1 * (1 + f))
    (hf : 0 < f.order) : absVal U ^ p = absVal x := by
  have hfp : absVal (f ^ p) < 1 := by
    rw [map_pow]
    exact pow_lt_one₀ zero_le (absVal_lt_one_of_order_pos hf) hp.out.ne_zero
  rw [← map_pow, pow_eq_mul_one_add_pow hx hU, map_mul, absVal_one_add_of_absVal_lt_one hfp,
    mul_one]

/-- Example 16.5.4 of Volume 10, the unit monomial: `ζ = U^p / x = 1 + f^p`. -/
theorem div_eq_one_add_pow (hx : x = single 1 1) (hU : U = single ((p : ℝ)⁻¹) 1 * (1 + f)) :
    U ^ p / x = 1 + f ^ p := by
  have hx0 : x ≠ 0 := by
    rw [hx]
    exact single_ne_zero one_ne_zero
  rw [pow_eq_mul_one_add_pow hx hU, mul_div_cancel_left₀ _ hx0]

/-- Example 16.5.4 of Volume 10: the residue of `ζ` is `1`. -/
theorem residue_div_eq_one (hx : x = single 1 1) (hU : U = single ((p : ℝ)⁻¹) 1 * (1 + f))
    (hf : 0 < f.order) : residue (U ^ p / x) = 1 := by
  have hfp : absVal (f ^ p) < 1 := by
    rw [map_pow]
    exact pow_lt_one₀ zero_le (absVal_lt_one_of_order_pos hf) hp.out.ne_zero
  rw [div_eq_one_add_pow hx hU, residue_add, residue_eq_zero_of_absVal_lt_one hfp, add_zero]
  simp [residue, HahnSeries.coeff_one]

/-- Example 16.5.4 of Volume 10: `|ζ - 1| = |f|^p`. -/
theorem absVal_div_sub_one_eq_pow (hx : x = single 1 1)
    (hU : U = single ((p : ℝ)⁻¹) 1 * (1 + f)) : absVal (U ^ p / x - 1) = absVal f ^ p := by
  rw [div_eq_one_add_pow hx hU, add_sub_cancel_left, map_pow]

/-- The element `f t^{-m}` of order `0` for `f` of order `m`: its residue is the leading coefficient of `f`. -/
theorem residue_mul_single_neg (m : ℕ) (hm : f.order = m) :
    residue (f * single (-(m : ℝ)) (1 : κ)) = f.leadingCoeff := by
  rw [residue, coeff_mul_single, zero_sub, neg_neg, mul_one, leadingCoeff_eq, hm]

/-- The element `f t^{-m}` has absolute value `1` when `f ≠ 0` has order `m`. -/
theorem absVal_mul_single_neg (m : ℕ) (hf0 : f ≠ 0) (hm : f.order = m) :
    absVal (f * single (-(m : ℝ)) (1 : κ)) = 1 := by
  rw [map_mul, absVal_of_ne_zero hf0, absVal_of_ne_zero (single_ne_zero one_ne_zero),
    order_single one_ne_zero, hm, ← Real.toNNReal_mul (Real.exp_pos _).le, ← Real.exp_add, neg_neg,
    neg_add_cancel, Real.exp_zero, Real.toNNReal_one]

/-- Example 16.5.4 of Volume 10: `ζ_2 = (ζ - 1) / U^{p^2 m}` is `(f t^{-m})^p / (1 + f^p)^{pm}`. -/
theorem secondCoord_eq (hx : x = single 1 1) (hU : U = single ((p : ℝ)⁻¹) 1 * (1 + f))
    (hf : 0 < f.order) (m : ℕ) :
    (U ^ p / x - 1) / U ^ (p ^ 2 * m) =
      (f * single (-(m : ℝ)) 1) ^ p / (1 + f ^ p) ^ (p * m) := by
  have hg : (1 + f ^ p) ^ (p * m) ≠ 0 := by
    refine pow_ne_zero _ (ne_zero_of_absVal_eq_one (absVal_one_add_of_absVal_lt_one ?_))
    rw [map_pow]
    exact pow_lt_one₀ zero_le (absVal_lt_one_of_order_pos hf) hp.out.ne_zero
  have hs : single (((p * m : ℕ) : ℝ)) (1 : κ) * single (p • -(m : ℝ)) 1 = 1 := by
    rw [single_mul_single, mul_one, nsmul_eq_mul, Nat.cast_mul,
      show (p : ℝ) * m + p * -m = 0 by ring, single_zero_one]
  have hUN : U ^ (p ^ 2 * m) = single (((p * m : ℕ) : ℝ)) 1 * (1 + f ^ p) ^ (p * m) := by
    rw [show p ^ 2 * m = p * (p * m) by ring, pow_mul U p (p * m), pow_eq_mul_one_add_pow hx hU,
    mul_pow,
      hx, single_pow, one_pow, nsmul_eq_mul, mul_one]
  rw [div_eq_one_add_pow hx hU, add_sub_cancel_left, hUN, mul_pow, single_pow, one_pow,
    div_eq_div_iff (mul_ne_zero (single_ne_zero one_ne_zero) hg) hg]
  linear_combination (-(f ^ p * (1 + f ^ p) ^ (p * m))) * hs

/-- Example 16.5.4 of Volume 10: `|ζ_2| = 1` for `ζ_2 = (ζ - 1) / U^{p^2 m}`, `m` the order of `f`. -/
theorem absVal_secondCoord (hx : x = single 1 1) (hU : U = single ((p : ℝ)⁻¹) 1 * (1 + f))
    (m : ℕ) (hm : f.order = m) (hm0 : 0 < m) :
    absVal ((U ^ p / x - 1) / U ^ (p ^ 2 * m)) = 1 := by
  have hf : 0 < f.order := by
    rw [hm]
    exact_mod_cast hm0
  have hf0 : f ≠ 0 := by
    rintro rfl
    simp at hf
  have hfp : absVal (f ^ p) < 1 := by
    rw [map_pow]
    exact pow_lt_one₀ zero_le (absVal_lt_one_of_order_pos hf) hp.out.ne_zero
  rw [secondCoord_eq hx hU hf, map_div₀, map_pow, map_pow, absVal_mul_single_neg m hf0 hm,
    absVal_one_add_of_absVal_lt_one hfp, one_pow, one_pow, div_one]

/-- Example 16.5.4 of Volume 10: the residue of `ζ_2 = (ζ - 1) / U^{p^2 m}` is `f_m^p`. -/
theorem residue_secondCoord (hx : x = single 1 1) (hU : U = single ((p : ℝ)⁻¹) 1 * (1 + f))
    (m : ℕ) (hm : f.order = m) (hm0 : 0 < m) :
    residue ((U ^ p / x - 1) / U ^ (p ^ 2 * m)) = f.leadingCoeff ^ p := by
  have hf : 0 < f.order := by
    rw [hm]
    exact_mod_cast hm0
  have hf0 : f ≠ 0 := by
    rintro rfl
    simp at hf
  have hfp : absVal (f ^ p) < 1 := by
    rw [map_pow]
    exact pow_lt_one₀ zero_le (absVal_lt_one_of_order_pos hf) hp.out.ne_zero
  have h1 := absVal_one_add_of_absVal_lt_one hfp
  have hh := absVal_mul_single_neg m hf0 hm
  have h1r : residue (1 : HahnSeries ℝ κ) = 1 := by simp [residue, HahnSeries.coeff_one]
  have ha : absVal ((f * single (-(m : ℝ)) (1 : κ)) ^ p) ≤ 1 := by rw [map_pow, hh, one_pow]
  have hs : absVal ((1 + f ^ p) ^ (p * m)) = 1 := by rw [map_pow, h1, one_pow]
  rw [secondCoord_eq hx hU hf, residue_div ha hs, residue_pow hh.le, residue_pow h1.le, residue_add,
    residue_eq_zero_of_absVal_lt_one hfp, add_zero, h1r, one_pow, div_one,
    residue_mul_single_neg m hm]

/-- Example 16.5.4 of Volume 10: `|ζ - 1| = |U|^{p^2 m}`, `m` the order of `f`. -/
theorem absVal_div_sub_one (hx : x = single 1 1) (hU : U = single ((p : ℝ)⁻¹) 1 * (1 + f))
    (m : ℕ) (hm : f.order = m) (hm0 : 0 < m) :
    absVal (U ^ p / x - 1) = absVal U ^ (p ^ 2 * m) := by
  have hU0 : U ≠ 0 := by
    rintro h
    have := absVal_pow_eq_absVal hx hU (by rw [hm]; exact_mod_cast hm0)
    rw [h, map_zero, zero_pow hp.out.ne_zero, hx] at this
    exact single_ne_zero one_ne_zero ((map_eq_zero absVal).1 this.symm)
  rw [← map_pow, ← div_mul_cancel₀ (U ^ p / x - 1) (pow_ne_zero (p ^ 2 * m) hU0), map_mul,
    absVal_secondCoord hx hU m hm hm0, one_mul]

end Singularity.Monomialization
