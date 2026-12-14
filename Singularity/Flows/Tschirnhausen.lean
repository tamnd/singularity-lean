/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.LinearCombination

/-!
# No Tschirnhausen translation in characteristic 2

This file proves Example 18.1.2 of Volume 10. Let `k` have characteristic `2` and `f = y^2 + x y + x^3`, a polynomial in `y` over `k[[x]]`. For every `a ∈ k[[x]]`, `f(x, y + a) = y^2 + x y + (a^2 + x a + x^3)`, since the cross term `2 a y` vanishes. So no substitution `y ↦ y + a(x)` removes the term `x y`, and for `y ↦ u y + a` with `u` a unit the coefficient of `y` becomes `u x ≠ 0`. If `2` is invertible in `k`, the substitution `y ↦ y - x/2` gives `f(x, y - x/2) = y^2 - x^2/4 + x^3`. In characteristic `2` the linear term `x y` equals `y ∂_y f`.

## Main definitions

* `Singularity.Tschirnhausen.cubic`: the polynomial `f = y^2 + x y + x^3` over `k[[x]]`.

## Main results

* `Singularity.Tschirnhausen.cubic_comp_X_add_C`: in characteristic `2`, `f(x, y + a) = y^2 + x y + (a^2 + x a + x^3)`.
* `Singularity.Tschirnhausen.cubic_comp_C_mul_X_add_C`, `Singularity.Tschirnhausen.coeff_one_cubic_comp`: in characteristic `2`, the coefficient of `y` in `f(x, u y + a)` is `u x`, nonzero when `u` is a unit.
* `Singularity.Tschirnhausen.cubic_comp_X_sub_half`: if `2 ≠ 0` in the field `k`, `f(x, y - x/2) = y^2 + (x^3 - x^2/4)`.
* `Singularity.Tschirnhausen.X_mul_derivative_cubic`: in characteristic `2`, `y ∂_y f = x y`.
-/

open Polynomial

namespace Singularity

namespace Tschirnhausen

variable (k : Type*) [CommRing k]

/-- Example 18.1.2: the polynomial `f = y^2 + x y + x^3` in `y` over `k[[x]]`. -/
noncomputable def cubic : (PowerSeries k)[X] :=
  X ^ 2 + C PowerSeries.X * X + C (PowerSeries.X ^ 3)

variable {k}

theorem two_eq_zero_polynomial [CharP k 2] : (2 : (PowerSeries k)[X]) = 0 := by
  rw [← map_ofNat (algebraMap k (PowerSeries k)[X]) 2, CharTwo.two_eq_zero, map_zero]

/-- Example 18.1.2: in characteristic `2`, `f(x, y + a) = y^2 + x y + (a^2 + x a + x^3)`. -/
theorem cubic_comp_X_add_C [CharP k 2] (a : PowerSeries k) :
    (cubic k).comp (X + C a) =
      X ^ 2 + C PowerSeries.X * X + C (a ^ 2 + PowerSeries.X * a + PowerSeries.X ^ 3) := by
  simp only [cubic, add_comp, mul_comp, pow_comp, X_comp, C_comp, map_add, map_mul, map_pow]
  linear_combination (C a * X) * two_eq_zero_polynomial (k := k)

/-- Example 18.1.2: in characteristic `2`, `f(x, u y + a) = u^2 y^2 + u x y + (a^2 + x a + x^3)`. -/
theorem cubic_comp_C_mul_X_add_C [CharP k 2] (u a : PowerSeries k) :
    (cubic k).comp (C u * X + C a) = C (u ^ 2) * X ^ 2 + C (u * PowerSeries.X) * X +
      C (a ^ 2 + PowerSeries.X * a + PowerSeries.X ^ 3) := by
  simp only [cubic, add_comp, mul_comp, pow_comp, X_comp, C_comp, map_add, map_mul, map_pow]
  linear_combination (C u * C a * X) * two_eq_zero_polynomial (k := k)

/-- Example 18.1.2: in characteristic `2`, the coefficient of `y` in `f(x, u y + a)` is `u x`. -/
theorem coeff_one_cubic_comp [CharP k 2] (u a : PowerSeries k) :
    ((cubic k).comp (C u * X + C a)).coeff 1 = u * PowerSeries.X := by
  rw [cubic_comp_C_mul_X_add_C, coeff_add, coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C,
    ite_eq_right (by decide : (1 : ℕ) ≠ 2), ite_eq_left rfl, ite_eq_right one_ne_zero, zero_add, add_zero]

/-- Example 18.1.2: in characteristic `2`, no substitution `y ↦ u y + a` with `u` a unit removes the term `x y`. -/
theorem coeff_one_cubic_comp_ne_zero [CharP k 2] [Nontrivial k] {u : PowerSeries k}
    (hu : IsUnit u) (a : PowerSeries k) : ((cubic k).comp (C u * X + C a)).coeff 1 ≠ 0 := by
  rw [coeff_one_cubic_comp, Ne, hu.mul_right_eq_zero]
  exact PowerSeries.X_ne_zero

/-- Example 18.1.2: in characteristic `2`, `y ∂_y f = x y`, so the linear term is invariant under translations in `y`. -/
theorem X_mul_derivative_cubic [CharP k 2] :
    X * derivative (cubic k) = C PowerSeries.X * X := by
  simp only [cubic, derivative_add, derivative_X_pow, derivative_mul, derivative_C, derivative_X,
    map_natCast]
  linear_combination X ^ 2 * two_eq_zero_polynomial (k := k)

/-- Example 18.1.2: if `2 ≠ 0` in the field `k`, the Tschirnhausen substitution `y ↦ y - x/2` gives `f(x, y - x/2) = y^2 + (x^3 - x^2/4)`. -/
theorem cubic_comp_X_sub_half {k : Type*} [Field k] (h2 : (2 : k) ≠ 0) :
    (cubic k).comp (X - C (PowerSeries.C (2⁻¹ : k) * PowerSeries.X)) =
      X ^ 2 + C (PowerSeries.X ^ 3 - PowerSeries.C (2⁻¹ : k) ^ 2 * PowerSeries.X ^ 2) := by
  have hc : (2 : (PowerSeries k)[X]) * C (PowerSeries.C (2⁻¹ : k)) = 1 := by
    rw [← map_ofNat (C : PowerSeries k →+* (PowerSeries k)[X]) 2, ← map_mul,
      ← map_ofNat (PowerSeries.C : k →+* PowerSeries k) 2, ← map_mul, mul_inv_cancel₀ h2,
      map_one, map_one]
  simp only [cubic, add_comp, mul_comp, pow_comp, X_comp, C_comp, map_mul, map_pow, map_sub]
  linear_combination (C (PowerSeries.C (2⁻¹ : k)) * C PowerSeries.X ^ 2 - C PowerSeries.X * X) * hc

end Tschirnhausen

end Singularity
