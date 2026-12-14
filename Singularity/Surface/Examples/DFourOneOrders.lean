/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Surface.Examples.DFourOneLink

/-!
# The orders along the exceptional curves of `z^2 + x^3 + y^3 = 0`

Handbook: Volume 10, Example 2.5.1, Steps 2, 3 and 6.

Let `X = V(z^2 + x^3 + y^3)` in characteristic 2 and `X_1 = Bl_𝔪 X`. Step 2 computes the orders along the reduced exceptional curve `E_red = V(x, z_1)` of chart 1: near a point where `1 + y_1^3` is a unit, `x = z_1^2/(1 + y_1^3)`, so `ord(x) = ord(y) = 2` and `ord(z) = 3` with `ord(z_1) = 1`. Step 6 computes the orders along the curve `F_j` of the blowup of `q_j`: on the second chart, with `x' = x ε_j = u x''` and `z_1 = u z''` on `z''^2 = x''`, `ord(x) = ord(y) = 1`, `ord(z) = 2` and `ord(y + ω^j x) = 2`, with `F_j = V(u)`.

This file states the orders through a multiplicative seminorm `v` bounded by `1`, as the corresponding points of the link: the uniformizer has a given value, the units have value `1`, and then `|x|`, `|y|` and `|z|` are powers of it. With `|z_1| = e^{-1/2}`, the point `|·|_E` has `|x| = |y| = e^{-1}` and `|z| = e^{-3/2}`, so it lies in the closed set `C` of Step 3. With `|u| = e^{-1}`, the point `|·|_{F_j}` has `|x| = |y| = e^{-1}` and `|y + ω^j x| = e^{-2}`, so it lies in `U_j`.

## Main results

* `Singularity.DFourOneIdeal.eq_neg_mul_sq_of_chart`: Step 2, `x = -e z_1^2` when `(1 + y_1^3) e = 1`.
* `Singularity.DFourOneIdeal.seminorm_x_of_chart`, `seminorm_y_of_chart` and `seminorm_z_of_chart`: Step 2, `|x| = |z_1|^2`, `|y| = |z_1|^2` and `|z| = |z_1|^3`.
* `Singularity.DFourOneIdeal.forall_not_lt_of_divisorE`: Step 3, the divisorial point of `E_red` lies in `C`.
* `Singularity.DFourOneIdeal.eq_neg_mul_of_blowup`: Step 6, `x = -e' u z''^2` on the second chart of the blowup of `q_j`.
* `Singularity.DFourOneIdeal.seminorm_x_of_blowup`, `seminorm_y_of_blowup`, `seminorm_z_of_blowup` and `seminorm_linear_of_blowup`: Step 6, `|x| = |y| = |u|`, `|z| = |u|^2` and `|y + ω^j x| = |u|^2`.
* `Singularity.DFourOneIdeal.lt_of_divisorF`: Step 6, the divisorial point of `F_j` lies in `U_j`.

## Where the valuations are

The statements here take a seminorm with the values of the uniformizer and of the units as hypotheses. The valuations `ord_{E_red}` and `ord_{F_j}` themselves are constructed in `Singularity.Surface.Examples.DFourOneDivisorial` (`Singularity.DFourOneIdeal.seminormE` and `Singularity.DFourOneIdeal.seminormF`), where these hypotheses are proved.
-/

namespace Singularity.DFourOneIdeal

variable {R : Type*} [CommRing R] {v : MulRingSeminorm R}

theorem exp_neg_half_sq : Real.exp (-1 / 2) ^ 2 = Real.exp (-1) := by
  rw [← Real.exp_nat_mul]
  norm_num

theorem exp_neg_half_pow_three : Real.exp (-1 / 2) ^ 3 = Real.exp (-3 / 2) := by
  rw [← Real.exp_nat_mul]
  norm_num

theorem exp_neg_one_sq : Real.exp (-1) ^ 2 = Real.exp (-2) := by
  rw [← Real.exp_nat_mul]
  norm_num

section DivisorE

variable {x y₁ z₁ e : R}

/-- **`x` near `E_red`** (Example 2.5.1, Step 2). On chart 1, `z_1^2 + x (1 + y_1^3) = 0`, so where `1 + y_1^3` has an inverse `e`, `x = -e z_1^2`. In characteristic 2 this is `x = z_1^2/(1 + y_1^3)`. -/
theorem eq_neg_mul_sq_of_chart (hg : z₁ ^ 2 + x * (1 + y₁ ^ 3) = 0) (he : (1 + y₁ ^ 3) * e = 1) :
    x = -(e * z₁ ^ 2) := by
  linear_combination e * hg - x * he

/-- **`ord_{E_red}(x) = 2`** (Example 2.5.1, Step 2): for a seminorm bounded by `1`, `|x| = |z_1|^2` where `1 + y_1^3` is a unit. -/
theorem seminorm_x_of_chart (hv : ∀ a, v a ≤ 1) (hg : z₁ ^ 2 + x * (1 + y₁ ^ 3) = 0)
    (he : (1 + y₁ ^ 3) * e = 1) : v x = v z₁ ^ 2 := by
  rw [eq_neg_mul_sq_of_chart hg he, map_neg_eq_map, map_mul, map_pow,
    seminorm_eq_one_of_mul_eq_one hv (b := 1 + y₁ ^ 3) (by rw [mul_comm]; exact he), one_mul]

/-- **`ord_{E_red}(y) = 2`** (Example 2.5.1, Step 2): with `y = x y_1` and `|y_1| = 1`, `|y| = |z_1|^2`. -/
theorem seminorm_y_of_chart (hv : ∀ a, v a ≤ 1) (hg : z₁ ^ 2 + x * (1 + y₁ ^ 3) = 0)
    (he : (1 + y₁ ^ 3) * e = 1) (hy₁ : v y₁ = 1) : v (x * y₁) = v z₁ ^ 2 := by
  rw [map_mul, hy₁, mul_one, seminorm_x_of_chart hv hg he]

/-- **`ord_{E_red}(z) = 3`** (Example 2.5.1, Step 2): with `z = x z_1`, `|z| = |z_1|^3`. -/
theorem seminorm_z_of_chart (hv : ∀ a, v a ≤ 1) (hg : z₁ ^ 2 + x * (1 + y₁ ^ 3) = 0)
    (he : (1 + y₁ ^ 3) * e = 1) : v (x * z₁) = v z₁ ^ 3 := by
  rw [map_mul, seminorm_x_of_chart hv hg he]
  ring

/-- **The divisorial point of `E_red` lies in `C`** (Example 2.5.1, Step 3). In characteristic 2, let `v` be a seminorm bounded by `1` on chart 1 with `|z_1| = e^{-1/2}`, `|y_1| = 1` and `1 + y_1^3` a unit, as for `|·|_E`. Then `|x| = |y| = e^{-1}`, `|z| = e^{-3/2}`, so `v` is a point of the link, and `|y + ω^j x| = e^{-1}` for every `j`, so it is not in any `U_j`. -/
theorem forall_not_lt_of_divisorE (hv : ∀ a, v a ≤ 1) (h2 : (2 : R) = 0) {ω : R}
    (hω : ω ^ 2 + ω + 1 = 0) (hg : z₁ ^ 2 + x * (1 + y₁ ^ 3) = 0) (he : (1 + y₁ ^ 3) * e = 1)
    (hy₁ : v y₁ = 1) (hz₁ : v z₁ = Real.exp (-1 / 2)) :
    max (max (v x) (v (x * y₁))) (v (x * z₁)) = Real.exp (-1) ∧
      ∀ j : Fin 3, ¬ v (x * y₁ + ω ^ (j : ℕ) * x) < Real.exp (-1) := by
  have hx : v x = Real.exp (-1) := by rw [seminorm_x_of_chart hv hg he, hz₁, exp_neg_half_sq]
  have hy : v (x * y₁) = Real.exp (-1) := by
    rw [seminorm_y_of_chart hv hg he hy₁, hz₁, exp_neg_half_sq]
  have hz : v (x * z₁) = Real.exp (-3 / 2) := by
    rw [seminorm_z_of_chart hv hg he, hz₁, exp_neg_half_pow_three]
  have hm : max (max (v x) (v (x * y₁))) (v (x * z₁)) = Real.exp (-1) := by
    rw [hx, hy, hz, max_self]
    exact max_eq_left (Real.exp_le_exp.2 (by norm_num))
  have hf : (x * z₁) ^ 2 = x ^ 3 + (x * y₁) ^ 3 := by
    linear_combination x ^ 2 * hg - (x ^ 3 + x ^ 3 * y₁ ^ 3) * h2
  exact ⟨hm, (forall_not_lt_iff_of_link hv hf hω hm).2 hz⟩

end DivisorE

section DivisorF

variable {x y₁ z₁ u x'' z'' e e' : R}

/-- **`x` near `F_j ∩ Ẽ`** (Example 2.5.1, Step 6). Let `x' = x e` with `e` a unit with inverse `e'` near `q_j` (the book takes `e = ε_j`). On the second chart of the blowup of `q_j`, `x' = u x''` and `z''^2 + x'' = 0`, so `x = -e' u z''^2`. -/
theorem eq_neg_mul_of_blowup (hx' : x * e = u * x'') (hs : z'' ^ 2 + x'' = 0) (he : e * e' = 1) :
    x = -(e' * u * z'' ^ 2) := by
  linear_combination -x * he + e' * hx' + e' * u * hs

/-- **`ord_{F_j}(x) = 1`** (Example 2.5.1, Step 6): for a seminorm bounded by `1` with `|z''| = 1`, `|x| = |u|`. -/
theorem seminorm_x_of_blowup (hv : ∀ a, v a ≤ 1) (hx' : x * e = u * x'') (hs : z'' ^ 2 + x'' = 0)
    (he : e * e' = 1) (hz'' : v z'' = 1) : v x = v u := by
  rw [eq_neg_mul_of_blowup hx' hs he, map_neg_eq_map, map_mul, map_mul, map_pow, hz'',
    seminorm_eq_one_of_mul_eq_one hv (b := e) (by rw [mul_comm]; exact he), one_pow, one_mul,
    mul_one]

/-- **`ord_{F_j}(y) = 1`** (Example 2.5.1, Step 6). With `u = y_1 + ω^j` and `|u| < 1`, `|y_1| = 1`, so `y = x y_1` has `|y| = |u|`. -/
theorem seminorm_y_of_blowup (hv : ∀ a, v a ≤ 1) {ω : R} (hω : ω ^ 2 + ω + 1 = 0) {j : ℕ}
    (hu : u = y₁ + ω ^ j) (hx' : x * e = u * x'') (hs : z'' ^ 2 + x'' = 0) (he : e * e' = 1)
    (hz'' : v z'' = 1) (hlt : v u < 1) : v (x * y₁) = v u := by
  have hωj : v (-ω ^ j) = 1 := by rw [map_neg_eq_map, map_pow, seminorm_omega hω, one_pow]
  have hy₁ : v y₁ = 1 := by
    rw [show y₁ = u + -ω ^ j by rw [hu]; ring, seminorm_add_eq_of_lt hv (by rw [hωj]; exact hlt),
      hωj]
  rw [map_mul, hy₁, mul_one, seminorm_x_of_blowup hv hx' hs he hz'']

/-- **`ord_{F_j}(z) = 2`** (Example 2.5.1, Step 6): with `z = x z_1` and `z_1 = u z''`, `|z| = |u|^2`. -/
theorem seminorm_z_of_blowup (hv : ∀ a, v a ≤ 1) (hx' : x * e = u * x'') (hs : z'' ^ 2 + x'' = 0)
    (he : e * e' = 1) (hz'' : v z'' = 1) (hz₁ : z₁ = u * z'') : v (x * z₁) = v u ^ 2 := by
  rw [map_mul, seminorm_x_of_blowup hv hx' hs he hz'', hz₁, map_mul, hz'', mul_one, sq]

/-- **`ord_{F_j}(y + ω^j x) = 2`** (Example 2.5.1, Step 6): `y + ω^j x = x (y_1 + ω^j) = x u`, so `|y + ω^j x| = |u|^2`. -/
theorem seminorm_linear_of_blowup (hv : ∀ a, v a ≤ 1) {ω : R} {j : ℕ} (hu : u = y₁ + ω ^ j)
    (hx' : x * e = u * x'') (hs : z'' ^ 2 + x'' = 0) (he : e * e' = 1) (hz'' : v z'' = 1) :
    v (x * y₁ + ω ^ j * x) = v u ^ 2 := by
  rw [show x * y₁ + ω ^ j * x = x * u by rw [hu]; ring, map_mul,
    seminorm_x_of_blowup hv hx' hs he hz'', sq]

/-- **The divisorial point of `F_j` lies in `U_j`** (Example 2.5.1, Step 6). Let `v` be a seminorm bounded by `1` on the second chart of the blowup of `q_j` with `|u| = e^{-1}` and `|z''| = 1`, as for `|·|_{F_j}`. Then `|x| = |y| = e^{-1}` and `|z| = e^{-2}`, so `v` is a point of the link, and `|y + ω^j x| = e^{-2} < e^{-1}`, so it lies in `U_j`. -/
theorem lt_of_divisorF (hv : ∀ a, v a ≤ 1) {ω : R} (hω : ω ^ 2 + ω + 1 = 0) {j : ℕ}
    (hu : u = y₁ + ω ^ j) (hx' : x * e = u * x'') (hs : z'' ^ 2 + x'' = 0) (he : e * e' = 1)
    (hz₁ : z₁ = u * z'') (hz'' : v z'' = 1) (huv : v u = Real.exp (-1)) :
    max (max (v x) (v (x * y₁))) (v (x * z₁)) = Real.exp (-1) ∧
      v (x * y₁ + ω ^ j * x) < Real.exp (-1) := by
  have hlt : v u < 1 := by rw [huv]; exact Real.exp_lt_one_iff.2 (by norm_num)
  rw [seminorm_x_of_blowup hv hx' hs he hz'', seminorm_y_of_blowup hv hω hu hx' hs he hz'' hlt,
    seminorm_z_of_blowup hv hx' hs he hz'' hz₁, seminorm_linear_of_blowup hv hu hx' hs he hz'',
    huv, max_self, exp_neg_one_sq]
  exact ⟨max_eq_left (Real.exp_le_exp.2 (by norm_num)), Real.exp_lt_exp.2 (by norm_num)⟩

end DivisorF

end Singularity.DFourOneIdeal
