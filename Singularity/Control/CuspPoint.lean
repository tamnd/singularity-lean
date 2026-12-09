/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Control.CrossingFibre
import Singularity.Control.CrossingInterior

/-!
# The cusp point of E1

This file proves the cusp point side of Example 7.6.7(2) of Volume 10 of the handbook. On the plane `𝔸² = Spec k[x, y]`, the cusp point of Example 7.2.8 is the seminorm `|f|_C = e^{-ord_t f(t², t³) / 2}`, read along the arc `t ↦ (t², t³)` of the cusp `y² = x³`. It has `|x|_C = e⁻¹` and `|y|_C = e^{-3/2}`. By Proposition 7.2.5 it is at most the monomial point `|·|_{1,3/2}` with `|x| = e⁻¹` and `|y| = e^{-3/2}`, the divisorial point of the last of the three blowups that resolve the cusp. The inequality is strict at `y² - x³`, where the left side is `0` and the right side is `e⁻³`. On the third blowup, `x₃ = x³ / y²` has `|x₃|_C = 1`, since `|x³|_C = |y²|_C`, and `|1 - x₃|_C = 0` while `|1 - x₃| = 1` at the divisorial point, since `|y² - x³|_{1,3/2} = |y²|_{1,3/2}`.

The polynomial ring `k[t]` is `MvPolynomial (Fin 1) k`. Over the trivial absolute value of `k`, the Gauss seminorm of `k[t]` with `|t| = e^{-1/2}` is `g ↦ e^{-ord_t g / 2}`, so `|·|_C` is the pull back of this Gauss seminorm along `f ↦ f(t², t³)`. The point `|·|_{1,3/2}` is the Gauss seminorm `Singularity.planeGauss` of `k[x, y]` with radii `(e⁻¹, e^{-3/2})`.

## Main definitions

* `Singularity.CuspPoint.arc`: the ring map `k[x, y] → k[t]`, `f ↦ f(t², t³)`.
* `Singularity.CuspPoint.cuspSeminorm`: the cusp point `|f|_C = e^{-ord_t f(t², t³) / 2}`.
* `Singularity.CuspPoint.radii`: the radii `(e⁻¹, e^{-3/2})` of the monomial point `|·|_{1,3/2}`.

## Main results

* `Singularity.CuspPoint.cuspSeminorm_eq_exp_order`: `|f|_C = e^{-ord_t f(t², t³) / 2}`.
* `Singularity.CuspPoint.cuspSeminorm_X_zero`, `Singularity.CuspPoint.cuspSeminorm_X_one`: `|x|_C = e⁻¹` and `|y|_C = e^{-3/2}`.
* `Singularity.CuspPoint.cuspSeminorm_le`: Proposition 7.2.5, `|·|_C ≤ |·|_{1,3/2}`.
* `Singularity.CuspPoint.cuspSeminorm_cusp`, `Singularity.CuspPoint.planeGauss_cusp`, `Singularity.CuspPoint.cuspSeminorm_cusp_lt`: the inequality is strict at `y² - x³`, with values `0` and `e⁻³`.
* `Singularity.CuspPoint.cuspSeminorm_X_zero_pow_three`: `|x³|_C = |y²|_C`, so `|x₃|_C = 1`.
* `Singularity.CuspPoint.planeGauss_cusp_eq`: `|y² - x³|_{1,3/2} = |y²|_{1,3/2}`, so `|1 - x₃| = 1` at the divisorial point of the last blowup.
-/

open MvPolynomial

universe u

namespace Singularity.CuspPoint

variable (k : Type u) [Field k]

/-- `(e^{-1/2})^n = e^{-n/2}`. -/
theorem exp_neg_half_pow (n : ℕ) : Real.exp (-1 / 2) ^ n = Real.exp (-(n : ℝ) / 2) := by
  rw [← Real.exp_nat_mul]
  congr 1
  ring

/-! ### The arc of the cusp -/

/-- The arc `t ↦ (t², t³)` of the cusp `y² = x³`, as the ring map `k[x, y] → k[t]`, `f ↦ f(t², t³)`. -/
noncomputable def arc : MvPolynomial (Fin 2) k →+* MvPolynomial (Fin 1) k :=
  (aeval (R := k) ![X 0 ^ 2, X 0 ^ 3]).toRingHom

theorem arc_X_zero : arc k (X 0) = X 0 ^ 2 := by
  simp [arc]

theorem arc_X_one : arc k (X 1) = X 0 ^ 3 := by
  simp [arc]

/-- The arc lies on the cusp: `y² - x³` maps to `(t³)² - (t²)³ = 0`. -/
theorem arc_cusp : arc k (X 1 ^ 2 - X 0 ^ 3) = 0 := by
  rw [map_sub, map_pow, map_pow, arc_X_zero, arc_X_one]
  ring

/-- The radius `e^{-1/2}` of `t`. -/
noncomputable def arcRadius : Fin 1 → ℝ :=
  fun _ => Real.exp (-1 / 2)

theorem arcRadius_pos (i : Fin 1) : 0 < arcRadius i :=
  Real.exp_pos _

theorem arcRadius_le_one (i : Fin 1) : arcRadius i ≤ 1 :=
  Real.exp_le_one_iff.mpr (by norm_num)

/-- The seminorm `g ↦ e^{-ord_t g / 2}` of `k[t]`: the Gauss seminorm with `|t| = e^{-1/2}` over the trivial absolute value of `k`. -/
noncomputable def arcGauss : MulRingSeminorm (MvPolynomial (Fin 1) k) :=
  open scoped Classical in
  gaussSeminorm 1 (isNonarchimedean_one_mulRingSeminorm k) arcRadius arcRadius_pos

variable {k}

theorem arcGauss_X : arcGauss k (X 0) = Real.exp (-1 / 2) :=
  gaussSeminorm_X _ _ _ _ 0

/-- `|g| = e^{-ord_t g / 2}` for a nonzero `g` in `k[t]`, where `ord_t g` is the smallest exponent of a monomial of `g`. -/
theorem arcGauss_eq_exp_order {g : MvPolynomial (Fin 1) k} (hg : g.support.Nonempty) :
    arcGauss k g = Real.exp (-(g.support.inf' hg (· 0) : ℕ) / 2) := by
  classical
  have hprod : ∀ t : Fin 1 →₀ ℕ,
      t.prod (arcRadius · ^ ·) = Real.exp (-(t 0 : ℝ) / 2) := by
    intro t
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_one, arcRadius,
      exp_neg_half_pow]
  simp only [arcGauss, gaussSeminorm_one_eq_sup' _ _ hg, hprod]
  obtain ⟨t₀, ht₀, he⟩ := Finset.exists_mem_eq_inf' hg (· 0)
  refine le_antisymm (Finset.sup'_le hg _ fun t ht => ?_) ?_
  · refine Real.exp_le_exp.mpr ?_
    have : g.support.inf' hg (· 0) ≤ t 0 := Finset.inf'_le (· 0) ht
    have : ((g.support.inf' hg (· 0) : ℕ) : ℝ) ≤ t 0 := by exact_mod_cast this
    linarith
  · rw [he]
    exact Finset.le_sup' (fun t : Fin 1 →₀ ℕ => Real.exp (-(t 0 : ℝ) / 2)) ht₀

theorem isNonarchimedean_arcGauss : IsNonarchimedean (arcGauss k) :=
  isNonarchimedean_gaussSeminorm _ _ _ _

theorem arcGauss_le_one (g : MvPolynomial (Fin 1) k) : arcGauss k g ≤ 1 := by
  classical
  refine gaussSeminorm_le_one _ _ _ _ (fun c => ?_) arcRadius_le_one g
  simp only [MulRingSeminorm.apply_one]
  split_ifs <;> norm_num

/-! ### The cusp point -/

variable (k) in
/-- The cusp point of Example 7.2.8, `|f|_C = e^{-ord_t f(t², t³) / 2}` on `k[x, y]`: the pull back of the seminorm `g ↦ e^{-ord_t g / 2}` of `k[t]` along the arc `f ↦ f(t², t³)`. -/
noncomputable def cuspSeminorm : MulRingSeminorm (MvPolynomial (Fin 2) k) :=
  comapSeminorm (arcGauss k) (arc k)

theorem cuspSeminorm_apply (f : MvPolynomial (Fin 2) k) : cuspSeminorm k f = arcGauss k (arc k f) :=
  rfl

/-- Example 7.2.8: `|f|_C = e^{-ord_t f(t², t³) / 2}` when `f(t², t³) ≠ 0`. -/
theorem cuspSeminorm_eq_exp_order {f : MvPolynomial (Fin 2) k} (hf : (arc k f).support.Nonempty) :
    cuspSeminorm k f = Real.exp (-((arc k f).support.inf' hf (· 0) : ℕ) / 2) :=
  arcGauss_eq_exp_order hf

/-- `|x|_C = e⁻¹`. -/
theorem cuspSeminorm_X_zero : cuspSeminorm k (X 0) = Real.exp (-1) := by
  rw [cuspSeminorm_apply, arc_X_zero, map_pow, arcGauss_X, exp_neg_half_pow]
  norm_num

/-- `|y|_C = e^{-3/2}`. -/
theorem cuspSeminorm_X_one : cuspSeminorm k (X 1) = Real.exp (-3 / 2) := by
  rw [cuspSeminorm_apply, arc_X_one, map_pow, arcGauss_X, exp_neg_half_pow]
  norm_num

theorem isNonarchimedean_cuspSeminorm : IsNonarchimedean (cuspSeminorm k) :=
  isNonarchimedean_comapSeminorm isNonarchimedean_arcGauss _

theorem cuspSeminorm_le_one (f : MvPolynomial (Fin 2) k) : cuspSeminorm k f ≤ 1 :=
  arcGauss_le_one _

/-- The cusp point has a nonzero kernel: `|y² - x³|_C = 0`. -/
theorem cuspSeminorm_cusp : cuspSeminorm k (X 1 ^ 2 - X 0 ^ 3) = 0 := by
  rw [cuspSeminorm_apply, arc_cusp, map_zero]

/-- `|x³|_C = |y²|_C = e⁻³`, so `x₃ = x³ / y²` has `|x₃|_C = 1` on the third blowup. -/
theorem cuspSeminorm_X_zero_pow_three :
    cuspSeminorm k (X 0 ^ 3) = cuspSeminorm k (X 1 ^ 2) := by
  rw [map_pow, map_pow, cuspSeminorm_X_zero, cuspSeminorm_X_one, ← Real.exp_nat_mul,
    ← Real.exp_nat_mul]
  norm_num

/-! ### The monomial point `|·|_{1,3/2}` -/

/-- The radii `(e⁻¹, e^{-3/2})` of the monomial point `|·|_{1,3/2}` in `(x, y)`. -/
noncomputable def radii : Fin 2 → ℝ :=
  ![Real.exp (-1), Real.exp (-3 / 2)]

theorem radii_pos (i : Fin 2) : 0 < radii i := by
  fin_cases i <;> simp [radii, Real.exp_pos]

theorem radii_zero : radii 0 = Real.exp (-1) :=
  rfl

theorem radii_one : radii 1 = Real.exp (-3 / 2) :=
  rfl

/-- Proposition 7.2.5: the cusp point is at most the monomial point `|·|_{1,3/2}`, since `|x|_C = e⁻¹` and `|y|_C = e^{-3/2}`. -/
theorem cuspSeminorm_le (f : MvPolynomial (Fin 2) k) :
    cuspSeminorm k f ≤ planeGauss k radii radii_pos f :=
  apply_le_planeGauss radii radii_pos _ isNonarchimedean_cuspSeminorm cuspSeminorm_le_one
    (by rw [cuspSeminorm_X_zero, radii_zero]) (by rw [cuspSeminorm_X_one, radii_one]) f

/-- `|y²|_{1,3/2} = e⁻³`. -/
theorem planeGauss_X_one_sq : planeGauss k radii radii_pos (X 1 ^ 2) = Real.exp (-3) := by
  rw [map_pow, planeGauss_X, radii_one, ← Real.exp_nat_mul]
  norm_num

/-- `|x³|_{1,3/2} = e⁻³`. -/
theorem planeGauss_X_zero_pow_three : planeGauss k radii radii_pos (X 0 ^ 3) = Real.exp (-3) := by
  rw [map_pow, planeGauss_X, radii_zero, ← Real.exp_nat_mul]
  norm_num

/-- `|y² - x³|_{1,3/2} = e⁻³`. -/
theorem planeGauss_cusp : planeGauss k radii radii_pos (X 1 ^ 2 - X 0 ^ 3) = Real.exp (-3) := by
  classical
  refine le_antisymm ?_ ?_
  · rw [sub_eq_add_neg]
    refine (isNonarchimedean_planeGauss radii radii_pos _ _).trans ?_
    rw [map_neg_eq_map, planeGauss_X_one_sq, planeGauss_X_zero_pow_three, max_self]
  · have ht : Finsupp.single (1 : Fin 2) 2 ∈
        (X 1 ^ 2 - X 0 ^ 3 : MvPolynomial (Fin 2) k).support := by
      rw [mem_support_iff, coeff_sub, coeff_X_pow, coeff_X_pow, ite_eq_left rfl,
        ite_eq_right (fun h => by simpa using Finsupp.single_eq_single_iff _ _ _ _ |>.mp h)]
      norm_num
    have h := le_planeGauss radii radii_pos ht
    rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide), pow_zero, one_mul,
      radii_one, ← Real.exp_nat_mul] at h
    norm_num at h
    exact h

/-- `|y² - x³|_{1,3/2} = |y²|_{1,3/2}`, so `1 - x₃ = (y² - x³) / y²` has `|1 - x₃| = 1` at the divisorial point of the third blowup. -/
theorem planeGauss_cusp_eq :
    planeGauss k radii radii_pos (X 1 ^ 2 - X 0 ^ 3) = planeGauss k radii radii_pos (X 1 ^ 2) := by
  rw [planeGauss_cusp, planeGauss_X_one_sq]

/-- Example 7.6.7(2): the inequality `|·|_C ≤ |·|_{1,3/2}` is strict at `y² - x³`, where the left side is `0` and the right side is `e⁻³`. -/
theorem cuspSeminorm_cusp_lt :
    cuspSeminorm k (X 1 ^ 2 - X 0 ^ 3) < planeGauss k radii radii_pos (X 1 ^ 2 - X 0 ^ 3) := by
  rw [cuspSeminorm_cusp, planeGauss_cusp]
  exact Real.exp_pos _

/-- The cusp point is not the monomial point `|·|_{1,3/2}`. -/
theorem cuspSeminorm_ne : cuspSeminorm k ≠ planeGauss k radii radii_pos := fun h =>
  (cuspSeminorm_cusp_lt (k := k)).ne (by rw [h])

end Singularity.CuspPoint
