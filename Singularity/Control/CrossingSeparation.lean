/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Control.CrossingFibre

/-!
# Separating a point of the link of the coordinate cross from the skeleton

Example 7.3.9 of Volume 10 of the handbook, part "Separation", works on the link of the coordinate cross E6, the pair `(𝔸²_k, x y)`. Let `w'` be the monomial point in the regular system of parameters `(x, y - x)` at the origin with weights `(1/2, 1)`: the value of a polynomial `f` is the Gauss norm of `f(x, x + z)` with `|x| = e^{-1/2}` and `|z| = e^{-1}` (`separationPoint`). Then `|x|_{w'} = |y|_{w'} = e^{-1/2}`, so `w'` is a point of the link, and every monomial `x^i y^j` has the same value at `w'` as at the skeleton point `w_{1/2}`. The ideal `J = (y - x) + (x, y)²` tells them apart: `|J|_{w_{1/2}} = e^{-1/2}` and `|J|_{w'} = e^{-1}`.

## Main definitions

* `Singularity.diagShear`: the substitution `f(x, y) ↦ f(x, x + z)` of `k[x, y]`, with `z` the second variable.
* `Singularity.separationPoint`: the point `w'` of the link of `(𝔸², x y)`.
* `Singularity.separationIdeal`: the ideal sheaf `J = (y - x) + (x, y)²` on `𝔸²_k`.

## Main results

* `Singularity.planeValue_separationPoint_X_mul_X_pow`, `Singularity.planeValue_segmentPoint_half_X_mul_X_pow`: `|x^i y^j|_{w'} = e^{-(i + j)/2} = |x^i y^j|_{w_{1/2}}`.
* `Singularity.segmentParam_separationPoint`, `Singularity.separationPoint_centre_eq_originPoint`: `a(w') = 1/2`, and the centre of `w'` is the origin.
* `Singularity.idealNorm_separationIdeal_segmentPoint`, `Singularity.idealNorm_separationIdeal_separationPoint`: `|J|_{w_{1/2}} = e^{-1/2}` and `|J|_{w'} = e^{-1}`.
* `Singularity.separationPoint_ne_segmentPoint`: `w' ≠ w_{1/2}`.
* `Singularity.separationPoint_mem_fibreBranchSet`: `w'` lies on the branch `B_1` of the fibre over `w_{1/2}` (Example 7.5.6(6)).

## Choices

The book adds that on the blowup of the origin, `w_{1/2}` is centred at the generic point of the exceptional line and `w'` at the closed point `y₁ = 1` of the chart `y = x y₁`. This file proves the inequalities behind it, `|y - x|_{w'} < |x|_{w'}` and `|y - x|_{w_{1/2}} = |x|_{w_{1/2}}` (`planeValue_separationPoint_sub_lt`, `planeValue_segmentPoint_half_sub`), that is `|y₁ - 1| < 1` at `w'` and `|y₁ - 1| = 1` at `w_{1/2}`, and does not build the blowup.
-/

open AlgebraicGeometry CategoryTheory MvPolynomial

universe u

namespace Singularity

variable (k : Type u) [Field k]

/-- The substitution `f(x, y) ↦ f(x, x + z)` of `k[x, y]`, with `z` the second variable: the coordinates `(x, z) = (x, y - x)`. -/
noncomputable def diagShear : MvPolynomial (Fin 2) k →+* MvPolynomial (Fin 2) k :=
  (aeval ![X 0, X 0 + X 1]).toRingHom

/-- The radii `(e^{-1/2}, e^{-1})` of `w'` for `|x|` and `|z| = |y - x|`. -/
noncomputable def separationRadii : Fin 2 → ℝ :=
  ![Real.exp (-(1 / 2)), Real.exp (-1)]

theorem separationRadii_pos (l : Fin 2) : 0 < separationRadii l := by
  fin_cases l <;> simp [separationRadii, Real.exp_pos]

theorem separationRadii_le_one (l : Fin 2) : separationRadii l ≤ 1 := by
  fin_cases l <;> simp [separationRadii]

/-- The seminorm `f ↦ |f(x, x + z)|` of `w'`, with the Gauss norm in `(x, z)` with radii `(e^{-1/2}, e^{-1})`. -/
noncomputable def separationSeminorm : MulRingSeminorm (MvPolynomial (Fin 2) k) :=
  comapSeminorm (planeGauss k separationRadii separationRadii_pos) (diagShear k)

variable {k}

theorem diagShear_X_zero : diagShear k (X 0) = X 0 := by
  simp [diagShear]

theorem diagShear_X_one : diagShear k (X 1) = X 0 + X 1 := by
  simp [diagShear]

theorem diagShear_X_one_sub_X_zero : diagShear k (X 1 - X 0) = X 1 := by
  rw [map_sub, diagShear_X_zero, diagShear_X_one, add_sub_cancel_left]

theorem separationSeminorm_apply (f : MvPolynomial (Fin 2) k) :
    separationSeminorm k f = planeGauss k separationRadii separationRadii_pos (diagShear k f) :=
  rfl

theorem separationSeminorm_le_one (f : MvPolynomial (Fin 2) k) : separationSeminorm k f ≤ 1 :=
  planeGauss_le_one _ separationRadii_pos separationRadii_le_one _

theorem separationSeminorm_X_zero : separationSeminorm k (X 0) = Real.exp (-(1 / 2)) := by
  rw [separationSeminorm_apply, diagShear_X_zero, planeGauss_X]
  simp [separationRadii]

/-- `|y - x|_{w'} = e⁻¹`. -/
theorem separationSeminorm_sub : separationSeminorm k (X 1 - X 0) = Real.exp (-1) := by
  rw [separationSeminorm_apply, diagShear_X_one_sub_X_zero, planeGauss_X]
  simp [separationRadii]

/-- `|y|_{w'} = |x + (y - x)|_{w'} = e^{-1/2}` by the strict ultrametric equality. -/
theorem separationSeminorm_X_one : separationSeminorm k (X 1) = Real.exp (-(1 / 2)) := by
  have hlt : Real.exp (-1) < Real.exp (-(1 / 2)) := Real.exp_lt_exp.mpr (by norm_num)
  rw [separationSeminorm_apply, diagShear_X_one]
  refine le_antisymm ?_ ?_
  · refine (isNonarchimedean_planeGauss _ _ _ _).trans (max_le ?_ ?_)
    · rw [planeGauss_X]
      simp [separationRadii]
    · rw [planeGauss_X]
      simpa [separationRadii] using hlt.le
  · have hne : (Finsupp.single (1 : Fin 2) 1 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 1 := by
      rw [Ne, Finsupp.single_left_inj one_ne_zero]
      decide
    have hmem : Finsupp.single 0 1 ∈ (X 0 + X 1 : MvPolynomial (Fin 2) k).support := by
      rw [mem_support_iff]
      simp [coeff_X, hne]
    have h := le_planeGauss separationRadii separationRadii_pos hmem
    simpa [separationRadii] using h

theorem separationSeminorm_X_mul_X : separationSeminorm k (X 0 * X 1) = Real.exp (-1) := by
  rw [map_mul, separationSeminorm_X_zero, separationSeminorm_X_one, ← Real.exp_add]
  norm_num

variable (k) in
/-- Example 7.3.9 of Volume 10 of the handbook: the point `w'` of the link of `(𝔸², x y)`, the monomial point in the parameters `(x, y - x)` at the origin with weights `(1/2, 1)`. -/
noncomputable def separationPoint : LinkPoint (Spec (.of (MvPolynomial (Fin 2) k))) (crossingIdeal k) :=
  planeSeminormPoint k (separationSeminorm k) separationSeminorm_le_one separationSeminorm_X_mul_X

theorem planeValue_separationPoint (q : MvPolynomial (Fin 2) k) :
    planeValue (separationPoint k) q = separationSeminorm k q :=
  planeValue_planeSeminormPoint _ _ _ q

/-- At a point of the link with `|x| = |y| = e^{-1/2}`, `|x^i y^j| = e^{-(i + j)/2}`. -/
theorem planeValue_X_mul_X_pow_of_eq
    {w : LinkPoint (Spec (.of (MvPolynomial (Fin 2) k))) (crossingIdeal k)}
    (hx : planeValue w (X 0) = Real.exp (-(1 / 2))) (hy : planeValue w (X 1) = Real.exp (-(1 / 2)))
    (i j : ℕ) : planeValue w (X 0 ^ i * X 1 ^ j) = Real.exp (-((i + j : ℝ) / 2)) := by
  rw [← planeValueSeminorm_apply, map_mul, map_pow, map_pow, planeValueSeminorm_apply,
    planeValueSeminorm_apply, hx, hy, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
  congr 1
  ring

theorem planeValue_separationPoint_X_zero :
    planeValue (separationPoint k) (X 0) = Real.exp (-(1 / 2)) := by
  rw [planeValue_separationPoint, separationSeminorm_X_zero]

theorem planeValue_separationPoint_X_one :
    planeValue (separationPoint k) (X 1) = Real.exp (-(1 / 2)) := by
  rw [planeValue_separationPoint, separationSeminorm_X_one]

theorem segmentClamp_one_half : segmentClamp (1 / 2) = 1 / 2 :=
  segmentClamp_of_mem (by norm_num) (by norm_num)

theorem planeValue_segmentPoint_half_X_zero :
    planeValue (segmentPoint k (1 / 2)) (X 0) = Real.exp (-(1 / 2)) := by
  rw [planeValue_segmentPoint, segmentClamp_one_half, segmentSeminorm_X_zero]

theorem planeValue_segmentPoint_half_X_one :
    planeValue (segmentPoint k (1 / 2)) (X 1) = Real.exp (-(1 / 2)) := by
  rw [planeValue_segmentPoint, segmentClamp_one_half, segmentSeminorm_X_one]
  norm_num

/-- Example 7.3.9 of Volume 10 of the handbook: `|x^i y^j|_{w'} = e^{-(i + j)/2}`. -/
theorem planeValue_separationPoint_X_mul_X_pow (i j : ℕ) :
    planeValue (separationPoint k) (X 0 ^ i * X 1 ^ j) = Real.exp (-((i + j : ℝ) / 2)) :=
  planeValue_X_mul_X_pow_of_eq planeValue_separationPoint_X_zero planeValue_separationPoint_X_one i j

/-- Example 7.3.9 of Volume 10 of the handbook: `|x^i y^j|_{w_{1/2}} = e^{-(i + j)/2}`, so `w'` and `w_{1/2}` agree on every monomial. -/
theorem planeValue_segmentPoint_half_X_mul_X_pow (i j : ℕ) :
    planeValue (segmentPoint k (1 / 2)) (X 0 ^ i * X 1 ^ j) = Real.exp (-((i + j : ℝ) / 2)) :=
  planeValue_X_mul_X_pow_of_eq planeValue_segmentPoint_half_X_zero
    planeValue_segmentPoint_half_X_one i j

/-- `|y - x|_{w'} = e⁻¹`. -/
theorem planeValue_separationPoint_sub :
    planeValue (separationPoint k) (X 1 - X 0) = Real.exp (-1) := by
  rw [planeValue_separationPoint, separationSeminorm_sub]

/-- `|y - x|_{w_{1/2}} = e^{-1/2}`, since both monomials of `y - x` have weight `1/2`. -/
theorem planeValue_segmentPoint_half_sub :
    planeValue (segmentPoint k (1 / 2)) (X 1 - X 0) = Real.exp (-(1 / 2)) := by
  have hne : (Finsupp.single (1 : Fin 2) 1 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 1 := by
    rw [Ne, Finsupp.single_left_inj one_ne_zero]
    decide
  refine le_antisymm ?_ ?_
  · rw [← planeValueSeminorm_apply, sub_eq_add_neg]
    refine (isNonarchimedean_planeValueSeminorm _ _ _).trans (max_le ?_ ?_)
    · rw [planeValueSeminorm_apply, planeValue_segmentPoint_half_X_one]
    · rw [map_neg_eq_map, planeValueSeminorm_apply, planeValue_segmentPoint_half_X_zero]
  · have hmem : Finsupp.single 0 1 ∈ (X 1 - X 0 : MvPolynomial (Fin 2) k).support := by
      rw [mem_support_iff]
      simp [coeff_X, hne]
    have h := exp_segmentWeight_le (1 / 2) hmem
    rw [planeValue_segmentPoint, segmentClamp_one_half]
    refine le_trans (le_of_eq ?_) h
    congr 1
    simp [segmentWeight]

/-- Example 7.3.9 of Volume 10 of the handbook: `|y - x|_{w'} < |x|_{w'}`, that is `|y₁ - 1| < 1` in the chart `y = x y₁` of the blowup of the origin, so the centre of `w'` there is the closed point `y₁ = 1`. -/
theorem planeValue_separationPoint_sub_lt :
    planeValue (separationPoint k) (X 1 - X 0) < planeValue (separationPoint k) (X 0) := by
  rw [planeValue_separationPoint_sub, planeValue_separationPoint_X_zero]
  exact Real.exp_lt_exp.mpr (by norm_num)

/-- `a(w') = 1/2`. -/
theorem segmentParam_separationPoint : segmentParam (separationPoint k) = 1 / 2 :=
  (segmentParam_eq_iff _ _).mpr planeValue_separationPoint_X_zero

/-- Example 7.3.9 of Volume 10 of the handbook: the centre of `w'` is the origin. -/
theorem separationPoint_centre_eq_originPoint :
    (separationPoint k).toBethPoint.centre = originPoint k := by
  rw [centre_eq_originPoint_iff_segmentParam, segmentParam_separationPoint]
  constructor <;> norm_num

/-- Example 7.5.6(6) of Volume 10 of the handbook: `w'` lies on the branch `B_1` of the fibre over `w_{1/2}`, since `|y - x|_{w'} = e⁻¹ < e^{-1/2}`. -/
theorem separationPoint_mem_fibreBranchSet : separationPoint k ∈ fibreBranchSet 1 1 (1 : k) := by
  refine ⟨?_, ?_⟩
  · rw [planeValue_separationPoint_X_zero, fibreParam]
    norm_num
  · rw [pow_one, pow_one, map_one, one_mul, planeValue_separationPoint_sub]
    exact Real.exp_lt_exp.mpr (by norm_num)

variable (k) in
/-- Example 7.3.9 of Volume 10 of the handbook: the ideal sheaf `J = (y - x) + (x, y)²` on `𝔸²_k`. -/
noncomputable def separationIdeal : (Spec (.of (MvPolynomial (Fin 2) k))).IdealSheafData :=
  Scheme.IdealSheafData.ofIdealTop (Ideal.span {planeSection k (X 1 - X 0)}) ⊔
    Scheme.IdealSheafData.ofIdealTop (Ideal.span {planeSection k (X 0), planeSection k (X 1)}) ^ 2

/-- `|J|_w = max(|y - x|_w, max(|x|_w, |y|_w)²)` at every point `w` of the link. -/
theorem idealNorm_separationIdeal
    (w : LinkPoint (Spec (.of (MvPolynomial (Fin 2) k))) (crossingIdeal k)) :
    w.toBethPoint.idealNorm (separationIdeal k) =
      max (planeValue w (X 1 - X 0)) (max (planeValue w (X 0)) (planeValue w (X 1)) ^ 2) := by
  rw [separationIdeal, BethPoint.idealNorm_sup, BethPoint.idealNorm_pow,
    idealNorm_ofIdealTop_span_singleton, idealNorm_ofIdealTop_span_pair]
  rfl

theorem exp_neg_one_half_sq : Real.exp (-(1 / 2)) ^ 2 = Real.exp (-1) := by
  rw [← Real.exp_nat_mul]
  norm_num

/-- Example 7.3.9 of Volume 10 of the handbook: `|J|_{w_{1/2}} = max(e^{-1/2}, e^{-1}) = e^{-1/2}`. -/
theorem idealNorm_separationIdeal_segmentPoint :
    (segmentPoint k (1 / 2)).toBethPoint.idealNorm (separationIdeal k) = Real.exp (-(1 / 2)) := by
  rw [idealNorm_separationIdeal, planeValue_segmentPoint_half_sub,
    planeValue_segmentPoint_half_X_zero, planeValue_segmentPoint_half_X_one, max_self,
    exp_neg_one_half_sq]
  exact max_eq_left (Real.exp_le_exp.mpr (by norm_num))

/-- Example 7.3.9 of Volume 10 of the handbook: `|J|_{w'} = max(e⁻¹, e⁻¹) = e⁻¹`. -/
theorem idealNorm_separationIdeal_separationPoint :
    (separationPoint k).toBethPoint.idealNorm (separationIdeal k) = Real.exp (-1) := by
  rw [idealNorm_separationIdeal, planeValue_separationPoint_sub, planeValue_separationPoint_X_zero,
    planeValue_separationPoint_X_one, max_self, exp_neg_one_half_sq, max_self]

/-- Example 7.3.9 of Volume 10 of the handbook: `w'` and `w_{1/2}` agree on every monomial, and are separated by the ideal `J = (y - x) + (x, y)²`, so they are different points of the link. -/
theorem separationPoint_ne_segmentPoint : separationPoint k ≠ segmentPoint k (1 / 2) := by
  intro h
  have h1 := idealNorm_separationIdeal_separationPoint (k := k)
  rw [h, idealNorm_separationIdeal_segmentPoint, Real.exp_eq_exp] at h1
  norm_num at h1

end Singularity
