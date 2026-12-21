/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.RingTheory.Valuation.ExtendToLocalization
import Singularity.Monomialization.Induction.GaussNorm

/-!
# The Gauss valuation of a radius

Let `K` be a field with a valuation `v` to `ℝ≥0` and let `r ≥ 0`. The Gauss norm
`‖P‖_r = max_j |P_j| r^j` of `Singularity.Monomialization.gaussNorm` is multiplicative and
ultrametric, so it is a valuation on `K[X]`. For `r > 0` it vanishes only at `0`, and it extends
to the field of rational functions `K(X)`. This is the valuation of the point of radius `r`
around `0` on the line over `K`.

A ring map `j : K →+* L` that keeps the valuations keeps Gauss norms: `‖P^j‖_r = ‖P‖_r`.

## Main definitions

* `Singularity.Monomialization.gaussNormValuation v r`: the Gauss norm as a valuation on `K[X]`.
* `Singularity.Monomialization.ratGaussValuation v r hr`: its extension to `RatFunc K`.

## Main results

* `Singularity.Monomialization.ratGaussValuation_algebraMap`: on polynomials the extension is
  the Gauss norm.
* `Singularity.Monomialization.gaussNorm_map_isometric`: maps that keep the valuations keep
  Gauss norms.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open Polynomial NNReal

namespace Singularity.Monomialization

variable {K : Type*} [Field K] (v : Valuation K ℝ≥0) (r : ℝ≥0)

/-- **The Gauss valuation.** The Gauss norm `‖P‖_r` as a valuation on `K[X]`. At `r = 0` it is
the value of the constant coefficient. -/
noncomputable def gaussNormValuation : Valuation K[X] ℝ≥0 where
  toFun := gaussNorm v r
  map_zero' := by simp [gaussNorm]
  map_one' := by
    show gaussNorm v r 1 = 1
    rw [← C_1, gaussNorm_C, map_one]
  map_mul' P Q := by
    show gaussNorm v r (P * Q) = gaussNorm v r P * gaussNorm v r Q
    rcases (zero_le : 0 ≤ r).eq_or_lt with h0 | hr
    · subst h0
      have hc : ∀ F : K[X], gaussNorm v 0 F = v (F.coeff 0) := fun F =>
        gaussNorm_eq_of (a := 0) (fun j => by cases j <;> simp) (by simp)
      simp only [hc, mul_coeff_zero, map_mul]
    · by_cases hP : P = 0
      · simp [hP, gaussNorm]
      by_cases hQ : Q = 0
      · simp [hQ, gaussNorm]
      exact gaussNorm_mul hr hP hQ
  map_add_le_max' P Q := gaussNorm_le fun j => by
    rw [coeff_add]
    calc v (P.coeff j + Q.coeff j) * r ^ j ≤ max (v (P.coeff j)) (v (Q.coeff j)) * r ^ j :=
          mul_le_mul' (v.map_add _ _) le_rfl
      _ = max (v (P.coeff j) * r ^ j) (v (Q.coeff j) * r ^ j) :=
          max_mul_of_nonneg _ _ zero_le
      _ ≤ max (gaussNorm v r P) (gaussNorm v r Q) :=
          max_le_max (le_gaussNorm P j) (le_gaussNorm Q j)

@[simp]
theorem gaussNormValuation_apply (P : K[X]) : gaussNormValuation v r P = gaussNorm v r P :=
  rfl

/-- For `r > 0` the Gauss valuation vanishes only at `0`, so it extends to fractions. -/
theorem nonZeroDivisors_le_primeCompl_gaussNormValuation (hr : 0 < r) :
    nonZeroDivisors K[X] ≤ (gaussNormValuation v r).supp.primeCompl := fun _ hP hP0 =>
  (gaussNorm_pos hr (nonZeroDivisors.ne_zero hP)).ne' ((Valuation.mem_supp_iff _ _).1 hP0)

/-- **The Gauss valuation on rational functions.** For `r > 0`, the Gauss valuation of radius `r`
extended from `K[X]` to `K(X)`. -/
noncomputable def ratGaussValuation (hr : 0 < r) : Valuation (RatFunc K) ℝ≥0 :=
  (gaussNormValuation v r).extendToLocalization
    (nonZeroDivisors_le_primeCompl_gaussNormValuation v r hr) (RatFunc K)

/-- On polynomials the Gauss valuation of `K(X)` is the Gauss norm. -/
@[simp]
theorem ratGaussValuation_algebraMap (hr : 0 < r) (P : K[X]) :
    ratGaussValuation v r hr (algebraMap K[X] (RatFunc K) P) = gaussNorm v r P :=
  Valuation.extendToLocalization_apply_map_apply _ _ _ P

variable {v r}

/-- **Isometric maps keep Gauss norms.** If `j : K →+* L` keeps the valuations, then
`‖P^j‖_r = ‖P‖_r`. -/
theorem gaussNorm_map_isometric {L : Type*} [Field L] {vL : Valuation L ℝ≥0} (j : K →+* L)
    (hj : ∀ x, vL (j x) = v x) (P : K[X]) : gaussNorm vL r (P.map j) = gaussNorm v r P :=
  le_antisymm (gaussNorm_le fun n => by rw [coeff_map, hj]; exact le_gaussNorm P n)
    (gaussNorm_le fun n => by rw [← hj (P.coeff n), ← coeff_map]; exact le_gaussNorm _ n)

end Singularity.Monomialization
