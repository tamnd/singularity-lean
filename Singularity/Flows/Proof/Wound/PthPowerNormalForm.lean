/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Polydisc.IntegralInverse
import Singularity.Flows.Proof.Wound.PthRootRemainder

/-!
# The `p`-th power normal form of a series

This file is part of item R-W of the plan for Statement F (issue #1434). Let `f` be a series
over a perfect field `P` of characteristic `p`, with coefficients of norm at most `B` and a nonzero
linear coefficient `a` at `X_i`, such that `|a|` bounds every coefficient of every partial
derivative of `f`. We find an integral coordinate change `c`, without constant terms, with an
integral inverse `d` and a linear part of determinant `1`, such that `f(c) = a X_i + G^p` for a
series `G` with coefficients of norm at most `max 1 B`.

## Main results

* `Singularity.Polydisc.det_linearCoeffMatrix_update_X`: replacing `X_i` by `R` in the
  coordinates gives a family whose linear part has determinant the linear coefficient of `R` at
  `X_i`.
* `Singularity.LineFlows.exists_subst_eq_C_mul_X_add_pow`: the normal form `f(c) = a X_i + G^p`.

## Proof

Write `f = a R + h^p`, where `h` is the `p`-th root series of `f` and `R` is the remainder of
`Proof/Wound/PthRootRemainder.lean`. The family `d` equal to `X` with `X_i` replaced by `R` is
integral, has no constant terms, and its linear part is the identity with row `i` replaced by the
linear part of `R`. That row is a combination of the rows of the identity, so the determinant is
the coefficient of `R` at `X_i`, which is `1`. The integral inverse `c` of `d`
(`Singularity.Polydisc.exists_integralInverse`) is then integral. Its linear part is inverse to
that of `d`, so it has determinant `1`. Substituting `c` gives `f(c) = a R(c) + h(c)^p`, with
`R(c) = X_i`, and `G = h(c)` keeps the bound of `h`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal

namespace Singularity.Polydisc

variable {A σ : Type*} [CommRing A] [Fintype σ] [DecidableEq σ]

/-- Replacing `X_i` by a series `R` in the coordinates gives a family whose linear part has
determinant the linear coefficient of `R` at `X_i`. -/
theorem det_linearCoeffMatrix_update_X (i : σ) (R : MvPowerSeries σ A) :
    (linearCoeffMatrix (Function.update (X : σ → MvPowerSeries σ A) i R)).det =
      coeff (Finsupp.single i 1) R := by
  have hM : linearCoeffMatrix (Function.update (X : σ → MvPowerSeries σ A) i R) =
      (1 : Matrix σ σ A).updateRow i
        (∑ k, coeff (Finsupp.single k 1) R • (1 : Matrix σ σ A) k) := by
    ext a b
    rcases eq_or_ne a i with rfl | ha
    · simp [linearCoeffMatrix, Finset.sum_apply, Matrix.one_apply]
    · rcases eq_or_ne a b with rfl | hab
      · simp [linearCoeffMatrix, Matrix.updateRow_ne ha, Function.update_of_ne ha, coeff_X]
      · have hba : Finsupp.single b 1 ≠ Finsupp.single a 1 := fun h =>
          hab ((Finsupp.single_left_inj one_ne_zero).1 h).symm
        simp [linearCoeffMatrix, Matrix.updateRow_ne ha, Function.update_of_ne ha, coeff_X, hba,
          Matrix.one_apply, hab]
  rw [hM, Matrix.det_updateRow_sum, Matrix.det_one, smul_eq_mul, mul_one]

end Singularity.Polydisc

namespace Singularity.LineFlows

open Polydisc

variable {P σ : Type*} [Field P] {p : ℕ} [Fact p.Prime] [CharP P p] [PerfectRing P p]
  (w : Valuation P ℝ≥0) [Fintype σ] [DecidableEq σ]

/-- **The `p`-th power normal form.** Let `f` be a series over a perfect field of characteristic
`p` with coefficients of norm at most `B` and a nonzero linear coefficient `a` at `X_i`, such that
`|a|` bounds every coefficient of every partial derivative of `f`. Then there are integral
families `c` and `d` without constant terms, inverse to each other under substitution, with the
linear part of `c` of determinant `1`, and a series `G` with coefficients of norm at most
`max 1 B`, such that `f(c) = a X_i + G^p`. -/
theorem exists_subst_eq_C_mul_X_add_pow {i : σ} {f : MvPowerSeries σ P}
    (ha : coeff (Finsupp.single i 1) f ≠ 0)
    (hd : ∀ m u, w (coeff u (pderiv m f)) ≤ w (coeff (Finsupp.single i 1) f))
    {B : ℝ≥0} (hB : ∀ u, w (coeff u f) ≤ B) :
    ∃ c d : σ → MvPowerSeries σ P,
      (∀ m, constantCoeff (c m) = 0) ∧ (∀ m u, w (coeff u (c m)) ≤ 1) ∧
      (∀ m, constantCoeff (d m) = 0) ∧ (∀ m u, w (coeff u (d m)) ≤ 1) ∧
      (∀ m, subst c (d m) = X m) ∧ (∀ m, subst d (c m) = X m) ∧
      (linearCoeffMatrix c).det = 1 ∧
      ∃ G : MvPowerSeries σ P, (∀ u, w (coeff u G) ≤ max 1 B) ∧
        subst c f = C (coeff (Finsupp.single i 1) f) * X i + G ^ p := by
  set d : σ → MvPowerSeries σ P :=
    Function.update (X : σ → MvPowerSeries σ P) i (pthRootRemainder p i f) with hd_def
  have hd0 : ∀ m, constantCoeff (d m) = 0 := fun m => by
    rcases eq_or_ne m i with rfl | hm
    · rw [hd_def, Function.update_self]
      exact constantCoeff_pthRootRemainder
    · rw [hd_def, Function.update_of_ne hm]
      exact constantCoeff_X m
  have hdb : ∀ m u, w (coeff u (d m)) ≤ 1 := fun m u => by
    rcases eq_or_ne m i with rfl | hm
    · rw [hd_def, Function.update_self]
      exact valuation_coeff_pthRootRemainder_le_one w ha hd u
    · rw [hd_def, Function.update_of_ne hm]
      exact valuation_coeff_X_le_one w m u
  have hdet : (linearCoeffMatrix d).det = 1 := by
    rw [hd_def, det_linearCoeffMatrix_update_X, coeff_single_pthRootRemainder ha]
  obtain ⟨c, hc0, hcd, hdc, hcb⟩ := exists_integralInverse (w := w) (f := d) hdb hd0
    (by rw [hdet]; exact one_ne_zero)
  have hcb' : ∀ m u, w (coeff u (c m)) ≤ 1 := fun m u => by
    have h := hcb m u
    rw [hdet, map_one, one_pow, mul_one] at h
    exact h
  -- the linear parts of `d` and `c` are inverse to each other
  have hlin : linearCoeffMatrix d * linearCoeffMatrix c = 1 := by
    ext a b
    have h := coeff_single_subst hc0 (d a) b
    rw [hcd a] at h
    rw [Matrix.mul_apply]
    simp only [linearCoeffMatrix, Matrix.of_apply]
    rw [← h, coeff_X, Matrix.one_apply]
    rcases eq_or_ne a b with rfl | hab
    · simp
    · simp [Finsupp.single_left_inj, hab, Ne.symm hab]
  have hdetc : (linearCoeffMatrix c).det = 1 := by
    have h := congrArg Matrix.det hlin
    rw [Matrix.det_mul, hdet, one_mul, Matrix.det_one] at h
    exact h
  have hR : subst c (pthRootRemainder p i f) = X i := by
    have h := hcd i
    rw [hd_def, Function.update_self] at h
    exact h
  have hs : HasSubst c := hasSubst_of_constantCoeff_zero hc0
  refine ⟨c, d, hc0, hcb', hd0, hdb, hcd, hdc, hdetc, subst c (pthRootSeries p f),
    coeff_subst_le w hc0 hcb' (valuation_coeff_pthRootSeries_le (p := p) w hB), ?_⟩
  conv_lhs => rw [eq_C_mul_pthRootRemainder_add (p := p) ha]
  rw [subst_add hs, subst_mul hs, subst_pow hs, subst_C, hR]

end Singularity.LineFlows
