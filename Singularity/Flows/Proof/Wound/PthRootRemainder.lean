/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Wound.PthRootChart

/-!
# The remainder of the `p`-th root series

This file is part of item R-W of the plan for Statement F (issue #1434). Let `P` be a perfect field
of characteristic `p` with a valuation `w : P → ℝ≥0`, let `f` be a power series over `P`, and let
`h` be the series of `p`-th roots of the coefficients of `f` at the exponents divisible by `p`
(`Singularity.LineFlows.pthRootSeries`). Let `a` be the linear coefficient of `f` at `X_i`. The
remainder is `R = a⁻¹ (f - h^p)`, so that `f = a R + h^p` when `a ≠ 0`.

The coefficients of `R` vanish at the exponents divisible by `p` and are `a⁻¹` times those of `f`
at the other exponents. So `R` has no constant term and linear coefficient `1` at `X_i`, the
monomials of `R - X_i` that contain `X_i` have degree at least `2`, and if `|a|` bounds the
coefficients of the partial derivatives of `f`, then the coefficients of `R` and of `R - X_i` have
norm at most `1`. The proof of `Singularity.LineFlows.exists_pthRootChart` builds `R` inline; this
file names it for the coordinate changes that use it.

## Main results

* `Singularity.LineFlows.pthRootRemainder`: the remainder `R`.
* `Singularity.LineFlows.eq_C_mul_pthRootRemainder_add`: `f = a R + h^p`.
* `Singularity.LineFlows.two_le_degree_of_coeff_pthRootRemainder_sub_X`: the monomials of
  `R - X_i` containing `X_i` have degree at least `2`.
* `Singularity.LineFlows.valuation_coeff_pthRootRemainder_sub_X_le_one`: the coefficients of
  `R - X_i` have norm at most `1`.
* `Singularity.LineFlows.valuation_coeff_pthRootSeries_le`: the coefficients of `h` have norm at
  most `max 1 B` if those of `f` have norm at most `B`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal

namespace Singularity.LineFlows

open Polydisc

variable {P σ : Type*} [Field P] (p : ℕ) [hp : Fact p.Prime] [CharP P p] [PerfectRing P p]

/-- The remainder `a⁻¹ (f - h^p)`, where `h` is the `p`-th root series of `f` and `a` is the
linear coefficient of `f` at `X_i`. -/
noncomputable def pthRootRemainder (i : σ) (f : MvPowerSeries σ P) : MvPowerSeries σ P :=
  C (coeff (Finsupp.single i 1) f)⁻¹ * (f - pthRootSeries p f ^ p)

variable {p} {i : σ} {f : MvPowerSeries σ P}

/-- If the linear coefficient `a` of `f` at `X_i` is nonzero, then `f = a R + h^p`. -/
theorem eq_C_mul_pthRootRemainder_add (ha : coeff (Finsupp.single i 1) f ≠ 0) :
    f = C (coeff (Finsupp.single i 1) f) * pthRootRemainder p i f + pthRootSeries p f ^ p := by
  unfold pthRootRemainder
  rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ ha, map_one, one_mul, sub_add_cancel]

/-- The remainder vanishes at the exponents all of whose entries are divisible by `p`. -/
theorem coeff_pthRootRemainder_of_forall_dvd {J : σ →₀ ℕ} (hJ : ∀ m, p ∣ J m) :
    coeff J (pthRootRemainder p i f) = 0 := by
  obtain ⟨I, rfl⟩ := exists_eq_smul_of_forall_dvd hJ
  rw [pthRootRemainder, coeff_C_mul, map_sub, coeff_pthRootSeries_pow_smul, sub_self, mul_zero]

/-- At an exponent with an entry prime to `p`, the remainder is `a⁻¹` times `f`. -/
theorem coeff_pthRootRemainder_of_not_dvd {J : σ →₀ ℕ} {m : σ} (hm : ¬ p ∣ J m) :
    coeff J (pthRootRemainder p i f) = (coeff (Finsupp.single i 1) f)⁻¹ * coeff J f := by
  rw [pthRootRemainder, coeff_C_mul, map_sub, coeff_pthRootSeries_pow_of_not_dvd f hm, sub_zero]

/-- The remainder has no constant term. -/
theorem constantCoeff_pthRootRemainder : constantCoeff (pthRootRemainder p i f) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  exact coeff_pthRootRemainder_of_forall_dvd fun m => by simp

/-- If `a ≠ 0`, the linear coefficient of the remainder at `X_i` is `1`. -/
theorem coeff_single_pthRootRemainder (ha : coeff (Finsupp.single i 1) f ≠ 0) :
    coeff (Finsupp.single i 1) (pthRootRemainder p i f) = 1 := by
  have h1 : ¬ p ∣ (Finsupp.single i 1 : σ →₀ ℕ) i := by simpa using hp.out.not_dvd_one
  rw [coeff_pthRootRemainder_of_not_dvd h1, inv_mul_cancel₀ ha]

/-- If `a ≠ 0`, a monomial of `R - X_i` that contains `X_i` has degree at least `2`. -/
theorem two_le_degree_of_coeff_pthRootRemainder_sub_X (ha : coeff (Finsupp.single i 1) f ≠ 0)
    {d : σ →₀ ℕ} (hd : coeff d (pthRootRemainder p i f - X i) ≠ 0) (hdi : d i ≠ 0) :
    2 ≤ d.degree := by
  classical
  by_contra hlt
  have hd0 : d.degree ≠ 0 := fun h0 => by
    rw [(Finsupp.degree_eq_zero_iff d).1 h0] at hdi
    simp at hdi
  obtain ⟨j, rfl⟩ := exists_eq_single_of_degree_eq_one (u := d) (by omega)
  obtain rfl : j = i := by
    by_contra hji
    simp [hji] at hdi
  simp [coeff_single_pthRootRemainder ha, coeff_X] at hd

variable (w : Valuation P ℝ≥0)

/-- If `a ≠ 0` and `|a|` bounds the coefficients of the partial derivatives of `f`, then the
coefficients of the remainder have norm at most `1`. -/
theorem valuation_coeff_pthRootRemainder_le_one (ha : coeff (Finsupp.single i 1) f ≠ 0)
    (hd : ∀ m u, w (coeff u (pderiv m f)) ≤ w (coeff (Finsupp.single i 1) f)) (J : σ →₀ ℕ) :
    w (coeff J (pthRootRemainder p i f)) ≤ 1 := by
  have hwa : w (coeff (Finsupp.single i 1) f) ≠ 0 := (Valuation.ne_zero_iff w).2 ha
  rw [pthRootRemainder, coeff_C_mul, map_mul, map_inv₀, inv_mul_le_iff₀ (pos_iff_ne_zero.2 hwa),
    mul_one]
  exact valuation_coeff_sub_pthRootSeries_pow_le w hd J

/-- Under the same hypotheses, the coefficients of `R - X_i` have norm at most `1`. -/
theorem valuation_coeff_pthRootRemainder_sub_X_le_one (ha : coeff (Finsupp.single i 1) f ≠ 0)
    (hd : ∀ m u, w (coeff u (pderiv m f)) ≤ w (coeff (Finsupp.single i 1) f)) (J : σ →₀ ℕ) :
    w (coeff J (pthRootRemainder p i f - X i)) ≤ 1 := by
  classical
  rw [map_sub]
  exact w.map_sub_le (valuation_coeff_pthRootRemainder_le_one w ha hd J)
    (valuation_coeff_X_le_one w i J)

/-- If the coefficients of `f` have norm at most `B`, those of its `p`-th root series have norm
at most `max 1 B`. -/
theorem valuation_coeff_pthRootSeries_le {B : ℝ≥0} (hB : ∀ u, w (coeff u f) ≤ B) (u : σ →₀ ℕ) :
    w (coeff u (pthRootSeries p f)) ≤ max 1 B := by
  rcases le_or_gt (w (coeff u (pthRootSeries p f))) 1 with h | h
  · exact h.trans (le_max_left _ _)
  calc w (coeff u (pthRootSeries p f)) ≤ w (coeff u (pthRootSeries p f)) ^ p :=
        le_self_pow₀ h.le hp.out.ne_zero
    _ = w (coeff (p • u) f) := by rw [← map_pow, coeff_pthRootSeries, frobeniusEquiv_symm_pow_p]
    _ ≤ max 1 B := (hB _).trans (le_max_right _ _)

end Singularity.LineFlows
