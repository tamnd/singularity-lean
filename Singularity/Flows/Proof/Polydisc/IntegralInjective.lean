/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Level.DeckPointSup
import Singularity.Flows.Proof.Polydisc.IntegralInverse

/-!
# Local injectivity of integral families

Part of item F25 of the plan for Statement F (issue #1434), the second step of the inverse
function theorem for families of integral series. Let `f` be a family of series with integral
coefficients and constant terms `0` whose linear part `M` has a nonzero determinant `J`. Then `f`
is injective on the polydisc `|z_i| < |J|`.

Write `f = Mz + g(z)` with `g` of order at least `2`. For two points `z, z'` with coordinates at
most `ρ < |J|` and at distance at most `d`, the values of `g` are at distance at most `ρ d`, while
some coordinate of `M(z - z')` has absolute value at least `|J| d`, since `|M⁻¹_ab| |J| ≤ 1`. So
equal values force `d = 0`.

## Main results

* `Singularity.Polydisc.valuation_pointMonomial_sub_le_mul`: monomials of degree at least `2` at
  two points of the polydisc of radius `ρ ≤ 1` at distance at most `d` are at distance at most
  `ρ d`.
* `Singularity.Polydisc.valuation_mul_det_le_of_mulVec`: `|x_b| |det M| ≤ max_a |(Mx)_a|` for an
  integral matrix `M`.
* `Singularity.Polydisc.eq_of_hasValueAt_eq` and `Singularity.Polydisc.eq_of_valueAt_eq`: local
  injectivity.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal

namespace Singularity.Polydisc

variable {P σ : Type*} [Field P] {w : Valuation P ℝ≥0}

/-- Monomials of degree at least `2` at two points of the polydisc of radius `ρ ≤ 1` whose
coordinates are at distance at most `d` are at distance at most `ρ d`. -/
theorem valuation_pointMonomial_sub_le_mul [DecidableEq σ] {z z' : σ → P} {ρ d : ℝ≥0}
    (hρ : ρ ≤ 1) (hz : ∀ i, w (z i) ≤ ρ) (hz' : ∀ i, w (z' i) ≤ ρ)
    (hd : ∀ i, w (z i - z' i) ≤ d) {u : σ →₀ ℕ} (hu : 2 ≤ u.degree) :
    w (pointMonomial z u - pointMonomial z' u) ≤ ρ * d := by
  have hu0 : u ≠ 0 := by
    rintro rfl
    simp at hu
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 hu0
  obtain ⟨u', rfl⟩ : ∃ u', u = Finsupp.single i 1 + u' :=
    ⟨_, (add_tsub_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hi))).symm⟩
  rw [map_add, Finsupp.degree_single] at hu
  have hs : ∀ y : σ → P, pointMonomial y (Finsupp.single i 1) = y i := fun y => by
    simp only [pointMonomial, Finsupp.prod_single_index, pow_zero, pow_one]
  rw [pointMonomial_add, pointMonomial_add, hs, hs]
  have e : z i * pointMonomial z u' - z' i * pointMonomial z' u' =
      (z i - z' i) * pointMonomial z u' + z' i * (pointMonomial z u' - pointMonomial z' u') := by
    ring
  rw [e]
  refine w.map_add_le ?_ ?_
  · rw [map_mul, mul_comm ρ d]
    exact mul_le_mul' (hd i)
      ((valuation_pointMonomial_le hz u').trans (pow_le_of_le_one zero_le hρ (by omega)))
  · rw [map_mul]
    exact mul_le_mul' (hz' i) (valuation_pointMonomial_sub_le (fun k => (hz k).trans hρ)
      (fun k => (hz' k).trans hρ) hd u')

variable [Fintype σ] [DecidableEq σ]

/-- For a matrix `M` with integral entries, `|x_b| |det M|` is at most every bound of the
coordinates of `Mx`. -/
theorem valuation_mul_det_le_of_mulVec {M : Matrix σ σ P} (hM : ∀ a b, w (M a b) ≤ 1)
    (hdet : M.det ≠ 0) {x : σ → P} {B : ℝ≥0} (hx : ∀ a, w (M.mulVec x a) ≤ B) (b : σ) :
    w (x b) * w M.det ≤ B := by
  have h : M⁻¹.mulVec (M.mulVec x) = x := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.2 hdet),
      Matrix.one_mulVec]
  rw [← h, ← map_mul, Matrix.mulVec, dotProduct, Finset.sum_mul]
  refine w.map_sum_le fun a _ => ?_
  rw [map_mul, map_mul, mul_right_comm]
  calc w (M⁻¹ b a) * w M.det * w (M.mulVec x a) ≤ 1 * B :=
        mul_le_mul' (valuation_inv_apply_le hM hdet b a) (hx a)
    _ = B := one_mul B

/-- **Local injectivity.** A family `f` with integral coefficients, constant terms `0` and a
linear part of nonzero determinant `J` takes different values at different points of the polydisc
`|z_i| < |J|`. -/
theorem eq_of_hasValueAt_eq {f : σ → MvPowerSeries σ P}
    (hf : ∀ a, HasIntegralCoeffs w (f a)) (h0 : ∀ a, constantCoeff (f a) = 0)
    (hJ : (linearCoeffMatrix f).det ≠ 0) {z z' : σ → P}
    (hz : ∀ i, w (z i) < w (linearCoeffMatrix f).det)
    (hz' : ∀ i, w (z' i) < w (linearCoeffMatrix f).det) {y : σ → P}
    (hy : ∀ a, HasValueAt w z (f a) (y a)) (hy' : ∀ a, HasValueAt w z' (f a) (y a)) : z = z' := by
  rcases isEmpty_or_nonempty σ with hσ | hσ
  · exact funext fun i => (IsEmpty.false i).elim
  set M := linearCoeffMatrix f with hM_def
  have hMi : ∀ a b, w (M a b) ≤ 1 := fun a b => hf a (Finsupp.single b 1)
  have hj1 : w M.det ≤ 1 := LineFlows.valuation_det_le_one w hMi
  set ρ := Finset.univ.sup fun i => max (w (z i)) (w (z' i)) with hρ_def
  set d := Finset.univ.sup fun i => w (z i - z' i) with hd_def
  have hρz : ∀ i, max (w (z i)) (w (z' i)) ≤ ρ := fun i =>
    Finset.le_sup (f := fun i => max (w (z i)) (w (z' i))) (Finset.mem_univ i)
  have hρ : ρ < w M.det := (Finset.sup_lt_iff (pos_iff_ne_zero.2 ((map_ne_zero w).2 hJ))).2
    fun i _ => max_lt (hz i) (hz' i)
  have hd : ∀ i, w (z i - z' i) ≤ d := fun i =>
    Finset.le_sup (f := fun i => w (z i - z' i)) (Finset.mem_univ i)
  -- the values of `f - Mz` at `z` and `z'` are at distance at most `ρ d`
  have hlin : ∀ a, w (M.mulVec (z - z') a) ≤ ρ * d := fun a => by
    have hval : ∀ x : σ → P, HasValueAt w x (f a) (y a) →
        HasValueAt w x (f a - linearSubst M a) (y a - M.mulVec x a) := fun x hx => by
      have hL : HasValueAt w x (linearSubst M a) (M.mulVec x a) := by
        simp only [linearSubst, smul_eq_C_mul]
        exact HasValueAt.sum fun k _ => (hasValueAt_X x k).C_mul (M a k)
      exact ((hasValueAt_iff_hasValuedSum.1 hx).sub hL).congr fun u => by
        simp only [pointMonomial, map_sub, sub_mul]
    have h := (HasValuedSum.sub (hval z (hy a)) (hval z' (hy' a))).valuation_le
      (C := ρ * d) fun u => by
        show w (coeff u (f a - linearSubst M a) * pointMonomial z u -
          coeff u (f a - linearSubst M a) * pointMonomial z' u) ≤ ρ * d
        rw [← mul_sub, map_mul]
        by_cases hu : u.degree < 2
        · rw [coeff_eq_zero_of_le_order (k := 2)
            (by exact_mod_cast two_le_order_sub_linearSubst_linearCoeffMatrix h0 a) hu,
            map_zero, zero_mul]
          exact zero_le
        · calc _ ≤ 1 * (ρ * d) := mul_le_mul' (hasIntegralCoeffs_sub_linearSubst hf a u)
                (valuation_pointMonomial_sub_le_mul (hρ.le.trans hj1)
                  (fun i => (le_max_left _ _).trans (hρz i))
                  (fun i => (le_max_right _ _).trans (hρz i)) hd (by omega))
            _ = ρ * d := one_mul _
    rw [Matrix.mulVec_sub, Pi.sub_apply, w.map_sub_swap]
    simpa only [sub_sub_sub_cancel_left] using h
  -- `|J| d ≤ ρ d` with `ρ < |J|` forces `d = 0`
  obtain ⟨b, -, hb⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    fun i => w (z i - z' i)
  have hdj : d * w M.det ≤ d * ρ := by
    have h := valuation_mul_det_le_of_mulVec hMi hJ (x := z - z') hlin b
    rwa [Pi.sub_apply, ← hb, ← hd_def, mul_comm ρ] at h
  have hd0 : d = 0 := by
    by_contra hne
    exact absurd (le_of_mul_le_mul_left hdj (pos_iff_ne_zero.2 hne)) (not_le.2 hρ)
  funext i
  have h := hd i
  rw [hd0, nonpos_iff_eq_zero, w.zero_iff, sub_eq_zero] at h
  exact h

/-- **Local injectivity for values.** Over a spherically complete field, a family `f` with
integral coefficients, constant terms `0` and a linear part of nonzero determinant `J` takes
different values at different points of the polydisc `|z_i| < |J|`. -/
theorem eq_of_valueAt_eq (hsc : IsSphericallyComplete w) {f : σ → MvPowerSeries σ P}
    (hf : ∀ a, HasIntegralCoeffs w (f a)) (h0 : ∀ a, constantCoeff (f a) = 0)
    (hJ : (linearCoeffMatrix f).det ≠ 0) {z z' : σ → P}
    (hz : ∀ i, w (z i) < w (linearCoeffMatrix f).det)
    (hz' : ∀ i, w (z' i) < w (linearCoeffMatrix f).det)
    (h : ∀ a, valueAt w z (f a) = valueAt w z' (f a)) : z = z' := by
  have hj1 := LineFlows.valuation_det_le_one w fun a b => hf a (Finsupp.single b 1)
  refine eq_of_hasValueAt_eq hf h0 hJ hz hz' (y := fun a => valueAt w z (f a))
    (fun a => (hf a).hasValueAt_valueAt hsc fun i => (hz i).trans_le hj1) fun a => ?_
  show HasValueAt w z' (f a) (valueAt w z (f a))
  rw [h a]
  exact (hf a).hasValueAt_valueAt hsc fun i => (hz' i).trans_le hj1

end Singularity.Polydisc
