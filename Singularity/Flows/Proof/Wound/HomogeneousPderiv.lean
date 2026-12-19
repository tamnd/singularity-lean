/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Level.Hull
import Singularity.Flows.Proof.Polydisc.FibreTranslate
import Singularity.Flows.Proof.Polydisc.IntegralInverse

/-!
# Partial derivatives of a homogeneous series

This file is part of item R-W of the plan for Statement F (issue #1434). Let `F` be a bounded
series in `j` variables over a large valued field `P` of characteristic `p`. Suppose `F` is
homogeneous: at every point `a` of the open unit polydisc there are an automorphism `g` of `P`
trivial on the graded ring and an automorphism `τ` of the closed unit polydisc with constant
terms `a` such that `F(τ) = g(F)`. If the linear coefficients of `F` have norm at most `c`, then
so does every coefficient of every partial derivative of `F`. This gives the hypothesis of the
`p`-th root chart for the series of a universal fibre.

## Main results

* `Singularity.Polydisc.coeff_single_comp_eq_sum`: the linear coefficients of `F(τ)` are the
  values at `a = τ(0)` of the partial derivatives of `F` times the linear part of `τ`.
* `Singularity.Polydisc.valuation_coeff_pderiv_le_of_comp_eq_map`: the bound on the partial
  derivatives of a homogeneous series.

## Proof

Write `τ = τ₀ + a` with `τ₀` integral without constant terms. Then `F(τ)` is `τ₀` substituted in
the translate `F(X + a)`, whose coefficient at `X_l` is `(∂_l F)(a)`. So the row vector `v` of
the values `(∂_l F)(a)` times the linear part `T` of `τ` is the row of the linear coefficients of
`g(F)`, which have the norms of those of `F`, at most `c`. The matrix `T` is integral with a
determinant of norm `1`, so `T⁻¹` is integral and `v = (v T) T⁻¹` has entries of norm at most
`c`. Over a large field a bound on the values on the open unit polydisc bounds the coefficients.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal
open scoped Matrix

namespace Singularity.Polydisc

open Hull

variable {k P : Type*} [Field k] [Field P] [Algebra k P] {w : Valuation P ℝ≥0} {j : ℕ}

/-- In characteristic `p` over a perfect spherically complete field, let `τ` be an integral
family with constant terms `a` in the open unit polydisc. Then the coefficient of `X_b` in `F(τ)`
is `∑_l (∂_l F)(a)` times the coefficient of `X_b` in `τ_l`. -/
theorem coeff_single_comp_eq_sum {p : ℕ} [Fact p.Prime] [CharP P p] [PerfectRing P p]
    (hsc : IsSphericallyComplete w) {a : Fin j → P} (ha : InOpenUnitPolydisc w a)
    {τ : Fin j → MvPowerSeries (Fin j) P} (hτ : ∀ l u, w (coeff u (τ l)) ≤ 1)
    (hτa : ∀ l, constantCoeff (τ l) = a l) {F : MvPowerSeries (Fin j) P}
    (hF : IsUnitBounded w F) (b : Fin j) :
    coeff (Finsupp.single b 1) (comp w τ F) =
      ∑ l, valueAt w a (pderiv l F) * coeff (Finsupp.single b 1) (τ l) := by
  obtain ⟨τ₀, hτ₀_def⟩ : ∃ τ₀ : Fin j → MvPowerSeries (Fin j) P,
      τ₀ = fun l => τ l - C (a l) := ⟨_, rfl⟩
  have hτ₀0 : ∀ l, constantCoeff (τ₀ l) = 0 := fun l => by
    simp [hτ₀_def, hτa]
  have hτ₀ : ∀ l, HasIntegralCoeffs w (τ₀ l) := fun l u => by
    simp only [hτ₀_def, map_sub]
    exact w.map_sub_le (hτ l u) (hasIntegralCoeffs_C (ha l).le u)
  have hτeq : (fun m => τ₀ m + C (a m)) = τ := by
    funext m
    simp only [hτ₀_def, sub_add_cancel]
  have h := (subst_comp_pointShift hsc ha hτ₀ hτ₀0 hF).trans
    (congrArg (fun t => comp w t F) hτeq)
  rw [← h, coeff_single_subst hτ₀0]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [coeff_single_comp_pointShift (p := p) hsc ha hF l]
  simp [hτ₀_def, coeff_C]

/-- **Partial derivatives of a homogeneous series.** Let `P` be a large valued field of
characteristic `p` and `F` a bounded series whose linear coefficients have norm at most `c`.
Suppose every point `a` of the open unit polydisc has an automorphism `g` of `P` trivial on the
graded ring and an automorphism `τ` of the closed unit polydisc with constant terms `a` and
`F(τ) = g(F)`. Then every coefficient of every partial derivative of `F` has norm at most `c`. -/
theorem valuation_coeff_pderiv_le_of_comp_eq_map {p : ℕ} [Fact p.Prime] [CharP P p]
    (hP : IsLargeValuedField k w) {F : MvPowerSeries (Fin j) P} {B : ℝ≥0}
    (hF : ∀ u, w (coeff u F) ≤ B) {c : ℝ≥0}
    (hc : ∀ l, w (coeff (Finsupp.single l 1) F) ≤ c)
    (hhom : ∀ a, InOpenUnitPolydisc w a →
      ∃ (g : P ≃ₐ[k] P) (τ : Fin j → MvPowerSeries (Fin j) P),
        IsTrivialOnGraded w g ∧ IsUnitPolydiscAutomorphism w τ ∧
          (∀ l, constantCoeff (τ l) = a l) ∧ comp w τ F = MvPowerSeries.map (g : P →+* P) F)
    (l : Fin j) (u : Fin j →₀ ℕ) : w (coeff u (pderiv l F)) ≤ c := by
  have : ExpChar P p := (expChar_prime_iff (R := P) (Fact.out : p.Prime)).mpr inferInstance
  have := hP.isAlgClosed
  have : PerfectRing P p := PerfectField.toPerfectRing p
  have hsc := hP.isSphericallyComplete
  refine valuation_coeff_le_of_forall_valueAt hP
    (isUnitBounded_of_le (valuation_coeff_pderiv_le hF l)) (fun a ha => ?_) u
  obtain ⟨g, τ, hg, hτ, hτa, hcmp⟩ := hhom a ha
  set T : Matrix (Fin j) (Fin j) P := Matrix.of fun m b => coeff (Finsupp.single b 1) (τ m)
  set v : Fin j → P := fun m => valueAt w a (pderiv m F)
  have hdet : T.det ≠ 0 := (Valuation.ne_zero_iff w).1 (by rw [hτ.2.2]; exact one_ne_zero)
  -- the row `v T` is the row of the linear coefficients of `g(F)`
  have hvT : ∀ b, (v ᵥ* T) b = g (coeff (Finsupp.single b 1) F) := fun b => by
    have h := coeff_single_comp_eq_sum (p := p) hsc ha hτ.1 hτa (isUnitBounded_of_le hF) b
    rw [hcmp, coeff_map] at h
    exact h.symm
  have hinv : ∀ b, w (T⁻¹ b l) ≤ 1 := fun b => by
    have h : w (T⁻¹ b l) * w T.det ≤ 1 := valuation_inv_apply_le (fun m b => hτ.1 m _) hdet b l
    rw [hτ.2.2, mul_one] at h
    exact h
  have hT1 : v ᵥ* T ᵥ* T⁻¹ = v := by
    rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdet),
      Matrix.vecMul_one]
  calc w (v l) = w ((v ᵥ* T ᵥ* T⁻¹) l) := by rw [hT1]
    _ = w (∑ b, (v ᵥ* T) b * T⁻¹ b l) := rfl
    _ ≤ c := w.map_sum_le fun b _ => by
      rw [map_mul, hvT b, hg.valuation_eq]
      exact (mul_le_mul' (hc b) (hinv b)).trans (mul_one c).le

end Singularity.Polydisc
