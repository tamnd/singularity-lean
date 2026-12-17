/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Polydisc.NormEval

/-!
# Norm form of the valuation-form hypotheses

Many results of the proof of Statement F (issue #1434) are stated for a field `P` with a real
valuation `w : Valuation P ℝ≥0`. Over an ultrametric normed field `K` the norm itself is such a
valuation, `NormedField.valuation`, whose value at `x` is `‖x‖₊`. This file restates the
valuation-form hypotheses used by those results in terms of the norm, so that a statement about
norms can call them directly. The adapters for sums, integral coefficients, the open unit polydisc
and the sup norm are in `Polydisc/NormEval.lean` and `PBasis/NormForm.lean`; this file adds the
comparisons of values, values of series at points, closed sets, series of constant absolute value
and automorphisms of the closed unit polydisc.

## Main results

* `Singularity.NormValuation.coe_valuation`, `Singularity.NormValuation.valuation_le_iff` and their
  companions: comparisons of values of `NormedField.valuation` are comparisons of norms.
* `Singularity.NormValuation.hasValueAt_valuation_iff`: a value at a point is a sum of the terms.
* `Singularity.NormValuation.valuedClosure_valuation`: the closure for the norm valuation is the
  metric closure, so `IsValuedClosed` is `IsClosed`.
* `Singularity.NormValuation.hasConstantNorm_valuation_iff` and
  `Singularity.NormValuation.isUnitPolydiscAutomorphism_valuation_iff`: norm forms of the two
  predicates on families of series.

## Proof

Each value `NormedField.valuation x` is `‖x‖₊`, whose coercion to `ℝ` is `‖x‖`, and the coercion
from `ℝ≥0` to `ℝ` preserves and reflects `≤`, `<` and `=`. The closure statement compares the two
ways of approximating a point: a bound `‖x - y‖ < ε` for real `ε > 0` and a bound for `ε` in
`ℝ≥0`, which are the same since the distance is the norm of the difference.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal Singularity.Polydisc

noncomputable section

namespace Singularity.NormValuation

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

section Compare

/-- The norm valuation of `x`, read as a real number, is `‖x‖`. -/
@[simp]
theorem coe_valuation (x : K) : (NormedField.valuation x : ℝ) = ‖x‖ := by
  rw [NormedField.valuation_apply, coe_nnnorm]

/-- The norm valuation of `x` is at most `r` exactly when `‖x‖ ≤ r`. -/
theorem valuation_le_iff {x : K} {r : ℝ≥0} : NormedField.valuation x ≤ r ↔ ‖x‖ ≤ r := by
  rw [← NNReal.coe_le_coe, coe_valuation]

/-- The norm valuation of `x` is below `r` exactly when `‖x‖ < r`. -/
theorem valuation_lt_iff {x : K} {r : ℝ≥0} : NormedField.valuation x < r ↔ ‖x‖ < r := by
  rw [← NNReal.coe_lt_coe, coe_valuation]

/-- The norm valuation of `x` is `1` exactly when `‖x‖ = 1`. -/
theorem valuation_eq_one_iff {x : K} : NormedField.valuation x = 1 ↔ ‖x‖ = 1 := by
  rw [← NNReal.coe_inj, coe_valuation, NNReal.coe_one]

/-- The norm valuations of `x` and `y` compare as their norms do. -/
theorem valuation_le_valuation_iff {x y : K} :
    NormedField.valuation x ≤ NormedField.valuation y ↔ ‖x‖ ≤ ‖y‖ := by
  rw [← NNReal.coe_le_coe, coe_valuation, coe_valuation]

/-- The norm valuations of `x` and `y` compare strictly as their norms do. -/
theorem valuation_lt_valuation_iff {x y : K} :
    NormedField.valuation x < NormedField.valuation y ↔ ‖x‖ < ‖y‖ := by
  rw [← NNReal.coe_lt_coe, coe_valuation, coe_valuation]

/-- An algebra map between normed fields keeps the norm valuation. -/
theorem valuation_algebraMap {F H : Type*} [NormedField F] [IsUltrametricDist F] [NormedField H]
    [IsUltrametricDist H] [NormedAlgebra F H] (x : F) :
    NormedField.valuation (algebraMap F H x) = NormedField.valuation x := by
  rw [← NNReal.coe_inj, coe_valuation, coe_valuation, norm_algebraMap']

end Compare

section Value

/-- For the norm valuation, the series `f` has the value `y` at `z` exactly when the terms
`a_u z^u` have the sum `y`. -/
theorem hasValueAt_valuation_iff {σ : Type*} {z : σ → K} {f : MvPowerSeries σ K} {y : K} :
    HasValueAt NormedField.valuation z f y ↔ HasSum (evalTerm f z) y :=
  hasValuedSum_valuation_iff

/-- For the norm valuation, the closure of a set is its metric closure. -/
theorem valuedClosure_valuation (S : Set K) :
    valuedClosure NormedField.valuation S = closure S := by
  ext x
  rw [Metric.mem_closure_iff]
  constructor
  · intro hx ε hε
    obtain ⟨y, hy, hxy⟩ := hx ⟨ε, hε.le⟩ hε
    exact ⟨y, hy, by rw [dist_eq_norm]; exact valuation_lt_iff.1 hxy⟩
  · intro hx ε hε
    obtain ⟨y, hy, hxy⟩ := hx ε (NNReal.coe_pos.2 hε)
    rw [dist_eq_norm] at hxy
    exact ⟨y, hy, valuation_lt_iff.2 hxy⟩

/-- For the norm valuation, a set is closed for the valuation exactly when it is closed. -/
theorem isValuedClosed_valuation_iff {S : Set K} :
    IsValuedClosed NormedField.valuation S ↔ IsClosed S := by
  rw [IsValuedClosed, valuedClosure_valuation, closure_subset_iff_isClosed]

end Value

section Family

/-- For the norm valuation, a series in `j` variables has constant absolute value on the closed
unit polydisc exactly when its constant term is nonzero and no coefficient has larger norm. -/
theorem hasConstantNorm_valuation_iff {j : ℕ} {f : MvPowerSeries (Fin j) K} :
    HasConstantNorm NormedField.valuation f ↔
      constantCoeff f ≠ 0 ∧ ∀ u, ‖coeff u f‖ ≤ ‖constantCoeff f‖ := by
  simp only [HasConstantNorm, valuation_le_valuation_iff]

/-- For the norm valuation, the family `τ` is an automorphism of the closed unit polydisc exactly
when its coefficients have norm at most `1`, its constant terms have norm below `1`, and the
determinant of its linear part has norm `1`. -/
theorem isUnitPolydiscAutomorphism_valuation_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {τ : ι → MvPowerSeries ι K} :
    IsUnitPolydiscAutomorphism NormedField.valuation τ ↔
      (∀ a u, ‖coeff u (τ a)‖ ≤ 1) ∧ (∀ a, ‖constantCoeff (τ a)‖ < 1) ∧
        ‖Matrix.det (Matrix.of fun a b => coeff (Finsupp.single b 1) (τ a))‖ = 1 := by
  have h1 : ((1 : ℝ≥0) : ℝ) = 1 := NNReal.coe_one
  simp only [IsUnitPolydiscAutomorphism, valuation_le_iff, valuation_lt_iff, valuation_eq_one_iff,
    h1]

end Family

end Singularity.NormValuation
