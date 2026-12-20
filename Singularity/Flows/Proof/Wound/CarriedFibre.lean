/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Wound.LeafFibre

/-!
# The displacement of the carried leaf fibre

Part of the descent on levels in the plan for Statement F (issue #1434, Handbook Section 19.3).
This file proves `Singularity.Model.CarriedFibreDisplacement`: a fibre of `K` that is a map of the
model field sending `t_j` to `η(t_j) + λ A(Z_0)`, followed by an integral substitution that does
not shrink coefficients, moves `t_j` by at least `|λ|` at some coefficient.

## Main results

* `Singularity.Model.coeff_powerSeries_subst_X_single`,
  `Singularity.Model.hasIntegralCoeffs_powerSeries_subst_X`: a series `A` in one variable,
  read as a series in the variable `Z_i`, keeps its coefficients.
* `Singularity.Model.carriedFibreDisplacement`: the proof of `CarriedFibreDisplacement`.

## Proof

Write `f = A(Z_0)`. The substitution `c` has no constant terms, so it is a map of algebras that
fixes constants, and `Ψ(t_j) - η(t_j) = λ c(f)`. The coefficients of `f` are those of `A`, so `f`
is integral and the coefficient of `Z_0^e` in `f` has absolute value `1` when the coefficient of
`A` at `e` does. As `c` does not shrink coefficients, some coefficient of `c(f)` has absolute value
at least `1`, and the same coefficient of `λ c(f)` has absolute value at least `|λ|`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/
open MvPowerSeries NNReal

universe u

namespace Singularity

namespace Model

open Polydisc Hull

variable {P : Type u} [Field P] {σ : Type*}

/-- The coefficient of `Z_i^m` in `A(Z_i)` is the coefficient of `A` at `m`. -/
theorem coeff_powerSeries_subst_X_single (A : PowerSeries P) (i : σ) (m : ℕ) :
    coeff (Finsupp.single i m) (PowerSeries.subst (X i : MvPowerSeries σ P) A) =
      PowerSeries.coeff m A := by
  classical
  simp [PowerSeries.coeff_subst_single]

/-- A series `A` in one variable with integral coefficients stays integral as a series in the
variable `Z_i`: each coefficient of `A(Z_i)` is a coefficient of `A` or `0`. -/
theorem hasIntegralCoeffs_powerSeries_subst_X {w : Valuation P ℝ≥0} {A : PowerSeries P}
    (hA : HasIntegralCoeffs w A) (i : σ) :
    HasIntegralCoeffs w (PowerSeries.subst (X i : MvPowerSeries σ P) A) := by
  classical
  intro e
  rw [PowerSeries.coeff_subst_single]
  split_ifs
  · exact hA _
  · rw [map_zero]
    exact zero_le_one

variable (k : Type u) [Field k] (p : ℕ)

/-- **The carried fibre moves the last base member by the speed.** A fibre of `K` that is a map of
the model field sending `t_j` to `η(t_j) + λ A(Z_0)`, followed by an integral substitution
without constant terms that does not shrink coefficients, moves `t_j` by at least `|λ|` at some
coefficient. -/
theorem carriedFibreDisplacement : CarriedFibreDisplacement k p := by
  intro _ _ _ _ _ _ n t _ j hj _ _ _ _ _ _ w η _ Y _ L u A hu Ψ₀ hΨ₀ Ψ c hc hΨc hdom
  have hc' : HasSubst c := hasSubst_of_constantCoeff_zero fun l => (hc l).1
  let z : Fin (n - j) := ⟨0, by omega⟩
  obtain ⟨e₀, he₀⟩ := hu.exists_unit
  obtain ⟨e, he⟩ := hdom _ (hasIntegralCoeffs_powerSeries_subst_X hu.A_integral.2 z)
    (Finsupp.single z e₀)
  rw [coeff_powerSeries_subst_X_single, he₀] at he
  refine ⟨e, ?_⟩
  have hΨt : Ψ (lastBase t hj) = subst c (Ψ₀ ⟨lastBase t hj, Y.lastBase_mem⟩) :=
    hΨc ⟨lastBase t hj, Y.lastBase_mem⟩
  rw [hΨt, hΨ₀, subst_add hc', subst_mul hc', subst_C, subst_C, add_sub_cancel_left,
    coeff_C_mul, map_mul]
  exact le_mul_of_one_le_right zero_le he

end Model

end Singularity
