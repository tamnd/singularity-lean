/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Inputs
import Singularity.Flows.Proof.Level.Hull

/-!
# Top coordinates

This file is item F22 of the plan for Statement F (issue #1434). It proves the input
`Singularity.Model.ExistsTopCoordinates` of the descent: a model at level `j` has quotient
coordinates of the kind `top`.

The coordinates are the variables themselves, `W = X`, the Artin-Schreier tower of height `0`, and
the base map factors through them as `β = baseMap`.

* `X` is a quotient polydisc: its entries have integral coefficients and constant term `0`, its
  Jacobian is `1`, every bounded series is `f(X) · 1`, and `f^(p^0) - f(X) = 0`.
* `X` is an automorphism of the closed unit polydisc fixing the origin, hence a tower of height `0`.
* The value of `X_m` at a point `a` is `a_m`, also after mapping the coefficients to a big
  extension, so two points of the open unit polydisc have the same image under `X` exactly when they
  are equal.

Neither fibre coordinates nor a large field are needed.

## Main results

* `Singularity.Polydisc.jacobian_X`, `Singularity.Polydisc.isQuotientPolydisc_X`,
  `Singularity.Polydisc.isUnitPolydiscAutomorphism_X` and
  `Singularity.Polydisc.isArtinSchreierTower_X`.
* `Singularity.Model.PowerSeriesModel.isQuotientCoordinates_top`: the variables and the base map are
  quotient coordinates of the kind `top`.
* `Singularity.Model.existsTopCoordinates`: the input `ExistsTopCoordinates` of the descent.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal

universe u

namespace Singularity

namespace Polydisc

section Variables

variable {P : Type*} [Field P] (w : Valuation P ℝ≥0) {j : ℕ}

/-- The value of the variable `X_l` at the point `z` is `z_l`. -/
theorem valueAt_X {σ : Type*} [DecidableEq σ] (z : σ → P) (l : σ) :
    valueAt w z (X l : MvPowerSeries σ P) = z l :=
  (hasValueAt_X z l).valueAt_eq

/-- A variable has integral coefficients. -/
theorem hasIntegralCoeffs_X {σ : Type*} (l : σ) : HasIntegralCoeffs w (X l : MvPowerSeries σ P) := by
  intro u
  classical
  rw [coeff_X]
  split_ifs <;> simp

/-- The series `1` has integral coefficients. -/
theorem hasIntegralCoeffs_one {σ : Type*} : HasIntegralCoeffs w (1 : MvPowerSeries σ P) := by
  intro u
  classical
  rw [coeff_one]
  split_ifs <;> simp

variable {w}

/-- The Jacobian of the variables is `1`. -/
theorem jacobian_X : jacobian (X : Fin j → MvPowerSeries (Fin j) P) = 1 := by
  have h : (Matrix.of fun a b => pderiv b (X a : MvPowerSeries (Fin j) P)) = 1 := by
    refine Matrix.ext fun a b => ?_
    rw [Matrix.of_apply]
    by_cases hab : a = b
    · subst hab
      rw [Matrix.one_apply_eq]
      exact pderiv_X_self
    · rw [Matrix.one_apply_ne hab]
      exact pderiv_X_of_ne hab
  rw [jacobian, h, Matrix.det_one]

variable (w)

/-- The variables form a quotient polydisc: the Jacobian is `1`, every bounded series is `f(X) · 1`,
and `f^(p^0) - f(X) = 0`. -/
theorem isQuotientPolydisc_X (p : ℕ) :
    IsQuotientPolydisc w p (X : Fin j → MvPowerSeries (Fin j) P) := by
  refine ⟨fun m => ⟨hasIntegralCoeffs_X w m, constantCoeff_X m⟩, ?_,
    ⟨1, fun _ => 1, fun _ => hasIntegralCoeffs_one w, fun f _ => ⟨fun _ => f, fun _ => ‹_›, ?_⟩,
      fun c _ i => ?_⟩, ⟨0, 0, zero_lt_one, fun f hf => ⟨f, hf, ?_⟩⟩⟩
  · rw [jacobian_X]
    refine ⟨by simp, fun u => ?_⟩
    classical
    rw [constantCoeff_one, Valuation.map_one]
    exact hasIntegralCoeffs_one w u
  · rw [Fin.sum_univ_one, subst_self, id, mul_one]
  · rw [Fin.sum_univ_one, subst_self, id, mul_one, Subsingleton.elim i 0]
  · rw [pow_zero, pow_one, subst_self, id, sub_self, unitNorm]
    simp

/-- The variables are an automorphism of the closed unit polydisc. -/
theorem isUnitPolydiscAutomorphism_X :
    IsUnitPolydiscAutomorphism w (X : Fin j → MvPowerSeries (Fin j) P) := by
  refine ⟨fun a => hasIntegralCoeffs_X w a, fun a => by simp, ?_⟩
  have h : (Matrix.of fun a b => coeff (Finsupp.single b 1) (X a : MvPowerSeries (Fin j) P)) = 1 := by
    refine Matrix.ext fun a b => ?_
    rw [Matrix.of_apply]
    by_cases hab : a = b
    · subst hab
      rw [Matrix.one_apply_eq, coeff_X, ite_eq_left_iff]
      exact fun h => absurd rfl h
    · rw [Matrix.one_apply_ne hab, coeff_X, ite_eq_right_iff]
      exact fun h => absurd ((Finsupp.single_left_inj one_ne_zero).mp h).symm hab
  rw [h, Matrix.det_one, map_one]

/-- The variables are an Artin-Schreier tower of height `0`. -/
theorem isArtinSchreierTower_X (p : ℕ) :
    IsArtinSchreierTower w p 0 (X : Fin j → MvPowerSeries (Fin j) P) :=
  .base X (isUnitPolydiscAutomorphism_X w) fun m => constantCoeff_X m

end Variables

end Polydisc

namespace Model

open Polydisc Hull

namespace PowerSeriesModel

variable {k K P : Type u} [Field k] [Field K] [Field P] [Algebra k K] [Algebra k P] {p : ℕ}
  {w : Valuation P ℝ≥0} {η : K →ₐ[k] P} {n j : ℕ} {t : Fin n → K}

/-- The base map is bounded on the closed unit polydisc. -/
theorem isUnitBounded_baseMap (S : PowerSeriesModel p w η t j) (hj : j ≤ n) (m : Fin j) :
    IsUnitBounded w (S.baseMap hj m) :=
  ⟨_, fun u => by
    rw [gaussTerm_one]
    exact_mod_cast S.valuation_coeff_Φ_le _ _⟩

/-- The variables and the base map are quotient coordinates of the kind `top`. -/
theorem isQuotientCoordinates_top (S : PowerSeriesModel p w η t j) (hj : j ≤ n) :
    S.IsQuotientCoordinates hj .top X (S.baseMap hj) where
  isQuotientPolydisc := isQuotientPolydisc_X w p
  isQuotientPolydisc_baseChange E := by
    simp only [map_X]
    exact isQuotientPolydisc_X E.val p
  exists_isArtinSchreierTower := ⟨0, isArtinSchreierTower_X w p⟩
  baseMap_eq m := ⟨S.isUnitBounded_baseMap hj m, by rw [subst_self, id]⟩
  separates a a' ha _ := by
    show _ ↔ InOpenUnitPolydisc w a ∧ a = a'
    simp only [valueAt_X]
    exact ⟨fun h => ⟨ha, funext h⟩, fun h m => h.2 ▸ rfl⟩
  separates_baseChange E S' _ a a' ha _ := by
    show _ ↔ InOpenUnitPolydisc E.val a ∧ a = a'
    simp only [map_X, valueAt_X]
    exact ⟨fun h => ⟨ha, funext h⟩, fun h m => h.2 ▸ rfl⟩

/-- Every model has quotient coordinates of the kind `top`. -/
theorem hasQuotientCoordinates_top (S : PowerSeriesModel p w η t j) (hj : j ≤ n) :
    S.HasQuotientCoordinates hj .top :=
  ⟨X, S.baseMap hj, S.isQuotientCoordinates_top hj⟩

end PowerSeriesModel

/-- **Top coordinates** (item F22). Over a large field, a model at level `j` with fibre coordinates
has quotient coordinates of the kind `top`. -/
theorem existsTopCoordinates (k : Type u) [Field k] (p : ℕ) : ExistsTopCoordinates k p :=
  fun _ _ _ _ _ _ _ _ _ hj _ _ _ _ _ _ _ _ _ S _ => S.hasQuotientCoordinates_top hj

end Model

end Singularity
