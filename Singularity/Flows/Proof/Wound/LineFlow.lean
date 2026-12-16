/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Wound.PthRootChart

/-!
# Line flows

This file is part (b) of item F35 of the plan for Statement F (issue #1434). Let `P` be a field with a valuation `w : Valuation P ℝ≥0`, let `σ` be a finite set of space variables and let `X_none` be one more variable, the time, so that a flow is a family `φ : σ → P⟦X_(Option σ)⟧`. For coordinates `β : σ → P⟦X_σ⟧`, an index `i` and a speed `λ ∈ P`, the flow `φ` is a line flow (`Singularity.LineFlows.IsLineFlow`) if

* every coefficient of every `φ_m` has norm at most `1` and `φ_m` has no constant term;
* `φ` is the identity at time zero: `φ_m(X, 0) = X_m`;
* `φ` moves the point along a line in the coordinates `β`: `β_m(φ) = β_m + λ X_none` if `m = i`, and `β_m(φ) = β_m` otherwise.

The substitution `X_o ↦ a_o T` for a direction `a : Option σ → P` and a series `T` without constant term is the line through the origin in the direction `a` (`Singularity.LineFlows.line`). Along such a line the coordinates move by `λ a_none T` in the direction `i` (`IsLineFlow.subst_line_eq`), and on the time axis, where `a` is `1` at the time and `0` in space, the orbit of the origin satisfies `β_m(orbit) = β_m(0) + λ T` if `m = i` and `β_m(0)` otherwise (`IsLineFlow.subst_orbit`). The coefficient bounds pass to the substitutions (`IsLineFlow.valuation_coeff_subst_le`, `valuation_coeff_subst_line_le`), and comparing the linear coefficients in the time gives the velocity of the flow at the origin: the linear part of `β` sends the vector of the coefficients of `X_none` in the `φ_k` to `λ e_i` (`IsLineFlow.sum_coeff_mul_coeff_none`).

## Main results

* `Singularity.LineFlows.IsLineFlow`: line flows.
* `Singularity.LineFlows.line`, `Singularity.LineFlows.orbit`: the line through the origin in a direction, and the orbit of the origin.
* `Singularity.LineFlows.IsLineFlow.subst_zeroTime_subst`: at time zero a line flow is the identity on every series.
* `Singularity.LineFlows.IsLineFlow.subst_line_eq`: the coordinates along a line through the origin.
* `Singularity.LineFlows.IsLineFlow.subst_orbit`: the coordinates along the orbit of the origin.
* `Singularity.LineFlows.IsLineFlow.sum_coeff_mul_coeff_none`: the velocity at the origin.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal

namespace Singularity.LineFlows

open Polydisc

variable {P σ τ : Type*} [Field P]

section Vars

/-- The space variables `X_m ↦ X_(some m)`, from `P⟦X_σ⟧` into `P⟦X_(Option σ)⟧`, where
`X_none` is the time. -/
noncomputable def spaceVars (m : σ) : MvPowerSeries (Option σ) P :=
  X (some m)

/-- Time zero: `X_none ↦ 0` and `X_(some m) ↦ X_m`. -/
noncomputable def zeroTime : Option σ → MvPowerSeries σ P := fun o => o.elim 0 X

/-- The line through the origin in the direction `a`, parametrised by `T`: `X_o ↦ a_o T`. -/
noncomputable def line (a : Option σ → P) (T : MvPowerSeries τ P) (o : Option σ) :
    MvPowerSeries τ P :=
  C (a o) * T

/-- The direction of the time axis: `1` at the time, `0` at the space variables. -/
def timeAxis : Option σ → P := fun o => o.elim 1 0

/-- The orbit of the origin under a flow, parametrised by `T`. -/
noncomputable def orbit (φ : σ → MvPowerSeries (Option σ) P) (T : MvPowerSeries τ P) (k : σ) :
    MvPowerSeries τ P :=
  subst (line (timeAxis : Option σ → P) T) (φ k)

theorem constantCoeff_spaceVars (m : σ) :
    constantCoeff (spaceVars m : MvPowerSeries (Option σ) P) = 0 :=
  constantCoeff_X _

theorem constantCoeff_zeroTime (o : Option σ) :
    constantCoeff (zeroTime o : MvPowerSeries σ P) = 0 := by
  cases o <;> simp [zeroTime]

theorem constantCoeff_line (a : Option σ → P) {T : MvPowerSeries τ P} (hT : constantCoeff T = 0)
    (o : Option σ) : constantCoeff (line a T o) = 0 := by
  simp [line, hT]

/-- A direction with entries of norm at most `1` and a parameter with coefficients of norm at
most `1` give a line with coefficients of norm at most `1`. -/
theorem valuation_coeff_line_le (w : Valuation P ℝ≥0) {a : Option σ → P} (ha : ∀ o, w (a o) ≤ 1)
    {T : MvPowerSeries τ P} (hT : ∀ u, w (coeff u T) ≤ 1) (o : Option σ) (u : τ →₀ ℕ) :
    w (coeff u (line a T o)) ≤ 1 := by
  rw [line, coeff_C_mul, map_mul]
  exact mul_le_one' (ha o) (hT u)

variable [Finite σ]

theorem hasSubst_spaceVars : HasSubst (spaceVars : σ → MvPowerSeries (Option σ) P) :=
  hasSubst_of_constantCoeff_zero constantCoeff_spaceVars

theorem hasSubst_zeroTime : HasSubst (zeroTime : Option σ → MvPowerSeries σ P) :=
  hasSubst_of_constantCoeff_zero constantCoeff_zeroTime

theorem hasSubst_line (a : Option σ → P) {T : MvPowerSeries τ P} (hT : constantCoeff T = 0) :
    HasSubst (line a T) :=
  hasSubst_of_constantCoeff_zero (constantCoeff_line a hT)

/-- Adding the time variable and then setting it to zero gives back the series. -/
theorem subst_zeroTime_subst_spaceVars (f : MvPowerSeries σ P) :
    subst (zeroTime (P := P)) (subst (spaceVars (P := P)) f) = f := by
  rw [subst_comp_subst_apply (hasSubst_spaceVars (P := P) (σ := σ)) (hasSubst_zeroTime (P := P) (σ := σ))]
  have : (fun m => subst (zeroTime (P := P)) (spaceVars m : MvPowerSeries (Option σ) P)) = X := by
    funext m
    rw [spaceVars, subst_X (hasSubst_zeroTime (P := P) (σ := σ))]
    rfl
  rw [this, subst_self]
  rfl

/-- Along a line through the origin, the space variables follow the space part of the
direction. -/
theorem subst_line_subst_spaceVars (a : Option σ → P) {T : MvPowerSeries τ P}
    (hT : constantCoeff T = 0) (f : MvPowerSeries σ P) :
    subst (line a T) (subst (spaceVars (P := P)) f) = subst (fun m => line a T (some m)) f := by
  rw [subst_comp_subst_apply (hasSubst_spaceVars (P := P) (σ := σ)) (hasSubst_line a hT)]
  congr 1
  funext m
  rw [spaceVars, subst_X (hasSubst_line a hT)]

/-- On the time axis the space variables vanish, so a series in them becomes its constant term. -/
theorem subst_timeAxis_subst_spaceVars {T : MvPowerSeries τ P} (hT : constantCoeff T = 0)
    (f : MvPowerSeries σ P) :
    subst (line (timeAxis : Option σ → P) T) (subst (spaceVars (P := P)) f) = C (constantCoeff f) := by
  rw [subst_line_subst_spaceVars (timeAxis : Option σ → P) hT]
  have : (fun m => line timeAxis T (some m)) = (0 : σ → MvPowerSeries τ P) := by
    funext m
    simp [line, timeAxis]
  rw [this, subst_zero_eq_C_constantCoeff, Algebra.algebraMap_self, map_id]
  rfl

/-- The coefficient bounds pass to the substitution along a line with direction and parameter
bounded by `1`. -/
theorem valuation_coeff_subst_line_le (w : Valuation P ℝ≥0) {a : Option σ → P}
    (ha : ∀ o, w (a o) ≤ 1) {T : MvPowerSeries τ P} (hT0 : constantCoeff T = 0)
    (hT : ∀ u, w (coeff u T) ≤ 1) {f : MvPowerSeries (Option σ) P} {B : ℝ≥0}
    (hf : ∀ u, w (coeff u f) ≤ B) (u : τ →₀ ℕ) : w (coeff u (subst (line a T) f)) ≤ B :=
  coeff_subst_le w (constantCoeff_line a hT0) (valuation_coeff_line_le w ha hT) hf u

end Vars

section LineFlow

variable (w : Valuation P ℝ≥0) [DecidableEq σ]

/-- A line flow for the coordinates `β` in the direction `i` with speed `λ`: the `φ_m` have
coefficients of norm at most `1` and no constant terms, `φ` is the identity at time zero, and
`β_m(φ) = β_m + λ X_none` for `m = i` while `β_m(φ) = β_m` for `m ≠ i`. -/
structure IsLineFlow (β : σ → MvPowerSeries σ P) (i : σ) (lam : P)
    (φ : σ → MvPowerSeries (Option σ) P) : Prop where
  coeff_le : ∀ m u, w (coeff u (φ m)) ≤ 1
  constantCoeff_eq : ∀ m, constantCoeff (φ m) = 0
  subst_zeroTime : ∀ m, subst (zeroTime (P := P)) (φ m) = X m
  subst_eq : ∀ m, subst φ (β m) = subst (spaceVars (P := P)) (β m) + if m = i then C lam * X none else 0

variable {w} {β : σ → MvPowerSeries σ P} {i : σ} {lam : P} {φ : σ → MvPowerSeries (Option σ) P}

namespace IsLineFlow

variable [Finite σ] (h : IsLineFlow w β i lam φ)
include h

theorem hasSubst : HasSubst φ :=
  hasSubst_of_constantCoeff_zero h.constantCoeff_eq

/-- At time zero a line flow is the identity on every series. -/
theorem subst_zeroTime_subst (f : MvPowerSeries σ P) : subst (zeroTime (P := P)) (subst φ f) = f := by
  rw [subst_comp_subst_apply h.hasSubst (hasSubst_zeroTime (P := P) (σ := σ))]
  have : (fun m => subst (zeroTime (P := P)) (φ m)) = X := funext h.subst_zeroTime
  rw [this, subst_self]
  rfl

/-- A line flow keeps coefficient bounds. -/
theorem valuation_coeff_subst_le {f : MvPowerSeries σ P} {B : ℝ≥0} (hf : ∀ u, w (coeff u f) ≤ B)
    (u : Option σ →₀ ℕ) : w (coeff u (subst φ f)) ≤ B :=
  coeff_subst_le w h.constantCoeff_eq h.coeff_le hf u

/-- Along the line through the origin in the direction `a`, the coordinate `β_i` moves by
`λ a_none T` and the other coordinates do not move. -/
theorem subst_line_eq (a : Option σ → P) {T : MvPowerSeries τ P} (hT : constantCoeff T = 0)
    (m : σ) :
    subst (fun k => subst (line a T) (φ k)) (β m) =
      subst (fun k => line a T (some k)) (β m) + if m = i then C (lam * a none) * T else 0 := by
  have hl := hasSubst_line a hT
  rw [← subst_comp_subst_apply h.hasSubst hl, h.subst_eq m, subst_add hl,
    subst_line_subst_spaceVars a hT]
  congr 1
  split_ifs
  · rw [subst_mul hl, subst_C, subst_X hl, line, map_mul, mul_assoc]
  · rw [← coe_substAlgHom hl, map_zero]

/-- The orbit of the origin has no constant term. -/
theorem constantCoeff_orbit {T : MvPowerSeries τ P} (hT : constantCoeff T = 0) (k : σ) :
    constantCoeff (orbit φ T k) = 0 :=
  constantCoeff_subst_eq_zero (hasSubst_line (timeAxis : Option σ → P) hT) (constantCoeff_line timeAxis hT)
    (h.constantCoeff_eq k)

/-- The orbit of the origin has coefficients of norm at most `1` when the parameter has. -/
theorem valuation_coeff_orbit_le {T : MvPowerSeries τ P} (hT0 : constantCoeff T = 0)
    (hT : ∀ u, w (coeff u T) ≤ 1) (k : σ) (u : τ →₀ ℕ) : w (coeff u (orbit φ T k)) ≤ 1 :=
  valuation_coeff_subst_line_le w (a := (timeAxis : Option σ → P)) (fun o => by cases o <;> simp [timeAxis]) hT0 hT
    (h.coeff_le k) u

/-- Along the orbit of the origin, `β_i` is `β_i(0) + λ T` and the other coordinates are
constant. -/
theorem subst_orbit {T : MvPowerSeries τ P} (hT : constantCoeff T = 0) (m : σ) :
    subst (orbit φ T) (β m) = C (constantCoeff (β m)) + if m = i then C lam * T else 0 := by
  have hl := hasSubst_line (timeAxis : Option σ → P) hT
  have e : orbit φ T = fun k => subst (line (timeAxis : Option σ → P) T) (φ k) := rfl
  rw [e, ← subst_comp_subst_apply h.hasSubst hl, h.subst_eq m, subst_add hl,
    subst_timeAxis_subst_spaceVars (σ := σ) hT]
  congr 1
  split_ifs
  · rw [subst_mul hl, subst_C, subst_X hl, line]
    simp [timeAxis]
  · rw [← coe_substAlgHom hl, map_zero]

omit [Finite σ] in
/-- The velocity at the origin: the linear part of `β` sends the vector of the coefficients of
the time in the `φ_k` to `λ e_i`. -/
theorem sum_coeff_mul_coeff_none [Fintype σ] (m : σ) :
    ∑ k, coeff (Finsupp.single k 1) (β m) * coeff (Finsupp.single none 1) (φ k) =
      if m = i then lam else 0 := by
  have hc := congrArg (coeff (Finsupp.single (none : Option σ) 1)) (h.subst_eq m)
  rw [coeff_single_subst h.constantCoeff_eq, map_add,
    coeff_single_subst (constantCoeff_spaceVars (P := P))] at hc
  rw [hc]
  have h0 : ∀ k : σ, coeff (Finsupp.single (none : Option σ) 1)
      (spaceVars k : MvPowerSeries (Option σ) P) = 0 := fun k => by
    rw [spaceVars, coeff_X]
    simp [Finsupp.single_left_inj one_ne_zero]
  simp only [h0, mul_zero, Finset.sum_const_zero, zero_add]
  split_ifs
  · simp [coeff_C_mul, coeff_X]
  · exact map_zero _

end IsLineFlow

end LineFlow

end Singularity.LineFlows
