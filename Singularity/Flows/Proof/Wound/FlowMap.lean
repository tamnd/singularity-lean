/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.HasseSchmidt
import Singularity.Flows.Proof.Wound.DichotomySplit

/-!
# The flow map of a line flow

This file is part of item A3 of the plan for the proof of Statement F (issue #1434), the kernel coordinates of a line flow. A line flow `L` of flat level data at level `j + 1` carries series `φ_i` in the base variables `X` and a time variable `T`. Substituting `φ` into a series `f` in the base variables and reading the result as a power series in `T` gives the flow map

`θ(f) = f(φ) = ∑_m θ_m(f) T^m`,

a Hasse-Schmidt map (Definition 18.2.1) of the ring of series in the base variables. Its constant term is `f`, since `φ` is the identity at time zero. The coefficient of `X^u` in `θ_m(f)` is the coefficient of `T^m X^u` in `f(φ)`, so `θ` keeps every bound on coefficients that `φ` keeps, and it fixes the constants.

## Main definitions

* `Singularity.Model.LineFlow.flowMap`: the flow map `θ` of a line flow, a Hasse-Schmidt map.

## Main results

* `Singularity.LineFlows.coeff_subst_zeroTime`: setting the time to zero keeps the coefficients without time.
* `Singularity.Model.LineFlow.coeff_flowMap_coeff`: the coefficient of `X^u` in `θ_m(f)` is the coefficient of `T^m X^u` in `f(φ)`.
* `Singularity.Model.LineFlow.flowMap_coeff_C`: `θ` fixes the constants.
* `Singularity.Model.LineFlow.valuation_coeff_flowMap_coeff_le`: the coefficients of `θ_m(f)` are at most any bound on the coefficients of `f`.
-/

open MvPowerSeries NNReal

noncomputable section

universe u

namespace Singularity

namespace LineFlows

variable {P σ : Type*} [Field P]

/-- The exponent `T^m X^u`, with the time indexed by `none` and the space variables by `some`. -/
theorem optionElim_eq_single_add_mapDomain (m : ℕ) (u : σ →₀ ℕ) :
    u.optionElim m = Finsupp.single none m + Finsupp.mapDomain some u := by
  classical
  ext o
  cases o with
  | none =>
    rw [Finsupp.optionElim_apply_none, Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.mapDomain_notin_range _ _ (by simp), add_zero]
  | some a =>
    rw [Finsupp.optionElim_apply_some, Finsupp.add_apply, Finsupp.single_eq_of_ne (by simp),
      Finsupp.mapDomain_apply (Option.some_injective _), zero_add]

/-- Setting the time to zero keeps the coefficients without time: the coefficient of `X^u` in
`G(X, 0)` is the coefficient of `T^0 X^u` in `G`. -/
theorem coeff_subst_zeroTime [Finite σ] (G : MvPowerSeries (Option σ) P) (u : σ →₀ ℕ) :
    coeff u (subst (zeroTime (P := P)) G) = coeff (u.optionElim 0) G := by
  classical
  have hprod : ∀ d : Option σ →₀ ℕ, (d.prod fun o e => (zeroTime o : MvPowerSeries σ P) ^ e) =
      0 ^ d none * monomial d.some 1 := fun d => by
    rw [Finsupp.prod_option_index _ _ (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
      monomial_eq, map_one, one_mul]
    rfl
  rw [coeff_subst hasSubst_zeroTime, finsum_eq_single _ (u.optionElim 0)]
  · rw [hprod, Finsupp.optionElim_apply_none, Finsupp.some_optionElim, pow_zero, one_mul,
      coeff_monomial_same, smul_eq_mul, mul_one]
  · intro d hd
    rw [hprod]
    rcases Nat.eq_zero_or_pos (d none) with h0 | h0
    · rw [h0, pow_zero, one_mul, coeff_monomial, if_neg, smul_zero]
      rintro rfl
      exact hd ((Finsupp.optionElim_some d).symm.trans (by rw [h0]))
    · rw [zero_pow h0.ne', zero_mul, map_zero, smul_zero]

end LineFlows

namespace Model

variable {k K P : Type u} [Field k] [Field K] [Field P] [Algebra k K] [Algebra k P]
  {p : ℕ} [ExpChar P p] {w : Valuation P ℝ≥0} {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ}
  {hj : j + 1 ≤ n} {Y : LevelData p w η t (j + 1) hj .flat}

namespace LineFlow

variable (L : LineFlow Y)

/-- The flow map of a line flow: `θ(f) = f(φ)` read as a power series in the time, a
Hasse-Schmidt map of the series in the base variables. Its constant term is `f` since `φ` is the
identity at time zero. -/
def flowMap : HasseSchmidtMap (MvPowerSeries (Fin (j + 1)) P) where
  toRingHom := (optionEquivLeft (Fin (j + 1)) P).toRingHom.comp
    (substAlgHom L.isLineFlow.hasSubst).toRingHom
  constantCoeff_apply' f := by
    ext u
    change coeff u (PowerSeries.coeff 0 (optionEquivLeft (Fin (j + 1)) P
      (substAlgHom L.isLineFlow.hasSubst f))) = coeff u f
    rw [coeff_coeff_optionEquivLeft, coe_substAlgHom, ← LineFlows.coeff_subst_zeroTime,
      L.isLineFlow.subst_zeroTime_subst]

theorem flowMap_apply (f : MvPowerSeries (Fin (j + 1)) P) :
    L.flowMap.toRingHom f = optionEquivLeft (Fin (j + 1)) P (subst L.φ f) := by
  change optionEquivLeft (Fin (j + 1)) P (substAlgHom L.isLineFlow.hasSubst f) = _
  rw [coe_substAlgHom]

/-- The coefficient of `X^u` in `θ_m(f)` is the coefficient of `T^m X^u` in `f(φ)`. -/
theorem coeff_flowMap_coeff (m : ℕ) (f : MvPowerSeries (Fin (j + 1)) P)
    (u : Fin (j + 1) →₀ ℕ) :
    coeff u (L.flowMap.coeff m f) =
      coeff (Finsupp.single none m + Finsupp.mapDomain some u) (subst L.φ f) := by
  rw [HasseSchmidtMap.coeff_apply, flowMap_apply, coeff_coeff_optionEquivLeft,
    LineFlows.optionElim_eq_single_add_mapDomain]

/-- The flow map fixes the constants. -/
theorem flowMap_coeff_C (m : ℕ) (a : P) :
    L.flowMap.coeff m (C a) = if m = 0 then C a else 0 := by
  rw [HasseSchmidtMap.coeff_apply, flowMap_apply, subst_C, optionEquivLeft_C, PowerSeries.coeff_C]

/-- The coefficients of `θ_m(f)` are at most any bound on the coefficients of `f`, since the
`φ_i` are integral without constant terms. -/
theorem valuation_coeff_flowMap_coeff_le (m : ℕ) {f : MvPowerSeries (Fin (j + 1)) P} {c : ℝ≥0}
    (hf : ∀ u, w (coeff u f) ≤ c) (u : Fin (j + 1) →₀ ℕ) :
    w (coeff u (L.flowMap.coeff m f)) ≤ c := by
  rw [coeff_flowMap_coeff]
  exact L.isLineFlow.valuation_coeff_subst_le hf _

end LineFlow

end Model

end Singularity
