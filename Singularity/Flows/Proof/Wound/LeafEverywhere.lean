/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Action.FrameOfTangent
import Singularity.Flows.Proof.Wound.RecentreTranslate

/-!
# Leaves at every point

Part of item R-W of the plan for Statement F (issue #1434, Handbook Section 19.3), toward
`existsLeafDisc_of_tower`. The leaf discs of the quotient coordinates are built step by step along
the tower, and the transfer of splitting radii between points needs the leaf at a moving point
`c`, not only at the origin. So the invariant of the construction asks for a leaf disc after
recentring at every point of the open unit disc.

## Main definitions

* `Singularity.Model.IsLeafEverywhere`: `(u, A)` is a leaf of `Z` over `U` at every point: for
  every `|c| < 1`, the recentred `(u_c, A_c)` is a leaf disc of `Z` translated at `u(c)` over `U`
  recentred at `A(c)`.

## Main results

* `Singularity.Model.IsLeafEverywhere.leafDisc`: at `c = 0` this is a leaf disc of `Z` over `U`.
* `Singularity.Model.IsLeafDisc.factor_powerSeries`: the factor clause of a leaf disc for discs in
  one variable, written with `PowerSeries`.

## Proof

At `c = 0` the point `u(0)` and the value `A(0)` are `0`, the translates at `0` of a family
without constant terms are the family, and the recentred series at `0` of a series without
constant term is the series. For discs in one variable, rename the variable along `Unit ≃ Fin 1`,
apply the factor clause in one variable `Fin 1`, and rename back.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by
Bhargav Bhatt and János Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026).
See `NOTICE.md`.
-/

open MvPowerSeries NNReal

noncomputable section

universe u

namespace Singularity

namespace Model

open Polydisc

section Everywhere

variable {P : Type u} [Field P] (w : Valuation P ℝ≥0) {j : ℕ}

/-- `(u, A)` is a leaf of `Z` over the curve `U` at every point: `u` and `A` are integral without
constant terms, and for every `|c| < 1` the recentred series `u_m(c + T) - u_m(c)` and
`A(c + T) - A(c)` form a leaf disc of the translates of `Z` at the point `u(c)` over the recentred
curve `U_m(A(c) + T) - U_m(A(c))`.

Not vacuous: for `Z = X` and `U` integral without constant terms, `(U, T)` is a leaf at every
point, since the translates of `X` are `X` and the factor clause holds with `θ = f`. -/
structure IsLeafEverywhere (Z : Fin j → MvPowerSeries (Fin j) P) (U u : Fin j → PowerSeries P)
    (A : PowerSeries P) : Prop where
  u_integral : ∀ m, PowerSeries.constantCoeff (u m) = 0 ∧ HasIntegralCoeffs w (u m)
  A_integral : PowerSeries.constantCoeff A = 0 ∧ HasIntegralCoeffs w A
  leaf : ∀ c : P, w c < 1 →
    IsLeafDisc w (shiftTail w (fun m => valueAt w (fun _ : Unit => c) (u m)) Z)
      (fun m => recentreTail w (valueAt w (fun _ : Unit => c) A) (U m))
      (fun m => recentreTail w c (u m)) (recentreTail w c A)

variable {w}

/-- **The leaf at the origin.** A leaf of `Z` over `U` at every point is a leaf disc of `Z` over
`U`, when `Z` and `U` have no constant terms. -/
theorem IsLeafEverywhere.leafDisc {Z : Fin j → MvPowerSeries (Fin j) P}
    {U u : Fin j → PowerSeries P} {A : PowerSeries P} (h : IsLeafEverywhere w Z U u A)
    (hZ : ∀ m, constantCoeff (Z m) = 0) (hU : ∀ m, PowerSeries.constantCoeff (U m) = 0) :
    IsLeafDisc w Z U u A := by
  have h0 : ∀ f : PowerSeries P, PowerSeries.constantCoeff f = 0 →
      valueAt w (fun _ : Unit => (0 : P)) f = 0 := fun f hf =>
    (hasValueAt_zero f).valueAt_eq.trans hf
  have hu0 : (fun m => valueAt w (fun _ : Unit => (0 : P)) (u m)) = 0 :=
    funext fun m => h0 _ (h.u_integral m).1
  have hU0 : (fun m => recentreTail w 0 (U m)) = U := funext fun m => recentreTail_zero (hU m)
  have hu' : (fun m => recentreTail w 0 (u m)) = u :=
    funext fun m => recentreTail_zero (h.u_integral m).1
  have hc := h.leaf 0 (by simp)
  rwa [hu0, shiftTail_zero hZ, h0 A h.A_integral.1, hU0, hu', recentreTail_zero h.A_integral.1]
    at hc

/-- **The factor clause in one variable.** An integral solution `(a, f)` of `W(a) = U(f)` by
series in one variable, without constant terms, over an isometric extension, is
`(u(θ), A(θ))` for an integral series `θ` in one variable without constant term. -/
theorem IsLeafDisc.factor_powerSeries {W : Fin j → MvPowerSeries (Fin j) P}
    {U u : Fin j → PowerSeries P} {A : PowerSeries P} (h : IsLeafDisc w W U u A)
    (Q : Type u) [Field Q] (w' : Valuation Q ℝ≥0) (i : P →+* Q) (hi : ∀ x, w' (i x) = w x)
    (a : Fin j → PowerSeries Q) (f : PowerSeries Q)
    (ha : ∀ m, PowerSeries.constantCoeff (a m) = 0 ∧ HasIntegralCoeffs w' (a m))
    (hf0 : PowerSeries.constantCoeff f = 0) (hfi : HasIntegralCoeffs w' f)
    (hWU : ∀ m, subst a (MvPowerSeries.map i (W m)) =
      PowerSeries.subst f (PowerSeries.map i (U m))) :
    ∃ θ : PowerSeries Q, PowerSeries.constantCoeff θ = 0 ∧ HasIntegralCoeffs w' θ ∧
      PowerSeries.subst θ (PowerSeries.map i A) = f ∧
      ∀ m, a m = PowerSeries.subst θ (PowerSeries.map i (u m)) := by
  set e : Unit ≃ Fin 1 := Equiv.ofUnique Unit (Fin 1)
  have hint : ∀ {σ τ : Type} (e' : σ ≃ τ) (g : MvPowerSeries σ Q), HasIntegralCoeffs w' g →
      HasIntegralCoeffs w' (MvPowerSeries.rename e' g) := fun e' g hg v => by
    rw [coeff_rename_equiv]
    exact hg _
  have hinv : ∀ g : MvPowerSeries Unit Q,
      MvPowerSeries.rename e.symm (MvPowerSeries.rename e g) = g := fun g => by
    rw [MvPowerSeries.rename_rename, Equiv.symm_comp_self, MvPowerSeries.rename_id_apply]
  have hsa : HasSubst a := hasSubst_of_constantCoeff_zero fun m => (ha m).1
  obtain ⟨θ, hθ0, hθi, hθA, hθu⟩ := h.factor Q w' i hi 1
    (fun m => MvPowerSeries.rename e (a m)) (MvPowerSeries.rename e f)
    (fun m => ⟨(constantCoeff_rename e (a m)).trans (ha m).1, hint e _ (ha m).2⟩)
    ((constantCoeff_rename e f).trans hf0) (hint e _ hfi) fun m => by
      rw [← rename_subst_equiv e hsa, hWU m]
      exact rename_subst_equiv e (hasSubst_of_constantCoeff_zero fun _ => hf0 :
        HasSubst fun _ : Unit => f) _
  have hθs : HasSubst fun _ : Unit => θ := hasSubst_of_constantCoeff_zero fun _ => hθ0
  refine ⟨MvPowerSeries.rename e.symm θ, (constantCoeff_rename e.symm θ).trans hθ0,
    hint e.symm θ hθi, ?_, fun m => ?_⟩
  · calc PowerSeries.subst (MvPowerSeries.rename e.symm θ) (PowerSeries.map i A)
        = MvPowerSeries.rename e.symm (PowerSeries.subst θ (PowerSeries.map i A)) :=
          (rename_subst_equiv e.symm hθs _).symm
      _ = MvPowerSeries.rename e.symm (MvPowerSeries.rename e f) := congrArg _ hθA
      _ = f := hinv f
  · calc a m = MvPowerSeries.rename e.symm (MvPowerSeries.rename e (a m)) := (hinv _).symm
      _ = MvPowerSeries.rename e.symm (PowerSeries.subst θ (PowerSeries.map i (u m))) :=
          congrArg _ (hθu m)
      _ = PowerSeries.subst (MvPowerSeries.rename e.symm θ) (PowerSeries.map i (u m)) :=
          rename_subst_equiv e.symm hθs _

end Everywhere

end Model

end Singularity
