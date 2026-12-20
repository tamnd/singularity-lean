/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Wound.LeafFibre
import Singularity.Flows.Proof.Level.Isometric.BaseDescentFibre

/-!
# The leaf fibre and the base members

Part of the descent on levels in the plan for Statement F (issue #1434, Handbook Section 19.3).
This file proves two steps of the leaf route stated in `Proof/Wound/LeafFibre.lean`.

The leaf substitution of a leaf disc `(u, A)` has entries without constant terms, since the `u_m`
have none. So it is a substitution, and substituting it into the virtual coordinates `Φ` of the
model is a map of `k`-algebras on the model field: this is `Singularity.Model.ExistsLeafFibre`.

For a base member `t_m` with `m < j`, the series `Φ(t_m)` is `β_m(W)` in the first `j + 1`
variables. On these variables the leaf substitution is `u(Z_0)`, and `W(u) = U(A)` for the orbit
`U` of the origin under the line flow. Along this orbit `β_m` does not move for `m ≠ j`, so the
leaf fibre sends `t_m` to the constant term `η(t_m)` of `β_m`: this is
`Singularity.Model.LeafFibreFixesBase`.

## Main results

* `Singularity.Model.hasSubst_leafSubst`: the leaf substitution is a substitution.
* `Singularity.Model.LevelData.leafFibre_base_eq`: a map of the model field that is the leaf
  substitution of `Φ` sends `t_m`, `m < j`, to `η(t_m)`.
* `Singularity.Model.existsLeafFibre`: the step `ExistsLeafFibre` holds.
* `Singularity.Model.leafFibreFixesBase`: the step `LeafFibreFixesBase` holds.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav
Bhatt and János Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See
`NOTICE.md`.
-/

open MvPowerSeries NNReal

universe u

namespace Singularity

namespace Model

open Polydisc Hull

section Subst

variable {P : Type u} [Field P] {n j : ℕ} (hj : j + 1 ≤ n) {u : Fin (j + 1) → PowerSeries P}

/-- Every entry of the leaf substitution has constant term `0` when every `u_m` has. -/
theorem constantCoeff_leafSubst (hu : ∀ m, PowerSeries.constantCoeff (u m) = 0) (m : Fin n) :
    constantCoeff (leafSubst hj u m) = 0 := by
  dsimp only [leafSubst]
  split_ifs
  · exact PowerSeries.constantCoeff_subst_eq_zero (constantCoeff_X _) _ (hu _)
  · exact constantCoeff_X _

/-- The leaf substitution of a family `u` without constant terms is a substitution. -/
theorem hasSubst_leafSubst (hu : ∀ m, PowerSeries.constantCoeff (u m) = 0) :
    HasSubst (leafSubst hj u) :=
  hasSubst_of_constantCoeff_zero (constantCoeff_leafSubst hj hu)

/-- On the variable `X_m`, `m ≤ j`, the leaf substitution is `u_m(Z_0)`. -/
theorem leafSubst_castLE (m : Fin (j + 1)) :
    leafSubst hj u (Fin.castLE hj m) =
      PowerSeries.subst (X ⟨0, by omega⟩ : MvPowerSeries (Fin (n - j)) P) (u m) := by
  dsimp only [leafSubst]
  exact dite_eq_left (Nat.le_of_lt_succ m.2)

end Subst

section Base

variable {k K P : Type u} [Field k] [Field K] [Field P] [Algebra k K] [Algebra k P] {p : ℕ}
  [ExpChar P p] {w : Valuation P ℝ≥0} {η : K →ₐ[k] P} {n j : ℕ} {t : Fin n → K}

/-- **The leaf fibre fixes the base members.** Let `(u, A)` be a leaf disc of the quotient
coordinates over the orbit of a line flow, and let `Ψ₀` be a map of the model field that is the
leaf substitution of the virtual coordinates. Then `Ψ₀` sends `t_m`, `m ≤ j` with `m ≠ j`, to the
constant `η(t_m)`. -/
theorem LevelData.leafFibre_base_eq {hj : j + 1 ≤ n} (Y : LevelData p w η t (j + 1) hj .flat)
    (L : LineFlow Y) {u : Fin (j + 1) → PowerSeries P} {A : PowerSeries P}
    (hL : IsLeafDisc w Y.W (LineFlows.orbit L.φ (PowerSeries.X : PowerSeries P)) u A)
    (Ψ₀ : Y.S.M →ₐ[k] MvPowerSeries (Fin (n - j)) P)
    (hΨ : ∀ h : Y.S.M, Ψ₀ h = subst (leafSubst hj u) (Y.S.Φ h)) (m : Fin (j + 1))
    (hm : m ≠ Fin.last j) :
    Ψ₀ ⟨t (Fin.castLE hj m), Y.S.base_mem ⟨Fin.castLE hj m, m.2⟩⟩ =
      C (η (t (Fin.castLE hj m))) := by
  have hWs : HasSubst Y.W := hasSubst_of_constantCoeff_zero fun l =>
    (Y.isQuotientCoordinates.isQuotientPolydisc.1 l).2
  have hus : HasSubst u := hasSubst_of_constantCoeff_zero fun l => (hL.u_integral l).1
  have hUs : HasSubst (LineFlows.orbit L.φ (PowerSeries.X : PowerSeries P)) :=
    hasSubst_of_constantCoeff_zero fun l =>
      L.isLineFlow.constantCoeff_orbit (constantCoeff_X _) l
  have hZ : PowerSeries.HasSubst (X ⟨0, by omega⟩ : MvPowerSeries (Fin (n - j)) P) :=
    PowerSeries.HasSubst.X _
  have hA : PowerSeries.HasSubst A := PowerSeries.HasSubst.of_constantCoeff_zero' hL.A_integral.1
  have hZu : ∀ g : MvPowerSeries (Fin (j + 1)) P,
      subst (fun b => PowerSeries.subst (X ⟨0, by omega⟩ : MvPowerSeries (Fin (n - j)) P) (u b))
        g = PowerSeries.subst (X ⟨0, by omega⟩ : MvPowerSeries (Fin (n - j)) P) (subst u g) :=
    fun g => by
      simp only [PowerSeries.subst_def]
      exact (subst_comp_subst_apply hus hZ.const g).symm
  have hAU : ∀ g : MvPowerSeries (Fin (j + 1)) P,
      subst (fun l => PowerSeries.subst A (LineFlows.orbit L.φ (PowerSeries.X : PowerSeries P) l))
        g = PowerSeries.subst A (subst (LineFlows.orbit L.φ (PowerSeries.X : PowerSeries P)) g) :=
    fun g => by
      simp only [PowerSeries.subst_def]
      exact (subst_comp_subst_apply hUs hA.const g).symm
  have e1 : (fun b => leafSubst hj u (Fin.castLE hj b)) =
      fun b => PowerSeries.subst (X ⟨0, by omega⟩ : MvPowerSeries (Fin (n - j)) P) (u b) :=
    funext (leafSubst_castLE hj)
  have e2 : (fun l => subst u (Y.W l)) =
      fun l => PowerSeries.subst A (LineFlows.orbit L.φ (PowerSeries.X : PowerSeries P) l) :=
    funext hL.subst_eq
  rw [hΨ, Y.S.Φ_base_eq_extendVars hj m, subst_extendVars hj (hasSubst_leafSubst hj
    fun l => (hL.u_integral l).1), (Y.isQuotientCoordinates.baseMap_eq m).2, e1, hZu,
    subst_comp_subst_apply hWs hus, e2, hAU, ← baseSeries_eq_β Y m,
    L.isLineFlow.subst_orbit (T := (PowerSeries.X : PowerSeries P)) (constantCoeff_X _) m,
    ite_eq_right hm, add_zero]
  simp only [PowerSeries.subst_def, subst_C]
  rw [baseSeries, Y.constantCoeff_tay']

end Base

variable (k : Type u) [Field k] (p : ℕ)

/-- **Leaf fibres exist.** The step `ExistsLeafFibre` holds: the leaf substitution of a leaf disc
is a substitution, and composing it with the virtual coordinates gives the leaf fibre. -/
theorem existsLeafFibre : ExistsLeafFibre k p := by
  intro _ K _ _ _ v n t s j hj _ _ P _ _ _ w η _ Y _ L u A hL
  have hτ := hasSubst_leafSubst hj fun l => (hL.u_integral l).1
  refine ⟨((substAlgHom hτ).restrictScalars k).comp Y.S.Φ, fun h => ?_⟩
  rw [AlgHom.comp_apply, AlgHom.restrictScalars_apply, coe_substAlgHom]

/-- **The leaf fibre fixes the base.** The step `LeafFibreFixesBase` holds, by
`Singularity.Model.LevelData.leafFibre_base_eq` at `m < j`. -/
theorem leafFibreFixesBase : LeafFibreFixesBase k p := by
  intro _ K _ _ _ v n t s j hj _ _ P _ _ _ w η _ Y _ L u A hL Ψ₀ hΨ m hm
  exact Y.leafFibre_base_eq L hL Ψ₀ hΨ ⟨m, by omega⟩ fun h =>
    Nat.ne_of_lt hm (congrArg Fin.val h)

end Model

end Singularity
