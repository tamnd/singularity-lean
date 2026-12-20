/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Level.BaseJacobian
import Singularity.Flows.Proof.Level.Isometric.BaseOnly
import Singularity.Flows.Proof.Wound.LineFlow

/-!
# Moving discs along the orbit of a line flow

This file is part of item R-W of the plan for Statement F (issue #1434). It gives two steps of the
proof that the leaf fibre of a level is a universal fibre.

* `Singularity.LineFlows.IsLineFlow.subst_map_orbit`: let `φ` be a line flow for the coordinates
  `β` in the direction `i` with speed `λ`, and let `U` be the orbit of the origin, parametrised by
  one variable. For a ring map `ι` and a series `g` without constant term, the coordinates of the
  disc `U(g)`, with coefficients mapped by `ι`, are `β_m(U(g)) = β_m(0) + λ g` for `m = i` and the
  constant `β_m(0)` otherwise.
* `Singularity.Model.LevelData.eq_of_subst_β_eq`: over a state frame, two families `a` and `a'`
  without constant terms on which every `β_m` of a level takes the same value are equal.

## Proof

For the orbit, substitution composes: `β_m(U(g))` is `β_m(U)` with `g` put in for the parameter.
The coordinates along the orbit are `β_m(U) = β_m(0) + λ X` for `m = i` and `β_m(0)` otherwise,
and mapping coefficients commutes with substitution.

For injectivity, the Jacobian of `β` has constant absolute value over a state frame, so its
constant term, the determinant of the linear part of `β`, is not zero, and it stays nonzero under a
map of fields. Substitution into a family whose linear part is invertible is injective on families
without constant terms.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal

universe u

namespace Singularity

namespace LineFlows

variable {P Q σ τ : Type*} [Field P] [Field Q] [Finite σ] [DecidableEq σ]
  {w : Valuation P ℝ≥0} {β : σ → MvPowerSeries σ P} {i : σ} {lam : P}
  {φ : σ → MvPowerSeries (Option σ) P}

/-- **Coordinates of a disc on the orbit.** Let `φ` be a line flow for `β` in the direction `i`
with speed `λ`, and `U` the orbit of the origin in one variable. For a ring map `ι` and a series
`g` without constant term, put `g` into the images of the `U_l` under `ι`. Then `β_i`, mapped by
`ι`, takes the value `ι(β_i(0)) + ι(λ) g` there, and every other `β_m` the constant `ι(β_m(0))`. -/
theorem IsLineFlow.subst_map_orbit (h : IsLineFlow w β i lam φ) (ι : P →+* Q)
    {g : MvPowerSeries τ Q} (hg : constantCoeff g = 0) (m : σ) :
    subst (fun l => PowerSeries.subst g (PowerSeries.map ι (orbit φ PowerSeries.X l)))
        (map ι (β m)) =
      C (ι (constantCoeff (β m))) + if m = i then C (ι lam) * g else 0 := by
  have hX : constantCoeff (PowerSeries.X : PowerSeries P) = 0 := PowerSeries.constantCoeff_X
  have hG : HasSubst fun _ : Unit => g := hasSubst_of_constantCoeff_zero fun _ => hg
  have hO : HasSubst (orbit φ (PowerSeries.X : PowerSeries P)) :=
    hasSubst_of_constantCoeff_zero (h.constantCoeff_orbit hX)
  have hU : HasSubst fun l => map ι (orbit φ (PowerSeries.X : PowerSeries P) l) :=
    hasSubst_of_constantCoeff_zero fun l => by
      rw [constantCoeff_map, h.constantCoeff_orbit hX, map_zero]
  have e : subst (fun _ : Unit => g)
      (subst (fun l => map ι (orbit φ (PowerSeries.X : PowerSeries P) l)) (map ι (β m))) =
      subst (fun l => PowerSeries.subst g (PowerSeries.map ι (orbit φ PowerSeries.X l)))
        (map ι (β m)) :=
    subst_comp_subst_apply hU hG _
  rw [← e, ← map_subst hO, h.subst_orbit hX m, map_add, map_C, subst_add hG, subst_C]
  congr 1
  split_ifs
  · rw [map_mul, map_C, subst_mul hG, subst_C, PowerSeries.X, map_X, subst_X hG]
  · rw [map_zero, ← coe_substAlgHom hG, map_zero]

end LineFlows

namespace Model

open Polydisc

variable {k K P : Type u} [Field k] [Field K] [Field P] [Algebra k K] [Algebra k P] {p : ℕ}
  [ExpChar P p] {w : Valuation P ℝ≥0} {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ}
  {hj : j ≤ n} {κ : QuotientKind}

/-- **The factor `β` separates discs.** Over a state frame, let `a` and `a'` be families of
series without constant terms over a field `Q` with a ring map `ι` from `P`. If every `β_m` of
the level, with coefficients mapped by `ι`, takes the same value at `a` and at `a'`, then
`a = a'`. -/
theorem LevelData.eq_of_subst_β_eq [CharP K p] {v : Valuation K ℝ≥0} {s : ℕ}
    (hS : StateFrame k p v t s) (Y : LevelData p w η t j hj κ) {Q : Type*} [Field Q]
    (ι : P →+* Q) {σ : Type*} {a a' : Fin j → MvPowerSeries σ Q}
    (ha : ∀ l, constantCoeff (a l) = 0) (ha' : ∀ l, constantCoeff (a' l) = 0)
    (h : ∀ m, subst a (map ι (Y.β m)) = subst a' (map ι (Y.β m))) : a = a' := by
  have : CharP P p := charP_of_injective_ringHom (η : K →+* P).injective p
  have : Fact p.Prime :=
    ⟨(expChar_is_prime_or_one P p).resolve_right (CharP.char_ne_one P p)⟩
  have : CharP Y.T.K' p := RingHom.charP Y.T.K'.subtype Subtype.val_injective p
  have : CharP Y.P₀ p := RingHom.charP Y.i₀.toRingHom Y.i₀.toRingHom.injective p
  have := Y.isLarge₀.isAlgClosed
  have hd := (Y.hasConstantNorm_jacobian_β hS).1
  rw [constantCoeff_jacobian] at hd
  refine eq_of_subst_eq_of_isUnit (fun m => map ι (Y.β m)) ?_ ha ha' h
  have e : (Matrix.of fun b m : Fin j => coeff (Finsupp.single m 1) (map ι (Y.β b))) =
      ι.mapMatrix (Matrix.of fun b m : Fin j => coeff (Finsupp.single m 1) (Y.β b)) := by
    ext b m
    simp [coeff_map]
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, e, ← RingHom.map_det]
  exact (map_ne_zero ι).2 hd

end Model

end Singularity
