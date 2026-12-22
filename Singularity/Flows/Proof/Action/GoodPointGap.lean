/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Action.LevelCurve
import Singularity.Flows.Proof.Level.BaseTranslateValue

/-!
# Good point data and the gap equation

This file is step 3 of the residue points of item F41 of the plan for Statement F (issue #1434).
Let `Y` be level data and `A` the closure of `K'[η(K)]`. A point `y : A → P` that is bounded and
close to the inclusion on `K'` is the Taylor map `tay'` of `K'` evaluated at the displacement
`a' = y(u) - u`. If moreover `y(η h) = Φ(h)(z)` for a point `z` of the open unit polydisc, the
value `ρ_z` of the Taylor map of the tangent polydisc at `z` agrees with `y` on `η(K)` and with
`ρ_b` on `K'`, where `b` is the value of the base series at `z`. With `δ = a' - b`, evaluated
iterativity gives the gap equation `Σ_α ρ_b(D^α v_m) δ^α = ρ_b(v_m)` for the base members
`v_m = η(t_m)`.

## Main definitions

* `Singularity.Model.LevelData.taylorValueAt`: the value `ρ_z` of the Taylor map of the tangent
  polydisc at a point `z`.
* `Singularity.Model.LevelData.HasPData`: `y(η h) = Φ(h)(z)` for every `h`.
* `Singularity.Model.LevelData.pointShift`, `baseValue`, `gapShift`: the points `a'`, `b`, `δ`.

## Main results

* `Singularity.Model.LevelData.valuation_taylorValueAt_sub_le`: `|ρ_z(e) - e| ≤ r |e|` when
  `|z_i| ≤ r ≤ 1`, so `ρ_z` is an isometry.
* `Singularity.Model.LevelData.hasValueAt_pointShift`: `y = tay'(·)(a')` on `K'`.
* `Singularity.Model.LevelData.taylorValueAt_K'`: `ρ_z = ρ_b` on `K'`.
* `Singularity.Model.LevelData.taylorValueAt_η`: `ρ_z = y` on `η(K)`.
* `Singularity.Model.LevelData.gap_equation`: the gap equation.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal

noncomputable section

universe u

namespace Singularity

namespace Model

open Polydisc Hull Arc

variable {k K P : Type u} [Field k] [Field K] [Field P] [Algebra k K] [Algebra k P] {p : ℕ}
  [ExpChar P p] {w : Valuation P ℝ≥0} {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ}
  {hj : j ≤ n} {κ : QuotientKind}

namespace LevelData

variable (Y : LevelData p w η t j hj κ) {y : Y.T.adjoinClosureSubring →+* P}
  {z₀ : Fin n → P} {z : Fin n ⊕ Fin 0 → P}

/-- The point `(z₀, ())` of the tangent polydisc in `n + 0` variables. -/
def tangentPoint (z₀ : Fin n → P) : Fin n ⊕ Fin 0 → P :=
  Sum.elim z₀ Fin.elim0

theorem inOpenUnitPolydisc_tangentPoint (hz₀ : InOpenUnitPolydisc w z₀) :
    InOpenUnitPolydisc w (tangentPoint z₀)
  | Sum.inl i => hz₀ i
  | Sum.inr i => i.elim0

/-- `ρ_z`: the value at `z` of the Taylor map of the tangent polydisc. -/
def taylorValueAt (hz : InOpenUnitPolydisc w z) : Y.T.KK →+* P :=
  valueRingHom Y.T.isLarge.isSphericallyComplete Y.T.taylor
    (fun x => isUnitBounded_of_le (Y.T.valuation_coeff_taylor_le x)) hz

theorem taylorValueAt_apply (hz : InOpenUnitPolydisc w z) (x : Y.T.KK) :
    Y.taylorValueAt hz x = valueAt w z (Y.T.taylor x) :=
  rfl

/-- The base series have integral coefficients. -/
private theorem hasIntegralCoeffs_base' (i : Fin j) : HasIntegralCoeffs w (Y.T.base i) := by
  classical
  intro u
  rw [Y.T.base_eq, map_sub]
  refine (Valuation.map_sub _ _ _).trans (max_le ((Y.T.valuation_coeff_taylor_le _ u).trans
    (Y.T.valuation_u i).le) ?_)
  rw [coeff_C]
  split_ifs
  · exact (Y.T.valuation_u i).le
  · rw [map_zero]
    exact zero_le

/-- **`ρ_z` is close to the identity.** If `|z_i| ≤ r ≤ 1` for every `i`, then
`|ρ_z(e) - e| ≤ r |e|`. -/
theorem valuation_taylorValueAt_sub_le (hz : InOpenUnitPolydisc w z) {r : ℝ≥0} (hr : r ≤ 1)
    (hzr : ∀ i, w (z i) ≤ r) (e : Y.T.KK) : w (Y.taylorValueAt hz e - e) ≤ r * w e := by
  classical
  by_cases he : (e : P) = 0
  · obtain rfl : e = 0 := Subtype.ext he
    simp
  have hw : w (e : P) ≠ 0 := (Valuation.ne_zero_iff w).2 he
  have hv := ((hasValueAt_valueRingHom Y.T.isLarge.isSphericallyComplete Y.T.taylor
    (fun x => isUnitBounded_of_le (Y.T.valuation_coeff_taylor_le x)) hz e).sub_C (e : P)).C_mul
    (e : P)⁻¹
  have hint : HasIntegralCoeffs w (C (e : P)⁻¹ * (Y.T.taylor e - C (e : P))) := fun u => by
    rw [coeff_C_mul, map_mul, map_inv₀, map_sub, coeff_C,
      inv_mul_le_iff₀ (pos_iff_ne_zero.2 hw), mul_one]
    refine (Valuation.map_sub _ _ _).trans (max_le (Y.T.valuation_coeff_taylor_le e u) ?_)
    split_ifs <;> simp
  have h0 : constantCoeff (C (e : P)⁻¹ * (Y.T.taylor e - C (e : P))) = 0 := by
    rw [map_mul, map_sub, Y.T.constantCoeff_taylor, constantCoeff_C, constantCoeff_C, sub_self,
      mul_zero]
  have h := hv.valuation_le_of_constantCoeff_eq_zero hint h0 hr hzr
  rw [map_mul, map_inv₀] at h
  calc w (Y.taylorValueAt hz e - e)
        = w (e : P) * ((w (e : P))⁻¹ * w (Y.taylorValueAt hz e - e)) := by
        rw [← mul_assoc, mul_inv_cancel₀ hw, one_mul]
    _ ≤ w (e : P) * r := by gcongr; exact h
    _ = r * w e := mul_comm _ _

/-- `|ρ_z(e) - e| < |e|` for `e ≠ 0`. -/
theorem valuation_taylorValueAt_sub_lt (hz : InOpenUnitPolydisc w z) {e : Y.T.KK}
    (he : (e : P) ≠ 0) : w (Y.taylorValueAt hz e - e) < w e := by
  obtain ⟨r, hr, hzr⟩ := hz.exists_le
  exact (Y.valuation_taylorValueAt_sub_le hz hr.le hzr e).trans_lt
    (mul_lt_of_lt_one_left (pos_iff_ne_zero.2 ((Valuation.ne_zero_iff w).2 he)) hr)

/-- **`ρ_z` is an isometry.** -/
theorem valuation_taylorValueAt (hz : InOpenUnitPolydisc w z) (e : Y.T.KK) :
    w (Y.taylorValueAt hz e) = w e := by
  by_cases he : (e : P) = 0
  · obtain rfl : e = 0 := Subtype.ext he
    simp
  exact Valuation.map_eq_of_sub_lt w (Y.valuation_taylorValueAt_sub_lt hz he)

/-- `|ρ_z(e) - e| < 1` for `|e| ≤ 1`. -/
theorem valuation_taylorValueAt_sub_lt_one (hz : InOpenUnitPolydisc w z) {e : Y.T.KK}
    (he : w (e : P) ≤ 1) : w (Y.taylorValueAt hz e - e) < 1 := by
  obtain ⟨r, hr, hzr⟩ := hz.exists_le
  exact (Y.valuation_taylorValueAt_sub_le hz hr.le hzr e).trans_lt
    ((mul_le_of_le_one_right zero_le he).trans_lt hr)

/-- **Point data.** The point `y` takes `η(h)` to the value of `Φ(h)` at the point `z₀` of the
open unit polydisc. -/
def HasPData (y : Y.T.adjoinClosureSubring →+* P) (z₀ : Fin n → P) : Prop :=
  InOpenUnitPolydisc w z₀ ∧
    ∀ h, HasValueAt w z₀ (Y.T.Φ h) (y ⟨η h, Y.T.map_mem_adjoinClosureSubring h⟩)

/-- `a'`: the displacement `y(u_i) - u_i` of the `p`-basis of `K'`. -/
def pointShift (y : Y.T.adjoinClosureSubring →+* P) : Fin j → P :=
  fun i => y ⟨Y.T.u i, Y.T.K'_le_adjoinClosureSubring (Y.T.u i).2⟩ - Y.T.u i

/-- `b`: the value of the base series at `(z₀, ())`. -/
def baseValue (z₀ : Fin n → P) : Fin j → P :=
  fun i => valueAt w (tangentPoint z₀) (Y.T.base i)

/-- `δ = a' - b`. -/
def gapShift (y : Y.T.adjoinClosureSubring →+* P) (z₀ : Fin n → P) : Fin j → P :=
  fun i => Y.pointShift y i - Y.baseValue z₀ i

theorem inOpenUnitPolydisc_pointShift
    (hy : IsBoundedCloseToInclusion w Y.T.K' Y.T.adjoinClosureSubring y) :
    InOpenUnitPolydisc w (Y.pointShift y) := fun i => by
  obtain ⟨c, hc, hcl⟩ := hy.2
  have h := hcl ⟨Y.T.u i, Y.T.K'_le_adjoinClosureSubring (Y.T.u i).2⟩ (Y.T.u i).2
  rw [show w ((Y.T.u i : P)) = 1 from Y.T.valuation_u i, mul_one] at h
  exact h.trans_lt hc

theorem inOpenUnitPolydisc_baseValue (hz₀ : InOpenUnitPolydisc w z₀) :
    InOpenUnitPolydisc w (Y.baseValue z₀) :=
  inOpenUnitPolydisc_valueAt_of_constantCoeff Y.T.isLarge.isSphericallyComplete
    Y.hasIntegralCoeffs_base' Y.T.constantCoeff_base (inOpenUnitPolydisc_tangentPoint hz₀)

theorem inOpenUnitPolydisc_gapShift
    (hy : IsBoundedCloseToInclusion w Y.T.K' Y.T.adjoinClosureSubring y)
    (hz₀ : InOpenUnitPolydisc w z₀) : InOpenUnitPolydisc w (Y.gapShift y z₀) := fun i =>
  (w.map_sub _ _).trans_lt
    (max_lt (Y.inOpenUnitPolydisc_pointShift hy i) (Y.inOpenUnitPolydisc_baseValue hz₀ i))

/-- **`y = ρ_{a'}` on `K'`.** -/
theorem hasValueAt_pointShift [Fact p.Prime] [CharP P p]
    (hy : IsBoundedCloseToInclusion w Y.T.K' Y.T.adjoinClosureSubring y) (g : Y.T.K') :
    HasValueAt w (Y.pointShift y) (Y.tay' g) (y ⟨g, Y.T.K'_le_adjoinClosureSubring g.2⟩) := by
  have : CharP Y.T.K' p := RingHom.charP Y.T.K'.subtype Subtype.val_injective p
  obtain ⟨c, hc, hcl⟩ := hy.2
  let ι : Y.T.K' →+* Y.T.adjoinClosureSubring :=
    { toFun := fun g => ⟨g, Y.T.K'_le_adjoinClosureSubring g.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  rw [Y.tay'_eq_taylorMap_u]
  exact Y.T.isOrthonormalPBasis_u.hasValueAt_taylorMap_of_close Y.T.isLarge.isSphericallyComplete
    (y.comp ι) hc (fun g => hcl (ι g) g.2) g

/-- **`ρ_z = ρ_b` on `K'`.** -/
theorem taylorValueAt_K' (hz₀ : InOpenUnitPolydisc w z₀) (g : Y.T.K') :
    Y.taylorValueAt (inOpenUnitPolydisc_tangentPoint hz₀) ⟨g, Y.T.K'_le g.2⟩ =
      Y.tay'ValueAt (Y.inOpenUnitPolydisc_baseValue hz₀) g := by
  rw [taylorValueAt_apply, Y.taylor_eq_subst_base, tay'ValueAt_apply,
    valueAt_subst Y.T.isLarge.isSphericallyComplete Y.hasIntegralCoeffs_base'
      Y.T.constantCoeff_base (isUnitBounded_of_le (Y.valuation_coeff_tay'_le g))
      (inOpenUnitPolydisc_tangentPoint hz₀)]
  rfl

/-- **`ρ_z = y` on `η(K)`.** -/
theorem taylorValueAt_η (hP : Y.HasPData y z₀) (h : K) :
    Y.taylorValueAt (inOpenUnitPolydisc_tangentPoint hP.1) ⟨η h, Y.T.map_mem_KK h⟩ =
      y ⟨η h, Y.T.map_mem_adjoinClosureSubring h⟩ := by
  rw [taylorValueAt_apply, Y.T.taylor_map, valueAt_subst Y.T.isLarge.isSphericallyComplete
    (fun _ => hasIntegralCoeffs_X w _) (fun _ => constantCoeff_X _)
    (isUnitBounded_of_le (Y.T.valuation_coeff_Φ_le h)) (inOpenUnitPolydisc_tangentPoint hP.1)]
  have hz : (fun m => valueAt w (tangentPoint z₀)
      (X (Sum.inl m) : MvPowerSeries (Fin n ⊕ Fin 0) P)) = z₀ :=
    funext fun m => valueAt_X w _ _
  rw [hz]
  exact (hP.2 h).valueAt_eq

/-- **Evaluated iterativity at `a' = b + δ`.** `Σ_α ρ_b(D^α g) δ^α = y(g)` for `g ∈ K'`. -/
theorem valueAt_gapShift [Fact p.Prime] [CharP P p]
    (hy : IsBoundedCloseToInclusion w Y.T.K' Y.T.adjoinClosureSubring y)
    (hz₀ : InOpenUnitPolydisc w z₀) (g : Y.T.K') :
    valueAt w (Y.gapShift y z₀)
        (Y.T.isOrthonormalPBasis_u.1.1.isRingPBasis.taylorMap
          (Y.tay'ValueAt (Y.inOpenUnitPolydisc_baseValue hz₀)) g) =
      y ⟨g, Y.T.K'_le_adjoinClosureSubring g.2⟩ := by
  rw [Y.valueAt_taylorMap_tay'ValueAt _ (Y.inOpenUnitPolydisc_gapShift hy hz₀) g]
  have hb : (fun i => Y.baseValue z₀ i + Y.gapShift y z₀ i) = Y.pointShift y :=
    funext fun i => add_sub_cancel _ _
  rw [hb]
  exact (Y.hasValueAt_pointShift hy g).valueAt_eq

/-- **The gap equation.** `Σ_α ρ_b(D^α v_m) δ^α = ρ_b(v_m)` for the base members
`v_m = η(t_m)`. -/
theorem gap_equation [Fact p.Prime] [CharP P p]
    (hy : IsBoundedCloseToInclusion w Y.T.K' Y.T.adjoinClosureSubring y) (hP : Y.HasPData y z₀)
    (m : Fin j) :
    valueAt w (Y.gapShift y z₀)
        (Y.T.isOrthonormalPBasis_u.1.1.isRingPBasis.taylorMap
          (Y.tay'ValueAt (Y.inOpenUnitPolydisc_baseValue hP.1)) (Y.baseK' m)) =
      Y.tay'ValueAt (Y.inOpenUnitPolydisc_baseValue hP.1) (Y.baseK' m) := by
  rw [Y.valueAt_gapShift hy hP.1, ← Y.taylorValueAt_K' hP.1]
  exact (Y.taylorValueAt_η hP (t (Fin.castLE hj m))).symm

end LevelData

end Model

end Singularity
