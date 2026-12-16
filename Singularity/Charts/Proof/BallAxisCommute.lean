/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.MvPowerSeries.Rename
import Singularity.Charts.Proof.BallLaw
import Singularity.Charts.Rescaled
import Singularity.Frames.Hartogs.Substitution

/-!
# A ball and an axis commute up to a change of variables

Let `q` be a coordinate ball on the coordinates `ξ` of a chart (item PC.9 of #1432, `Charts.IsCoordinateBall`), and let `θ : L → L⟦T⟧` be an axis: a `k`-algebra map with constant coefficient the identity that moves the coordinates as `θ(ξ_i) = ξ_i + λ_i w_i` with `w_i(0) = 0`, where `λ_i` is the scale of the ball (`Charts.coordScale`). The axes of the chain flows and of the torus of a kept chart are of this form. Applying `q` to the coefficients of `θ(f)` gives `θ(q(f))` up to the change of variables

  `X_i ↦ Y_i = (X_i + (1 + [ε_i] X_i) q(w_i) - w_i(T)) / (1 + [ε_i] w_i(T))`,

on a separable chart, by the uniqueness of algebra maps on a separating transcendence basis (`Polydisc.algHom_ext_of_isSeparable`), as for the law of the ball (`Charts.IsCoordinateBall.ballCompose_eq`). No normalization of `q` is assumed.

The series in `T` are written over the variable type `Unit`. Both composites are flattened by `Algebra.joinAlgHom`, one in the variables `X ⊕ T` and one in `T ⊕ X`; the substitution sends `T` to `T` and `X_i` to `Y_i`.

The integrality of the new variables over a kept ring is in `Singularity.Charts.Proof.BallAxisKept`.

## Main definitions and results

* `Charts.axisBallVars`, `Charts.axisVars`: the new variables `Y_i`, and the substitution `T ↦ T`, `X_i ↦ Y_i`.
* `Charts.axisCompose`, `Charts.axisSubst`: `q` applied after `θ`, and `θ` applied after `q` followed by the substitution.
* `Charts.IsCoordinateBall.axisCompose_eq`: the two agree on a separable chart, and `Charts.IsCoordinateBall.coeff_axis_eq` is the same statement in coefficients.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries Finsupp

universe u

namespace Singularity.Charts

section Rename

variable {σ τ R : Type*} [CommRing R]

/-- A series in the inner variables, seen as a constant nested series and flattened, is the series renamed. -/
theorem joinAlgHom_C_eq_rename [Finite σ] (p : MvPowerSeries σ R) :
    Algebra.joinAlgHom σ τ R (C p) = rename Sum.inl p := by
  classical
  ext E
  obtain ⟨⟨x, y⟩, rfl⟩ := sumFinsuppEquivProdFinsupp.symm.surjective E
  rw [Algebra.coeff_joinAlgHom, coeff_C]
  have h := coeff_rename_inl (τ := τ) p x y
  split_ifs with hy
  · exact (h.trans (ite_eq_left hy)).symm
  · rw [map_zero]
    exact (h.trans (ite_eq_right hy)).symm

theorem subst_joinAlgHom_C [Finite σ] {υ : Type*} {S : σ ⊕ τ → MvPowerSeries υ R}
    (hS : HasSubst S) (p : MvPowerSeries σ R) :
    subst S (Algebra.joinAlgHom σ τ R (C p)) = subst (S ∘ Sum.inl) p := by
  rw [joinAlgHom_C_eq_rename, rename_eq_subst, subst_comp_subst_apply (HasSubst.X_comp _) hS]
  congr 1
  funext i
  exact subst_X hS (Sum.inl i)

theorem constantCoeff_joinAlgHom (p : MvPowerSeries τ (MvPowerSeries σ R)) :
    constantCoeff (Algebra.joinAlgHom σ τ R p) = constantCoeff (constantCoeff p) := by
  have h0 : (0 : σ ⊕ τ →₀ ℕ) = sumFinsuppEquivProdFinsupp.symm (0, 0) := by
    ext (j | j) <;> simp
  rw [← coeff_zero_eq_constantCoeff_apply, h0, Algebra.coeff_joinAlgHom,
    coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply]

end Rename

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ] {d : ℕ}
  {L : IntermediateField k (HahnSeries ℝ κ)} {ξ : Fin d → L} {ε : Fin d → Bool}
  {q : L →ₐ[k] MvPowerSeries (Fin d) L} {θ : L →ₐ[k] MvPowerSeries Unit L}
  {w : Fin d → MvPowerSeries Unit L}

section Commute

/-- The unit `1 + [ε_i] w_i` by which the axis moves the scale `λ_i`. -/
noncomputable def axisUnit (ε : Fin d → Bool) (w : Fin d → MvPowerSeries Unit L) (i : Fin d) :
    MvPowerSeries Unit L :=
  1 + if ε i then w i else 0

variable (ε q) in
/-- The new variables `Y_i = (X_i + (1 + [ε_i] X_i) q(w_i) - w_i(T)) / (1 + [ε_i] w_i(T))`, in the variables `X ⊕ T`. -/
noncomputable def axisBallVars (w : Fin d → MvPowerSeries Unit L) (i : Fin d) :
    MvPowerSeries (Fin d ⊕ Unit) L :=
  (X (Sum.inl i) + (1 + if ε i then X (Sum.inl i) else 0) *
      Algebra.joinAlgHom (Fin d) Unit L (mapAlgHom q (w i)) - rename Sum.inr (w i)) *
    rename Sum.inr (axisUnit ε w i)⁻¹

variable (ε q) in
/-- The substitution `T ↦ T`, `X_i ↦ Y_i`, from the variables `T ⊕ X` to `X ⊕ T`. -/
noncomputable def axisVars (w : Fin d → MvPowerSeries Unit L) :
    Unit ⊕ Fin d → MvPowerSeries (Fin d ⊕ Unit) L :=
  Sum.elim (fun t => X (Sum.inr t)) (axisBallVars ε q w)

theorem constantCoeff_axisBallVars (hw0 : ∀ i, constantCoeff (w i) = 0) (i : Fin d) :
    constantCoeff (axisBallVars ε q w i) = 0 := by
  have hc : coeff (0 : Unit →₀ ℕ) (w i) = 0 := by rw [coeff_zero_eq_constantCoeff_apply, hw0]
  have h : constantCoeff (Algebra.joinAlgHom (Fin d) Unit L (mapAlgHom q (w i))) = 0 := by
    rw [constantCoeff_joinAlgHom, mapAlgHom_apply, ← coeff_zero_eq_constantCoeff_apply (φ := map _ _),
      coeff_map, hc, map_zero, map_zero]
  simp [axisBallVars, h, hw0]

theorem axisVars_inr (i : Fin d) : axisVars ε q w (Sum.inr i) = axisBallVars ε q w i := rfl

theorem constantCoeff_axisVars (hw0 : ∀ i, constantCoeff (w i) = 0) (s : Unit ⊕ Fin d) :
    constantCoeff (axisVars ε q w s) = 0 := by
  rcases s with t | i
  · simp [axisVars]
  · exact constantCoeff_axisBallVars hw0 i

variable (ε q) in
theorem hasSubst_axisVars (hw0 : ∀ i, constantCoeff (w i) = 0) : HasSubst (axisVars ε q w) :=
  hasSubst_of_constantCoeff_zero (constantCoeff_axisVars hw0)

variable (q) in
/-- `q` applied to the coefficients of `θ(f)`, as a series in `X ⊕ T`. -/
noncomputable def axisCompose (θ : L →ₐ[k] MvPowerSeries Unit L) :
    L →ₐ[k] MvPowerSeries (Fin d ⊕ Unit) L :=
  ((Algebra.joinAlgHom (Fin d) Unit L).restrictScalars k).comp ((mapAlgHom q).comp θ)

variable (q) in
/-- `θ` applied to the coefficients of `q(f)`, flattened in `T ⊕ X`, with `T ↦ T` and `X_i ↦ Y_i`. -/
noncomputable def axisSubst (hS : HasSubst (axisVars ε q w)) (θ : L →ₐ[k] MvPowerSeries Unit L) :
    L →ₐ[k] MvPowerSeries (Fin d ⊕ Unit) L :=
  ((substAlgHom hS).restrictScalars k).comp
    (((Algebra.joinAlgHom Unit (Fin d) L).restrictScalars k).comp ((mapAlgHom θ).comp q))

theorem coeff_axisCompose (f : L) (x : Fin d →₀ ℕ) (l : Unit →₀ ℕ) :
    coeff (sumFinsuppEquivProdFinsupp.symm (x, l)) (axisCompose q θ f) =
      coeff x (q (coeff l (θ f))) := by
  rw [axisCompose, AlgHom.comp_apply, AlgHom.restrictScalars_apply, Algebra.coeff_joinAlgHom,
    AlgHom.comp_apply, mapAlgHom_apply, coeff_map, AlgHom.coe_toRingHom]

theorem IsCoordinateBall.constantCoeff_axisCompose (hq : IsCoordinateBall ξ ε q)
    (hθ0 : ∀ f, constantCoeff (θ f) = f) (f : L) : constantCoeff (axisCompose q θ f) = f := by
  rw [axisCompose, AlgHom.comp_apply, AlgHom.restrictScalars_apply, constantCoeff_joinAlgHom,
    AlgHom.comp_apply, mapAlgHom_apply, constantCoeff_map, AlgHom.coe_toRingHom, hθ0,
    hq.constantCoeff_eq]

theorem IsCoordinateBall.constantCoeff_axisSubst (hq : IsCoordinateBall ξ ε q)
    (hθ0 : ∀ f, constantCoeff (θ f) = f) (hw0 : ∀ i, constantCoeff (w i) = 0) (f : L) :
    constantCoeff (axisSubst q (hasSubst_axisVars ε q hw0) θ f) = f := by
  rw [axisSubst, AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.comp_apply,
    AlgHom.restrictScalars_apply, AlgHom.restrictScalars_apply, coe_substAlgHom]
  set p := Algebra.joinAlgHom Unit (Fin d) L (mapAlgHom θ (q f))
  have hp : constantCoeff p = f := by
    rw [constantCoeff_joinAlgHom, mapAlgHom_apply, constantCoeff_map, AlgHom.coe_toRingHom,
      hq.constantCoeff_eq, hθ0]
  have hz : constantCoeff (p - C f) = 0 := by rw [map_sub, hp, constantCoeff_C, sub_self]
  have hsplit : p = C f + (p - C f) := by ring
  rw [hsplit, subst_add (hasSubst_axisVars ε q hw0), map_add,
    constantCoeff_subst_eq_zero (hasSubst_axisVars ε q hw0) (constantCoeff_axisVars hw0) hz,
    add_zero, subst_C, constantCoeff_C]

/-- The axis moves the scale `λ_i` by the unit `1 + [ε_i] w_i`. -/
theorem map_coordScale_axis (hw : ∀ i, θ (ξ i) = C (ξ i) + C (coordScale ξ ε i) * w i)
    (i : Fin d) : θ (coordScale ξ ε i) = C (coordScale ξ ε i) * axisUnit ε w i := by
  unfold axisUnit
  by_cases hi : ε i
  · simp only [coordScale, hi, ↓reduceIte]
    rw [hw i]
    simp only [coordScale, hi, ↓reduceIte]
    ring
  · simp [coordScale, hi]

theorem substAlgHom_axisVars_joinAlgHom_C (hS : HasSubst (axisVars ε q w))
    (p : MvPowerSeries Unit L) :
    substAlgHom hS (Algebra.joinAlgHom Unit (Fin d) L (C p)) = rename Sum.inr p := by
  rw [coe_substAlgHom, subst_joinAlgHom_C hS, rename_eq_subst]
  rfl

theorem IsCoordinateBall.axisCompose_coord (hq : IsCoordinateBall ξ ε q)
    (hw : ∀ i, θ (ξ i) = C (ξ i) + C (coordScale ξ ε i) * w i)
    (hw0 : ∀ i, constantCoeff (w i) = 0) (i : Fin d) :
    axisCompose q θ (ξ i) = axisSubst q (hasSubst_axisVars ε q hw0) θ (ξ i) := by
  have hJ : Algebra.joinAlgHom (Fin d) Unit L (C (q (coordScale ξ ε i))) =
      C (coordScale ξ ε i) * (1 + if ε i then X (Sum.inl i) else 0) := by
    rw [hq.map_coordScale i]
    split_ifs <;> simp [Algebra.joinAlgHom_C, Algebra.joinAlgHom_C_X]
  have hU : rename (Sum.inr : Unit → Fin d ⊕ Unit) (axisUnit ε w i) *
      rename Sum.inr (axisUnit ε w i)⁻¹ = 1 := by
    rw [← map_mul, MvPowerSeries.mul_inv_cancel, map_one]
    simp only [axisUnit, map_add, map_one]
    split_ifs <;> simp [hw0]
  have key : ∀ {A : Type _} [CommRing A] (a b x e v v' u u' : A), u * u' = 1 →
      a + b * x + b * e * v = a + b * v' + b * u * ((x + e * v - v') * u') := by
    intro A _ a b x e v v' u u' h
    linear_combination (-(b * (x + e * v - v'))) * h
  have hL : axisCompose q θ (ξ i) = C (ξ i) + C (coordScale ξ ε i) * X (Sum.inl i) +
      C (coordScale ξ ε i) * (1 + if ε i then X (Sum.inl i) else 0) *
        Algebra.joinAlgHom (Fin d) Unit L (mapAlgHom q (w i)) := by
    rw [axisCompose, AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.restrictScalars_apply, hw i]
    simp only [map_add, map_mul, mapAlgHom_apply, map_C, AlgHom.coe_toRingHom,
      hq.map_coord_eq i, Algebra.joinAlgHom_C, Algebra.joinAlgHom_C_X, hJ]
  have hR : axisSubst q (hasSubst_axisVars ε q hw0) θ (ξ i) =
      C (ξ i) + C (coordScale ξ ε i) * rename Sum.inr (w i) +
        C (coordScale ξ ε i) * rename Sum.inr (axisUnit ε w i) * axisBallVars ε q w i := by
    rw [axisSubst, AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.comp_apply,
      AlgHom.restrictScalars_apply, AlgHom.restrictScalars_apply, hq.map_coord_eq i]
    simp only [map_add, map_mul, mapAlgHom_apply, map_C, map_X, AlgHom.coe_toRingHom,
      Algebra.joinAlgHom_X, substAlgHom_X, substAlgHom_axisVars_joinAlgHom_C, axisVars_inr]
    rw [hw i, map_coordScale_axis hw i]
    simp only [map_add, map_mul, rename_C]
  rw [hL, hR]
  exact key _ _ _ _ _ _ _ _ hU

/-- **A ball and an axis commute up to a change of variables.** On a separable chart, `q` applied after `θ` and flattened is `θ` applied after `q`, flattened, with `T ↦ T` and `X_i ↦ Y_i`. -/
theorem IsCoordinateBall.axisCompose_eq (hq : IsCoordinateBall ξ ε q)
    [Algebra.IsSeparable (IntermediateField.adjoin k (Set.range ξ)) L]
    (hθ0 : ∀ f, constantCoeff (θ f) = f)
    (hw : ∀ i, θ (ξ i) = C (ξ i) + C (coordScale ξ ε i) * w i)
    (hw0 : ∀ i, constantCoeff (w i) = 0) :
    axisCompose q θ = axisSubst q (hasSubst_axisVars ε q hw0) θ :=
  Polydisc.algHom_ext_of_isSeparable ξ _ _
    (fun f => by rw [hq.constantCoeff_axisCompose hθ0, hq.constantCoeff_axisSubst hθ0 hw0])
    (hq.axisCompose_coord hw hw0)

/-- The commutation in coefficients: the coefficient of `X^x` in `q` of the coefficient of `T^l` in `θ(f)` is the coefficient of `X^x T^l` in `θ(q(f))` at `T ↦ T`, `X_i ↦ Y_i`. -/
theorem IsCoordinateBall.coeff_axis_eq (hq : IsCoordinateBall ξ ε q)
    [Algebra.IsSeparable (IntermediateField.adjoin k (Set.range ξ)) L]
    (hθ0 : ∀ f, constantCoeff (θ f) = f)
    (hw : ∀ i, θ (ξ i) = C (ξ i) + C (coordScale ξ ε i) * w i)
    (hw0 : ∀ i, constantCoeff (w i) = 0) (f : L) (x : Fin d →₀ ℕ) (l : Unit →₀ ℕ) :
    coeff x (q (coeff l (θ f))) = coeff (sumFinsuppEquivProdFinsupp.symm (x, l))
      (subst (axisVars ε q w) (Algebra.joinAlgHom Unit (Fin d) L (mapAlgHom θ (q f)))) := by
  rw [← coeff_axisCompose, hq.axisCompose_eq hθ0 hw hw0, axisSubst, AlgHom.comp_apply,
    AlgHom.restrictScalars_apply, coe_substAlgHom, AlgHom.comp_apply,
    AlgHom.restrictScalars_apply, AlgHom.comp_apply]

end Commute

end Singularity.Charts
