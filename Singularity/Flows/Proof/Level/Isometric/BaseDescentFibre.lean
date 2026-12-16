/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Level.Isometric.AutomorphismBase
import Singularity.Flows.Proof.Level.Isometric.BaseOnly
import Singularity.Flows.Proof.Model.VirtualBase

/-!
# The base components of an automorphism of the model over the generic embedding

This file is a lemma for part (c) of step F26-8 of item F26 of the plan for Statement F (issue #1434), the step `Singularity.Model.TaylorDataAutomorphismLift` (paragraph *The inputs at one level.* of the subsection "The descent on levels" of Section 19.3). Let `φ` and `ψ` be embeddings of the big extension `E` into a big extension `E'`, and let `ρ` be series without constant terms in all `n` variables which turn `φ(Φ'(h))` into `ψ(Φ'(h))`, where `Φ'` is the expansion of the model `S'` of Taylor data over a state frame. Then the base components `ρ_m`, `m < j`, involve only the base variables, and their parts `σ_m` in the base variables turn `φ` of the base map of `S'` into `ψ` of it.

## Main results

* `Singularity.Model.eq_extendVars_frameCoeff_of_mem_varsIn`: a series that involves only the base variables is `extendVars` of its part in the base variables.
* `Singularity.Model.subst_extendVars`: substituting `ρ` into `extendVars hj f` is substituting the base components of `ρ` into `f`.
* `Singularity.Model.PowerSeriesModel.Φ_base_eq_extendVars`: `Φ(t_m) = extendVars hj (baseMap m)` for `m < j`.
* `Singularity.Model.LevelTower.TaylorData.extendVars_frameCoeff_of_subst_map`: each base component `ρ_m` involves only the base variables.
* `Singularity.Model.LevelTower.TaylorData.subst_frameCoeff_baseMap`: the parts `σ_m` in the base variables turn `φ(baseMap m)` into `ψ(baseMap m)`.
* `Singularity.Model.LevelTower.TaylorData.subst_extendVars_eq`: substituting `ρ` into a series in the base variables is substituting `σ`.

## Proof

Since `Φ'(t_b)` involves only the base variables, it is `extendVars hj (baseMap b)`. Substituting `ρ` into `extendVars hj f` is substituting the base components `ρ_m`, `m < j`, into `f`, so `φ(baseMap b) ∘ (ρ_m)_m = extendVars hj (ψ(baseMap b))` involves only the base variables. The linear part of the family `φ(baseMap b)` is `φ` of the transpose of the base Jacobian of `S'`, which is invertible over a state frame (`Singularity.Model.PowerSeriesModel.exists_mul_baseJacobian_eq_one`). So `Singularity.Model.extendVars_frameCoeff_of_subst` gives `ρ_m = extendVars hj σ_m`. Then `extendVars hj (φ(baseMap b) ∘ σ) = φ(baseMap b) ∘ (ρ_m)_m = extendVars hj (ψ(baseMap b))`, and `extendVars hj` is injective. Neither isometry nor integrality is used.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal

open scoped Matrix

noncomputable section

universe u

namespace Singularity

namespace Model

open Polydisc Hull PowerSeriesModel

section Frame

variable {R : Type*} [Field R] {n j : ℕ} (hj : j ≤ n)

/-- **A series that involves only the base variables** is `extendVars hj` of its part in the base
variables. -/
theorem eq_extendVars_frameCoeff_of_mem_varsIn {f : MvPowerSeries (Fin n) R}
    (hf : f ∈ varsIn {m : Fin n | (m : ℕ) < j}) : f = extendVars hj (frameCoeff hj f 0) := by
  classical
  ext u
  by_cases hu : ∀ i, u i ≠ 0 → (i : ℕ) < j
  · have hrange : (u.support : Set (Fin n)) ⊆ Set.range (Fin.castLE hj) := fun i hi =>
      ⟨⟨i, hu i (Finsupp.mem_support_iff.1 hi)⟩, Fin.ext rfl⟩
    rw [← Finsupp.mapDomain_comapDomain _ (Fin.castLE_injective hj) u hrange, coeff_extendVars,
      coeff_frameCoeff, Finsupp.mapDomain_zero, add_zero]
  · obtain ⟨i, hi⟩ := not_forall.1 hu
    obtain ⟨hi, hij⟩ := not_imp.1 hi
    have hij' : i ∉ {m : Fin n | (m : ℕ) < j} := hij
    rw [coeff_eq_zero_of_mem_varsIn hf hi hij',
      coeff_eq_zero_of_mem_varsIn (extendVars_mem_varsIn hj _) hi hij']

/-- **Substitution into a series in the base variables.** Substituting `ρ` into `extendVars hj f`
is substituting the base components `ρ_m`, `m < j`, into `f`. -/
theorem subst_extendVars {τ : Type*} {ρ : Fin n → MvPowerSeries τ R} (hρ : HasSubst ρ)
    (f : MvPowerSeries (Fin j) R) :
    subst ρ (extendVars hj f) = subst (fun m => ρ (Fin.castLE hj m)) f := by
  rw [extendVars,
    subst_comp_subst_apply (hasSubst_of_constantCoeff_zero fun _ => constantCoeff_X _) hρ]
  congr 1
  funext m
  exact subst_X hρ _

/-- The part in the base variables of a series has the same constant term. -/
private theorem constantCoeff_frameCoeff_zero (f : MvPowerSeries (Fin n) R) :
    constantCoeff (frameCoeff hj f 0) = constantCoeff f := by
  rw [← coeff_zero_eq_constantCoeff_apply, ← coeff_zero_eq_constantCoeff_apply,
    coeff_frameCoeff, Finsupp.mapDomain_zero, Finsupp.mapDomain_zero, add_zero]

/-- The parts in the base variables of the base components of `ρ` form a substitution. -/
private theorem hasSubst_frameCoeff {ρ : Fin n → MvPowerSeries (Fin n) R}
    (hρ0 : ∀ l, constantCoeff (ρ l) = 0) :
    HasSubst fun m => frameCoeff hj (ρ (Fin.castLE hj m)) 0 :=
  hasSubst_of_constantCoeff_zero fun m => by
    rw [constantCoeff_frameCoeff_zero, hρ0]

end Frame

variable {k K P : Type u} [Field k] [Field K] [Field P] [Algebra k K] [Algebra k P] {p : ℕ}
  {w : Valuation P ℝ≥0} {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ}

/-- **The expansions of the base members** are `extendVars hj` of the base map: for `m < j`,
`Φ(t_m) = extendVars hj (baseMap m)`. -/
theorem PowerSeriesModel.Φ_base_eq_extendVars (S : PowerSeriesModel p w η t j) (hj : j ≤ n)
    (m : Fin j) :
    S.Φ ⟨t (Fin.castLE hj m), S.base_mem ⟨Fin.castLE hj m, m.2⟩⟩ =
      extendVars hj (S.baseMap hj m) :=
  eq_extendVars_frameCoeff_of_mem_varsIn hj (S.base ⟨Fin.castLE hj m, m.2⟩)

/-- The base indices are the `j` base variables. -/
private def finEquivBaseIndex (hj : j ≤ n) : Fin j ≃ BaseIndex n j where
  toFun m := ⟨Fin.castLE hj m, m.2⟩
  invFun b := ⟨b.1, b.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

namespace LevelTower

variable {S : PowerSeriesModel p w η t j} {hj : j ≤ n} {W : Fin j → MvPowerSeries (Fin j) P}
  {E : BigIsometricExtension k w} [ExpChar E.Q p] {L : LevelTower S hj W E}

namespace TaylorData

variable (Y : L.TaylorData) {E' : BigIsometricExtension k E.val}

/-- The base components of `ρ` turn `φ(baseMap b)` into `extendVars hj (ψ(baseMap b))`. -/
private theorem subst_castLE_map_baseMap (φ ψ : E.Q →ₐ[k] E'.Q)
    (ρ : Fin n → MvPowerSeries (Fin n) E'.Q) (hρ0 : ∀ l, constantCoeff (ρ l) = 0)
    (hρ : ∀ h, subst ρ (MvPowerSeries.map (φ : E.Q →+* E'.Q) (Y.S'.Φ h)) =
      MvPowerSeries.map (ψ : E.Q →+* E'.Q) (Y.S'.Φ h)) (b : Fin j) :
    subst (fun m => ρ (Fin.castLE hj m))
        (MvPowerSeries.map (φ : E.Q →+* E'.Q) (Y.S'.baseMap hj b)) =
      extendVars hj (MvPowerSeries.map (ψ : E.Q →+* E'.Q) (Y.S'.baseMap hj b)) := by
  have h := hρ ⟨t (Fin.castLE hj b), Y.S'.base_mem ⟨Fin.castLE hj b, b.2⟩⟩
  rwa [Φ_base_eq_extendVars, map_extendVars, map_extendVars,
    subst_extendVars hj (hasSubst_of_constantCoeff_zero hρ0)] at h

variable [Fact p.Prime] [CharP K p] [CharP E.Q p] {v : Valuation K ℝ≥0} {s : ℕ}

/-- The linear part of the family `φ(baseMap b)` is invertible: it is `φ` of the transpose of the
base Jacobian of `S'`. -/
private theorem isUnit_linear_map_baseMap (hS : StateFrame k p v t s) (φ : E.Q →ₐ[k] E'.Q) :
    IsUnit (Matrix.of fun b m : Fin j =>
      coeff (Finsupp.single m 1)
        (MvPowerSeries.map (φ : E.Q →+* E'.Q) (Y.S'.baseMap hj b))) := by
  obtain ⟨C, hC⟩ := exists_mul_baseJacobian_eq_one hS Y.S'
  have e : (Matrix.of fun b m : Fin j =>
      coeff (Finsupp.single m 1) (MvPowerSeries.map (φ : E.Q →+* E'.Q) (Y.S'.baseMap hj b))) =
      ((Y.S'.baseJacobian.map (φ : E.Q →+* E'.Q))ᵀ).submatrix (finEquivBaseIndex hj)
        (finEquivBaseIndex hj) := by
    ext b m
    rw [Matrix.of_apply, Matrix.submatrix_apply, Matrix.transpose_apply, Matrix.map_apply,
      coeff_map, baseMap, coeff_frameCoeff, Finsupp.mapDomain_single, Finsupp.mapDomain_zero,
      add_zero]
    rfl
  have hd := (Matrix.isUnit_det_of_left_inverse hC).map (φ : E.Q →+* E'.Q)
  rw [RingHom.map_det, RingHom.mapMatrix_apply] at hd
  rwa [Matrix.isUnit_iff_isUnit_det, e, Matrix.det_submatrix_equiv_self, Matrix.det_transpose]

/-- **The base components involve only the base variables.** Over a state frame, let `ρ` be
series without constant terms in all `n` variables which turn `φ(Φ'(h))` into `ψ(Φ'(h))` for every
`h`. Then for `m < j` the component `ρ_m` is its part `frameCoeff hj ρ_m 0` in the base
variables. -/
theorem extendVars_frameCoeff_of_subst_map (hS : StateFrame k p v t s)
    (φ ψ : E.Q →ₐ[k] E'.Q) (ρ : Fin n → MvPowerSeries (Fin n) E'.Q)
    (hρ0 : ∀ l, constantCoeff (ρ l) = 0)
    (hρ : ∀ h, subst ρ (MvPowerSeries.map (φ : E.Q →+* E'.Q) (Y.S'.Φ h)) =
      MvPowerSeries.map (ψ : E.Q →+* E'.Q) (Y.S'.Φ h)) (m : Fin j) :
    ρ (Fin.castLE hj m) = extendVars hj (frameCoeff hj (ρ (Fin.castLE hj m)) 0) :=
  extendVars_frameCoeff_of_subst hj
    (fun b => MvPowerSeries.map (φ : E.Q →+* E'.Q) (Y.S'.baseMap hj b))
    (Y.isUnit_linear_map_baseMap hS φ) (fun m => ρ (Fin.castLE hj m)) (fun _ => hρ0 _)
    (fun b => ⟨_, Y.subst_castLE_map_baseMap φ ψ ρ hρ0 hρ b⟩) m

/-- **The base descent of the base map.** Under the hypotheses of
`extendVars_frameCoeff_of_subst_map`, the parts `σ_m = frameCoeff hj ρ_m 0`, `m < j`, of the base
components of `ρ` turn `φ(baseMap m)` into `ψ(baseMap m)`. -/
theorem subst_frameCoeff_baseMap (hS : StateFrame k p v t s) (φ ψ : E.Q →ₐ[k] E'.Q)
    (ρ : Fin n → MvPowerSeries (Fin n) E'.Q) (hρ0 : ∀ l, constantCoeff (ρ l) = 0)
    (hρ : ∀ h, subst ρ (MvPowerSeries.map (φ : E.Q →+* E'.Q) (Y.S'.Φ h)) =
      MvPowerSeries.map (ψ : E.Q →+* E'.Q) (Y.S'.Φ h)) (m : Fin j) :
    subst (fun m' => frameCoeff hj (ρ (Fin.castLE hj m')) 0)
        (MvPowerSeries.map (φ : E.Q →+* E'.Q) (Y.S'.baseMap hj m)) =
      MvPowerSeries.map (ψ : E.Q →+* E'.Q) (Y.S'.baseMap hj m) := by
  refine extendVars_injective hj ?_
  rw [extendVars_subst hj (hasSubst_frameCoeff hj hρ0),
    ← Y.subst_castLE_map_baseMap φ ψ ρ hρ0 hρ m]
  congr 1
  funext m'
  exact (Y.extendVars_frameCoeff_of_subst_map hS φ ψ ρ hρ0 hρ m').symm

/-- **Substitution into a series in the base variables.** Under the hypotheses of
`extendVars_frameCoeff_of_subst_map`, substituting `ρ` into `extendVars hj f` is `extendVars hj` of
substituting the parts `σ_m = frameCoeff hj ρ_m 0`, `m < j`, into `f`. -/
theorem subst_extendVars_eq (hS : StateFrame k p v t s) (φ ψ : E.Q →ₐ[k] E'.Q)
    (ρ : Fin n → MvPowerSeries (Fin n) E'.Q) (hρ0 : ∀ l, constantCoeff (ρ l) = 0)
    (hρ : ∀ h, subst ρ (MvPowerSeries.map (φ : E.Q →+* E'.Q) (Y.S'.Φ h)) =
      MvPowerSeries.map (ψ : E.Q →+* E'.Q) (Y.S'.Φ h)) (f : MvPowerSeries (Fin j) E'.Q) :
    subst ρ (extendVars hj f) =
      extendVars hj (subst (fun m => frameCoeff hj (ρ (Fin.castLE hj m)) 0) f) := by
  rw [subst_extendVars hj (hasSubst_of_constantCoeff_zero hρ0),
    extendVars_subst hj (hasSubst_frameCoeff hj hρ0)]
  congr 1
  funext m
  exact Y.extendVars_frameCoeff_of_subst_map hS φ ψ ρ hρ0 hρ m

end TaylorData

end LevelTower

end Model

end Singularity
