/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Action.LevelApprox
import Singularity.Flows.Proof.Wound.PthRootChart

/-!
# Taylor data for the tensor norm condition

The tensor norm condition (`Singularity.Arc.HasTensorNorm`) for `Frob^D η(F) ⊆ η(F)` and
`Frob^D N` reads only a few pieces of data: virtual coordinates `Φ` of a field `F` over
`η : F → P` in `n` variables, a subfield `N` of `P` containing `η(F)`, and a Taylor map
`tay : N → P[[X]]` in the same `n` variables with constant terms the identity, coefficients
bounded by the absolute value, and `tay ∘ η = Φ`. This file collects these pieces in one record
and builds it in the two places where the condition is used.

* A tangent setting `T` with virtual coordinates `T.Φ` gives the record over `K` with `N = KK`.
  The Taylor map is that of `T` with the last `n'` variables set to `0`. This is the shape over
  `η(K)` and `KK`.
* A level `Y` gives the record over the subfield `M` of its model with `N = KKj` and the Taylor
  map `tayj`. This is the shape over `η(M)` and `KKj` that
  `Singularity.Model.LevelData.happrox_of_hasTensorNorm` takes.

## Main definitions

* `Singularity.Arc.TensorTaylorData`: the record.
* `Singularity.Arc.TensorTaylorData.HasTensorNormAll`: the tensor norm condition of the record at
  every Frobenius level.
* `Singularity.Hull.TangentSetting.toTensorTaylorData`: the record of a tangent setting.
* `Singularity.Model.LevelData.toTensorTaylorData`: the record of a level.

## Main statements

* `Singularity.Model.LevelData.hasTensorNorm_of_tensorTaylorData`: the condition for the record of
  a level is the input of `Singularity.Model.LevelData.happrox_of_hasTensorNorm`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal

noncomputable section

universe u

namespace Singularity

namespace Arc

open Polydisc Model

variable {k F P : Type u} [Field k] [Field F] [Field P] [Algebra k F] [Algebra k P]

/-- Taylor data for the tensor norm condition: virtual coordinates `Φ` of `F` over `η`, a subfield
`N` of `P` containing `η(F)`, and a ring map `tay : N → P[[X]]` in the variables of `Φ` with
constant terms the identity, coefficients bounded by the absolute value, and
`tay(η(h)) = Φ(h)`. -/
structure TensorTaylorData (p : ℕ) (w : Valuation P ℝ≥0) {n : ℕ} (η : F →ₐ[k] P)
    (Φ : F →ₐ[k] MvPowerSeries (Fin n) P) where
  isVirtualCoordinates : IsVirtualCoordinates p w η Φ
  /-- The field of the Taylor map. -/
  N : Subfield P
  map_mem : ∀ h, η h ∈ N
  /-- The Taylor map. -/
  tay : N →+* MvPowerSeries (Fin n) P
  constantCoeff_tay : ∀ x, constantCoeff (tay x) = x
  valuation_coeff_tay_le : ∀ x u, w (coeff u (tay x)) ≤ w x
  tay_η : ∀ h, tay ⟨η h, map_mem h⟩ = Φ h

namespace TensorTaylorData

variable {p : ℕ} {w : Valuation P ℝ≥0} {n : ℕ} {η : F →ₐ[k] P}
  {Φ : F →ₐ[k] MvPowerSeries (Fin n) P}

/-- The tensor norm condition of the record at every Frobenius level `D`: for `Frob^D η(F)`,
`η(F)` and `Frob^D N`. -/
def HasTensorNormAll [ExpChar P p] (R : TensorTaylorData p w η Φ) : Prop :=
  ∀ D, HasTensorNorm w (iterateFrobeniusImage p D η.fieldRange.toSubfield)
    η.fieldRange.toSubfield (iterateFrobeniusImage p D R.N)

end TensorTaylorData

end Arc

namespace Hull

namespace TangentSetting

open Polydisc Arc Model

variable {k K P : Type u} [Field k] [Field K] [Field P] [Algebra k K] [Algebra k P] {p : ℕ}
  [ExpChar P p] {w : Valuation P ℝ≥0} {η : K →ₐ[k] P} {n n' j : ℕ}
  (T : TangentSetting p w η n n' j)

/-- The substitution `X_(inl m) ↦ X_m`, `X_(inr m) ↦ 0`, which sets the last `n'` variables to
`0`. -/
def dropInr (n n' : ℕ) : Fin n ⊕ Fin n' → MvPowerSeries (Fin n) P :=
  Sum.elim X 0

theorem constantCoeff_dropInr (l : Fin n ⊕ Fin n') :
    constantCoeff (dropInr (P := P) n n' l) = 0 := by
  rcases l with m | m
  · exact constantCoeff_X m
  · simp [dropInr]

theorem hasSubst_dropInr : HasSubst (dropInr (P := P) n n') :=
  hasSubst_of_constantCoeff_zero constantCoeff_dropInr

/-- The Taylor map of `T` in the first `n` variables: the last `n'` variables set to `0`. -/
def tayFin : T.KK →+* MvPowerSeries (Fin n) P :=
  (substAlgHom (R := P) hasSubst_dropInr).toRingHom.comp T.taylor

theorem tayFin_apply (x : T.KK) : T.tayFin x = subst (dropInr n n') (T.taylor x) := by
  rw [tayFin, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    substAlgHom_apply]

theorem constantCoeff_tayFin (x : T.KK) : constantCoeff (T.tayFin x) = x := by
  rw [tayFin_apply, constantCoeff_subst_of_constantCoeff_zero hasSubst_dropInr
    constantCoeff_dropInr, T.constantCoeff_taylor]

theorem valuation_coeff_tayFin_le (x : T.KK) (u : Fin n →₀ ℕ) :
    w (coeff u (T.tayFin x)) ≤ w x := by
  rw [tayFin_apply]
  refine LineFlows.coeff_subst_le w constantCoeff_dropInr ?_ (T.valuation_coeff_taylor_le x) u
  rintro (m | m) v
  · change w (coeff v (X m : MvPowerSeries (Fin n) P)) ≤ 1
    rw [coeff_X]
    split_ifs <;> simp
  · simp [dropInr]

theorem tayFin_η (h : K) : T.tayFin ⟨η h, T.map_mem_KK h⟩ = T.Φ h := by
  have hι : HasSubst (fun m => (X (Sum.inl m) : MvPowerSeries (Fin n ⊕ Fin n') P)) :=
    hasSubst_of_constantCoeff_zero fun m => constantCoeff_X _
  rw [tayFin_apply, T.taylor_map, subst_comp_subst_apply hι hasSubst_dropInr,
    show (fun m => subst (dropInr n n') (X (Sum.inl m) : MvPowerSeries (Fin n ⊕ Fin n') P)) = X
      from funext fun m => subst_X hasSubst_dropInr (Sum.inl m), subst_self, id_eq]

/-- The Taylor data of a tangent setting whose map `Φ` is a system of virtual coordinates: the
field `KK` with the Taylor map of `T` in the first `n` variables. -/
def toTensorTaylorData (hΦ : IsVirtualCoordinates p w η T.Φ) : TensorTaylorData p w η T.Φ where
  isVirtualCoordinates := hΦ
  N := T.KK
  map_mem := T.map_mem_KK
  tay := T.tayFin
  constantCoeff_tay := T.constantCoeff_tayFin
  valuation_coeff_tay_le := T.valuation_coeff_tayFin_le
  tay_η := T.tayFin_η

end TangentSetting

end Hull

namespace Model

namespace LevelData

open Polydisc Hull Arc

variable {k K P : Type u} [Field k] [Field K] [Field P] [Algebra k K] [Algebra k P] {p : ℕ}
  [ExpChar P p] {w : Valuation P ℝ≥0} {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ}
  {hj : j ≤ n} {κ : QuotientKind} (Y : LevelData p w η t j hj κ)

/-- The Taylor data of a level: the subfield `M` of its model with the virtual coordinates of the
model, and the field `KKj` with its Taylor map `tayj`. -/
def toTensorTaylorData [Fact p.Prime] [CharP Y.P₀ p] [PerfectRing Y.P₀ p] :
    TensorTaylorData p w (η.comp Y.S.M.val) Y.S.Φ where
  isVirtualCoordinates := Y.S.isVirtualCoordinates
  N := Y.KKj
  map_mem h := Y.map_mem_KKj h
  tay := Y.tayj
  constantCoeff_tay := Y.constantCoeff_tayj
  valuation_coeff_tay_le := Y.valuation_coeff_tayj_le
  tay_η h := (Y.Φ_eq_tayj h).symm

/-- The image of the subfield of the model is `η(M)`. -/
theorem fieldRange_comp_val (Y : LevelData p w η t j hj κ) :
    (η.comp Y.S.M.val).fieldRange.toSubfield = Y.modelField := by
  ext x
  refine ⟨fun hx => ?_, fun hx => ?_⟩
  · obtain ⟨h, rfl⟩ := (AlgHom.mem_fieldRange (f := η.comp Y.S.M.val)).1 hx
    exact Y.mem_modelField.2 ⟨h, h.2, rfl⟩
  · obtain ⟨h, hh, rfl⟩ := Y.mem_modelField.1 hx
    exact (AlgHom.mem_fieldRange (f := η.comp Y.S.M.val)).2 ⟨⟨h, hh⟩, rfl⟩

/-- The tensor norm condition for the Taylor data of a level is the input of
`Singularity.Model.LevelData.happrox_of_hasTensorNorm`. -/
theorem hasTensorNorm_of_tensorTaylorData [Fact p.Prime] [CharP Y.P₀ p] [PerfectRing Y.P₀ p]
    (htens : Y.toTensorTaylorData.HasTensorNormAll) (D : ℕ) :
    HasTensorNorm w (iterateFrobeniusImage p D Y.modelField) Y.modelField
      (iterateFrobeniusImage p D Y.KKj) := by
  have h := htens D
  rw [Y.fieldRange_comp_val] at h
  exact h

end LevelData

end Model

end Singularity
