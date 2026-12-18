/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Frame.Reduced
import Singularity.Flows.Proof.Level.Isometric.TowerOfLevel

/-!
# Frames of level data and of its rebuilt Taylor data

This file is part of item R-W of the plan for Statement F (issue #1434). Level data `Y` give a
level tower and Taylor data (`Singularity.Model.LevelData.toTaylorData`), and the tangent setting
of these Taylor data is the tangent setting of the hull setting `T` of `Y`
(`Singularity.Model.LevelData.toTangentSetting_toTaylorData`). This file carries the hypotheses
that the inputs of the descent state on `Y` across this equality, in both directions: the
preservation of orthonormality over the base, the orthonormal flag frames with their windings,
and the deck properties of the model of the Taylor data, which is the model `S` of `Y`.

So a result proved for the Taylor data of a level tower applies to level data, with its
hypotheses and conclusions read on the tangent setting of `T`.

## Main results

* `Singularity.Model.LevelData.towerTangentSetting`: the tangent setting of the rebuilt Taylor
  data, and `towerTangentSetting_eq`, its equality with that of `T`.
* `Singularity.Model.LevelData.orthonormalPreserved_towerTangentSetting`: one preserves
  orthonormality over the base exactly when the other does.
* `Singularity.Model.LevelData.frameEquiv`: the orthonormal flag frames of the two settings
  correspond, with `isWound_frameEquiv` and `isWound_frameEquiv_symm` for their windings.
* `Singularity.Model.LevelData.deckProperties_toTaylorData`: the deck properties of the model of
  the Taylor data are those of `S`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal

universe u

noncomputable section

namespace Singularity

namespace Model

open Polydisc Hull PowerSeriesModel

namespace LevelData

variable {k K P : Type u} [Field k] [Field K] [Field P] [Algebra k K] [Algebra k P] {p : ℕ}
  [ExpChar P p] {w : Valuation P ℝ≥0} {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ}
  {hj : j ≤ n} {κ : QuotientKind} (Y : LevelData p w η t j hj κ)

/-- The tangent setting of the Taylor data rebuilt from `Y`, with perfect field the image of `i₀`
and constants the base field. -/
abbrev towerTangentSetting : TangentSetting p w η n 0 j :=
  Y.toTaylorData.toTangentSetting Y.isLarge₀ Y.projectionSurjective_toTaylorData
    Y.automorphismLift_toTaylorData Y.henselApproximation_toLevelTower

/-- The tangent setting of the rebuilt Taylor data is that of the hull setting `T`. -/
theorem towerTangentSetting_eq : Y.towerTangentSetting = Y.T.toTangentSetting :=
  Y.toTangentSetting_toTaylorData

/-- **Orthonormality over the base.** The tangent setting of the rebuilt Taylor data preserves
orthonormality over the base exactly when the tangent setting of `T` does. -/
theorem orthonormalPreserved_towerTangentSetting :
    Y.towerTangentSetting.OrthonormalPreserved ↔ Y.T.toTangentSetting.OrthonormalPreserved := by
  rw [Y.towerTangentSetting_eq]

/-- **Frames.** The orthonormal flag frames of the tangent setting of the rebuilt Taylor data are
those of the tangent setting of `T`. -/
def frameEquiv :
    OrthonormalFlagFrame Y.towerTangentSetting ≃ OrthonormalFlagFrame Y.T.toTangentSetting :=
  Equiv.cast (congrArg (fun T => OrthonormalFlagFrame T) Y.towerTangentSetting_eq)

/-- A frame moved along an equality of tangent settings is wound exactly when it was. -/
private theorem isWound_cast {n' : ℕ} {T₁ T₂ : TangentSetting p w η n n' j} (h : T₁ = T₂)
    (F : OrthonormalFlagFrame T₁) :
    (Equiv.cast (congrArg (fun T => OrthonormalFlagFrame T) h) F).IsWound ↔ F.IsWound := by
  subst h
  rfl

/-- A frame of the rebuilt tangent setting is wound exactly when its image over `T` is. -/
theorem isWound_frameEquiv (F : OrthonormalFlagFrame Y.towerTangentSetting) :
    (Y.frameEquiv F).IsWound ↔ F.IsWound :=
  isWound_cast Y.towerTangentSetting_eq F

/-- A frame over `T` is wound exactly when its image over the rebuilt tangent setting is. -/
theorem isWound_frameEquiv_symm (F : OrthonormalFlagFrame Y.T.toTangentSetting) :
    (Y.frameEquiv.symm F).IsWound ↔ F.IsWound := by
  rw [← Y.isWound_frameEquiv, Equiv.apply_symm_apply]

/-- The tangent setting of the rebuilt Taylor data has an orthonormal flag frame exactly when the
tangent setting of `T` has one. -/
theorem nonempty_frame_iff :
    Nonempty (OrthonormalFlagFrame Y.towerTangentSetting) ↔
      Nonempty (OrthonormalFlagFrame Y.T.toTangentSetting) :=
  Y.frameEquiv.nonempty_congr

/-- The model of the rebuilt Taylor data is the model `S` of `Y`. -/
theorem toTaylorData_S' : Y.toTaylorData.S' = Y.S :=
  rfl

/-- The model of the rebuilt Taylor data has the deck properties exactly when `S` has them. -/
theorem deckProperties_toTaylorData :
    Y.toTaylorData.S'.DeckProperties hj ↔ Y.S.DeckProperties hj :=
  Iff.rfl

end LevelData

end Model

end Singularity
