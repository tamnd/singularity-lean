/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Frame.Assembly
import Singularity.Flows.Proof.Inputs

/-!
# Orthonormal frames at every level from the residue input

This file is part of item F28-2 of the plan for the proof of Statement F (issue #1434). It
reduces the input `Singularity.Model.ExistsOrthonormalFrame` of the descent (item F28) to the
open residue input of flags (`Singularity.Hull.TangentSetting.FlagFrameInput`, hypothesis hR)
at every level, asked for one family `h_0 = 1, h_1, ..., h_r` that generates `K` over `k`,
unless `(K, v)` has a separating flow. The residue input of that family gives an orthonormal
flag frame (`Singularity.Hull.TangentSetting.nonempty_orthonormalFlagFrame`).

## Main definitions

* `Singularity.Model.FlagFrameInputAtLevels`: the open hypothesis hR at every level.

## Main results

* `Singularity.Model.existsOrthonormalFrame_of_flagFrameInputAtLevels`: item F28 from hR at
  every level.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

universe u

namespace Singularity

namespace Model

open Hull

variable (k : Type u) [Field k] (p : ℕ)

/-- **Open hypothesis hR at every level.** Over a perfect field `k`, for a state frame with
`s < n`, level data over an isometric embedding whose tangent setting preserves orthonormality,
of any kind, have a family `h_0 = 1, h_1, ..., h_r` that generates `K` over `k` and has the
residue input of flags (`Singularity.Hull.TangentSetting.FlagFrameInput`), unless `(K, v)` has a
separating flow. This is an OPEN hypothesis: it is the open hard problem hR of item F28-2,
asked at every level. -/
def FlagFrameInputAtLevels : Prop :=
  ∀ [PerfectField k] (K : Type u) [Field K] [CharP K p] [Algebra k K] (v : Valuation K ℝ≥0)
    {n : ℕ} (t : Fin n → K) (s j : ℕ) (hj : j ≤ n), StateFrame k p v t s → s ≤ j → s < n →
    ∀ (P : Type u) [Field P] [Algebra k P] [ExpChar P p] (w : Valuation P ℝ≥0) (η : K →ₐ[k] P),
      (∀ g, w (η g) = v g) → ∀ (κ : QuotientKind) (Y : LevelData p w η t j hj κ),
        Y.T.toTangentSetting.OrthonormalPreserved →
          HasSeparatingFlow k v ∨ ∃ (r : ℕ) (h : Fin (r + 1) → K), h 0 = 1 ∧
            IntermediateField.adjoin k (Set.range h) = ⊤ ∧ Y.T.toTangentSetting.FlagFrameInput h

variable {k p}

/-- **Orthonormal frames from hR at every level** (item F28). If the residue input of flags holds
at every level (`Singularity.Model.FlagFrameInputAtLevels`), then level data whose tangent
setting preserves orthonormality have an orthonormal flag frame, unless `(K, v)` has a separating
flow: `Singularity.Hull.TangentSetting.nonempty_orthonormalFlagFrame` turns the generating family
with the residue input into the frame. -/
theorem existsOrthonormalFrame_of_flagFrameInputAtLevels (hR : FlagFrameInputAtLevels k p) :
    ExistsOrthonormalFrame k p := by
  intro _ K _ _ _ v n t s j hj hst hsj hsn P _ _ _ w η hη κ Y hY
  obtain hflow | ⟨r, h, h0, hgen, hin⟩ := hR K v t s j hj hst hsj hsn P w η hη κ Y hY
  · exact Or.inl hflow
  · exact Or.inr (Y.T.toTangentSetting.nonempty_orthonormalFlagFrame h h0 hgen hin)

end Model

end Singularity
