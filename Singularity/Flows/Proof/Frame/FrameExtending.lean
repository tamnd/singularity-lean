/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Inputs

/-!
# Orthonormal flag frames extending a given family

This file is part of item F28 of the plan for the proof of Statement F (issue #1434). It states
the input of orthonormal frames in the form that the curve of a flow that is not visible uses
(item F36): every hull setting whose tangent setting preserves orthonormality has, for every
family `h_0 = 1, h_1, ..., h_r` of `K` whose images are linearly independent over `K'`, an
orthonormal flag frame whose first `r + 1` elements are the `h_l`, unless `(K, v)` has a
separating flow. The input of the descent (`Singularity.Model.ExistsOrthonormalFrame`) is the
case of the family `h_0 = 1` at the hull setting of level data.

## Main definitions

* `Singularity.Hull.ExistsOrthonormalFrameExtending`: orthonormal flag frames extending a given
  family, at every hull setting that preserves orthonormality.

## Main results

* `Singularity.Model.existsOrthonormalFrame_of_extending`: item F28 from
  `ExistsOrthonormalFrameExtending`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

universe u

namespace Singularity

namespace Hull

variable (k : Type u) [Field k] (p : ℕ)

/-- **Orthonormal flag frames extending a family.** Over a perfect field `k`, for an isometric
embedding `η : K → P` and a hull setting whose tangent setting preserves orthonormality, every
family `h_0 = 1, h_1, ..., h_r` of `K` whose images `η(h_l)` are linearly independent over `K'`
is the start `h_0, ..., h_r` of the elements of some orthonormal flag frame, unless `(K, v)` has
a separating flow. This is an OPEN hypothesis. -/
def ExistsOrthonormalFrameExtending : Prop :=
  ∀ [PerfectField k] (K : Type u) [Field K] [CharP K p] [Algebra k K] (v : Valuation K ℝ≥0)
    (P : Type u) [Field P] [Algebra k P] [ExpChar P p] (w : Valuation P ℝ≥0) (η : K →ₐ[k] P),
      (∀ g, w (η g) = v g) → ∀ {n n' j m : ℕ} (T : HullSetting p w η n n' j m),
        T.toTangentSetting.OrthonormalPreserved →
          HasSeparatingFlow k v ∨ ∀ (r : ℕ) (h₀ : Fin (r + 1) → K), h₀ 0 = 1 →
            (∀ c : Fin (r + 1) → P, (∀ l, c l ∈ T.K') → ∑ l, c l * η (h₀ l) = 0 → ∀ l, c l = 0) →
            ∃ (F : OrthonormalFlagFrame T.toTangentSetting) (hr : r + 1 ≤ F.M),
              ∀ l, F.h (Fin.castLE hr l) = h₀ l

end Hull

namespace Model

variable {k : Type u} [Field k] {p : ℕ}

/-- **Orthonormal frames from frames extending a family** (item F28). The family `h_0 = 1` has
linearly independent image, so `Singularity.Hull.ExistsOrthonormalFrameExtending` at the hull
setting of level data gives an orthonormal flag frame, unless `(K, v)` has a separating flow. -/
theorem existsOrthonormalFrame_of_extending (h : Hull.ExistsOrthonormalFrameExtending k p) :
    ExistsOrthonormalFrame k p := by
  intro _ K _ _ _ v n t s j hj hst hsj hsn P _ _ _ w η hη κ Y hY
  obtain hflow | hext := h K v P w η hη Y.T hY
  · exact Or.inl hflow
  · obtain ⟨F, -, -⟩ := hext 0 (fun _ => 1) rfl fun c _ hc l => by
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, map_one, mul_one, add_zero] at hc
      exact Fin.cases hc (fun i => i.elim0) l
    exact Or.inr ⟨F⟩

end Model

end Singularity
