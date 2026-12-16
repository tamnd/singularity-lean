/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.StableIdeals
import Singularity.Statements.GlobalR

/-!
# The absolute form of global property (R)

This file proves the absolute form of global property (R) (the Remark after Definition 11.1.9 and Corollary 11.1.12): for every stable ideal `J` some stable ideal controls `J` at every point of the link. Chapter 12 uses this form. The clause of Corollary 11.1.12 on log regularity, for `J = 𝒪`, needs Proposition 9.2.5(4) and is `LinkFrame.HasGlobalR.exists_isLogRegular` in `Singularity/Control/GaussLink.lean`.

## Main results

* `LinkFrame.HasGlobalR.exists_controls_univ`: the absolute form of global property (R), Corollary 11.1.12.

## The choices

The book takes `a = b = I₀ = 𝒪`, `x' = 1/4` and `x = 1/2`. Then `|a|_w = |b|_w = 1`, so the region `|a|_w ≤ x |b|_w` is empty and the hypothesis of global property (R) holds. The unit ideal is stable by Proposition 11.1.5(2) (`LinkFrame.isStable_top`).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry

universe u

namespace Singularity

namespace LinkFrame

variable {k : Type u} [Field k] {A : LinkFrame k} {p : ℕ}

/-- The absolute form of global property (R) (the Remark after Definition 11.1.9): if `A` has global property (R), then every stable ideal `J` is controlled at every point of the link by one stable ideal `I`. -/
theorem HasGlobalR.exists_controls_univ (h : A.HasGlobalR p)
    {J : A.X.IdealSheafData} (hJ : A.IsStable J) :
    ∃ I : A.X.IdealSheafData, A.IsStable I ∧ ∀ w : A.Link, ControlsAt p A.boundary I J w.toBethPoint := by
  obtain ⟨I, hI, hIJ, -⟩ := h J ⊤ ⊤ ⊤ hJ A.isStable_top A.isStable_top A.isStable_top (1 / 4) (1 / 2)
    (by norm_num) (by norm_num)
    (fun w hw => by
      rw [BethPoint.idealNorm_top] at hw
      norm_num at hw)
  exact ⟨I, hI, hIJ⟩

/-- The absolute form of global property (R) of the link frame `A` (the Remark after Definition 11.1.9): every stable ideal `J` is controlled at every point of the link by one stable ideal `I`. -/
def HasAbsoluteGlobalR (p : ℕ) (A : LinkFrame k) : Prop :=
  ∀ J : A.X.IdealSheafData, A.IsStable J →
    ∃ I : A.X.IdealSheafData, A.IsStable I ∧ ∀ w : A.Link, ControlsAt p A.boundary I J w.toBethPoint

/-- Global property (R) implies its absolute form (Corollary 11.1.12). -/
theorem HasGlobalR.hasAbsoluteGlobalR (h : A.HasGlobalR p) : A.HasAbsoluteGlobalR p :=
  fun _ hJ => h.exists_controls_univ hJ

end LinkFrame

end Singularity
