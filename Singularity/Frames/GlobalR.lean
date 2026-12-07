/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Statements.GlobalR
import Singularity.Link.IdealNorm

/-!
# The absolute form of global property (R)

This file proves the absolute form of global property (R) (the Remark after Definition 11.1.9): if the unit ideal is stable, then for every stable ideal `J` some stable ideal controls `J` at every point of the link. Chapter 12 uses this form.

## Main results

* `LinkFrame.HasGlobalR.exists_controls_univ`: the absolute form of global property (R).

## The choices

The book takes `a = b = I₀ = 𝒪`, `x' = 1/4` and `x = 1/2`. Then `|a|_w = |b|_w = 1`, so the region `|a|_w ≤ x |b|_w` is empty and the hypothesis of global property (R) holds. This needs `𝒪` to be a stable ideal. For the trivial chain it is; for a chain whose flows are not bounded by their radii on the local rings it need not be, so the theorem takes it as a hypothesis.
-/

open AlgebraicGeometry

universe u

namespace Singularity

namespace LinkFrame

variable {k : Type u} [Field k] {A : LinkFrame k} {p : ℕ}

/-- The absolute form of global property (R) (the Remark after Definition 11.1.9): if `A` has global property (R) and the unit ideal is stable, then every stable ideal `J` is controlled at every point of the link by one stable ideal `I`. -/
theorem HasGlobalR.exists_controls_univ (h : A.HasGlobalR p) (htop : A.IsStable ⊤)
    {J : A.X.IdealSheafData} (hJ : A.IsStable J) :
    ∃ I : A.X.IdealSheafData, A.IsStable I ∧ ∀ w : A.Link, ControlsAt p A.boundary I J w.toBethPoint := by
  obtain ⟨I, hI, hIJ, -⟩ := h J ⊤ ⊤ ⊤ hJ htop htop htop (1 / 4) (1 / 2) (by norm_num) (by norm_num)
    (fun w hw => by
      rw [BethPoint.idealNorm_top] at hw
      norm_num at hw)
  exact ⟨I, hI, hIJ⟩

end LinkFrame

end Singularity
