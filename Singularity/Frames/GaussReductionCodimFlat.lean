/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.GaussReductionCodim

/-!
# P4 and P8 at maximal points from (R2), resp. (R1), alone

`LinkFrame.FrameSystem.localBoxAt_and_chartsNearFibreAt_of_maximal` gives P4 and P8 together from property (R) at the valuative points. Each of them needs only one clause: P4 (local boxes) comes from (R2), P8 (charts near the level fibre) from (R1). This file states the two halves separately, from (R2), resp. (R1), at the valuative points and at the maximal points of the level fibres that are not valuative.

## Main results

* `LinkFrame.FrameSystem.chartsNearFibreAt_of_maximal`, `LinkFrame.FrameSystem.localBoxAt_of_maximal`: P8, resp. P4, at every point of `L_∅` from (R1), resp. (R2), at the valuative points and at the maximal points of the level fibres that are not valuative.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

universe u

namespace Singularity

namespace LinkFrame

variable {k : Type u} [Field k] {A : LinkFrame.{u} k}

/-- P8 at every point `z` of `L_∅` from (R1) at the valuative points of the link and at the maximal points of the level fibres that are not valuative. The image of `z` in the link has a maximal point `x` in its level fibre, and (R1) at `x` is (R1) at that image. -/
theorem FrameSystem.chartsNearFibreAt_of_maximal {p : ℕ} (G : A.FrameSystem p)
    (hR : ∀ w : A.Link, w.IsValuative → A.ChartNearFibreAt p w)
    (h : ∀ x : A.Link, IsMaximalInFibre x → ¬ x.IsValuative → A.ChartNearFibreAt p x)
    (z : G.sys.L ∅) : G.sys.ChartsNearFibreAt z := by
  obtain ⟨x, hx, hmax⟩ := exists_isMaximalInFibre (G.link z)
  have hRx : A.ChartNearFibreAt p x := by
    by_cases hv : x.IsValuative
    · exact hR x hv
    · exact h x hmax hv
  exact G.chartsNearFibreAt ((chartNearFibreAt_iff_of_mem_levelFibre hx).2 hRx)

/-- P4 at every point `z` of `L_∅` from (R2) at the valuative points of the link and at the maximal points of the level fibres that are not valuative, as in `FrameSystem.chartsNearFibreAt_of_maximal`. -/
theorem FrameSystem.localBoxAt_of_maximal {p : ℕ} (G : A.FrameSystem p)
    (hR : ∀ w : A.Link, w.IsValuative → A.ChartsOverBoxesAt p w)
    (h : ∀ x : A.Link, IsMaximalInFibre x → ¬ x.IsValuative → A.ChartsOverBoxesAt p x)
    (z : G.sys.L ∅) : G.sys.LocalBoxAt z := by
  obtain ⟨x, hx, hmax⟩ := exists_isMaximalInFibre (G.link z)
  have hRx : A.ChartsOverBoxesAt p x := by
    by_cases hv : x.IsValuative
    · exact hR x hv
    · exact h x hmax hv
  exact G.localBoxAt ((chartsOverBoxesAt_congr (levelFibre_eq_of_mem hx)).1 hRx)

end LinkFrame

end Singularity
