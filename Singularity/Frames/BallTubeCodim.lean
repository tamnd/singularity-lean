/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.BallTubeCore
import Singularity.Link.BoundaryCentres
import Singularity.Link.Separation

/-!
# The codimension of a ball tube

This file is part of item PC.9, step 3, of the route for Statement P on issue #1432 (PR 10c of the step 3 core). Let `C` be a ball tube over `A` (`Singularity.LinkFrame.BallTube`). If the codimension of `A` is at most `m` at every point of its link, and the ball is visible at the centre of every point of the link of `C` where the amount `T` of the ball lies in the maximal ideal, then the codimension of `C` is at most `m - 1` at every point of its link.

## Main results

* `Singularity.LinkFrame.BallTube.codimLE`: the global form of `codimLEAtPoint`. The centre `z` of a point of the link of `C` lies on the boundary (`idealNorm_boundary_lt_one`), so its image in `A` does too (`BallTube.boundary`), and it is the centre of a point of the link of `A` (`BethPoint.exists_linkPoint_centre_of_isReduced`), since the local rings of `A` are domains and the boundary is invertible.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry IsLocalRing

universe u

namespace Singularity

namespace LinkFrame

variable {k : Type u} [Field k]

attribute [local instance] LinkFrame.algebraFunctionField

namespace BallTube

variable {A C : LinkFrame.{u} k} {p : ℕ} [Fact p.Prime] [CharP A.X.functionField p]
  [CharP C.X.functionField p] (Tb : A.BallTube C p)

/-- The image in `A` of a point of `C` on the boundary is on the boundary of `A`. -/
private theorem base_mem_support {z : C.X}
    (hz : stalkIdeal C.boundary z ≤ maximalIdeal (C.X.presheaf.stalk z)) :
    Tb.base z ∈ A.boundary.support := by
  by_contra hy
  have h := Tb.boundary z
  rw [stalkIdeal_eq_top_of_notMem hy, Ideal.map_top] at h
  rw [h, top_le_iff] at hz
  exact (maximalIdeal.isMaximal _).ne_top hz

/-- **The codimension drops on a ball tube.** If the codimension of `A` is at most `m` on its link, and the ball is visible at the centre of every point of the link of `C` where `T` lies in the maximal ideal, then the codimension of `C` is at most `m - 1` on its link. At a point `w` of the link of `C`, the image of the centre of `w` is the centre of a point of the link of `A`, and `codimLEAtPoint` applies. -/
theorem codimLE (hA : A.ChainConditions) (hC : C.ChainConditions) [CharP k p]
    (hk : IsFFiniteField k p) {m : ℕ} (hcod : A.CodimLE m)
    (hvis : ∀ w : C.Link, Tb.TGerm w.centre ∈ maximalIdeal (C.X.presheaf.stalk w.centre) →
      Tb.BallVisible w.centre) :
    C.CodimLE (m - 1) := by
  intro w
  have : LocallyOfFiniteType C.toBase := IsVariety.finiteType
  have : LocallyOfFiniteType A.toBase := IsVariety.finiteType
  have : IsLocallyNoetherian C.X := LocallyOfFiniteType.isLocallyNoetherian C.toBase
  have : IsLocallyNoetherian A.X := LocallyOfFiniteType.isLocallyNoetherian A.toBase
  have hz : stalkIdeal C.boundary w.centre ≤ maximalIdeal (C.X.presheaf.stalk w.centre) :=
    stalkIdeal_le_maximalIdeal
      ((BethPoint.idealNorm_lt_one_iff w.toBethPoint).1 w.idealNorm_boundary_lt_one)
  have h0 : stalkIdeal A.boundary (Tb.base w.centre) ≠ ⊥ := by
    obtain ⟨a, ha, hspan⟩ := A.boundary_invertible (Tb.base w.centre)
    rw [hspan, ne_eq, Ideal.span_singleton_eq_bot]
    rintro rfl
    exact zero_notMem_nonZeroDivisors ha
  obtain ⟨w', hw'⟩ := BethPoint.exists_linkPoint_centre_of_isReduced (Tb.base_mem_support hz) h0
  have hcod' : A.CodimLEAtPoint (Tb.base w.centre) m := hw' ▸ hcod w'
  exact Tb.codimLEAtPoint hA hC hk hz hcod' (hvis w)

end BallTube

end LinkFrame

end Singularity
