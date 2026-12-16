/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.StableLogResolution
import Singularity.Reduction.SncOpen

/-!
# The bad locus of the boundary of a frame

For Statement P (node SG0V10110G), item pbad-C, on issue #1432. The bad locus of a link frame `A` is the set of the points at which the boundary is not snc. It is closed, since the snc locus of an ideal sheaf on a scheme locally of finite type over a field is open. The bad ideal is its vanishing ideal, the reduced ideal sheaf with the bad locus as support. The bad locus lies in the boundary, since off the boundary the local rings are regular and the reduced ideal of the boundary is the unit ideal there. Off the support of the bad ideal the boundary is snc, which is the hypothesis on the snc locus that partial principalization (item P 21a) asks of a stable ideal. Lemma 11.1(d) of Volume 10 of the handbook says that the bad ideal is stable; that is proved from the descent of the snc property along the generic translate of a flow.

## Main definitions

* `Singularity.LinkFrame.badLocus`: the points at which the boundary is not snc.
* `Singularity.LinkFrame.badIdeal`: the reduced ideal sheaf of the bad locus.

## Main results

* `Singularity.LinkFrame.isClosed_badLocus`: the bad locus is closed.
* `Singularity.LinkFrame.coe_support_badIdeal`: the support of the bad ideal is the bad locus.
* `Singularity.LinkFrame.badLocus_subset_boundary`: the bad locus lies in the boundary.
* `Singularity.LinkFrame.isSncPointOf_of_notMem_support_badIdeal`: off the support of the bad ideal the boundary is snc.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry

universe u

namespace Singularity.LinkFrame

variable {k : Type u} [Field k] (A : LinkFrame.{u} k)

/-- **The bad locus** of the boundary: the points at which the boundary is not snc. -/
def badLocus : Set A.X := {x | ¬ IsSncPointOf A.boundary x}

/-- The bad locus is closed: the snc locus of an ideal sheaf on a scheme locally of finite type over a field is open. -/
theorem isClosed_badLocus : IsClosed A.badLocus := by
  have : LocallyOfFiniteType A.toBase := IsVariety.finiteType
  exact (isOpen_setOf_isSncAt A.toBase
    (Scheme.IdealSheafData.vanishingIdeal A.boundary.support)).isClosed_compl

/-- **The bad ideal**: the reduced ideal sheaf with the bad locus as support. -/
noncomputable def badIdeal : A.X.IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal ⟨A.badLocus, A.isClosed_badLocus⟩

theorem coe_support_badIdeal : (A.badIdeal.support : Set A.X) = A.badLocus :=
  Scheme.IdealSheafData.coe_support_vanishingIdeal ⟨A.badLocus, A.isClosed_badLocus⟩

/-- The bad locus lies in the boundary: off the boundary the local ring is regular and the reduced ideal of the boundary is the unit ideal, which is snc. -/
theorem badLocus_subset_boundary :
    A.badLocus ⊆ (A.boundary.support : Set A.X) := by
  intro x hx
  by_contra hb
  have : IsRegularLocalRing (A.X.presheaf.stalk x) := A.regular_off_boundary hb
  have hv : x ∉ (Scheme.IdealSheafData.vanishingIdeal A.boundary.support).support := by
    rw [← SetLike.mem_coe, Scheme.IdealSheafData.coe_support_vanishingIdeal]
    exact hb
  have hsnc : IsSncPointOf A.boundary x := by
    rw [IsSncPointOf, stalkIdeal_eq_top_of_notMem hv]
    exact isSncAt_top
  exact (show ¬ IsSncPointOf A.boundary x from hx) hsnc

/-- Off the support of the bad ideal the boundary is snc. -/
theorem isSncPointOf_of_notMem_support_badIdeal {x : A.X} (hx : x ∉ A.badIdeal.support) :
    IsSncPointOf A.boundary x := by
  rw [← SetLike.mem_coe, coe_support_badIdeal] at hx
  exact not_not.1 (show ¬ ¬ IsSncPointOf A.boundary x from hx)

end Singularity.LinkFrame
