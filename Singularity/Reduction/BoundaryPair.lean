/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Scheme.OneBlowup

/-!
# Boundary pairs

This file states Definition 8.2.1 of Volume 10, a boundary pair `(Y, π)`, and proves part 2 of Lemma 8.2.4, the reduction to the exceptional locus: a blowup of `Y` along an ideal sheaf `J` with support inside the boundary is regular if and only if it is regular at every point over the boundary.

## Main definitions

* `Singularity.IsBoundaryPair`: Definition 8.2.1, a boundary pair.

## Main results

* `Singularity.IsBlowup.isRegularScheme_iff`: Lemma 8.2.4(2).

## What is not proved

Part 1 of Lemma 8.2.4 says that the blowup `W` is integral and that `σ` is projective. The library does not prove that a morphism with the universal property of `IsBlowup` is projective, or that it is dominant. Part 3 says that each point of `W` over the boundary is the centre of a point of the link. Its proof needs a discrete valuation ring that dominates a Noetherian local domain [EGA2, 7.1.7], which Mathlib does not have, and the comparison of links along a model (Theorem 7.3.5). Lemma 12.3.2 takes part 3 as a hypothesis (`Singularity/Frames/Principalization.lean`).
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace Singularity

variable {Y W : Scheme.{u}}

/-- Definition 8.2.1, a boundary pair over `k`. The scheme `Y` is a normal integral variety over `k` and `π` is a nonzero ideal sheaf on `Y`, the boundary ideal, such that the complement of its support, the boundary, is regular. A variety is reduced, so it is integral when it is irreducible, and its local rings are integrally closed domains when it is normal. -/
structure IsBoundaryPair {k : Type u} [Field k] (f : Y ⟶ Spec (.of k)) (π : Y.IdealSheafData) :
    Prop where
  isVariety : IsVariety Y f
  irreducible : IrreducibleSpace Y
  normal : ∀ y : Y, IsIntegrallyClosed (Y.presheaf.stalk y)
  ne_bot : π ≠ ⊥
  regular : (π.support : Set Y)ᶜ ⊆ regularLocus Y

/-- Lemma 8.2.4(2), the reduction to the exceptional locus. Let `σ : W ⟶ Y` be the blowup along an ideal sheaf `J` whose support lies in the support of `π`, and assume that `Y` is regular off the support of `π`, as for a boundary pair. Then `W` is regular if and only if it is regular at every point over the support of `π`: over the complement the blowup is an isomorphism. -/
theorem IsBlowup.isRegularScheme_iff [IsLocallyNoetherian Y] {σ : W ⟶ Y} {J π : Y.IdealSheafData}
    (hσ : IsBlowup σ J) (hJ : (J.support : Set Y) ⊆ π.support)
    (hreg : (π.support : Set Y)ᶜ ⊆ regularLocus Y) :
    IsRegularScheme W ↔ ∀ w : W, σ w ∈ π.support → IsRegularLocalRing (W.presheaf.stalk w) := by
  refine ⟨fun h w _ => h w, fun h w => ?_⟩
  by_cases hw : σ w ∈ π.support
  · exact h w hw
  · exact (hσ.isRegularLocalRing_stalk_iff fun hwJ => hw (hJ hwJ)).2 (hreg hw)

end Singularity
