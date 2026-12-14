/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Scheme.NormalizedBlowupExists
import Singularity.Scheme.Projective
import Singularity.Scheme.Reduction

/-!
# Boundary pairs

This file states Definition 8.2.1 of Volume 10, a boundary pair `(Y, π)`, and proves parts 1 and 2 of Lemma 8.2.4. Part 1 says that a blowup of `Y` along an ideal sheaf `J` with support inside the support of `π` is integral, projective and an isomorphism off the support of `π`. Part 2 is the reduction to the exceptional locus: such a blowup is regular if and only if it is regular at every point over the support of `π`.

## Main definitions

* `Singularity.IsBoundaryPair`: Definition 8.2.1, a boundary pair.

## Main results

* `Singularity.IsBoundaryPair.isNowhereDense_support`: the support of `π` is nowhere dense.
* `Singularity.IsBoundaryPair.blowup`: Lemma 8.2.4(1).
* `Singularity.IsBlowup.isRegularScheme_iff`: Lemma 8.2.4(2).

## Part 3

Part 3 of Lemma 8.2.4 says that each point of `W` over the support of `π` is the centre of a point of the link. It is proved in `Singularity/Reduction/LinkCentre.lean` (`exists_linkPoint_centre`) from result A.1.16, a discrete valuation ring that dominates a Noetherian local domain [EGA2, 7.1.7], which is proved in `Singularity/Link/DominatingDVRExists.lean`.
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

/-- The support of the boundary ideal of a boundary pair is nowhere dense. Its support is closed, and if it had an interior point then, `Y` being irreducible, its interior would be dense and the support would be all of `Y`. On the reduced scheme `Y` only the zero ideal sheaf has full support, and `π` is nonzero. -/
theorem IsBoundaryPair.isNowhereDense_support {k : Type u} [Field k] {f : Y ⟶ Spec (.of k)}
    {π : Y.IdealSheafData} (hY : IsBoundaryPair f π) : IsNowhereDense (π.support : Set Y) := by
  have := hY.isVariety
  have := hY.irreducible
  have : IsReduced Y := IsVariety.reduced (f := f)
  rw [π.support.isClosed.isNowhereDense_iff, ← Set.not_nonempty_iff_eq_empty]
  intro hne
  have huniv : (π.support : Set Y) = Set.univ := Set.eq_univ_of_univ_subset <|
    (isOpen_interior.dense hne).closure_eq ▸
      π.support.isClosed.closure_subset_iff.2 interior_subset
  exact hY.ne_bot (Scheme.IdealSheafData.support_eq_top_iff.1
    (SetLike.coe_injective (huniv.trans TopologicalSpace.Closeds.coe_top.symm)))

/-- Lemma 8.2.4(1). Let `(Y, π)` be a boundary pair and let `σ : W ⟶ Y` be the blowup along an ideal sheaf `J` whose support lies in the support of `π`. Then `W` is integral, and `σ` is projective and an isomorphism over the complement of the support of `π`. The support of `J` is nowhere dense, so this is Proposition 6.1.4. -/
theorem IsBoundaryPair.blowup {k : Type u} [Field k] {f : Y ⟶ Spec (.of k)}
    {π J : Y.IdealSheafData} (hY : IsBoundaryPair f π) (hJ : (J.support : Set Y) ⊆ π.support)
    {σ : W ⟶ Y} (hσ : IsBlowup σ J) :
    IsIntegral W ∧ IsLocallyProjective σ ∧ IsIso (σ ∣_ supportCompl π) := by
  have := hY.isVariety
  have := hY.irreducible
  have := Reduction.isNoetherian_of_isVariety f
  have : IsReduced Y := IsVariety.reduced (f := f)
  have : IsIntegral Y := isIntegral_of_irreducibleSpace_of_isReduced Y
  have := hσ.isIso_restrict_supportCompl
  exact ⟨hσ.isIntegral (hY.isNowhereDense_support.mono hJ), hσ.isLocallyProjective,
    Reduction.isIso_restrict_of_le σ (U := supportCompl J) fun y hy hJy => hy (hJ hJy)⟩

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
