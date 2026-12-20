/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Algebra.RegularIntegrallyClosed
import Singularity.Frames.ClosureKernelLocal
import Singularity.Frames.ClosureLogResolutionWall
import Singularity.Frames.ConductorNormalLocus

/-!
# The normalization of the closure is regular off the boundary

For Statement P (node SG0V10110G), step (6r) of leaf L6 of the closure frames, on issue #1432. Let `A_V` be the frame of the closure step on the open set `V` of the stable log resolution `g : Y ⟶ X`, taken with `b` the bad ideal of the closure of a point `ξ` of `X`. Let `η` be a point of `V` over `ξ`, let `Z` be the closure of `η` in `V`, and let `ν : Z̃ ⟶ Z` be a normalization. The frame on `Z̃` has the boundary `π 𝒪_{Z̃}`, so it has to be regular off the support of `π 𝒪_{Z̃}`.

## The proof

Let `w` be a point of `Z̃` off the support of `π 𝒪_{Z̃}`, and `y` its image in `V`. Then `y` lies off the boundary of `A_V`, so `g y` lies off the boundary of `A` and, as `y ∈ V`, off the support of `b`. The point `g y` lies in the closure of `ξ = g η`, so the closure of `ξ` is regular at `g y`: `𝒪_{X, g y} / I_{ξ}` is a regular local ring. The map `g` is an isomorphism over the complement of the boundary, so the map of local rings at `y` is an isomorphism. It carries the prime of `ξ` in `𝒪_{X, g y}` to the prime of `η` in `𝒪_{V, y}`, since a map of local rings pulls the maximal ideal back to the maximal ideal and commutes with the maps to the local rings of generizations. So `Z` is regular at the image `z` of `w`.

A regular local ring is an integrally closed domain, so `z` lies off the support of the conductor of `ν` (Lemma 12.2.1 of Volume 10). Then `ν` is an isomorphism over a neighbourhood of `z`, so it is an isomorphism on local rings at `w`, and `Z̃` is regular at `w`.

## Main results

* `Singularity.IsNormalization.isIso_stalkMap_of_isIntegrallyClosed`: a normalization is an isomorphism on local rings over a point at which the local ring is an integrally closed domain.
* `Singularity.IsNormalization.isRegularLocalRing_stalk`: the normalization is regular over a regular point.
* `Singularity.isRegularLocalRing_quotient_of_isIso_stalkMap`: regularity of the closure of a point moves along an isomorphism of local rings.
* `Singularity.LinkFrame.IsStableLogResolution.isRegularLocalRing_closure_localFrame`: the closure of `η` is regular off the boundary of `A_V`.
* `Singularity.LinkFrame.IsStableLogResolution.regular_off_boundary_closure`: its normalization is regular off the inverse image of the boundary.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory Topology

universe u

namespace Singularity

section Normalization

variable {Z Y : Scheme.{u}} [IsReduced Z] [IsLocallyNoetherian Z] {ν : Y ⟶ Z}

/-- **A normalization is a local isomorphism over normal points.** If the local ring of `Z` at `ν y` is an integrally closed domain, then `ν y` lies off the support of the conductor, so some section `c` of the conductor on an affine open set is a unit at `ν y`. The normalization is an isomorphism over `D(c)`, and so on local rings at `y`. -/
theorem IsNormalization.isIso_stalkMap_of_isIntegrallyClosed (hν : IsNormalization ν) (y : Y)
    [IsDomain (Z.presheaf.stalk (ν y))] [IsIntegrallyClosed (Z.presheaf.stalk (ν y))] :
    IsIso (ν.stalkMap y) := by
  have hy := OneBlowup.notMem_support_conductorSheaf hν (x := ν y)
  obtain ⟨V, hV⟩ := exists_affineOpens_mem (ν y)
  rw [Scheme.IdealSheafData.mem_support_iff_of_mem hV, Scheme.mem_zeroLocus_iff] at hy
  push Not at hy
  obtain ⟨c, hc, hyc⟩ := hy
  have := OneBlowup.isIso_restrict_basicOpen_of_mem_conductorSheaf hν V hc
  exact isIso_stalkMap_of_isIso_morphismRestrict ν _ hyc

/-- **The normalization is regular over a regular point**: a regular local ring is an integrally closed domain, so `ν` is an isomorphism on local rings at `y`. -/
theorem IsNormalization.isRegularLocalRing_stalk (hν : IsNormalization ν) (y : Y)
    [IsRegularLocalRing (Z.presheaf.stalk (ν y))] : IsRegularLocalRing (Y.presheaf.stalk y) := by
  have := Algebra.isDomain_of_isRegularLocalRing (Z.presheaf.stalk (ν y))
  have := Algebra.isIntegrallyClosed_of_isRegularLocalRing (Z.presheaf.stalk (ν y))
  have := hν.isIso_stalkMap_of_isIntegrallyClosed y
  exact IsRegularLocalRing.of_ringEquiv (asIso (ν.stalkMap y)).commRingCatIsoToRingEquiv

end Normalization

/-- **Regularity of a closure moves along an isomorphism of local rings.** Let `f : V ⟶ X`, let `y` lie in the closure of `η`, and let the map of local rings at `y` be an isomorphism. If the closure of `f η` is regular at `f y`, the closure of `η` is regular at `y`. The isomorphism pulls the prime of `η` back to the prime of `f η`: an element `a` lies in the first exactly when its image in the local ring at `η` is not a unit, and that image is the image of `a` in the local ring at `f η` followed by the local map at `η`. -/
theorem isRegularLocalRing_quotient_of_isIso_stalkMap {V X : Scheme.{u}} (f : V ⟶ X) {η y : V}
    {ξ : X} (hη : f η = ξ) (hy : y ∈ closure {η}) [IsIso (f.stalkMap y)]
    (h : IsRegularLocalRing (X.presheaf.stalk (f y) ⧸ stalkIdeal (componentIdeal {ξ}) (f y))) :
    IsRegularLocalRing (V.presheaf.stalk y ⧸ stalkIdeal (componentIdeal {η}) y) := by
  subst hη
  have hs : η ⤳ y := specializes_iff_mem_closure.2 hy
  rw [stalkIdeal_componentIdeal_singleton (f.base.hom.map_specializes hs)] at h
  rw [stalkIdeal_componentIdeal_singleton hs]
  let e := (asIso (f.stalkMap y)).commRingCatIsoToRingEquiv
  have hc : (generizationPrime hs).comap e =
      generizationPrime (f.base.hom.map_specializes hs) := by
    ext a
    simp only [generizationPrime, Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    change ¬IsUnit ((V.presheaf.stalkSpecializes hs).hom ((f.stalkMap y).hom a)) ↔ _
    rw [← Scheme.Hom.stalkSpecializes_stalkMap_apply, isUnit_map_iff]
  clear_value e
  refine IsRegularLocalRing.of_ringEquiv (Ideal.quotientEquiv
    (generizationPrime (f.base.hom.map_specializes hs)) (generizationPrime hs) e ?_)
  rw [Ideal.map_comap_of_equiv, ← hc, Ideal.comap_symm, Ideal.map_comap_eq_self_of_equiv]

namespace LinkFrame

variable {k : Type u} [Field k] {A : LinkFrame.{u} k} {J b I : A.X.IdealSheafData} {M : ℕ}
  {Y : Scheme.{u}} {g : Y ⟶ A.X}

/-- At a point of `V` over the complement of the boundary, the map of local rings along `V ⟶ X` is an isomorphism: `g` is an isomorphism over the complement of the boundary, and `V` is open in `Y`. -/
theorem IsStableLogResolution.isIso_stalkMap_localMap
    (hLR : A.IsStableLogResolution (J * (b ⊔ A.boundary ^ M)) I g)
    (hint : ∀ i, ∃ N, A.IsIntegralFlow i N) (hbinv : A.IsInvariant b) (hb0 : ∃ x, x ∉ b.support)
    (hJ : A.IsStable J) (hbM : A.IsStable (b ⊔ A.boundary ^ M))
    {y : (hLR.localFrame hint hbinv hb0).X} (hy : hLR.localMap hint hbinv hb0 y ∉ A.boundary.support) :
    IsIso ((hLR.localMap hint hbinv hb0).stalkMap y) := by
  have := hLR.isIso_restrict_boundary hJ hbM
  have := Reduction.isIso_stalkMap_of_isIso_restrict g (supportCompl A.boundary)
    ((hLR.localOpen hint hbinv hb0).U.ι y) hy
  have h1 := (IsOpenImmersion.iff_isIso_stalkMap.1
    (hLR.localOpen hint hbinv hb0).U.instIsOpenImmersionι).2 y
  exact cast (congrArg IsIso
    (Scheme.Hom.stalkMap_comp (hLR.localOpen hint hbinv hb0).U.ι g y).symm)
    (IsIso.comp_isIso' this h1)

variable {ξ : A.X} (hLR : A.IsStableLogResolution (J * (A.closureBadIdeal ξ ⊔ A.boundary ^ M)) I g)
  (hint : ∀ i, ∃ N, A.IsIntegralFlow i N) (hbinv : A.IsInvariant (A.closureBadIdeal ξ))
  (hb0 : ∃ x, x ∉ (A.closureBadIdeal ξ).support) (hJ : A.IsStable J)
  (hbM : A.IsStable (A.closureBadIdeal ξ ⊔ A.boundary ^ M))
  {η : (hLR.localFrame hint hbinv hb0).X} (hη : hLR.localMap hint hbinv hb0 η = ξ)
include hJ hbM hη

/-- **The closure of `η` is regular off the boundary of `A_V`.** Let `z` be a point of the closure `Z` of `η` whose image `y` in `V` is off the boundary of `A_V`. Then `g y` is off the boundary of `A` and off the support of the bad ideal of the closure of `ξ`, and lies in that closure, so the closure of `ξ` is regular at `g y`. The map of local rings at `y` is an isomorphism, so `Z` is regular at `z`. -/
theorem IsStableLogResolution.isRegularLocalRing_closure_localFrame
    (z : (componentIdeal {η}).subscheme)
    (hz : (componentIdeal {η}).subschemeι z ∉ (hLR.localFrame hint hbinv hb0).boundary.support) :
    IsRegularLocalRing ((componentIdeal {η}).subscheme.presheaf.stalk z) := by
  rw [isRegularLocalRing_stalk_subscheme_iff]
  set y := (componentIdeal {η}).subschemeι z
  have hyc : y ∈ closure {η} := by
    rw [← coe_support_componentIdeal_singleton, ← Scheme.IdealSheafData.range_subschemeι]
    exact ⟨z, rfl⟩
  have hgy : (hLR.localOpen hint hbinv hb0).U.ι y ∉ (A.boundary.comap g).support :=
    fun h => hz ((mem_support_comap _ _ _).2 h)
  have hx : hLR.localMap hint hbinv hb0 y ∉ A.boundary.support :=
    fun h => hgy ((mem_support_comap _ _ _).2 h)
  have hxb := hLR.notMem_support_of_mem_localOpen hint hbinv hb0
    y.2 hgy
  have hxc : hLR.localMap hint hbinv hb0 y ∈ closure {ξ} := by
    have hs := (hLR.localMap hint hbinv hb0).base.hom.map_specializes
      (specializes_iff_mem_closure.2 hyc)
    rw [← specializes_iff_mem_closure]
    convert hs using 1
    exact hη.symm
  have := hLR.isIso_stalkMap_localMap hint hbinv hb0 hJ hbM hx
  exact isRegularLocalRing_quotient_of_isIso_stalkMap _ hη hyc
    (isRegularLocalRing_quotient_of_notMem_support_closureBadIdeal hxc hxb)

/-- **The normalization of the closure is regular off the boundary** (step (6r)). Let `ν : Z̃ ⟶ Z` be a normalization of the closure `Z` of `η`. A point `w` of `Z̃` off the support of `π 𝒪_{Z̃}` maps to a point of `Z` off the boundary of `A_V`, at which `Z` is regular, and `ν` is an isomorphism on local rings over a regular point. -/
theorem IsStableLogResolution.regular_off_boundary_closure
    [IsIntegral (componentIdeal {η}).subscheme] {Z : Scheme.{u}}
    {ν : Z ⟶ (componentIdeal {η}).subscheme} (hν : IsNormalization ν) :
    (((hLR.localFrame hint hbinv hb0).boundary.comap (ν ≫ (componentIdeal {η}).subschemeι)).support :
      Set Z)ᶜ ⊆ regularLocus Z := by
  intro w hw
  have : IsLocallyNoetherian (componentIdeal {η}).subscheme :=
    LocallyOfFiniteType.isLocallyNoetherian (componentIdeal {η}).subschemeι
  have := hLR.isRegularLocalRing_closure_localFrame hint hbinv hb0 hJ hbM hη (ν w)
    fun h => hw ((mem_support_comap _ _ _).2 h)
  exact hν.isRegularLocalRing_stalk w

end LinkFrame

end Singularity
