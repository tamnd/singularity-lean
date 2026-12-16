/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.BadLocus
import Singularity.Scheme.StalkIdealGeneralization

/-!
# The bad ideal of the closure of a point

For Statement P (node SG0V10110G), leaf L9 of the closure frames, on issue #1432. Let `A` be a link frame, `ξ` a point of `X` and `Y` the closure of `ξ`, with its reduced ideal `I_Y`. The bad set of `Y` is the set of the points of `Y` that lie on the boundary or at which `Y` is not regular, that is at which `𝒪_{X,y} / I_{Y,y}` is not a regular local ring. It is closed: `Y` is a closed subscheme of `X`, so it is of finite type over `k`, and its regular locus is open. The bad ideal of `Y` is the vanishing ideal of the bad set. Proposition 11.11(e) of Volume 10 of the handbook needs an ideal `b` that is the unit ideal at `ξ` and such that at every point of `Y` at which `b` is the unit ideal, `Y` is regular and the boundary is the unit ideal. The bad ideal has these properties when `ξ` is not on the boundary: `𝒪_{X,ξ} / I_{Y,ξ}` is the residue field at `ξ`.

The stalk of `I_Y` at a point `y` of `Y` is the prime of `ξ` in `𝒪_{X,y}` (`stalkIdeal_componentIdeal_singleton`): both are the radical ideal whose primes are the points of `Y` that specialize to `y`.

## Main definitions

* `Singularity.LinkFrame.closureBadSet`: the points of the closure of `ξ` on the boundary or at which the closure is not regular.
* `Singularity.LinkFrame.closureBadIdeal`: the reduced ideal sheaf of the bad set.

## Main results

* `Singularity.stalkIdeal_componentIdeal_singleton`: the stalk of the ideal of the closure of `ξ` at a specialization `y` is the prime of `ξ` in `𝒪_{X,y}`.
* `Singularity.LinkFrame.isClosed_closureBadSet`: the bad set is closed.
* `Singularity.LinkFrame.notMem_support_closureBadIdeal`: if `ξ` is not on the boundary, the bad ideal is the unit ideal at `ξ`.
* `Singularity.LinkFrame.notMem_boundary_of_notMem_support_closureBadIdeal` and `Singularity.LinkFrame.isRegularLocalRing_quotient_of_notMem_support_closureBadIdeal`: at a point of the closure off the support of the bad ideal, the boundary is the unit ideal and the closure is regular.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

namespace Singularity

variable {X : Scheme.{u}}

/-- The ideal of the closure of a point is the vanishing ideal of that closure. -/
theorem componentIdeal_singleton_eq (ξ : X) :
    componentIdeal {ξ} = Scheme.IdealSheafData.vanishingIdeal ⟨closure {ξ}, isClosed_closure⟩ :=
  rfl

/-- The support of the ideal of the closure of a point is that closure. -/
theorem coe_support_componentIdeal_singleton (ξ : X) :
    ((componentIdeal {ξ}).support : Set X) = closure {ξ} :=
  Scheme.IdealSheafData.coe_support_vanishingIdeal _

/-- **The stalk of the ideal of the closure of `ξ`** at a specialization `y` of `ξ` is the prime of `ξ` in `𝒪_{X,y}`. The stalk lies in that prime, since `ξ` is in the support. It is radical, and a prime that contains it is the prime of a generization `s` of `y` in the closure of `ξ`, which contains the prime of `ξ`. -/
theorem stalkIdeal_componentIdeal_singleton {ξ y : X} (h : ξ ⤳ y) :
    stalkIdeal (componentIdeal {ξ}) y = generizationPrime h := by
  have hsupp := coe_support_componentIdeal_singleton ξ
  refine le_antisymm ((stalkIdeal_le_generizationPrime_iff _ h).2 ?_) ?_
  · rw [← SetLike.mem_coe, hsupp]
    exact subset_closure (Set.mem_singleton ξ)
  · rw [componentIdeal, ← (isRadical_stalkIdeal_vanishingIdeal _ y).radical,
      Ideal.radical_eq_sInf]
    refine le_sInf fun q ⟨hle, hq⟩ => ?_
    have := hq
    obtain ⟨s, hs, rfl⟩ := exists_generizationPrime_eq y q
    have hsY : s ∈ closure {ξ} := by
      rw [← hsupp, SetLike.mem_coe]
      exact (stalkIdeal_le_generizationPrime_iff _ hs).1 hle
    exact (generizationPrime_le_iff h hs).2 (specializes_iff_mem_closure.2 hsY)

/-- The stalk of the ideal of the closure of `ξ` at `ξ` is the maximal ideal. -/
theorem stalkIdeal_componentIdeal_singleton_self (ξ : X) :
    stalkIdeal (componentIdeal {ξ}) ξ = maximalIdeal (X.presheaf.stalk ξ) := by
  rw [stalkIdeal_componentIdeal_singleton (specializes_refl ξ)]
  ext g
  simp only [generizationPrime, Ideal.mem_comap, TopCat.Presheaf.stalkSpecializes_refl]
  rfl

/-- A point `y` of the closure of `ξ` is the image of a point `z` of the closed subscheme, and the local ring of the closed subscheme at `z` is regular if and only if `𝒪_{X,y} / I_{Y,y}` is. -/
theorem isRegularLocalRing_stalk_subscheme_iff (ξ : X) (z : (componentIdeal {ξ}).subscheme) :
    IsRegularLocalRing ((componentIdeal {ξ}).subscheme.presheaf.stalk z) ↔
      IsRegularLocalRing (X.presheaf.stalk ((componentIdeal {ξ}).subschemeι z) ⧸
        stalkIdeal (componentIdeal {ξ}) ((componentIdeal {ξ}).subschemeι z)) :=
  ⟨fun _ => IsRegularLocalRing.of_ringEquiv (stalkSubschemeEquiv _ z).symm,
    fun _ => IsRegularLocalRing.of_ringEquiv (stalkSubschemeEquiv _ z)⟩

namespace LinkFrame

variable {k : Type u} [Field k] (A : LinkFrame.{u} k)

/-- **The bad set of the closure of `ξ`**: the points `y` of the closure `Y` of `ξ` that lie on the boundary, or at which `Y` is not regular: `𝒪_{X,y} / I_{Y,y}` is not a regular local ring. -/
def closureBadSet (ξ : A.X) : Set A.X :=
  {y | y ∈ closure {ξ} ∧ (y ∈ A.boundary.support ∨
    ¬ IsRegularLocalRing (A.X.presheaf.stalk y ⧸ stalkIdeal (componentIdeal {ξ}) y))}

/-- The bad set is the part of the closure of `ξ` on the boundary, together with the image of the complement of the regular locus of the closed subscheme. -/
theorem closureBadSet_eq (ξ : A.X) :
    A.closureBadSet ξ = (closure {ξ} ∩ (A.boundary.support : Set A.X)) ∪
      (componentIdeal {ξ}).subschemeι '' (regularLocus (componentIdeal {ξ}).subscheme)ᶜ := by
  have hrange : Set.range (componentIdeal {ξ}).subschemeι = closure {ξ} := by
    rw [Scheme.IdealSheafData.range_subschemeι, coe_support_componentIdeal_singleton]
  ext y
  constructor
  · rintro ⟨hy, hb | hreg⟩
    · exact Or.inl ⟨hy, hb⟩
    · obtain ⟨z, rfl⟩ : y ∈ Set.range (componentIdeal {ξ}).subschemeι := hrange ▸ hy
      exact Or.inr ⟨z, fun hz => hreg ((isRegularLocalRing_stalk_subscheme_iff ξ z).1 hz), rfl⟩
  · rintro (⟨hy, hb⟩ | ⟨z, hz, rfl⟩)
    · exact ⟨hy, Or.inl hb⟩
    · exact ⟨hrange ▸ Set.mem_range_self z,
        Or.inr fun h => hz ((isRegularLocalRing_stalk_subscheme_iff ξ z).2 h)⟩

/-- The bad set is closed. The closed subscheme on the closure of `ξ` is of finite type over `k`, so its regular locus is open, and the closed embedding maps the complement to a closed set. -/
theorem isClosed_closureBadSet (ξ : A.X) : IsClosed (A.closureBadSet ξ) := by
  have : LocallyOfFiniteType A.toBase := IsVariety.finiteType
  have hopen := regularLocus_isOpen_of_field _ ((componentIdeal {ξ}).subschemeι ≫ A.toBase)
  rw [closureBadSet_eq]
  exact (isClosed_closure.inter A.boundary.support.isClosed).union
    ((componentIdeal {ξ}).subschemeι.isClosedEmbedding.isClosedMap _ hopen.isClosed_compl)

/-- **The bad ideal of the closure of `ξ`**: the reduced ideal sheaf with the bad set as support. -/
noncomputable def closureBadIdeal (ξ : A.X) : A.X.IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal ⟨A.closureBadSet ξ, A.isClosed_closureBadSet ξ⟩

theorem coe_support_closureBadIdeal (ξ : A.X) :
    ((A.closureBadIdeal ξ).support : Set A.X) = A.closureBadSet ξ :=
  Scheme.IdealSheafData.coe_support_vanishingIdeal _

/-- The support of the bad ideal lies in the closure of `ξ`. -/
theorem support_closureBadIdeal_subset (ξ : A.X) :
    ((A.closureBadIdeal ξ).support : Set A.X) ⊆ closure {ξ} := by
  rw [coe_support_closureBadIdeal]
  exact fun _ hy => hy.1

variable {A}

/-- **The bad ideal is the unit ideal at `ξ`** if `ξ` is not on the boundary: `𝒪_{X,ξ} / I_{Y,ξ}` is the residue field at `ξ`, which is regular. -/
theorem notMem_support_closureBadIdeal {ξ : A.X} (hξ : ξ ∉ A.boundary.support) :
    ξ ∉ (A.closureBadIdeal ξ).support := by
  rw [← SetLike.mem_coe, coe_support_closureBadIdeal]
  rintro ⟨-, hb | hreg⟩
  · exact hξ hb
  · apply hreg
    rw [stalkIdeal_componentIdeal_singleton_self]
    exact IsRegularLocalRing.of_ringEquiv (RingEquiv.refl (ResidueField (A.X.presheaf.stalk ξ)))

/-- At a point of the closure of `ξ` off the support of the bad ideal, the boundary is the unit ideal. -/
theorem notMem_boundary_of_notMem_support_closureBadIdeal {ξ y : A.X} (hy : y ∈ closure {ξ})
    (hb : y ∉ (A.closureBadIdeal ξ).support) : y ∉ A.boundary.support := fun h =>
  hb (by
    rw [← SetLike.mem_coe, coe_support_closureBadIdeal]
    exact ⟨hy, Or.inl h⟩)

/-- At a point `y` of the closure `Y` of `ξ` off the support of the bad ideal, `Y` is regular: `𝒪_{X,y} / I_{Y,y}` is a regular local ring. -/
theorem isRegularLocalRing_quotient_of_notMem_support_closureBadIdeal {ξ y : A.X}
    (hy : y ∈ closure {ξ}) (hb : y ∉ (A.closureBadIdeal ξ).support) :
    IsRegularLocalRing (A.X.presheaf.stalk y ⧸ stalkIdeal (componentIdeal {ξ}) y) := by
  by_contra h
  apply hb
  rw [← SetLike.mem_coe, coe_support_closureBadIdeal]
  exact ⟨hy, Or.inr h⟩

end LinkFrame

end Singularity
