/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.StableLogResolution
import Singularity.Frames.TubeFrame
import Singularity.Frames.ClassCorrection
import Singularity.Frames.ClassCorrectionControl
import Singularity.Frames.FrameSliceStable
import Singularity.Frames.OneBlowupMain
import Singularity.Control.CommonRefinement
import Singularity.Scheme.BlowupStratumGowardMonomial
import Singularity.Link.Skeleton
import Singularity.Scheme.Reduction

/-!
# Partial principalization

For Statement P (node SG0V10110G), item P 21a, on issue #1432. In the loop of Proposition 11.22 of Volume 10 we have a link frame `A`, a stable ideal `φ` whose stalks are principal and off whose support the boundary is snc, and a finite set `l` of generic points of deeper strata that are already snc. Put `σ = ∏_{ξ' ∈ l} I_{cl ξ'}`. A stable log resolution `g` of `φ + σ` is a partial principalization: it is an isomorphism off the support of `φ`, the inverse image of `φ + σ` is invertible, at each point one of the inverse images of `φ` and `σ` contains the other, the points where the inverse image of `σ` is proper or that of `φ` is the unit ideal are snc, the inverse image of `φ` is not inside that of `σ` near the points over `l`, and over a point `ξ` of the stratum it is.

The next step localizes at the locus where `φ ≤ σ`. On a torus stable open set this locus is the wall of `φ + σ` and `σ`, so each of its points has a basic open neighbourhood of a homogeneous section inside it.

## Main definitions

* `LinkFrame.closureProduct`: the product of the ideals of the closures of the points of `l`.
* `LinkFrame.DeeperStrata`: the conditions on the deeper strata.
* `LinkFrame.IsPartialPrincipalization`: the properties of a partial principalization.

## Main results

* `Singularity.le_or_le_of_sup_eq_span_singleton`: in a local ring, if the sum of two ideals is principal, one contains the other.
* `LinkFrame.IsStableLogResolution.isPartialPrincipalization`: a stable log resolution of `φ + σ` is a partial principalization.
* `LinkFrame.StableOpen.exists_basicOpen_stalkIdeal_le`: the locus where `φ ≤ σ` contains a basic open neighbourhood of a homogeneous section around each of its points.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory Topology

universe u

namespace Singularity

/-- **In a local ring, if the sum of two ideals is principal, one of them contains the other.** Write the generator as `p + q` with `p ∈ P` and `q ∈ Q`, and `p = r (p + q)`, `q = s (p + q)`. If `r + s` is a unit then `r` or `s` is a unit, and then `p + q` lies in `P` or in `Q`. Otherwise `1 - r - s` is a unit that kills `p + q`, so both ideals are zero. -/
theorem le_or_le_of_sup_eq_span_singleton {R : Type*} [CommRing R] [IsLocalRing R]
    {P Q : Ideal R} {a : R} (h : P ⊔ Q = Ideal.span {a}) : P ≤ Q ∨ Q ≤ P := by
  have ha : a ∈ P ⊔ Q := h ▸ Ideal.mem_span_singleton_self a
  obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.1 ha
  have hpP : p ∈ Ideal.span {p + q} := by rw [← h]; exact Ideal.mem_sup_left hp
  have hqQ : q ∈ Ideal.span {p + q} := by rw [← h]; exact Ideal.mem_sup_right hq
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.1 hpP
  obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.1 hqQ
  have hmem : ∀ {I : Ideal R} {x c : R}, x ∈ I → IsUnit c → c * (p + q) = x → p + q ∈ I := by
    intro I x c hx hc hcx
    obtain ⟨u, rfl⟩ := hc
    have : p + q = ↑u⁻¹ * x := by rw [← hcx, ← mul_assoc, Units.inv_mul, one_mul]
    rw [this]
    exact I.mul_mem_left _ hx
  have hle : ∀ {I : Ideal R}, p + q ∈ I → P ⊔ Q ≤ I := fun hI =>
    h.le.trans (Ideal.span_le.2 (Set.singleton_subset_iff.2 hI))
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self (r + s) with hu | hu
  · rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add hu with hr' | hs'
    · exact Or.inr (le_sup_right.trans (hle (hmem hp hr' hr)))
    · exact Or.inl (le_sup_left.trans (hle (hmem hq hs' hs)))
  · have h0 : p + q = 0 := by
      have : (1 - (r + s)) * (p + q) = 0 := by
        rw [sub_mul, one_mul, add_mul, hr, hs, sub_self]
      exact hu.mul_right_eq_zero.1 this
    have hbot : P ⊔ Q ≤ ⊥ := hle (by rw [h0]; exact Submodule.zero_mem _)
    exact Or.inl (le_sup_left.trans (hbot.trans bot_le))


section Pullback

variable {X Y : Scheme.{u}} (g : Y ⟶ X) {J : X.IdealSheafData} {y : Y}

/-- If `g y` lies in the support of `J`, the inverse image of `J` at `y` is proper, because the stalk map is a local homomorphism. -/
theorem pullbackIdealAt_ne_top_of_mem_support (h : g y ∈ J.support) : pullbackIdealAt g J y ≠ ⊤ := by
  intro htop
  apply (IsLocalRing.maximalIdeal.isMaximal (Y.presheaf.stalk y)).ne_top
  rw [eq_top_iff, ← htop, pullbackIdealAt, Ideal.map_le_iff_le_comap]
  refine (stalkIdeal_le_maximalIdeal h).trans fun r hr => Ideal.mem_comap.2 ?_
  exact (IsLocalRing.mem_maximalIdeal _).2 fun hu =>
    (IsLocalRing.mem_maximalIdeal _).1 hr (isUnit_of_map_unit _ r hu)

/-- If `g y` is outside the support of `J`, the inverse image of `J` at `y` is the unit ideal. -/
theorem pullbackIdealAt_eq_top_of_notMem (h : g y ∉ J.support) : pullbackIdealAt g J y = ⊤ := by
  rw [pullbackIdealAt, stalkIdeal_eq_top_of_notMem h, Ideal.map_top]

/-- A point is in the support of the ideal of the closure of `Z` exactly when it is in the closure of `Z`. -/
theorem mem_support_componentIdeal (Z : Set X) (x : X) :
    x ∈ (componentIdeal Z).support ↔ x ∈ closure Z := by
  rw [componentIdeal, ← SetLike.mem_coe, Scheme.IdealSheafData.coe_support_vanishingIdeal]
  rfl

/-- An ideal sheaf whose inverse image along the identity is invertible has principal stalks. -/
theorem exists_stalkIdeal_eq_span_of_isInvertibleInverseImage_id {D : X.IdealSheafData}
    (hD : IsInvertibleInverseImage (𝟙 X) D) (x : X) : ∃ a, stalkIdeal D x = Ideal.span {a} := by
  obtain ⟨a, -, h⟩ := hD x
  rw [Scheme.Hom.stalkMap_id] at h
  erw [CommRingCat.hom_id, Ideal.map_id] at h
  exact ⟨a, h⟩

end Pullback

namespace LinkFrame

variable {k : Type u} [Field k] (A : LinkFrame.{u} k)

/-- The product `σ = ∏_{ξ' ∈ l} I_{cl ξ'}` of the ideals of the closures of the points of `l`. -/
noncomputable def closureProduct (l : Finset A.X) : A.X.IdealSheafData :=
  ∏ ξ' ∈ l, componentIdeal {ξ'}

/-- **The deeper strata** in the loop of Proposition 11.22. At each point `ξ'` of `l` the ideal `φ` is the unit ideal, the ideal of the closure of `ξ'` is stable and is generated by boundary sections at the snc points of the boundary, and every point of the closure of `ξ'` is an snc point of the boundary. -/
structure DeeperStrata (φ : A.X.IdealSheafData) (l : Finset A.X) : Prop where
  notMem_support : ∀ ξ' ∈ l, ξ' ∉ φ.support
  isStable : ∀ ξ' ∈ l, A.IsStable (componentIdeal {ξ'})
  isBoundaryGen : ∀ ξ' ∈ l, ∀ x, IsSncPointOf A.boundary x →
    IsBoundaryGen (stalkIdeal A.boundary x) (stalkIdeal (componentIdeal {ξ'}) x)
  snc : ∀ ξ' ∈ l, ∀ x ∈ closure {ξ'}, IsSncPointOf A.boundary x

/-- **A partial principalization** of `φ + σ`, with `σ` the product of the ideals of the closures of the points of `l`, for the stratum with generic point `ξ`. The morphism `g` is an isomorphism off the support of `φ`, and the inverse image of `φ + σ` is invertible. At each point one of the inverse images of `φ` and `σ` contains the other. A point is snc for the inverse image of the boundary when the inverse image of `σ` there is proper, or that of `φ` is the unit ideal. Near the points over `l` the inverse image of `φ` is not inside that of `σ`, and at some point over `ξ` it is. -/
structure IsPartialPrincipalization (φ : A.X.IdealSheafData) (l : Finset A.X) (ξ : A.X)
    {Y : Scheme.{u}} (g : Y ⟶ A.X) : Prop where
  isIso : IsIso (g ∣_ supportCompl φ)
  invertible : IsInvertibleInverseImage g (φ ⊔ A.closureProduct l)
  le_or_le : ∀ y, pullbackIdealAt g φ y ≤ pullbackIdealAt g (A.closureProduct l) y ∨
    pullbackIdealAt g (A.closureProduct l) y ≤ pullbackIdealAt g φ y
  snc : ∀ y, pullbackIdealAt g (A.closureProduct l) y ≠ ⊤ →
    IsSncPointOf (A.boundary.comap g) y
  snc_off : ∀ y, pullbackIdealAt g φ y = ⊤ → IsSncPointOf (A.boundary.comap g) y
  not_le : ∀ ξ' ∈ l, ∀ y' y, g y' = ξ' → y' ⤳ y →
    ¬ pullbackIdealAt g φ y ≤ pullbackIdealAt g (A.closureProduct l) y
  xi : ∃ y, g y = ξ ∧ pullbackIdealAt g φ y ≤ pullbackIdealAt g (A.closureProduct l) y

variable {A}

/-- The ideal `φ + σ` is stable when `φ` is stable and the ideals of the closures of the points of `l` are stable. -/
theorem isStable_sup_closureProduct {φ : A.X.IdealSheafData} (hφ : A.IsStable φ)
    {l : Finset A.X} (hl : A.DeeperStrata φ l) : A.IsStable (φ ⊔ A.closureProduct l) :=
  hφ.sup (IsStable.prod l hl.isStable)

/-- At a point outside the closures of the points of `l`, the stalk of `σ` is the unit ideal. -/
theorem stalkIdeal_closureProduct_eq_top {l : Finset A.X} {x : A.X}
    (h : ∀ ξ' ∈ l, x ∉ closure ({ξ'} : Set A.X)) : stalkIdeal (A.closureProduct l) x = ⊤ := by
  rw [closureProduct, stalkIdeal_prod, ← Ideal.one_eq_top]
  refine Finset.prod_eq_one fun ξ' hξ' => ?_
  rw [Ideal.one_eq_top]
  exact stalkIdeal_eq_top_of_notMem fun hx => h ξ' hξ' ((mem_support_componentIdeal _ x).1 hx)

/-- A point of the support of `σ` lies in the closure of a point of `l`. -/
theorem exists_mem_closure_of_mem_support_closureProduct {l : Finset A.X} {x : A.X}
    (h : x ∈ (A.closureProduct l).support) : ∃ ξ' ∈ l, x ∈ closure ({ξ'} : Set A.X) := by
  by_contra hne
  push_neg at hne
  exact stalkIdeal_ne_top_iff.2 h (stalkIdeal_closureProduct_eq_top hne)

/-- Each point `ξ'` of `l` lies in the support of `σ`. -/
theorem mem_support_closureProduct {l : Finset A.X} {ξ' : A.X} (h : ξ' ∈ l) :
    ξ' ∈ (A.closureProduct l).support := by
  refine stalkIdeal_ne_top_iff.1 fun htop => ?_
  have hle : stalkIdeal (A.closureProduct l) ξ' ≤ stalkIdeal (componentIdeal {ξ'}) ξ' := by
    rw [closureProduct, stalkIdeal_prod]
    exact Ideal.prod_le_inf.trans (Finset.inf_le h)
  exact stalkIdeal_ne_top_iff.2
    ((mem_support_componentIdeal ({ξ'} : Set A.X) ξ').2 (subset_closure (Set.mem_singleton ξ')))
    (top_le_iff.1 (htop.ge.trans hle))

/-- **Partial principalization** (item P 21a). Let `φ` be a stable ideal with principal stalks, off whose support the boundary is snc, let `l` satisfy the conditions on the deeper strata, and let `ξ` be a point outside the support of `φ` and outside the closures of the points of `l`. Then a stable log resolution `g` of `φ + σ` is a partial principalization. -/
theorem IsStableLogResolution.isPartialPrincipalization {φ : A.X.IdealSheafData}
    (hφ : A.IsStable φ) (hφi : IsInvertibleInverseImage (𝟙 A.X) φ)
    (hsnc : ∀ x, x ∉ φ.support → IsSncPointOf A.boundary x)
    {l : Finset A.X} (hl : A.DeeperStrata φ l)
    {I : A.X.IdealSheafData} {Y : Scheme.{u}} {g : Y ⟶ A.X}
    (hLR : A.IsStableLogResolution (φ ⊔ A.closureProduct l) I g)
    {ξ : A.X} (hξ : ξ ∉ φ.support) (hξl : ∀ ξ' ∈ l, ξ ∉ closure ({ξ'} : Set A.X)) :
    A.IsPartialPrincipalization φ l ξ g := by
  have : IsLocallyNoetherian Y := hLR.isNormalizedBlowup.isLocallyNoetherian
  have hiso : IsIso (g ∣_ supportCompl φ) := hLR.isIso_of_snc _ fun x hx =>
    ⟨fun hJ => hx (Scheme.IdealSheafData.support_antitone le_sup_left hJ), hsnc x hx⟩
  refine ⟨hiso, hLR.invertible, fun y => ?_, fun y hy => ?_, fun y hy => ?_,
    fun ξ' hξ' y' y hgy' hsp hle => ?_, ?_⟩
  · -- `le_or_le`: the inverse image of `φ + σ` is principal.
    obtain ⟨a, -, ha⟩ := hLR.invertible y
    rw [stalkIdeal_sup, Ideal.map_sup] at ha
    exact le_or_le_of_sup_eq_span_singleton ha
  · -- `snc`: at a point of the support of `σ`, the ideal `φ + σ` is generated by boundary sections.
    obtain ⟨ξ', hξ', hx⟩ := exists_mem_closure_of_mem_support_closureProduct
      (mem_support_of_pullbackIdealAt_ne_top hy)
    have hxs := hl.snc ξ' hξ' (g y) hx
    obtain ⟨a, ha⟩ := exists_stalkIdeal_eq_span_of_isInvertibleInverseImage_id hφi (g y)
    have hφg : IsBoundaryGen (stalkIdeal A.boundary (g y)) (stalkIdeal φ (g y)) := by
      have hrad := OneBlowup.stalkIdeal_le_radical_of_support_subset (I := A.boundary) hφ.2.1 (g y)
      rw [ha] at hrad ⊢
      exact isBoundaryGen_span_singleton hrad
    have hσg : IsBoundaryGen (stalkIdeal A.boundary (g y)) (stalkIdeal (A.closureProduct l) (g y)) := by
      rw [closureProduct, stalkIdeal_prod]
      exact IsBoundaryGen.prod l fun ξ'' h => hl.isBoundaryGen ξ'' h (g y) hxs
    refine hLR.snc_of_isBoundaryGen y hxs ?_
    rw [stalkIdeal_sup]
    exact hφg.sup hσg
  · -- `snc_off`: off the support of `φ` the morphism is an isomorphism.
    have hgy : g y ∉ φ.support := fun h => pullbackIdealAt_ne_top_of_mem_support g h hy
    have := Reduction.isIso_stalkMap_of_isIso_restrict g (supportCompl φ) y hgy
    exact (isSncPointOf_comap_iff A.boundary g (ConcreteCategory.bijective_of_isIso _)).2
      (hsnc _ hgy)
  · -- `not_le`: the inclusion spreads to the generization `y'`, where it fails.
    rw [← stalkIdeal_comap, ← stalkIdeal_comap] at hle
    have hle' := ((eventually_stalkIdeal_le hle).filter_mono
      (specializes_iff_nhds.1 hsp)).self_of_nhds
    rw [stalkIdeal_comap, stalkIdeal_comap] at hle'
    have hφ' : pullbackIdealAt g φ y' = ⊤ :=
      pullbackIdealAt_eq_top_of_notMem g (hgy' ▸ hl.notMem_support ξ' hξ')
    have hσ' : g y' ∈ (A.closureProduct l).support := hgy' ▸ mem_support_closureProduct hξ'
    exact pullbackIdealAt_ne_top_of_mem_support g hσ' (top_le_iff.1 (hφ'.ge.trans hle'))
  · -- `xi`: the point over `ξ` given by the isomorphism off the support of `φ`.
    obtain ⟨y', hy'⟩ := (g ∣_ supportCompl φ).surjective (⟨ξ, hξ⟩ : supportCompl φ)
    have hgy : g ((g ⁻¹ᵁ supportCompl φ).ι y') = ξ := by
      have := congrArg (⇑(supportCompl φ).ι) hy'
      rw [← Scheme.Hom.comp_apply, morphismRestrict_ι, Scheme.Hom.comp_apply] at this
      exact this
    have hσ : g ((g ⁻¹ᵁ supportCompl φ).ι y') ∉ (A.closureProduct l).support := by
      rw [hgy]
      exact fun h => stalkIdeal_ne_top_iff.2 h (stalkIdeal_closureProduct_eq_top hξl)
    refine ⟨_, hgy, ?_⟩
    rw [pullbackIdealAt_eq_top_of_notMem g hσ]
    exact le_top

/-! ### The localization open -/

/-- The wall of `φ + σ` and `σ` in a torus stable open set `O` is the locus of `O` where `φ ≤ σ`. -/
theorem mem_wallLocus_sup_iff (O : A.StableOpen) {φ σ : A.X.IdealSheafData} {y : A.X} :
    y ∈ wallLocus O (φ ⊔ σ) σ ↔ y ∈ O.U ∧ stalkIdeal φ y ≤ stalkIdeal σ y := by
  simp only [wallLocus, Set.mem_ofPred_eq, stalkIdeal_sup, sup_eq_right]

/-- **The localization open** (item P 21a). Let `φ` and `σ` be invariant and `z` a point of the torus stable open set `O` with `φ_z ≤ σ_z`. Then there is a homogeneous section `t` on the chart of `O` at `z`, a unit at `z`, with `φ_y ≤ σ_y` at every point `y` of its basic open set. The locus where `φ ≤ σ` is the wall of `φ + σ` and `σ`. -/
theorem StableOpen.exists_basicOpen_stalkIdeal_le (O : A.StableOpen) {φ σ : A.X.IdealSheafData}
    (hφ : A.IsInvariant φ) (hσ : A.IsInvariant σ) {z : A.X} (hz : z ∈ O.U)
    (hle : stalkIdeal φ z ≤ stalkIdeal σ z) :
    ∃ t : Γ(A.X, O.chart z hz),
      (∃ m, sectionsToFunctionField (O.chart z hz : A.X.Opens) z (O.mem_chart z hz) t ∈
        A.weight m) ∧
      z ∈ A.X.basicOpen t ∧ ∀ y ∈ A.X.basicOpen t, y ∈ O.U ∧ stalkIdeal φ y ≤ stalkIdeal σ y := by
  obtain ⟨t, ht, hzt, hsub⟩ := exists_basicOpen_subset_wallLocus O (hφ.sup hσ) hσ
    ((mem_wallLocus_sup_iff O).2 ⟨hz, hle⟩)
  exact ⟨t, ht, hzt, fun y hy => (mem_wallLocus_sup_iff O).1 (hsub hy)⟩

end LinkFrame

end Singularity
