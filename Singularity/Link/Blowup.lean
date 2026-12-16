/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Algebra.RegularUFD
import Singularity.Link.Divisorial
import Singularity.Scheme.NormalIsoCriterion
import Singularity.Scheme.NormalizedBlowupExists
import Singularity.Scheme.NormalizedBlowupIso
import Singularity.Scheme.OneBlowup

/-!
# Blowups act on the link by homeomorphisms

This file proves Theorem 7.6.3 of Volume 10. Let `(X, π)` be a pair, let `J` be an ideal sheaf on `X` with `V(J) ⊆ V(π)`, and let `p : W ⟶ X` be the blowup or the normalized blowup of `X` along `J`.

1. `p` is a model of `(X, π)`, and the restriction map `L(W, π 𝒪_W) → L(X, π)` is a homeomorphism.
2. `p(red_W(w)) = red_X(w)` for every point `w` of the link.
3. `|J' 𝒪_W|_w = |J'|_w` for every ideal sheaf `J'` on `X` and every point `w` of the link.

The book says that `p` is a model in the paragraph after Definition 7.3.1. Here it is proved.

* The blowup is proper, and it is an isomorphism over the complement of `V(J)`, which contains the complement of `V(π)`.
* The inverse image of `J` on the blowup is invertible, so every point of the blowup specializes from a point over the complement of `V(J)`. Since `V(π)` has empty interior, the inverse image of the complement of `V(π)` is dense.
* The same fact shows that the blowup of a reduced scheme is reduced.
* For the normalized blowup, the normalization is an isomorphism over the inverse image of the complement of `V(π)`, because `X` is regular there, so its local rings are integrally closed domains.

Theorem 7.3.5 (`Singularity.IsModel.comapHomeomorph`) then gives the homeomorphism. Parts (2) and (3) hold for every model (`Singularity.LinkPoint.apply_reduction`, `Singularity.LinkPoint.idealNorm_lift`).

The older forms of part (1) do not ask `(X, π)` to be a pair. For the blowup they need only `V(J) ⊆ V(π)`. For the normalized blowup they ask `X` to be integral with integrally closed local rings.

## Main results

* `Singularity.IsBlowup.isModel`, `Singularity.IsNormalizedBlowup.isModel`: the blowup and the normalized blowup along `J` with `V(J) ⊆ V(π)` are models.
* `Singularity.IsPair.link_of_isBlowup`, `Singularity.IsPair.link_of_isNormalizedBlowup`: Theorem 7.6.3 for a pair.
* `Singularity.IsBlowup.isHomeomorph_comap`: Theorem 7.6.3(1) for the blowup, without the pair hypotheses.
* `Singularity.IsNormalizedBlowup.isHomeomorph_comap`: Theorem 7.6.3(1) for the normalized blowup of an integral scheme with integrally closed local rings.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory Topology

universe u

namespace Singularity

variable {X W : Scheme.{u}} {p : W ⟶ X} {J π : X.IdealSheafData}

/-- A proper morphism that is an isomorphism over the complement of `V(J)`, with `V(J) ⊆ V(π)`,
restricts to a homeomorphism of normalized links `L(W, π 𝒪_W) → L(X, π)`. -/
theorem isHomeomorph_comap_of_isIso_restrict_supportCompl [CompactSpace X]
    [IsLocallyNoetherian X] [IsLocallyNoetherian W] [IsProper p] [IsIso (p ∣_ supportCompl J)]
    (hJ : J.support ≤ π.support) : IsHomeomorph (LinkPoint.comap (π := π) p) := by
  have := QuasiCompact.compactSpace_of_compactSpace p
  have h := (LinkPoint.comapHomeomorph p (U := supportCompl J)
    (Set.compl_subset_compl.mpr hJ)).isHomeomorph
  rwa [show ⇑(LinkPoint.comapHomeomorph p (U := supportCompl J) (Set.compl_subset_compl.mpr hJ)) =
    LinkPoint.comap p from funext (LinkPoint.comapHomeomorph_apply p _)] at h

/-- Theorem 7.6.3(1) for blowups: if `p : W ⟶ X` is the blowup of a quasi-compact locally
Noetherian scheme `X` along an ideal sheaf `J` with `V(J) ⊆ V(π)`, the restriction map
`L(W, π 𝒪_W) → L(X, π)` is a homeomorphism. -/
theorem IsBlowup.isHomeomorph_comap [CompactSpace X] [IsLocallyNoetherian X] (hp : IsBlowup p J)
    (hJ : J.support ≤ π.support) : IsHomeomorph (LinkPoint.comap (π := π) p) := by
  have := hp.isProper
  have := hp.locallyNoetherian
  have := hp.isIso_restrict_supportCompl
  exact isHomeomorph_comap_of_isIso_restrict_supportCompl hJ

/-- Theorem 7.6.3(1) for normalized blowups: if `p : W ⟶ X` is the normalized blowup of a
quasi-compact locally Noetherian integral scheme `X` with integrally closed local rings along an
ideal sheaf `J` with `V(J) ⊆ V(π)`, the restriction map `L(W, π 𝒪_W) → L(X, π)` is a
homeomorphism. -/
theorem IsNormalizedBlowup.isHomeomorph_comap [CompactSpace X] [IsLocallyNoetherian X]
    [IsIntegral X] (hX : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    (hp : IsNormalizedBlowup p J) (hJ : J.support ≤ π.support) :
    IsHomeomorph (LinkPoint.comap (π := π) p) := by
  have := hp.isProper
  have := hp.isLocallyNoetherian
  have := hp.isIso_restrict_supportCompl hX
  exact isHomeomorph_comap_of_isIso_restrict_supportCompl hJ

/-- If `g : Y ⟶ Z` is an isomorphism over an open set `U` whose inverse image is dense in `Y`, then
the inverse image of every dense open set `V` of `Z` is dense in `Y`. A nonempty open set of `Y`
meets `g⁻¹(U)`, and `g` maps this intersection onto a nonempty open set of `Z`, which meets `V`. -/
theorem dense_preimage_of_isIso_restrict {Y Z : Scheme.{u}} (g : Y ⟶ Z) (U : Z.Opens)
    [IsIso (g ∣_ U)] (hd : Dense (g ⁻¹ᵁ U : Set Y)) {V : Z.Opens} (hV : Dense (V : Set Z)) :
    Dense (g ⁻¹ᵁ V : Set Y) := by
  refine fun y => mem_closure_iff.2 fun o ho hyo => ?_
  obtain ⟨y₁, hy₁o, hy₁U⟩ := hd.inter_open_nonempty o ho ⟨y, hyo⟩
  have : IsOpenImmersion ((g ⁻¹ᵁ U).ι ≫ g) := by
    rw [← morphismRestrict_ι]
    infer_instance
  have hopen : IsOpen (((g ⁻¹ᵁ U).ι ≫ g) '' ((g ⁻¹ᵁ U).ι ⁻¹' o)) :=
    ((g ⁻¹ᵁ U).ι ≫ g).isOpenEmbedding.isOpenMap _ (ho.preimage (g ⁻¹ᵁ U).ι.continuous)
  obtain ⟨_, ⟨y₂, hy₂o, rfl⟩, hy₂V⟩ :=
    hV.inter_open_nonempty _ hopen ⟨_, ⟨⟨y₁, hy₁U⟩, hy₁o, rfl⟩⟩
  exact ⟨(g ⁻¹ᵁ U).ι y₂, hy₂o, by rwa [Scheme.Hom.comp_apply] at hy₂V⟩

/-- The inverse image of the complement of the support of `J` is dense in the blowup along `J`:
every point of the blowup is a specialization of a point of it, as the inverse image of `J` is
invertible. -/
theorem IsBlowup.dense_preimage (hp : IsBlowup p J) :
    Dense (p ⁻¹ᵁ supportCompl J : Set W) := fun w => by
  obtain ⟨s, hs, hsJ⟩ := hp.invertible.exists_specializes_notMem w
  exact closure_mono (Set.singleton_subset_iff.mpr hsJ) (specializes_iff_mem_closure.mp hs)

/-- The blowup of a reduced locally Noetherian scheme is reduced. Over the complement of the centre
the blowup is an isomorphism, so its local rings there are reduced, and the inverse image of the
centre is invertible (`Singularity.IsInvertibleInverseImage.isReduced_stalk`). -/
theorem IsBlowup.isReduced [IsLocallyNoetherian X] [IsReduced X] (hp : IsBlowup p J) :
    IsReduced W := by
  set O := supportCompl J
  have := hp.isIso_restrict_supportCompl
  have : IsReduced (p ⁻¹ᵁ O).toScheme := isReduced_of_isOpenImmersion (p ∣_ O)
  have hred : ∀ s : W, p s ∉ J.support → _root_.IsReduced (W.presheaf.stalk s) := fun s hs => by
    have := isReduced_stalk_of_isReduced (X := (p ⁻¹ᵁ O).toScheme) ⟨s, hs⟩
    let e := ((p ⁻¹ᵁ O).stalkIso ⟨s, hs⟩).commRingCatIsoToRingEquiv
    exact isReduced_of_injective e.symm.toRingHom e.symm.injective
  have := hp.invertible.isReduced_stalk hred
  exact isReduced_of_isReduced_stalk W

/-- The paragraph after Definition 7.3.1 of Volume 10 for blowups: the blowup `p : W ⟶ X` of a
reduced locally Noetherian scheme along `J` with `V(J) ⊆ V(π)` is a model of `(X, π)` when `V(π)`
has empty interior. It is proper, `W` is reduced, `p` is an isomorphism over the complement of
`V(J)`, hence over the smaller complement of `V(π)`, and the inverse image of the complement of
`V(π)` is dense. -/
theorem IsBlowup.isModel [IsLocallyNoetherian X] [IsReduced X] (hp : IsBlowup p J)
    (hJ : J.support ≤ π.support) (hπ : interior (π.support : Set X) = ∅) : IsModel p π := by
  have := hp.isIso_restrict_supportCompl
  exact ⟨hp.isProper, hp.isReduced,
    Reduction.isIso_restrict_of_le p (U := supportCompl J) fun _ hx hxJ => hx (hJ hxJ),
    dense_preimage_of_isIso_restrict p (supportCompl J) hp.dense_preimage
      (interior_eq_empty_iff_dense_compl.mp hπ)⟩

/-- The paragraph after Definition 7.3.1 of Volume 10 for normalized blowups: the normalized blowup
`p : W ⟶ X` of a locally Noetherian scheme along `J` with `V(J) ⊆ V(π)` is a model of `(X, π)` when
`V(π)` has empty interior and contains the points where `X` is not regular. The blowup `b : B ⟶ X`
is an isomorphism over the complement `U` of `V(π)`, and `X` is regular there. So the local rings of
`B` over `U` are integrally closed domains, and the normalization of `B` is an isomorphism over the
inverse image of `U` (`Singularity.isIso_morphismRestrict_of_isDomain`). -/
theorem IsNormalizedBlowup.isModel [IsLocallyNoetherian X] (hp : IsNormalizedBlowup p J)
    (hJ : J.support ≤ π.support) (hπ : interior (π.support : Set X) = ∅)
    (hreg : (regularLocus X)ᶜ ⊆ π.support) : IsModel p π := by
  have hproper := hp.isProper
  obtain ⟨B, b, ν, hb, hν, rfl⟩ := hp
  set O := supportCompl π
  have := hb.isIso_restrict_supportCompl
  have := hb.locallyNoetherian
  have := hν.isIntegralHom
  have hbO : IsIso (b ∣_ O) :=
    Reduction.isIso_restrict_of_le b (U := supportCompl J) fun _ hx hxJ => hx (hJ hxJ)
  have hbd : Dense (b ⁻¹ᵁ O : Set B) := dense_preimage_of_isIso_restrict b (supportCompl J)
    hb.dense_preimage (interior_eq_empty_iff_dense_compl.mp hπ)
  have : ∀ y : W, _root_.IsReduced (W.presheaf.stalk y) := fun y => by
    have := hν.isDomain y
    infer_instance
  have : IsReduced W := isReduced_of_isReduced_stalk W
  have hR : ∀ x ∈ b ⁻¹ᵁ O, IsRegularLocalRing (X.presheaf.stalk (b x)) := fun x hx =>
    not_not.1 fun h => hx (hreg h)
  obtain ⟨U₀, hU₀, hνU₀, hiso⟩ := hν.birational
  have hνO : IsIso (ν ∣_ b ⁻¹ᵁ O) := by
    refine isIso_morphismRestrict_of_isDomain ν (b ⁻¹ᵁ O) (fun x hx => ?_) (fun x hx => ?_) U₀
      hU₀ hνU₀
    · have := Reduction.isIso_stalkMap_of_isIso_restrict b O x hx
      have := hR x hx
      have := Algebra.isDomain_of_isRegularLocalRing (X.presheaf.stalk (b x))
      let e := (asIso (b.stalkMap x)).commRingCatIsoToRingEquiv
      exact e.symm.injective.isDomain e.symm.toRingHom
    · have := Reduction.isIso_stalkMap_of_isIso_restrict b O x hx
      have := hR x hx
      have := Algebra.isDomain_of_isRegularLocalRing (X.presheaf.stalk (b x))
      have := Algebra.uniqueFactorizationMonoid_of_isRegularLocalRing (X.presheaf.stalk (b x))
      exact IsIntegrallyClosed.of_equiv (asIso (b.stalkMap x)).commRingCatIsoToRingEquiv
  refine ⟨hproper, inferInstance, ?_, dense_preimage_of_isIso_restrict ν U₀ hνU₀ hbd⟩
  rw [morphismRestrict_comp]
  exact IsIso.comp_isIso' hνO hbO

/-- The homeomorphism of Theorem 7.3.5 for a model, as a statement about the restriction map. -/
theorem IsModel.isHomeomorph_comap [CompactSpace X] [IsLocallyNoetherian X] (hp : IsModel p π) :
    IsHomeomorph (LinkPoint.comap (π := π) p) :=
  hp.comapHomeomorph.isHomeomorph

namespace IsPair

variable {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}

/-- Theorem 7.6.3(1) of Volume 10, first half, for blowups: for a pair `(X, π)` and an ideal sheaf
`J` with `V(J) ⊆ V(π)`, the blowup of `X` along `J` is a model of `(X, π)`. -/
theorem isModel_of_isBlowup (hX : IsPair f π) (hp : IsBlowup p J) (hJ : J.support ≤ π.support) :
    IsModel p π := by
  have := hX.locallyOfFiniteType
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have := hX.isReduced
  exact hp.isModel hJ hX.interior_support

/-- Theorem 7.6.3(1) of Volume 10, first half, for normalized blowups: for a pair `(X, π)` and an
ideal sheaf `J` with `V(J) ⊆ V(π)`, the normalized blowup of `X` along `J` is a model of `(X, π)`.
-/
theorem isModel_of_isNormalizedBlowup (hX : IsPair f π) (hp : IsNormalizedBlowup p J)
    (hJ : J.support ≤ π.support) : IsModel p π := by
  have := hX.locallyOfFiniteType
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  exact hp.isModel hJ hX.interior_support hX.compl_regularLocus_subset

/-- **Theorem 7.6.3** of Volume 10 for a model `p : W ⟶ X` of a pair `(X, π)`: the restriction map
`L(W, π 𝒪_W) → L(X, π)` is a homeomorphism, `p(red_W(w)) = red_X(w)`, and
`|J' 𝒪_W|_w = |J'|_w` for every ideal sheaf `J'` on `X`. -/
theorem link_of_isModel (hX : IsPair f π) (hp : IsModel p π) :
    IsHomeomorph (LinkPoint.comap (π := π) p) ∧
      (∀ w : LinkPoint X π, p (LinkPoint.reduction hp w) = w.centre) ∧
      ∀ (w : LinkPoint X π) (J' : X.IdealSheafData),
        (LinkPoint.lift hp w).idealNorm (J'.comap p) = w.idealNorm J' := by
  have := hX.locallyOfFiniteType
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have := hX.quasiCompact
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  exact ⟨hp.isHomeomorph_comap, LinkPoint.apply_reduction hp, LinkPoint.idealNorm_lift hp⟩

/-- **Theorem 7.6.3** of Volume 10 for blowups: for a pair `(X, π)` and an ideal sheaf `J` with
`V(J) ⊆ V(π)`, the blowup `p : W ⟶ X` along `J` is a model of `(X, π)`, the restriction map
`L(W, π 𝒪_W) → L(X, π)` is a homeomorphism, `p(red_W(w)) = red_X(w)`, and `|J' 𝒪_W|_w = |J'|_w`
for every ideal sheaf `J'` on `X`. -/
theorem link_of_isBlowup (hX : IsPair f π) (hp : IsBlowup p J) (hJ : J.support ≤ π.support) :
    ∃ hm : IsModel p π, IsHomeomorph (LinkPoint.comap (π := π) p) ∧
      (∀ w : LinkPoint X π, p (LinkPoint.reduction hm w) = w.centre) ∧
      ∀ (w : LinkPoint X π) (J' : X.IdealSheafData),
        (LinkPoint.lift hm w).idealNorm (J'.comap p) = w.idealNorm J' :=
  ⟨hX.isModel_of_isBlowup hp hJ, hX.link_of_isModel _⟩

/-- **Theorem 7.6.3** of Volume 10 for normalized blowups: for a pair `(X, π)` and an ideal sheaf
`J` with `V(J) ⊆ V(π)`, the normalized blowup `p : W ⟶ X` along `J` is a model of `(X, π)`, the
restriction map `L(W, π 𝒪_W) → L(X, π)` is a homeomorphism, `p(red_W(w)) = red_X(w)`, and
`|J' 𝒪_W|_w = |J'|_w` for every ideal sheaf `J'` on `X`. -/
theorem link_of_isNormalizedBlowup (hX : IsPair f π) (hp : IsNormalizedBlowup p J)
    (hJ : J.support ≤ π.support) :
    ∃ hm : IsModel p π, IsHomeomorph (LinkPoint.comap (π := π) p) ∧
      (∀ w : LinkPoint X π, p (LinkPoint.reduction hm w) = w.centre) ∧
      ∀ (w : LinkPoint X π) (J' : X.IdealSheafData),
        (LinkPoint.lift hm w).idealNorm (J'.comap p) = w.idealNorm J' :=
  ⟨hX.isModel_of_isNormalizedBlowup hp hJ, hX.link_of_isModel _⟩

end IsPair

end Singularity
