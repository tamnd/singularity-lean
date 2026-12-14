/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Scheme.NormalizedBlowupGeneric
import Singularity.Scheme.NormalizedBlowupIso

/-!
# An isomorphism criterion over a normal locally Noetherian scheme

Let `X` be a locally Noetherian scheme whose local rings are integrally closed domains, and `g : Y ⟶ X` an integral morphism from a reduced scheme which is an isomorphism over a dense open set `U` with dense inverse image. This file proves that `g` is an isomorphism. The case of an integral `X` is `isIso_of_isIntegralHom_of_isIso_morphismRestrict`. The general case reduces to it, because each point of `X` has an irreducible open neighbourhood.

A point `x` whose local ring is a domain lies on only one irreducible component: the generic point of a component through `x` is a generization of `x`, so it comes from a prime of the local ring at `x`, and that prime is minimal, so it is zero. An affine open neighbourhood of `x` is a Noetherian space with finitely many irreducible components, and removing those that miss `x` leaves an open neighbourhood of `x` inside the irreducible component through `x`.

## Main results

* `Singularity.eq_of_mem_irreducibleComponents_of_isDomain`: a point whose local ring is a domain lies on only one irreducible component.
* `Singularity.exists_isIrreducible_open_of_isDomain`: such a point of a locally Noetherian scheme has an irreducible open neighbourhood.
* `Singularity.exists_isIntegral_open_of_isDomain`: a locally Noetherian scheme whose local rings are domains, for instance a normal one, is locally integral.
* `Singularity.isIso_of_isIntegralHom_of_isIso_morphismRestrict_of_isDomain`: the isomorphism criterion over a normal locally Noetherian scheme.
* `Singularity.isIso_morphismRestrict_of_isDomain`: the same criterion over an open set on which the local rings are integrally closed domains.
-/

open AlgebraicGeometry CategoryTheory Topology TopologicalSpace

universe u

namespace Singularity

variable {X Y : Scheme.{u}}

/-- The generic point of an irreducible component through `x` is the image of the zero ideal of the local ring at `x`, if this local ring is a domain. -/
theorem exists_eq_bot_of_mem_irreducibleComponents {x : X} [IsDomain (X.presheaf.stalk x)]
    {Z : Set X} (hZ : Z ∈ irreducibleComponents X) (hxZ : x ∈ Z) :
    ∃ p : PrimeSpectrum (X.presheaf.stalk x), p.asIdeal = ⊥ ∧
      closure ({X.fromSpecStalk x p} : Set X) = Z := by
  have hZi : IsIrreducible Z := hZ.1
  have hη : closure ({hZi.genericPoint} : Set X) = Z :=
    hZi.closure_genericPoint (isClosed_of_mem_irreducibleComponents Z hZ)
  have hηx : hZi.genericPoint ⤳ x := specializes_iff_mem_closure.mpr (by rw [hη]; exact hxZ)
  obtain ⟨p, hp⟩ : hZi.genericPoint ∈ Set.range (X.fromSpecStalk x) := by
    rw [Scheme.range_fromSpecStalk]
    exact hηx
  refine ⟨p, ?_, by rw [hp, hη]⟩
  let b : PrimeSpectrum (X.presheaf.stalk x) := ⟨⊥, Ideal.isPrime_bot⟩
  have h1 : b ⤳ p := (PrimeSpectrum.le_iff_specializes _ _).mp bot_le
  have h2 : X.fromSpecStalk x b ⤳ X.fromSpecStalk x p :=
    (X.fromSpecStalk x).base.hom.map_specializes h1
  have hgen : closure ({X.fromSpecStalk x p} : Set X) ∈ irreducibleComponents X := by
    rw [hp, hη]
    exact hZ
  have h3 := closure_singleton_mem_irreducibleComponents_iff.mp hgen _ h2
  exact le_bot_iff.mp ((PrimeSpectrum.le_iff_specializes _ _).mpr
    ((X.fromSpecStalk x).isEmbedding.isInducing.specializes_iff.mp h3))

/-- A point whose local ring is a domain lies on only one irreducible component. -/
theorem eq_of_mem_irreducibleComponents_of_isDomain {x : X} [IsDomain (X.presheaf.stalk x)]
    {Z₁ Z₂ : Set X} (h₁ : Z₁ ∈ irreducibleComponents X) (h₂ : Z₂ ∈ irreducibleComponents X)
    (hx₁ : x ∈ Z₁) (hx₂ : x ∈ Z₂) : Z₁ = Z₂ := by
  obtain ⟨p₁, hp₁, rfl⟩ := exists_eq_bot_of_mem_irreducibleComponents h₁ hx₁
  obtain ⟨p₂, hp₂, rfl⟩ := exists_eq_bot_of_mem_irreducibleComponents h₂ hx₂
  rw [PrimeSpectrum.ext (hp₁.trans hp₂.symm)]

/-- A point of a locally Noetherian scheme whose local ring is a domain has an irreducible open neighbourhood. Remove from an affine open neighbourhood, a Noetherian space, its finitely many irreducible components that miss the point. -/
theorem exists_isIrreducible_open_of_isDomain [IsLocallyNoetherian X] (x : X)
    [IsDomain (X.presheaf.stalk x)] : ∃ V : X.Opens, x ∈ V ∧ IsIrreducible (V : Set X) := by
  obtain ⟨U, hU⟩ := exists_affineOpens_mem x
  have := IsLocallyNoetherian.component_noetherian U
  have : NoetherianSpace U.1 := noetherianSpace_of_isAffineOpen U.1 U.2
  obtain ⟨Z₀, hZ₀, hxZ₀⟩ :=
    exists_mem_irreducibleComponents_subset_of_isIrreducible {x} isIrreducible_singleton
  let S : Set (Set U.1) := {C | C ∈ irreducibleComponents U.1 ∧ (⟨x, hU⟩ : U.1) ∉ C}
  have hS : S.Finite := NoetherianSpace.finite_irreducibleComponents.subset fun C hC => hC.1
  have hF : IsClosed (⋃₀ S) := by
    rw [Set.sUnion_eq_biUnion]
    exact hS.isClosed_biUnion fun C hC => isClosed_of_mem_irreducibleComponents C hC.1
  let V : X.Opens := ⟨Subtype.val '' (⋃₀ S)ᶜ, U.1.isOpenEmbedding'.isOpenMap _ hF.isOpen_compl⟩
  have hxV : x ∈ V := ⟨⟨x, hU⟩, fun ⟨C, hC, hxC⟩ => hC.2 hxC, rfl⟩
  have hVZ : (V : Set X) ⊆ Z₀ := by
    rintro _ ⟨y, hyO, rfl⟩
    obtain ⟨C, hC, hyC⟩ :=
      exists_mem_irreducibleComponents_subset_of_isIrreducible {y} isIrreducible_singleton
    have hxC : (⟨x, hU⟩ : U.1) ∈ C := by
      by_contra h
      exact hyO ⟨C, ⟨hC, h⟩, hyC rfl⟩
    obtain ⟨Z, hZ, hCZ⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible
      (Subtype.val '' C) (hC.1.image _ continuous_subtype_val.continuousOn)
    rw [← eq_of_mem_irreducibleComponents_of_isDomain hZ hZ₀ (hCZ ⟨_, hxC, rfl⟩) (hxZ₀ rfl)]
    exact hCZ ⟨y, hyC rfl, rfl⟩
  exact ⟨V, hxV, ⟨x, hxV⟩, hZ₀.1.2.open_subset V.isOpen hVZ⟩

/-- A locally Noetherian scheme whose local rings are domains is locally integral: every point has
an open neighbourhood that is an integral scheme. This applies to a normal locally Noetherian
scheme, as in Proposition 6.2.5(3) of Volume 10. The irreducible open neighbourhood of
`exists_isIrreducible_open_of_isDomain` is reduced, since its local rings are domains. -/
theorem exists_isIntegral_open_of_isDomain [IsLocallyNoetherian X]
    (hD : ∀ x : X, IsDomain (X.presheaf.stalk x)) (x : X) :
    ∃ V : X.Opens, x ∈ V ∧ IsIntegral V.toScheme := by
  have := hD x
  obtain ⟨V, hxV, hV⟩ := exists_isIrreducible_open_of_isDomain x
  have : IrreducibleSpace V := isIrreducible_iff_irreducibleSpace.mp hV
  have : ∀ v : V.toScheme, _root_.IsReduced (V.toScheme.presheaf.stalk v) := fun v => by
    have := hD (V.ι v)
    let e := (asIso (V.ι.stalkMap v)).commRingCatIsoToRingEquiv
    have : IsDomain (V.toScheme.presheaf.stalk v) := e.symm.injective.isDomain e.symm.toRingHom
    infer_instance
  have : IsReduced V.toScheme := isReduced_of_isReduced_stalk V.toScheme
  exact ⟨V, hxV, isIntegral_of_irreducibleSpace_of_isReduced V.toScheme⟩

/-- An integral morphism `g : Y ⟶ X` from a reduced scheme to a locally Noetherian scheme whose local rings are integrally closed domains is an isomorphism if it is an isomorphism over a dense open set `U` whose inverse image is dense. Over an irreducible open set `V` of `X`, which is an integral scheme, this is `isIso_of_isIntegralHom_of_isIso_morphismRestrict`, and such sets cover `X`. -/
theorem isIso_of_isIntegralHom_of_isIso_morphismRestrict_of_isDomain (g : Y ⟶ X)
    [IsIntegralHom g] [IsReduced Y] [IsLocallyNoetherian X]
    (hD : ∀ x : X, IsDomain (X.presheaf.stalk x))
    (hX : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) (U : X.Opens) [IsIso (g ∣_ U)]
    (hU : Dense (U : Set X)) (hd : Dense (g ⁻¹ᵁ U : Set Y)) : IsIso g := by
  have : ∀ x : X, _root_.IsReduced (X.presheaf.stalk x) := fun x => by
    have := hD x
    infer_instance
  have : IsReduced X := isReduced_of_isReduced_stalk X
  have key : ∀ V : X.Opens, IsIrreducible (V : Set X) → IsIso (g ∣_ V) := by
    intro V hV
    have : IrreducibleSpace V := isIrreducible_iff_irreducibleSpace.mp hV
    have : IsIntegral V.toScheme := isIntegral_of_irreducibleSpace_of_isReduced V.toScheme
    have hVn : ∀ v : V.toScheme, IsIntegrallyClosed (V.toScheme.presheaf.stalk v) := fun v => by
      have := hX (V.ι v)
      exact IsIntegrallyClosed.of_equiv (asIso (V.ι.stalkMap v)).commRingCatIsoToRingEquiv
    let U' : V.toScheme.Opens := V.ι ⁻¹ᵁ U
    have : IsIso (g ∣_ V ∣_ U') := by
      have : IsIso (g ∣_ V.ι ''ᵁ U') :=
        Reduction.isIso_restrict_of_le g (by rintro _ ⟨y, hy, rfl⟩; exact hy)
      exact ((MorphismProperty.isomorphisms Scheme).arrow_mk_iso_iff
        (morphismRestrictRestrict g V U')).mpr this
    have hne : (U' : Set V.toScheme).Nonempty := by
      obtain ⟨x, hxV, hxU⟩ := hU.inter_open_nonempty V V.isOpen hV.nonempty
      exact ⟨⟨x, hxV⟩, hxU⟩
    have hset : (((g ∣_ V) ⁻¹ᵁ U' : (g ⁻¹ᵁ V).toScheme.Opens) : Set (g ⁻¹ᵁ V).toScheme) =
        (g ⁻¹ᵁ V).ι ⁻¹' (g ⁻¹ᵁ U : Set Y) := by
      ext y
      show V.ι ((g ∣_ V) y) ∈ U ↔ g ((g ⁻¹ᵁ V).ι y) ∈ U
      rw [← Scheme.Hom.comp_apply, morphismRestrict_ι, Scheme.Hom.comp_apply]
    exact isIso_of_isIntegralHom_of_isIso_morphismRestrict (g ∣_ V) hVn U' hne
      (by rw [hset]; exact hd.preimage (g ⁻¹ᵁ V).ι.isOpenEmbedding.isOpenMap)
  refine IsZariskiLocalAtTarget.of_iSup_eq_top (P := MorphismProperty.isomorphisms Scheme)
    (fun V : {V : X.Opens // IsIrreducible (V : Set X)} => V.1) ?_ fun V => key V.1 V.2
  refine top_le_iff.mp fun x _ => ?_
  have := hD x
  obtain ⟨V, hxV, hV⟩ := exists_isIrreducible_open_of_isDomain x
  exact Opens.mem_iSup.mpr ⟨⟨V, hV⟩, hxV⟩

/-- An integral morphism `g : Y ⟶ X` from a reduced scheme to a locally Noetherian scheme, which is an isomorphism over a dense open set `U` with dense inverse image, is an isomorphism over every open set `V` on which the local rings of `X` are integrally closed domains. This is `isIso_of_isIntegralHom_of_isIso_morphismRestrict_of_isDomain` for the restriction of `g` over `V`. -/
theorem isIso_morphismRestrict_of_isDomain (g : Y ⟶ X) [IsIntegralHom g] [IsReduced Y]
    [IsLocallyNoetherian X] (V : X.Opens) (hD : ∀ x ∈ V, IsDomain (X.presheaf.stalk x))
    (hX : ∀ x ∈ V, IsIntegrallyClosed (X.presheaf.stalk x)) (U : X.Opens) [IsIso (g ∣_ U)]
    (hU : Dense (U : Set X)) (hd : Dense (g ⁻¹ᵁ U : Set Y)) : IsIso (g ∣_ V) := by
  let U' : V.toScheme.Opens := V.ι ⁻¹ᵁ U
  have : IsIso (g ∣_ V ∣_ U') := by
    have : IsIso (g ∣_ V.ι ''ᵁ U') :=
      Reduction.isIso_restrict_of_le g (by rintro _ ⟨y, hy, rfl⟩; exact hy)
    exact ((MorphismProperty.isomorphisms Scheme).arrow_mk_iso_iff
      (morphismRestrictRestrict g V U')).mpr this
  have hset : (((g ∣_ V) ⁻¹ᵁ U' : (g ⁻¹ᵁ V).toScheme.Opens) : Set (g ⁻¹ᵁ V).toScheme) =
      (g ⁻¹ᵁ V).ι ⁻¹' (g ⁻¹ᵁ U : Set Y) := by
    ext y
    show V.ι ((g ∣_ V) y) ∈ U ↔ g ((g ⁻¹ᵁ V).ι y) ∈ U
    rw [← Scheme.Hom.comp_apply, morphismRestrict_ι, Scheme.Hom.comp_apply]
  refine isIso_of_isIntegralHom_of_isIso_morphismRestrict_of_isDomain (g ∣_ V) (fun v => ?_)
    (fun v => ?_) U' (hU.preimage V.ι.isOpenEmbedding.isOpenMap)
    (by rw [hset]; exact hd.preimage (g ⁻¹ᵁ V).ι.isOpenEmbedding.isOpenMap)
  · have := hD (V.ι v) v.2
    let e := (asIso (V.ι.stalkMap v)).commRingCatIsoToRingEquiv
    exact e.symm.injective.isDomain e.symm.toRingHom
  · have := hX (V.ι v) v.2
    exact IsIntegrallyClosed.of_equiv (asIso (V.ι.stalkMap v)).commRingCatIsoToRingEquiv

end Singularity
