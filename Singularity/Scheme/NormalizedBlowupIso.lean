/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.Morphisms.Integral
import Mathlib.RingTheory.LocalProperties.IntegrallyClosed
import Singularity.Scheme.OneBlowup
import Singularity.Statements.Control

/-!
# A normalized blowup of a normal scheme is an isomorphism off the centre

Let `X` be an integral locally Noetherian scheme whose local rings are integrally closed, and let `f : Y ⟶ X` be the normalized blowup of `X` along an ideal sheaf `I`. This file proves that `f` is an isomorphism over the complement of the support of `I`. The blowup is an isomorphism there (`IsBlowup.isIso_restrict_supportCompl`). The normalization is a finite morphism that is an isomorphism over a dense open set, and such a morphism onto a normal integral scheme is an isomorphism.

The last step is affine local. Over a nonempty affine open set `V` of the target, with ring `R`, the morphism is given by an integral ring map `R → S`. The ring `S` embeds into the fraction field of `R`: restrict to the inverse image of a nonempty open set over which the morphism is an isomorphism, which is dense because the source is reduced, and go to the function field. An integral element of the fraction field of the integrally closed domain `R` lies in `R`, so `R → S` is bijective.

## Main results

* `Singularity.bijective_of_isIntegral_of_injective_comp`: an integral ring map `R → S` from an integrally closed domain, with `S` embedded into the fraction field of `R` over `R`, is bijective.
* `Singularity.isIntegrallyClosed_of_isAffineOpen`: on an integral scheme with integrally closed local rings, the ring of sections of a nonempty affine open set is integrally closed.
* `Singularity.isIso_of_isIntegralHom_of_isIso_morphismRestrict`: an integral morphism from a reduced scheme onto an integral scheme with integrally closed local rings, which is an isomorphism over a nonempty open set with dense inverse image, is an isomorphism.
* `Singularity.IsNormalizedBlowup.isIso_restrict_supportCompl`: a normalized blowup of a normal integral locally Noetherian scheme along `I` is an isomorphism over the complement of the support of `I`.
* `Singularity.IsNormalizedBlowup.exists_isIso_restrict`: with no normality, a normalized blowup is an isomorphism over a nonempty open set inside the complement of the support of `I`.
-/

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

namespace Singularity

/-- An integral ring map `φ : R → S` from an integrally closed domain `R` is bijective if `S` embeds
into the fraction field `K` of `R` by a map `ψ` with `ψ ∘ φ` the inclusion of `R` into `K`. -/
theorem bijective_of_isIntegral_of_injective_comp {R S K : Type*} [CommRing R] [IsDomain R]
    [IsIntegrallyClosed R] [CommRing S] [Field K] [Algebra R K] [IsFractionRing R K]
    (φ : R →+* S) (hφ : φ.IsIntegral) (ψ : S →+* K) (hψ : Function.Injective ψ)
    (h : ψ.comp φ = algebraMap R K) : Function.Bijective φ := by
  refine ⟨fun a b hab => IsFractionRing.injective R K ?_, fun s => ?_⟩
  · rw [← h, RingHom.comp_apply, RingHom.comp_apply, hab]
  · obtain ⟨p, hp, hps⟩ := hφ s
    have hint : IsIntegral R (ψ s) := ⟨p, hp, by
      rw [← h, ← Polynomial.hom_eval₂, hps, map_zero]⟩
    obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
    refine ⟨y, hψ ?_⟩
    rw [← RingHom.comp_apply, h, hy]

variable {X Y : Scheme.{u}}

set_option backward.isDefEq.respectTransparency false in
/-- On an integral scheme whose local rings are integrally closed, the ring of sections of a
nonempty affine open set is integrally closed: its localizations at maximal ideals are local rings
of the scheme. -/
theorem isIntegrallyClosed_of_isAffineOpen [IsIntegral X]
    (hX : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) {V : X.Opens} (hV : IsAffineOpen V)
    [Nonempty V] : IsIntegrallyClosed Γ(X, V) := by
  refine IsIntegrallyClosed.of_localization_maximal fun P _ hP => ?_
  set y : PrimeSpectrum Γ(X, V) := ⟨P, hP.isPrime⟩
  have hy : hV.fromSpec y ∈ V := by
    have h := hV.range_fromSpec
    rw [Set.ext_iff] at h
    exact (h _).mp ⟨y, rfl⟩
  let _ := TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨hV.fromSpec y, hy⟩
  have := hV.isLocalization_stalk' y hy
  have := hX (hV.fromSpec y)
  have e := IsLocalization.algEquiv y.asIdeal.primeCompl (X.presheaf.stalk (hV.fromSpec y))
    (Localization.AtPrime P)
  exact IsIntegrallyClosed.of_equiv e.toRingEquiv

/-- If `g` is an isomorphism over `U`, the map `g.app U` of rings of sections is an isomorphism. -/
theorem isIso_app_of_isIso_morphismRestrict (g : Y ⟶ X) (U : X.Opens) [IsIso (g ∣_ U)] :
    IsIso (g.app U) := by
  have h1 : IsIso ((g ∣_ U).app ⊤) := inferInstance
  rw [morphismRestrict_app] at h1
  have h2 : IsIso (g.app (U.ι ''ᵁ ⊤)) :=
    @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ (Functor.map_isIso Y.presheaf _) h1
  rwa [Scheme.Opens.ι_image_top] at h2

/-- On a reduced scheme, the restriction of sections from `W` to an open set `W'` whose closure
contains `W` is injective. -/
theorem presheaf_map_injective_of_subset_closure [IsReduced Y] {W W' : Y.Opens} (i : W' ⟶ W)
    (hd : (W : Set Y) ⊆ closure (W' : Set Y)) : Function.Injective (Y.presheaf.map i.op).hom := by
  rw [injective_iff_map_eq_zero]
  intro s hs
  rw [← basicOpen_eq_bot_iff]
  have h0 : Y.basicOpen ((Y.presheaf.map i.op).hom s) = ⊥ := by
    rw [hs]
    simp
  rw [Scheme.basicOpen_res] at h0
  refine eq_bot_iff.mpr fun y hy => ?_
  obtain ⟨z, hz1, hz2⟩ := mem_closure_iff.mp (hd (Y.basicOpen_le s hy)) _ (Y.basicOpen s).isOpen hy
  have hz : z ∈ (W' ⊓ Y.basicOpen s : Y.Opens) := ⟨hz2, hz1⟩
  rw [h0] at hz
  simp at hz

/-- An integral morphism `g : Y ⟶ X` from a reduced scheme onto an integral scheme with integrally
closed local rings is an isomorphism if it is an isomorphism over a nonempty open set `U` whose
inverse image is dense. -/
theorem isIso_of_isIntegralHom_of_isIso_morphismRestrict (g : Y ⟶ X) [IsIntegralHom g]
    [IsReduced Y] [IsIntegral X] (hX : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    (U : X.Opens) [IsIso (g ∣_ U)] (hU : (U : Set X).Nonempty) (hd : Dense (g ⁻¹ᵁ U : Set Y)) :
    IsIso g := by
  have key : ∀ V : X.Opens, IsAffineOpen V → (V : Set X).Nonempty → IsIso (g ∣_ V) := by
    intro V hV hne
    rw [isIso_morphismRestrict_iff_isIso_app g hV]
    have : Nonempty V := hne.to_subtype
    have := isIntegrallyClosed_of_isAffineOpen hX hV
    have := functionField_isFractionRing_of_isAffineOpen X V hV
    have hWne : ((V ⊓ U : X.Opens) : Set X).Nonempty := by
      obtain ⟨x, hx⟩ := (U.isOpen.dense hU).inter_open_nonempty V V.isOpen hne
      exact ⟨x, hx.1, hx.2⟩
    have : Nonempty (V ⊓ U : X.Opens) := hWne.to_subtype
    have : IsIso (g ∣_ (V ⊓ U)) := Reduction.isIso_restrict_of_le g inf_le_right
    have : IsIso (g.app (V ⊓ U)) := isIso_app_of_isIso_morphismRestrict g _
    have hle : g ⁻¹ᵁ (V ⊓ U) ≤ g ⁻¹ᵁ V := g.preimage_mono inf_le_left
    have hres := presheaf_map_injective_of_subset_closure (homOfLE hle)
      (hd.open_subset_closure_inter (g ⁻¹ᵁ V).isOpen)
    have hinv : Function.Injective (inv (g.app (V ⊓ U))).hom := Function.LeftInverse.injective
      (g := (g.app (V ⊓ U)).hom) fun x => by
        rw [← CommRingCat.comp_apply, IsIso.inv_hom_id, CommRingCat.id_apply]
    have hcat : g.app V ≫ Y.presheaf.map (homOfLE hle).op ≫ inv (g.app (V ⊓ U)) ≫
        X.germToFunctionField (V ⊓ U) = X.germToFunctionField V := by
      have hn : X.presheaf.map (homOfLE (inf_le_left : V ⊓ U ≤ V)).op ≫ g.app (V ⊓ U) =
          g.app V ≫ Y.presheaf.map (homOfLE hle).op := g.naturality _
      rw [← Category.assoc, ← hn, Category.assoc, IsIso.hom_inv_id_assoc]
      exact X.presheaf.germ_res _ _ _
    refine (ConcreteCategory.isIso_iff_bijective _).mpr
      (bijective_of_isIntegral_of_injective_comp (K := X.functionField) (g.app V).hom
        (g.isIntegral_app V hV)
        (Y.presheaf.map (homOfLE hle).op ≫ inv (g.app (V ⊓ U)) ≫
          X.germToFunctionField (V ⊓ U)).hom ?_ ?_)
    · simp only [CommRingCat.hom_comp, RingHom.coe_comp]
      exact (X.germToFunctionField_injective _).comp (hinv.comp hres)
    · rw [← CommRingCat.hom_comp, hcat]
      rfl
  refine IsZariskiLocalAtTarget.of_iSup_eq_top (P := MorphismProperty.isomorphisms Scheme)
    (fun V : {V : X.affineOpens // (V : Set X).Nonempty} => V.1.1) ?_ fun V => key _ V.1.2 V.2
  refine top_le_iff.mp fun x _ => ?_
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  exact Opens.mem_iSup.mpr ⟨⟨⟨V, hV⟩, ⟨x, hxV⟩⟩, hxV⟩

/-- A normalized blowup `f : Y ⟶ X` along `I` of an integral locally Noetherian scheme `X` with
integrally closed local rings is an isomorphism over the complement of the support of `I`. The
blowup `b : B ⟶ X` is an isomorphism there. The normalization `ν : Y ⟶ B` is finite and an
isomorphism over a dense open set, and the inverse image of the complement of the support of `I` in
`B` is an open subscheme isomorphic to an open subscheme of `X`, so `ν` is an isomorphism over it by
`isIso_of_isIntegralHom_of_isIso_morphismRestrict`. -/
theorem IsNormalizedBlowup.isIso_restrict_supportCompl [IsLocallyNoetherian X] [IsIntegral X]
    (hX : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) {f : Y ⟶ X} {I : X.IdealSheafData}
    (hf : IsNormalizedBlowup f I) : IsIso (f ∣_ supportCompl I) := by
  obtain ⟨B, b, ν, hb, hν, rfl⟩ := hf
  set W := supportCompl I
  rcases (W : Set X).eq_empty_or_nonempty with hW | hW
  · have : IsEmpty W := Set.isEmpty_coe_sort.mpr hW
    refine IsZariskiLocalAtTarget.of_iSup_eq_top (P := MorphismProperty.isomorphisms Scheme)
      (fun i : PEmpty.{u + 1} => (⊤ : W.toScheme.Opens)) ?_ fun i => i.elim
    exact Opens.ext (Set.ext fun x => (IsEmpty.false x).elim)
  have hbW : IsIso (b ∣_ W) := hb.isIso_restrict_supportCompl
  rw [morphismRestrict_comp]
  suffices h : IsIso (ν ∣_ b ⁻¹ᵁ W) from @IsIso.comp_isIso _ _ _ _ _ _ _ h hbW
  set V := b ⁻¹ᵁ W
  have := hν.isIntegralHom
  have : ∀ y : Y, _root_.IsReduced (Y.presheaf.stalk y) := fun y => by
    have := hν.isDomain y
    infer_instance
  have : IsReduced Y := isReduced_of_isReduced_stalk Y
  obtain ⟨x, hx⟩ := hW
  have : Nonempty V := ⟨inv (b ∣_ W) ⟨x, hx⟩⟩
  have : IsOpenImmersion (b ∣_ W ≫ W.ι) := inferInstance
  have : IsIntegral V.toScheme := isIntegral_of_isOpenImmersion (b ∣_ W ≫ W.ι)
  have hV : ∀ v : V.toScheme, IsIntegrallyClosed (V.toScheme.presheaf.stalk v) := fun v => by
    have := hX ((b ∣_ W ≫ W.ι) v)
    exact IsIntegrallyClosed.of_equiv
      (asIso ((b ∣_ W ≫ W.ι).stalkMap v)).commRingCatIsoToRingEquiv
  obtain ⟨U₀, hU₀, hνU₀, hiso⟩ := hν.birational
  have hVU : ((V ⊓ U₀ : B.Opens) : Set B).Nonempty := by
    obtain ⟨v, hv⟩ := hU₀.inter_open_nonempty V V.isOpen
      ⟨_, (inv (b ∣_ W) ⟨x, hx⟩).2⟩
    exact ⟨v, hv.1, hv.2⟩
  have : IsIso (ν ∣_ (V ⊓ U₀)) := Reduction.isIso_restrict_of_le ν inf_le_right
  have e : V.ι ''ᵁ (V.ι ⁻¹ᵁ U₀) = V ⊓ U₀ := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
  have : IsIso ((ν ∣_ V) ∣_ (V.ι ⁻¹ᵁ U₀)) := by
    have h := (MorphismProperty.isomorphisms Scheme).arrow_mk_iso_iff
      (morphismRestrictRestrict ν V (V.ι ⁻¹ᵁ U₀))
    rw [e] at h
    exact h.mpr (show IsIso (ν ∣_ (V ⊓ U₀)) from inferInstance)
  refine isIso_of_isIntegralHom_of_isIso_morphismRestrict (ν ∣_ V) hV (V.ι ⁻¹ᵁ U₀) ?_ ?_
  · obtain ⟨v, hv1, hv2⟩ := hVU
    exact ⟨⟨v, hv1⟩, hv2⟩
  · have hset : ((ν ∣_ V) ⁻¹ᵁ (V.ι ⁻¹ᵁ U₀) : Set (ν ⁻¹ᵁ V).toScheme) =
        (ν ⁻¹ᵁ V).ι ⁻¹' (ν ⁻¹ᵁ U₀ : Set Y) := by
      ext y
      change V.ι ((ν ∣_ V) y) ∈ U₀ ↔ ν ((ν ⁻¹ᵁ V).ι y) ∈ U₀
      rw [← Scheme.Hom.comp_apply, morphismRestrict_ι, Scheme.Hom.comp_apply]
    rw [hset]
    exact hνU₀.preimage (ν ⁻¹ᵁ V).ι.isOpenEmbedding.isOpenMap

/-- A normalized blowup `f : Y ⟶ X` along `I` is an isomorphism over some nonempty open set `V`
contained in the complement of the support of `I`, whenever that complement is nonempty. No
normality of `X` is needed. Write `f = ν ≫ b` with `b` the blowup, an isomorphism over the
complement `W` of the support, and `ν` the normalization, an isomorphism over a dense open set
`U₀`. Take `V = W ∖ b(B ∖ U₀)`, open because `b` is proper. Its inverse image lies in `U₀`, and it
contains `b(u)` for a point `u` of `U₀` over `W`, because `b` is injective over `W`. This is the
form of the isomorphism over the generic point used for Theorem 6.2.8(1) of Volume 10 over a domain
that need not be normal. -/
theorem IsNormalizedBlowup.exists_isIso_restrict [IsLocallyNoetherian X] {f : Y ⟶ X}
    {I : X.IdealSheafData} (hf : IsNormalizedBlowup f I)
    (hW : ((supportCompl I : X.Opens) : Set X).Nonempty) :
    ∃ V : X.Opens, V ≤ supportCompl I ∧ (V : Set X).Nonempty ∧ IsIso (f ∣_ V) := by
  obtain ⟨B, b, ν, hb, hν, rfl⟩ := hf
  set W := supportCompl I
  have hbW : IsIso (b ∣_ W) := hb.isIso_restrict_supportCompl
  have := hb.isProper
  obtain ⟨U₀, hU₀, -, hiso⟩ := hν.birational
  have hcl : IsClosed (b '' (U₀ : Set B)ᶜ) := b.isClosedMap _ U₀.isOpen.isClosed_compl
  let V : X.Opens := W ⊓ ⟨(b '' (U₀ : Set B)ᶜ)ᶜ, hcl.isOpen_compl⟩
  have hinj : ∀ z u : B, (hz : z ∈ b ⁻¹ᵁ W) → (hu : u ∈ b ⁻¹ᵁ W) → b z = b u → z = u := by
    intro z u hz hu he
    let z' : (b ⁻¹ᵁ W).toScheme := ⟨z, hz⟩
    let u' : (b ⁻¹ᵁ W).toScheme := ⟨u, hu⟩
    have h : (b ∣_ W) z' = (b ∣_ W) u' := Subtype.ext ((morphismRestrict_base_coe b W z').trans
      (he.trans (morphismRestrict_base_coe b W u').symm))
    exact congrArg Subtype.val ((b ∣_ W).isOpenEmbedding.injective h)
  have hVU : b ⁻¹ᵁ V ≤ U₀ := by
    intro z hz
    by_contra h
    exact hz.2 ⟨z, h, rfl⟩
  refine ⟨V, inf_le_left, ?_, ?_⟩
  · obtain ⟨x, hx⟩ := hW
    obtain ⟨u, huW, huU⟩ := dense_iff_inter_open.1 hU₀ _ (b ⁻¹ᵁ W).isOpen
      ⟨_, (inv (b ∣_ W) ⟨x, hx⟩).2⟩
    refine ⟨b u, huW, ?_⟩
    rintro ⟨z, hz, he⟩
    have hzW : z ∈ b ⁻¹ᵁ W := show b z ∈ W by rw [he]; exact huW
    exact hz (hinj z u hzW huW he ▸ huU)
  · have h1 : IsIso (b ∣_ V) := Reduction.isIso_restrict_of_le b inf_le_left
    have h2 : IsIso (ν ∣_ b ⁻¹ᵁ V) := Reduction.isIso_restrict_of_le ν hVU
    rw [morphismRestrict_comp]
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ h2 h1

end Singularity
