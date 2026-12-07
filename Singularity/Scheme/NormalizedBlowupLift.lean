/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Scheme.NormalIsoCriterion
import Singularity.Scheme.NormalizedBlowupUniversal

/-!
# Proposition 6.2.5(2): existence of the factorization through a normalized blowup

Let `X` be a locally Noetherian scheme, `J` an ideal sheaf on `X` whose support is nowhere dense, and `ρ : Y ⟶ X` the normalized blowup of `X` along `J`, the composite of a normalization `ν : Y ⟶ B` and the blowup `b : B ⟶ X`. Let `h : W ⟶ X` be a morphism from a locally Noetherian scheme whose local rings are integrally closed domains, which preserves generic points and has an invertible inverse image of `J`. This file proves the existence half of Proposition 6.2.5(2) of Volume 10: `h` factors through `ρ`.

The universal property of the blowup gives `g : W ⟶ B` with `g ≫ b = h`. Let `U` be a dense open set of `B` over which `ν` is an isomorphism. The open set `W' = g⁻¹ U` holds every generic point of `W`, so it is dense, and over it `g` lifts to `Y` through the inverse of `ν`. This lift is a section `σ` over `W'` of the projection `p : W ×_B Y ⟶ W`. Let `Z` be the scheme-theoretic image of `σ` and `q : Z ⟶ W` the restriction of `p`. Then:

* `q` is integral, as a closed immersion followed by a base change of the finite morphism `ν`, and so separated;
* `Z` is reduced, since `W'` is reduced and its sections inject into those of `Z`;
* `σ` lands in `Z` with dense image, and it is a section of `q` over `W'`. A section of a separated morphism is a closed immersion, and a closed immersion with dense image into a reduced scheme is an isomorphism, so `q` is an isomorphism over `W'` with dense inverse image.

The local rings of `W` are integrally closed domains, so `q` is an isomorphism (`isIso_of_isIntegralHom_of_isIso_morphismRestrict_of_isDomain`), and the inverse of `q` followed by the projection to `Y` factors `h` through `ρ`.

Together with statement 1 (`NormalizedBlowupGeneric`), uniqueness (`NormalizedBlowupUniversal`) and the converse direction (`GenericPoints`), this gives Proposition 6.2.5(1) and (2) in full (`IsNormalizedBlowup.universalProperty`).

## Main results

* `Singularity.isIso_morphismRestrict_of_comp_eq_ι`: a separated morphism from a reduced scheme with a section of dense image over an open set is an isomorphism over that set.
* `Singularity.IsBlowup.mem_of_closure_mem_irreducibleComponents`: a lift to the blowup of a morphism that preserves generic points maps generic points into every dense open set.
* `Singularity.IsNormalizedBlowup.exists_lift`: the existence in Proposition 6.2.5(2).
* `Singularity.IsNormalizedBlowup.universalProperty`: Proposition 6.2.5(1) and (2).
-/

open AlgebraicGeometry CategoryTheory Limits Topology TopologicalSpace

universe u

namespace Singularity

variable {X Y W : Scheme.{u}}

/-- Let `q : Z ⟶ T` be a separated morphism from a reduced scheme, `O` an open set of `T` and `τ : O ⟶ Z` a section of `q` over `O` with dense image. Then `q` is an isomorphism over `O`. The section is a closed immersion into the inverse image of `O` with dense image, so it is surjective, and a surjective closed immersion into a reduced scheme is an isomorphism. -/
theorem isIso_morphismRestrict_of_comp_eq_ι {Z T : Scheme.{u}} (q : Z ⟶ T) [IsSeparated q]
    [IsReduced Z] (O : T.Opens) (τ : O.toScheme ⟶ Z) (hτ : τ ≫ q = O.ι)
    (hd : Dense (Set.range τ)) : IsIso (q ∣_ O) := by
  have hr : Set.range τ ⊆ Set.range (q ⁻¹ᵁ O).ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x, rfl⟩
    show q (τ x) ∈ O
    rw [← Scheme.Hom.comp_apply, hτ]
    exact x.2
  let τ' := IsOpenImmersion.lift (q ⁻¹ᵁ O).ι τ hr
  have hs : τ' ≫ q ∣_ O = 𝟙 _ := by
    rw [← cancel_mono O.ι, Category.assoc, morphismRestrict_ι, IsOpenImmersion.lift_fac_assoc, hτ,
      Category.id_comp]
  have : IsClosedImmersion (τ' ≫ q ∣_ O) := by rw [hs]; infer_instance
  have : IsClosedImmersion τ' := IsClosedImmersion.of_comp τ' (q ∣_ O)
  have hrange : Set.range τ' = (q ⁻¹ᵁ O).ι ⁻¹' Set.range τ := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x, by rw [← Scheme.Hom.comp_apply, IsOpenImmersion.lift_fac]⟩
    · rintro ⟨x, hx⟩
      refine ⟨x, (q ⁻¹ᵁ O).ι.isOpenEmbedding.injective ?_⟩
      rw [← Scheme.Hom.comp_apply, IsOpenImmersion.lift_fac, hx]
  have hdn : Dense (Set.range τ') := by
    rw [hrange]
    exact hd.preimage (q ⁻¹ᵁ O).ι.isOpenEmbedding.isOpenMap
  have : Surjective τ' := ⟨by
    rw [← Set.range_eq_univ, ← τ'.isClosedEmbedding.isClosed_range.closure_eq, hdn.closure_eq]⟩
  have : IsIso τ' := isIso_of_isClosedImmersion_of_surjective τ'
  have : IsIso (τ' ≫ q ∣_ O) := by rw [hs]; infer_instance
  exact IsIso.of_isIso_comp_left τ' (q ∣_ O)

variable {J : X.IdealSheafData}

/-- Let `b : B ⟶ X` be the blowup of a locally Noetherian scheme along `J`, whose support is nowhere dense, and `g : W ⟶ B` a morphism such that `g ≫ b` preserves generic points. Then `g` maps the generic point of every irreducible component of `W` into every dense open set of `B`. -/
theorem IsBlowup.mem_of_closure_mem_irreducibleComponents [IsLocallyNoetherian X] {B : Scheme.{u}}
    {b : B ⟶ X} (hb : IsBlowup b J) (hJ : IsNowhereDense (J.support : Set X)) {U : B.Opens}
    (hUd : Dense (U : Set B)) {g : W ⟶ B} (hh : PreservesGenericPoints (g ≫ b)) {η : W}
    (hη : closure ({η} : Set W) ∈ irreducibleComponents W) : g η ∈ U := by
  have := hb.locallyNoetherian
  have := hb.isIso_restrict_supportCompl
  have hX : closure ({b (g η)} : Set X) ∈ irreducibleComponents X := by
    rw [← Scheme.Hom.comp_apply]
    exact hh η hη
  have h1 : b (g η) ∈ supportCompl J :=
    notMem_of_isNowhereDense_of_closure_mem_irreducibleComponents hX J.support.isClosed hJ
  exact mem_of_dense_of_closure_mem_irreducibleComponents
    (closure_mem_irreducibleComponents_of_isIso_restrict_of_image b _ h1 hX) U.isOpen hUd

variable {ρ : Y ⟶ X}

/-- Proposition 6.2.5(2) of Volume 10, existence. Let `ρ : Y ⟶ X` be the normalized blowup of a locally Noetherian scheme along `J`, whose support is nowhere dense. Let `h : W ⟶ X` be a morphism from a locally Noetherian scheme whose local rings are integrally closed domains, which preserves generic points and has an invertible inverse image of `J`. Then `h` factors through `ρ`. -/
theorem IsNormalizedBlowup.exists_lift [IsLocallyNoetherian X]
    (hJ : IsNowhereDense (J.support : Set X)) (hρ : IsNormalizedBlowup ρ J) [IsLocallyNoetherian W]
    (hD : ∀ w : W, IsDomain (W.presheaf.stalk w))
    (hN : ∀ w : W, IsIntegrallyClosed (W.presheaf.stalk w)) {h : W ⟶ X}
    (hh : PreservesGenericPoints h) (hinv : IsInvertibleInverseImage h J) :
    ∃ k : W ⟶ Y, k ≫ ρ = h := by
  obtain ⟨B, b, ν, hb, hν, rfl⟩ := hρ
  have := hb.locallyNoetherian
  have := hν.isFinite
  have : ∀ w : W, _root_.IsReduced (W.presheaf.stalk w) := fun w => by
    have := hD w
    infer_instance
  have : IsReduced W := isReduced_of_isReduced_stalk W
  obtain ⟨U, hUd, -, hiso⟩ := hν.birational
  obtain ⟨g, hg, -⟩ := hb.universal W h hinv
  let W' : W.Opens := g ⁻¹ᵁ U
  have hW'd : Dense (W' : Set W) := dense_of_forall_closure_mem_irreducibleComponents fun η hη =>
    hb.mem_of_closure_mem_irreducibleComponents hJ hUd (by rwa [hg]) hη
  let t : W'.toScheme ⟶ Y := (g ∣_ U) ≫ inv (ν ∣_ U) ≫ (ν ⁻¹ᵁ U).ι
  have ht : W'.ι ≫ g = t ≫ ν := by
    simp only [t, Category.assoc]
    rw [← morphismRestrict_ι ν U, IsIso.inv_hom_id_assoc, morphismRestrict_ι]
  let σ : W'.toScheme ⟶ pullback g ν := pullback.lift W'.ι t ht
  have hσ : σ ≫ pullback.fst g ν = W'.ι := pullback.lift_fst _ _ _
  have : QuasiCompact (σ ≫ pullback.fst g ν) := by rw [hσ]; infer_instance
  have : QuasiCompact σ := QuasiCompact.of_comp σ (pullback.fst g ν)
  let q : σ.image ⟶ W := σ.imageι ≫ pullback.fst g ν
  have hτ : σ.toImage ≫ q = W'.ι := by
    show σ.toImage ≫ σ.imageι ≫ pullback.fst g ν = W'.ι
    rw [← Category.assoc, σ.toImage_imageι, hσ]
  have : IsReduced σ.image := by
    refine ⟨fun V => ⟨fun a ha => ?_⟩⟩
    obtain ⟨n, hn⟩ := ha
    obtain ⟨s, hs, hV⟩ := σ.imageι.isClosedEmbedding.isInducing.isOpen_iff.mp V.isOpen
    refine σ.image.IsSheaf.section_ext (U := Opposite.op V) (t := 0) fun x hx => ?_
    have hx' : σ.imageι x ∈ s := by
      have : x ∈ (V : Set σ.image) := hx
      rw [← hV] at this
      exact this
    obtain ⟨_, ⟨U₀, hU₀, rfl⟩, hxU₀, hU₀s⟩ :=
      (pullback g ν).isBasis_affineOpens.exists_subset_of_mem_open hx' hs
    have hle : σ.imageι ⁻¹ᵁ U₀ ≤ V := fun y hy => by
      show y ∈ (V : Set σ.image)
      rw [← hV]
      exact hU₀s hy
    refine ⟨σ.imageι ⁻¹ᵁ U₀, hle, hxU₀, ?_⟩
    rw [map_zero]
    apply σ.toImage_app_injective ⟨U₀, hU₀⟩
    rw [map_zero]
    refine IsReduced.eq_zero _ ⟨n, ?_⟩
    rw [← map_pow, ← map_pow, hn, map_zero, map_zero]
  have hd : Dense (Set.range σ.toImage) := σ.toImage.denseRange
  have : IsIso (q ∣_ W') := isIso_morphismRestrict_of_comp_eq_ι q W' σ.toImage hτ hd
  have hqd : Dense (q ⁻¹ᵁ W' : Set σ.image) := hd.mono (by
    rintro _ ⟨x, rfl⟩
    show q (σ.toImage x) ∈ W'
    rw [← Scheme.Hom.comp_apply, hτ]
    exact x.2)
  have : IsIso q := isIso_of_isIntegralHom_of_isIso_morphismRestrict_of_isDomain q hD hN W' hW'd hqd
  refine ⟨inv q ≫ σ.imageι ≫ pullback.snd g ν, ?_⟩
  rw [Category.assoc, Category.assoc, ← pullback.condition_assoc, hg]
  rw [← Category.assoc σ.imageι]
  exact IsIso.inv_hom_id_assoc q h

/-- Proposition 6.2.5(1) and (2) of Volume 10 of the handbook, the universal property of the normalized blowup. Let `X` be a locally Noetherian scheme, `J` an ideal sheaf whose support is nowhere dense and `ρ : Y ⟶ X` a normalized blowup along `J`.

1. The ideal `J 𝒪_Y` is invertible, and `ρ` preserves generic points.
2. Let `W` be a normal locally Noetherian scheme and `h : W ⟶ X` a morphism that preserves generic points. If `J 𝒪_W` is invertible, there is a unique morphism `k : W ⟶ Y` with `k ≫ ρ = h`. Conversely, if such a `k` exists, then `J 𝒪_W` is invertible. -/
theorem IsNormalizedBlowup.universalProperty [IsLocallyNoetherian X]
    (hJ : IsNowhereDense (J.support : Set X)) (hρ : IsNormalizedBlowup ρ J) :
    (IsInvertibleInverseImage ρ J ∧ PreservesGenericPoints ρ) ∧
      ∀ (W : Scheme.{u}) [IsLocallyNoetherian W],
        (∀ x : W, IsDomain (W.presheaf.stalk x) ∧ IsIntegrallyClosed (W.presheaf.stalk x)) →
        ∀ h : W ⟶ X, PreservesGenericPoints h →
          (IsInvertibleInverseImage h J → ∃! k : W ⟶ Y, k ≫ ρ = h) ∧
          ((∃ k : W ⟶ Y, k ≫ ρ = h) → IsInvertibleInverseImage h J) := by
  refine ⟨⟨hρ.isInvertibleInverseImage hJ, hρ.preservesGenericPoints⟩,
    fun W _ hW h hh => ⟨fun hinv => ?_, fun ⟨k, hk⟩ => ?_⟩⟩
  · obtain ⟨k, hk⟩ := hρ.exists_lift hJ (fun w => (hW w).1) (fun w => (hW w).2) hh hinv
    have : ∀ w : W, _root_.IsReduced (W.presheaf.stalk w) := fun w => by
      have := (hW w).1
      infer_instance
    have : IsReduced W := isReduced_of_isReduced_stalk W
    exact ⟨k, hk, fun k' hk' => hρ.hom_ext hJ hh hinv hk' hk⟩
  · exact hh.isInvertibleInverseImage_of_comp (fun w => (hW w).1) hJ
      (hρ.isInvertibleInverseImage hJ) k hk

end Singularity
