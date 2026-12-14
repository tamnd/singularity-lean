/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.AllFields.BaseChange
import Singularity.AllFields.FilteredUnionGluing
import Singularity.AllFields.KrullDimBaseChange
import Singularity.Scheme.Dimension
import Singularity.Statements.Basic

/-!
# Fields of definition

Proposition 23.1.3 of Volume 10 of the handbook. A reduced separated scheme `X` of finite type over a field `K` is defined over every subfield that contains a certain finite set `S ⊆ K`, and every model of `X` of finite type over a subfield `E` is reduced and separated, of the same dimension as `X`.

## Main results

* `exists_model_over_subfield`: Proposition 23.1.3, existence of models.
* `isVariety_of_isPullback_specOfSubfield`: Proposition 23.1.3, a model is reduced and separated, of the same dimension.
* `exists_iso_preimage_affineOpen`: the preimage of an affine open `Spec A` of a model is `Spec (A ⊗_E K)`.
* `topologicalKrullDim_eq_of_isPullback`: a scheme of finite type over `E` and its base change to `K` have the same dimension.

## The proof

The proof follows the book. Appendix A.6.1, the model over a subfield, is proved for separated schemes as `schemeOverFilteredUnion_of_isSeparated`. Appendix A.6.4, the dimension of a base change, is proved as `krullDimBaseChangeField_holds`. Appendix A.6.2, the descent of separatedness, is proved as `fpqcDescentSeparated_holds`. The book takes `X` defined over a subfield `K₁` finitely generated over the prime field and `S` a set of generators of `K₁`; here `S` comes from A.6.1 with `k = ⊥`. A model over `E ⊇ S` is the base change of the model over `K₁`.

For reducedness the book uses that `A → A ⊗_E K` is injective for an affine open `Spec A` of `X_E`. The proof here uses the same fact on stalks: `q : X ⟶ X_E` is flat and surjective, so each stalk map of `q` is a flat local homomorphism, hence faithfully flat and injective. For the dimension, the preimage of an affine open `V` of `X_E` is `Spec (Γ(V) ⊗_E K)`, as the pullback of `Spec K ⟶ Spec E` along `V ⟶ Spec E`, and the dimension of a scheme is the supremum of the dimensions of the members of an open cover.
-/

open AlgebraicGeometry CategoryTheory Limits TensorProduct TopologicalSpace

universe u

namespace Singularity

variable {K : Type u} [Field K]

/-- **Fields of definition** (Proposition 23.1.3, existence). Let `X` be a reduced separated scheme of finite type over a field `K`. There is a finite set `S ⊆ K` such that for every subfield `E ⊆ K` with `S ⊆ E` there is a scheme `X_E` of finite type over `E` with `X_E ×_E K ≅ X` over `K`. Appendix A.6.1 is `schemeOverFilteredUnion_of_isSeparated`. -/
theorem exists_model_over_subfield (X : Scheme.{u})
    (f : X ⟶ Spec (.of K)) [IsVariety X f] :
    ∃ S : Finset K, ∀ E : Subfield K, (S : Set K) ⊆ E →
      ∃ (X₀ : Scheme.{u}) (f₀ : X₀ ⟶ Spec (.of E)) (q : X ⟶ X₀),
        LocallyOfFiniteType f₀ ∧ QuasiCompact f₀ ∧ IsPullback q f f₀ (specOfSubfield E) := by
  have : IsSeparated f := IsVariety.separated (X := X)
  obtain ⟨S, X₁, f₁, q₁, _, _, hq₁⟩ := schemeOverFilteredUnion_of_isSeparated K ⊥ X f
    (IsVariety.finiteType (f := f)) (IsVariety.quasiCompact (f := f))
  refine ⟨S, fun E hSE => ?_⟩
  let g : Spec (.of E) ⟶ Spec (.of (Subfield.closure ((⊥ : Subfield K) ∪ S : Set K))) :=
    Spec.map (CommRingCat.ofHom (Subfield.inclusion
      (Subfield.closure_le.2 (Set.union_subset (SetLike.coe_subset_coe.2 bot_le) hSE))))
  have hg : specOfSubfield E ≫ g = specOfSubfield _ := by
    rw [specOfSubfield, specOfSubfield, ← Spec.map_comp]
    rfl
  refine ⟨pullback f₁ g, pullback.snd f₁ g, pullback.lift q₁ (f ≫ specOfSubfield E)
    (by rw [hq₁.w, Category.assoc, hg]),
    inferInstance, inferInstance, .of_right ?_ (pullback.lift_snd _ _ _) (.of_hasPullback f₁ g)⟩
  rwa [pullback.lift_fst, hg]

variable {E : Subfield K} {X X₀ : Scheme.{u}}
  {f : X ⟶ Spec (.of K)} {f₀ : X₀ ⟶ Spec (.of E)} {q : X ⟶ X₀}

/-- Let `X_E` be a scheme locally of finite type over a subfield `E ⊆ K`, let `X = X_E ×_E K` and let `q : X ⟶ X_E` be the projection. For an affine open `V` of `X_E`, the ring `Γ(V)` is a finitely generated `E`-algebra and `q⁻¹(V) ≅ Spec (Γ(V) ⊗_E K)`. -/
theorem exists_iso_preimage_affineOpen [LocallyOfFiniteType f₀]
    (hq : IsPullback q f f₀ (specOfSubfield E)) (V : X₀.affineOpens) :
    ∃ _ : Algebra E Γ(X₀, V.1), Algebra.FiniteType E Γ(X₀, V.1) ∧
      Nonempty ((q ⁻¹ᵁ V.1 : Scheme.{u}) ≅ Spec (.of (Γ(X₀, V.1) ⊗[E] K))) := by
  obtain ⟨V, hV⟩ := V
  let φ : CommRingCat.of E ⟶ Γ(X₀, V) := (Scheme.ΓSpecIso _).inv ≫ f₀.appLE ⊤ V le_top
  let := φ.hom.toAlgebra
  have hφ : V.ι ≫ f₀ = hV.isoSpec.hom ≫ Spec.map φ := by
    rw [← hV.isoSpec_hom_fromSpec, Category.assoc,
      ← IsAffineOpen.SpecMap_appLE_fromSpec f₀ (isAffineOpen_top _) hV le_top,
      IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Spec.map_comp]
  have h₁ : IsPullback (q ∣_ V ≫ hV.isoSpec.hom) ((q ⁻¹ᵁ V).ι ≫ f) (Spec.map φ)
      (specOfSubfield E) :=
    ((isPullback_morphismRestrict q V).paste_vert hq).of_iso (Iso.refl _) hV.isoSpec
      (Iso.refl _) (Iso.refl _) (by simp) (by simp) (by simpa using hφ) (by simp)
  exact ⟨this, RingHom.FiniteType.comp (HasRingHomProperty.appLE (P := @LocallyOfFiniteType) f₀
      ‹_› ⟨⊤, isAffineOpen_top _⟩ ⟨V, hV⟩ le_top)
      (.of_surjective _ (Scheme.ΓSpecIso _).symm.commRingCatIsoToRingEquiv.surjective),
    ⟨h₁.isoIsPullback _ _ (isPullback_SpecMap_of_isPushout _ _ _ _
      (CommRingCat.isPushout_tensorProduct E Γ(X₀, V) K))⟩⟩

/-- Let `X_E` be a scheme locally of finite type over a subfield `E ⊆ K` and `X = X_E ×_E K`. The preimage in `X` of an affine open `V` of `X_E` has the dimension of `V`: it is `Spec (Γ(V) ⊗_E K)`, and Appendix A.6.4 is `krullDimBaseChangeField_holds`. -/
theorem topologicalKrullDim_preimage_affineOpen [LocallyOfFiniteType f₀]
    (hq : IsPullback q f f₀ (specOfSubfield E)) (V : X₀.affineOpens) :
    topologicalKrullDim (q ⁻¹ᵁ V.1) = topologicalKrullDim V.1 := by
  obtain ⟨_, _, ⟨e⟩⟩ := exists_iso_preimage_affineOpen hq V
  rw [IsHomeomorph.topologicalKrullDim_eq _ e.hom.homeomorph.isHomeomorph,
    IsHomeomorph.topologicalKrullDim_eq _ V.2.isoSpec.hom.homeomorph.isHomeomorph]
  exact (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _).trans
    ((krullDimBaseChangeField_holds E K Γ(X₀, V.1)).trans
      (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _).symm)

/-- Let `X_E` be a scheme locally of finite type over a subfield `E ⊆ K` and `X = X_E ×_E K`. Then `dim X_E = dim X`: the preimages of the affine opens of `X_E` cover `X`, each of the dimension of its image by `topologicalKrullDim_preimage_affineOpen`. Appendix A.6.4 is `krullDimBaseChangeField_holds`. -/
theorem topologicalKrullDim_eq_of_isPullback [LocallyOfFiniteType f₀]
    (hq : IsPullback q f f₀ (specOfSubfield E)) :
    topologicalKrullDim X₀ = topologicalKrullDim X := by
  rw [topologicalKrullDim_eq_iSup_of_cover (U := fun V : X₀.affineOpens => (V.1 : Set X₀))
      (fun V => V.1.isOpen) fun x => ?_,
    topologicalKrullDim_eq_iSup_of_cover (U := fun V : X₀.affineOpens => (q ⁻¹ᵁ V.1 : Set X))
      (fun V => (q ⁻¹ᵁ V.1).isOpen) fun x => ?_]
  · exact iSup_congr fun V => (topologicalKrullDim_preimage_affineOpen hq V).symm
  · obtain ⟨V, hV⟩ := Opens.mem_iSup.1
      (show q x ∈ ⨆ V : X₀.affineOpens, V.1 by rw [iSup_affineOpens_eq_top]; trivial)
    exact ⟨V, hV⟩
  · exact Opens.mem_iSup.1 (by rw [iSup_affineOpens_eq_top]; trivial)

/-- **Fields of definition** (Proposition 23.1.3, models). Let `X` be a reduced separated scheme of finite type over a field `K`. Every scheme `X_E` of finite type over a subfield `E ⊆ K` with `X_E ×_E K ≅ X` over `K` is reduced and separated, and `dim X_E = dim X`. Appendix A.6.4 is `krullDimBaseChangeField_holds`, and Appendix A.6.2 is `fpqcDescentSeparated_holds`. -/
theorem isVariety_of_isPullback_specOfSubfield [IsVariety X f]
    [LocallyOfFiniteType f₀] [QuasiCompact f₀] (hq : IsPullback q f f₀ (specOfSubfield E)) :
    IsVariety X₀ f₀ ∧ topologicalKrullDim X₀ = topologicalKrullDim X := by
  obtain ⟨⟨hs, hfl⟩, -⟩ := specOfSubfield_faithfullyFlat E
  have : Flat q := MorphismProperty.of_isPullback hq.flip hfl
  have : Surjective q := MorphismProperty.of_isPullback hq.flip hs
  have : IsReduced X := IsVariety.reduced (f := f)
  have : ∀ x₀ : X₀, _root_.IsReduced (X₀.presheaf.stalk x₀) := fun x₀ => by
    obtain ⟨x, rfl⟩ := q.surjective x₀
    algebraize [(q.stalkMap x).hom]
    have : Module.FaithfullyFlat (X₀.presheaf.stalk (q x)) (X.presheaf.stalk x) :=
      @Module.FaithfullyFlat.of_flat_of_isLocalHom _ _ _ _ _ _ _ (Flat.stalkMap q x)
        (q.toLRSHom.prop x)
    exact isReduced_of_injective _ ‹RingHom.FaithfullyFlat _›.injective
  exact ⟨⟨isReduced_of_isReduced_stalk X₀, ‹_›, ‹_›, MorphismProperty.of_isPullback_of_descendsAlong
    hq.flip (specOfSubfield_faithfullyFlat E) (IsVariety.separated (f := f))⟩,
    topologicalKrullDim_eq_of_isPullback hq⟩

end Singularity
