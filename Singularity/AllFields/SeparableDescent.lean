/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.AllFields.BlowupBaseChange
import Singularity.AllFields.FieldOfDefinition
import Singularity.AllFields.ReducedBaseChange
import Singularity.AllFields.RegularStalkMap
import Singularity.AllFields.ResolutionOver
import Singularity.AllFields.SeparablyPlaced

/-!
# Separable descent of resolutions

Theorem 23.1.4 of Volume 10 of the handbook. A strong resolution over a subfield `K₀` over which `K` is separable gives a strong resolution over `K` by base change.

## Main results

* `isReduced_of_isPullback_specOfSubfield`: a separable base change of a reduced scheme locally of finite type is reduced.
* `isVariety_baseChange_of_separable`: Theorem 23.1.4(1), the base change `X` of `X₀` is reduced, separated and of finite type, `dim X = dim X₀` and `Sing X = q⁻¹(Sing X₀)`.
* `strongResolution_baseChange_of_separable`: Theorem 23.1.4(2), the base change of a strong resolution is a strong resolution.

## The proof

The proof follows the book. Appendix A.6.3 is proved for schemes locally of finite type, as `separableGeometricallyRegular_of_locallyOfFiniteType` in `Singularity/AllFields/RegularStalkMap.lean`. Appendix A.6.4 is proved, as `reducedBaseChangeSeparable_holds` for the reducedness and `krullDimBaseChangeField_holds` for the dimension, and A.6.5 is `blowupFlatBaseChange_holds`. Appendix A.6.3 gives Steps 1, 2, 4 and 5 of the book: the singular locus of a base change is the preimage of the singular locus, and the snc condition is preserved. Applied to `W₀`, the first claim shows that `W` is regular. The reducedness of `X` is A.6.4 on the affine cover `q⁻¹(V) = Spec (Γ(V) ⊗_{K₀} K)` of `X`.

## The choices

A scheme of finite type over a field is a morphism that is locally of finite type and quasi-compact. A base change `X = X₀ ×_{K₀} K` is a pullback square (`IsPullback`) along `specOfSubfield K₀`, so the statement does not depend on the choice of the fibre product. The ideal `J₀ 𝒪_X` of Theorem 23.1.4 is the inverse image `J₀.comap q` of Mathlib, the ideal of the closed subscheme `q⁻¹(V(J₀))`, and the blowup `W₀ ×_{K₀} K ⟶ X` is the base change `W₀ ×_{X₀} X ⟶ X` of `π₀` along `q`. That `K / K₀` is separable is `IsSeparablyPlaced p K₀`, which is `Algebra.IsTranscendentalSeparable K₀ K` by `isSeparablyPlaced_iff_isTranscendentalSeparable`.
-/

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace

universe u

namespace Singularity

variable {K : Type u} [Field K] {X X₀ : Scheme.{u}} {f : X ⟶ Spec (.of K)} {q : X ⟶ X₀}

/-- Let `E ⊆ K` be fields with `K / E` separable, let `X_E` be a reduced scheme locally of finite type over `E` and let `X = X_E ×_E K`. Then `X` is reduced: it is covered by the preimages `Spec (Γ(V) ⊗_E K)` of the affine opens `V` of `X_E`, and Appendix A.6.4 is `reducedBaseChangeSeparable_holds`. -/
theorem isReduced_of_isPullback_specOfSubfield
    {E : Subfield K} {f₀ : X₀ ⟶ Spec (.of E)} [Algebra.IsTranscendentalSeparable E K]
    [IsReduced X₀] [LocallyOfFiniteType f₀]
    (hq : IsPullback q f f₀ (specOfSubfield E)) : IsReduced X := by
  have (V : X₀.affineOpens) : IsReduced (q ⁻¹ᵁ V.1) := by
    obtain ⟨_, -, ⟨e⟩⟩ := exists_iso_preimage_affineOpen hq V
    have := reducedBaseChangeSeparable_holds E K Γ(X₀, V.1)
    exact isReduced_of_isOpenImmersion e.hom
  exact @IsReduced.of_openCover X (X.openCoverOfIsOpenCover (fun V : X₀.affineOpens => q ⁻¹ᵁ V.1)
    (IsOpenCover.comap (v := fun V : X₀.affineOpens => V.1) (iSup_affineOpens_eq_top X₀)
      q.base.hom)) this

variable {p : ℕ} [Fact p.Prime] [CharP K p] {K₀ : Subfield K} {f₀ : X₀ ⟶ Spec (.of K₀)}

/-- **Separable descent of resolutions** (Theorem 23.1.4(1)). Let `K₀ ⊆ K` be fields of characteristic `p` with `K / K₀` separable, let `X₀` be a reduced separated scheme of finite type over `K₀`, let `X = X₀ ×_{K₀} K` and let `q : X ⟶ X₀` be the projection. Then `X` is reduced, separated and of finite type over `K`, `dim X = dim X₀`, and `Sing X = q⁻¹(Sing X₀)`. Appendix A.6.3 is `separableGeometricallyRegular_of_locallyOfFiniteType`, and Appendix A.6.4 is `reducedBaseChangeSeparable_holds` and `krullDimBaseChangeField_holds`. -/
theorem isVariety_baseChange_of_separable (hK₀ : IsSeparablyPlaced p K₀) [IsVariety X₀ f₀]
    (hq : IsPullback q f f₀ (specOfSubfield K₀)) :
    IsVariety X f ∧ topologicalKrullDim X = topologicalKrullDim X₀ ∧
      (regularLocus X)ᶜ = q.base ⁻¹' (regularLocus X₀)ᶜ := by
  have := (isSeparablyPlaced_iff_isTranscendentalSeparable K₀).1 hK₀
  have : IsReduced X₀ := IsVariety.reduced (f := f₀)
  have : LocallyOfFiniteType f₀ := IsVariety.finiteType (f := f₀)
  refine ⟨⟨isReduced_of_isPullback_specOfSubfield hq, MorphismProperty.of_isPullback hq ‹_›,
    MorphismProperty.of_isPullback hq (IsVariety.quasiCompact (f := f₀)),
    MorphismProperty.of_isPullback hq (IsVariety.separated (f := f₀))⟩,
    (topologicalKrullDim_eq_of_isPullback hq).symm,
    (separableGeometricallyRegular_of_locallyOfFiniteType hq).1⟩

/-- **Separable descent of resolutions** (Theorem 23.1.4(2)). Let `K₀ ⊆ K` be fields of characteristic `p` with `K / K₀` separable, let `X₀` be a reduced separated scheme of finite type over `K₀`, let `X = X₀ ×_{K₀} K` and let `q : X ⟶ X₀` be the projection. If `J₀` is a strong resolution of `X₀` with blowup `π₀ : W₀ ⟶ X₀`, then `J = J₀ 𝒪_X` is a strong resolution of `X`, with blowup the base change `W₀ ×_{X₀} X ⟶ X` of `π₀`. The field `K₀` need not be finitely generated, and `K / K₀` need not be algebraic. Appendix A.6.3 is `separableGeometricallyRegular_of_locallyOfFiniteType`, and Appendix A.6.5 is `blowupFlatBaseChange_holds`. -/
theorem strongResolution_baseChange_of_separable (hK₀ : IsSeparablyPlaced p K₀) [IsVariety X₀ f₀]
    (hq : IsPullback q f f₀ (specOfSubfield K₀)) {W₀ W : Scheme.{u}} {π₀ : W₀ ⟶ X₀}
    {J₀ : X₀.IdealSheafData} (hJ₀ : IsStrongResolution π₀ J₀) {π : W ⟶ X} {q' : W ⟶ W₀}
    (hq' : IsPullback q' π π₀ q) : IsStrongResolution π (J₀.comap q) := by
  have := (isSeparablyPlaced_iff_isTranscendentalSeparable K₀).1 hK₀
  have : LocallyOfFiniteType f₀ := IsVariety.finiteType (f := f₀)
  have : LocallyOfFiniteType f := MorphismProperty.of_isPullback hq this
  have := LocallyOfFiniteType.isLocallyNoetherian f₀
  have := hJ₀.isBlowup.locallyNoetherian
  have : IsProper π₀ := hJ₀.proper
  have hX := separableGeometricallyRegular_of_locallyOfFiniteType hq
  have hW := separableGeometricallyRegular_of_locallyOfFiniteType (f₀ := π₀ ≫ f₀) (f := π ≫ f)
    (hq'.paste_vert hq)
  obtain ⟨E₀, hE₀, hsnc⟩ := hJ₀.snc
  refine ⟨blowupFlatBaseChange_holds X₀ X W₀ W q π₀ π q' J₀ ‹_›
    (LocallyOfFiniteType.isLocallyNoetherian f)
    (MorphismProperty.of_isPullback hq.flip (specOfSubfield_faithfullyFlat K₀).1.2) hJ₀.isBlowup
    hq', ?_, ?_, MorphismProperty.of_isPullback hq' hJ₀.proper, E₀.comap q', ?_, hW.2 E₀ hsnc⟩
  · simpa [hX.1] using Set.preimage_mono (f := q.base) hJ₀.support_subset
  · have h := hW.1
    rw [(regularLocus_eq_univ_iff W₀).2 hJ₀.regular, Set.compl_univ, Set.preimage_empty,
      Set.compl_empty_iff] at h
    exact (regularLocus_eq_univ_iff W).1 h
  · ext w
    simp only [Scheme.IdealSheafData.support_comap, Closeds.coe_preimage, Set.mem_preimage, hE₀]
    rw [← Scheme.Hom.comp_apply, hq'.w, Scheme.Hom.comp_apply]

end Singularity
