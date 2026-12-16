/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.FieldTheory.TranscendentalSeparable
import Singularity.Statements.Blowup

/-!
# Base change along a field extension

Section 23.1 of Volume 10 of the handbook passes from a field `K` to a subfield `E` by base change along `Spec K ⟶ Spec E`. This file defines this morphism, proves Appendix A.6.2 of the handbook on fpqc descent for separated, quasi-compact and proper morphisms, and states the other results of Appendix A.6 on limits, field extensions and blowups that the proofs of Proposition 23.1.3 and Theorem 23.1.4 cite.

## Main definitions

* `specOfSubfield E`: the morphism `Spec K ⟶ Spec E` of the inclusion of a subfield `E` of `K`.
* `SchemeOverFilteredUnion`: Appendix A.6.1 for fields, a scheme of finite type over `K` is defined over a subfield finitely generated over a given subfield `k`.
* `FpqcDescentSeparated`: Appendix A.6.2 for separated morphisms, separatedness descends along faithfully flat quasi-compact morphisms. It holds, `fpqcDescentSeparated_holds`.
* `SeparableGeometricallyRegular`: the consequence for schemes in Appendix A.6.3, a base change along a separable field extension preserves the singular locus and the snc condition, for schemes locally of finite type. It holds, `separableGeometricallyRegular_holds` in `Singularity/AllFields/RegularStalkMap.lean`.
* `ReducedBaseChangeSeparable`: the first claim of Appendix A.6.4, `A ⊗_E K` is reduced for a reduced `E`-algebra `A` and a separable extension `K / E`. It holds, `reducedBaseChangeSeparable_holds` in `Singularity/AllFields/ReducedBaseChange.lean`.
* `KrullDimBaseChangeField`: the second claim of Appendix A.6.4, `dim (A ⊗_E K) = dim A` for a finitely generated algebra `A` over a field `E ⊆ K`. It holds, `krullDimBaseChangeField_holds` in `Singularity/AllFields/KrullDimBaseChange.lean`.
* `BlowupFlatBaseChange`: Appendix A.6.5, blowing up commutes with flat base change. It holds, `blowupFlatBaseChange_holds` in `Singularity/AllFields/BlowupBaseChange.lean`.

## Main results

* `spec_algebraMap_faithfullyFlat`, `specOfSubfield_faithfullyFlat`: `Spec K ⟶ Spec E` is surjective, flat and quasi-compact for a field extension `K / E`.
* `isSeparated_descendsAlong`, `quasiCompact_descendsAlong`, `isProper_descendsAlong`: Appendix A.6.2, separated, quasi-compact and proper morphisms descend along faithfully flat quasi-compact morphisms. Mathlib gives finite type and smooth morphisms.
* `fpqcDescentSeparated_holds`: `FpqcDescentSeparated` holds.
* `smooth_isProper_of_isPullback`: Step 1 of the proof of Proposition 23.3.5, a scheme `Y` over a field `k` whose base change to an extension `Ω` is a base change of a smooth proper scheme over another field `K` is smooth and proper over `k`.

## Why these are cited

Mathlib descends universally closed, finite type and smooth morphisms along faithfully flat quasi-compact morphisms, and descends the diagonal of a property that descends. A morphism is separated if and only if its diagonal is universally closed, which gives Appendix A.6.2 for separated and proper morphisms. Mathlib has neither the limit theorem for schemes of finite presentation, nor the regularity of separable field extensions, nor blowups. The statements are the ones of Appendix A.6, as definitions of propositions. The regularity of a separable base change is proved from formally smooth flat local homomorphisms in `Singularity/Algebra/SeparableRegular.lean` and `Singularity/AllFields/RegularStalkMap.lean`, the dimension of a base change from Noether normalization in `Singularity/AllFields/KrullDimBaseChange.lean`, its reducedness from separating transcendence bases and unramified algebras in `Singularity/AllFields/ReducedBaseChange.lean`, and Appendix A.6.5 from Theorem 6.1.3(3) in `Singularity/AllFields/BlowupBaseChange.lean`.

A field extension `K / K₀` is separable in the sense of Appendix A.6.3 and [Stacks, Tag 030O] if it is `Algebra.IsTranscendentalSeparable K₀ K`: every finitely generated subextension is separably generated. A blowup is `IsBlowup`, the universal property of [Stacks, Tag 0806] among locally Noetherian schemes, so Appendix A.6.5 is stated for locally Noetherian schemes, where every quasi-coherent ideal is of finite type.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory Limits TensorProduct

universe u

namespace Singularity

/-- The morphism `Spec K ⟶ Spec E` of the inclusion of a subfield `E` of `K`. -/
noncomputable def specOfSubfield {K : Type u} [Field K] (E : Subfield K) :
    Spec (.of K) ⟶ Spec (.of E) :=
  Spec.map (CommRingCat.ofHom (algebraMap E K))

/-- The morphism `Spec K ⟶ Spec E` of a field extension `K / E` is surjective, flat and quasi-compact: `K` is a faithfully flat `E`-module. -/
theorem spec_algebraMap_faithfullyFlat (E K : Type u) [Field E] [Field K] [Algebra E K] :
    (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme.{u})
      (Spec.map (CommRingCat.ofHom (algebraMap E K))) := by
  have h := (flat_and_surjective_SpecMap_iff (CommRingCat.ofHom (algebraMap E K))).2
    (RingHom.faithfullyFlat_algebraMap_iff.2 inferInstance)
  exact ⟨⟨h.2, h.1⟩, inferInstanceAs (QuasiCompact (Spec.map _))⟩

/-- The morphism `Spec K ⟶ Spec E` is surjective, flat and quasi-compact: `K` is a faithfully flat `E`-module. -/
theorem specOfSubfield_faithfullyFlat {K : Type u} [Field K] (E : Subfield K) :
    (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme.{u}) (specOfSubfield E) :=
  spec_algebraMap_faithfullyFlat E K

/-- **Schemes over a filtered union of rings** (Appendix A.6.1, [Stacks, Tag 01ZM], [EGA4, 8.8.2 and 8.10.5]), for fields, a cited result. Let `k ⊆ K` be fields. A scheme `X` of finite type over `K` is defined over a subfield of `K` that is finitely generated over `k`: there are a finite set `S ⊆ K` and a scheme `X₁` of finite type over the subfield `k(S)` of `K` generated by `k` and `S`, with `X₁ ×_{k(S)} K ≅ X` over `K`. This is a definition of a proposition. -/
def SchemeOverFilteredUnion : Prop :=
  ∀ (K : Type u) [Field K] (k : Subfield K) (X : Scheme.{u}) (f : X ⟶ Spec (.of K)),
    LocallyOfFiniteType f → QuasiCompact f →
      ∃ (S : Finset K) (X₁ : Scheme.{u})
        (f₁ : X₁ ⟶ Spec (.of (Subfield.closure ((k : Set K) ∪ S)))) (q : X ⟶ X₁),
        LocallyOfFiniteType f₁ ∧ QuasiCompact f₁ ∧ IsPullback q f f₁ (specOfSubfield _)

/-- **Properties local for the fpqc topology** (Appendix A.6.2, [Stacks, Tag 02KU]), for separated morphisms. Let `S' ⟶ S` be faithfully flat and quasi-compact and `X ⟶ S` a morphism. If `X ×_S S' ⟶ S'` is separated, then so is `X ⟶ S`. Appendix A.6.2 also states this for finite type, smooth and proper morphisms; Section 23.1 uses it for separated morphisms. This is a definition of a proposition, proved in `fpqcDescentSeparated_holds`. -/
def FpqcDescentSeparated : Prop :=
  MorphismProperty.DescendsAlong (@IsSeparated : MorphismProperty Scheme.{u})
    (@Surjective ⊓ @Flat ⊓ @QuasiCompact)

/-- A morphism is separated if and only if its diagonal is universally closed: the diagonal is an immersion, and an immersion with closed image is a closed immersion. -/
theorem isSeparated_eq_diagonal_universallyClosed :
    @IsSeparated = MorphismProperty.diagonal @UniversallyClosed := by
  rw [IsSeparated.isSeparated_eq_diagonal_isClosedImmersion]
  ext X Y f
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have : IsClosedImmersion (pullback.diagonal f) := h
    exact inferInstanceAs (UniversallyClosed (pullback.diagonal f))
  · have : UniversallyClosed (pullback.diagonal f) := h
    exact IsClosedImmersion.of_isPreimmersion _ (pullback.diagonal f).isClosedMap.isClosed_range

/-- If `f ≫ g` is quasi-compact and `f` is surjective, then `g` is quasi-compact: the preimage under `g` of an open set is the image under `f` of its preimage under `f ≫ g`. -/
theorem quasiCompact_of_comp_surjective {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    [Surjective f] [QuasiCompact (f ≫ g)] : QuasiCompact g where
  isCompact_preimage U hU hc := by
    have h := (QuasiCompact.isCompact_preimage (f := f ≫ g) U hU hc).image f.continuous
    convert h using 1
    rw [← Set.image_preimage_eq (g ⁻¹' U) f.surjective]
    rfl

/-- Quasi-compactness descends along faithfully flat quasi-compact morphisms (Appendix A.6.2). -/
instance quasiCompact_descendsAlong :
    MorphismProperty.DescendsAlong (@QuasiCompact : MorphismProperty Scheme.{u})
      (@Surjective ⊓ @Flat ⊓ @QuasiCompact) where
  of_isPullback {_ _ _ _ fst snd f g} h hf hfst := by
    have : Surjective snd := MorphismProperty.of_isPullback (P := @Surjective) h hf.1.1
    have : QuasiCompact f := hf.2
    have : QuasiCompact fst := hfst
    have : QuasiCompact (snd ≫ g) := by rw [← h.w]; infer_instance
    exact quasiCompact_of_comp_surjective snd g

/-- Separatedness descends along faithfully flat quasi-compact morphisms (Appendix A.6.2, [Stacks, Tag 02KU]): the diagonal is universally closed after base change, and universal closedness descends. -/
instance isSeparated_descendsAlong :
    MorphismProperty.DescendsAlong (@IsSeparated : MorphismProperty Scheme.{u})
      (@Surjective ⊓ @Flat ⊓ @QuasiCompact) := by
  have := universallyClosed_respectsIso
  have : MorphismProperty.IsStableUnderBaseChange
      (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme.{u}) :=
    ⟨fun sq hg => ⟨⟨MorphismProperty.of_isPullback sq hg.1.1,
      MorphismProperty.of_isPullback sq hg.1.2⟩, MorphismProperty.of_isPullback sq hg.2⟩⟩
  rw [isSeparated_eq_diagonal_universallyClosed]
  exact MorphismProperty.instDescendsAlongDiagonalOfRespectsIsoOfIsStableUnderBaseChange _ _

/-- Appendix A.6.2 for separated morphisms holds. -/
theorem fpqcDescentSeparated_holds : FpqcDescentSeparated.{u} :=
  isSeparated_descendsAlong

/-- Properness descends along faithfully flat quasi-compact morphisms (Appendix A.6.2, [Stacks, Tag 02L1]): proper is separated, universally closed and locally of finite type, and each of the three descends. -/
instance isProper_descendsAlong :
    MorphismProperty.DescendsAlong (@IsProper : MorphismProperty Scheme.{u})
      (@Surjective ⊓ @Flat ⊓ @QuasiCompact) where
  of_isPullback h hf hfst := by
    have : IsProper _ := hfst
    have : IsSeparated _ := MorphismProperty.of_isPullback_of_descendsAlong h hf
      (inferInstanceAs (IsSeparated _))
    have : UniversallyClosed _ := MorphismProperty.of_isPullback_of_descendsAlong h hf
      (inferInstanceAs (UniversallyClosed _))
    have : LocallyOfFiniteType _ := MorphismProperty.of_isPullback_of_descendsAlong h hf
      (inferInstanceAs (LocallyOfFiniteType _))
    exact ⟨⟩

/-- Two schemes with a common base change. Let `Z` be the base change of `f : X ⟶ S` along `c : S' ⟶ S` and of `g : Y ⟶ T` along `d : S' ⟶ T`. If `P` is stable under base change and descends along `d`, then `P f` implies `P g`. -/
theorem of_commonBaseChange {P Q : MorphismProperty Scheme.{u}}
    [P.IsStableUnderBaseChange] [P.DescendsAlong Q] {X Y Z S S' T : Scheme.{u}}
    {f : X ⟶ S} {g : Y ⟶ T} {c : S' ⟶ S} {d : S' ⟶ T} {fZ : Z ⟶ S'} {qX : Z ⟶ X}
    {qY : Z ⟶ Y} (hX : IsPullback fZ qX c f) (hY : IsPullback fZ qY d g) (hd : Q d)
    (hf : P f) : P g :=
  P.of_isPullback_of_descendsAlong hY hd (P.of_isPullback hX.flip hf)

/-- **Step 1 of the proof of Proposition 23.3.5**, the model over `k̄₀`. Let `k → Ω` and `K → Ω` be field extensions, `X` a scheme over `K` and `Y` a scheme over `k` with `Y ×_k Ω ≅ X ×_K Ω` over `Ω`: both are the scheme `Z` over `Ω`. If `X` is smooth and proper over `K`, then `Y` is smooth and proper over `k`, hence of finite type. The morphism `Spec Ω ⟶ Spec k` is faithfully flat and quasi-compact, and smoothness and properness are fpqc local on the base (Appendix A.6.2). -/
theorem smooth_isProper_of_isPullback {k K Ω : Type u} [Field k] [Field K] [Field Ω]
    [Algebra k Ω] [Algebra K Ω] {X Y Z : Scheme.{u}} {f : X ⟶ Spec (.of K)}
    {g : Y ⟶ Spec (.of k)} {fZ : Z ⟶ Spec (.of Ω)} {qX : Z ⟶ X} {qY : Z ⟶ Y}
    (hX : IsPullback fZ qX (Spec.map (CommRingCat.ofHom (algebraMap K Ω))) f)
    (hY : IsPullback fZ qY (Spec.map (CommRingCat.ofHom (algebraMap k Ω))) g)
    [Smooth f] [IsProper f] : Smooth g ∧ IsProper g :=
  ⟨of_commonBaseChange hX hY (spec_algebraMap_faithfullyFlat k Ω) ‹_›,
    of_commonBaseChange hX hY (spec_algebraMap_faithfullyFlat k Ω) ‹_›⟩

/-- **Dimension under field extension** (Appendix A.6.4, second claim, [Stacks, Tag 00P3]), proved as `krullDimBaseChangeField_holds`. Let `E ⊆ K` be fields. If `A` is a finitely generated `E`-algebra, then `dim (A ⊗_E K) = dim A`. This is a definition of a proposition. -/
def KrullDimBaseChangeField : Prop :=
  ∀ (E K A : Type u) [Field E] [Field K] [Algebra E K] [CommRing A] [Algebra E A]
    [Algebra.FiniteType E A], ringKrullDim (A ⊗[E] K) = ringKrullDim A

/-- **Separable extensions are geometrically regular** (Appendix A.6.3, [Stacks, Tags 0322, 07BZ, 07EQ, 0381 and 0382], with Appendix A.1.9), the consequence for schemes, proved as `separableGeometricallyRegular_holds`. Let `K₀ ⊆ K` be fields with `K / K₀` separable, let `X₀` be a scheme locally of finite type over `K₀`, let `X = X₀ ×_{K₀} K` and let `q : X ⟶ X₀` be the projection. Then `q` preserves the singular locus, `Sing X = q⁻¹(Sing X₀)`, and the snc condition: the inverse image `D 𝒪_X` of a divisor `D` with simple normal crossings on `X₀` is a divisor with simple normal crossings on `X`. Appendix A.6.3 also states that `q` is flat with regular fibres, which Mathlib gives or Section 23.1 does not use. The handbook states it for locally Noetherian `X₀`. Section 23.1 uses it for schemes of finite type, and the proof reduces it to the local rings of finitely generated `K₀`-algebras. This is a definition of a proposition. -/
def SeparableGeometricallyRegular : Prop :=
  ∀ (K : Type u) [Field K] (K₀ : Subfield K) [Algebra.IsTranscendentalSeparable K₀ K]
    (X₀ X : Scheme.{u}) (f₀ : X₀ ⟶ Spec (.of K₀)) (f : X ⟶ Spec (.of K)) (q : X ⟶ X₀),
    LocallyOfFiniteType f₀ → IsPullback q f f₀ (specOfSubfield K₀) →
      (regularLocus X)ᶜ = q.base ⁻¹' (regularLocus X₀)ᶜ ∧
      ∀ D : X₀.IdealSheafData, IsSncDivisor D → IsSncDivisor (D.comap q)

/-- **Reducedness under field extension** (Appendix A.6.4, first claim, [Stacks, Tag 030U]), proved as `reducedBaseChangeSeparable_holds`. Let `E ⊆ K` be fields with `K / E` separable. If `A` is a reduced `E`-algebra, then `A ⊗_E K` is reduced. This is a definition of a proposition. -/
def ReducedBaseChangeSeparable : Prop :=
  ∀ (E K A : Type u) [Field E] [Field K] [Algebra E K] [Algebra.IsTranscendentalSeparable E K]
    [CommRing A] [Algebra E A] [_root_.IsReduced A], _root_.IsReduced (A ⊗[E] K)

/-- **Blowups and flat base change** (Appendix A.6.5, [Stacks, Tag 0805]), proved as `blowupFlatBaseChange_holds`. Let `X` and `X'` be locally Noetherian schemes, `J` an ideal sheaf on `X` and `g : X' ⟶ X` a flat morphism. If `π : W ⟶ X` is the blowup of `X` along `J`, then its base change `W ×_X X' ⟶ X'` is the blowup of `X'` along the inverse image `J 𝒪_{X'}`. This is a definition of a proposition. -/
def BlowupFlatBaseChange : Prop :=
  ∀ (X X' W W' : Scheme.{u}) (g : X' ⟶ X) (π : W ⟶ X) (π' : W' ⟶ X') (g' : W' ⟶ W)
    (J : X.IdealSheafData), IsLocallyNoetherian X → IsLocallyNoetherian X' → Flat g →
      IsBlowup π J → IsPullback g' π' π g → IsBlowup π' (J.comap g)

end Singularity
