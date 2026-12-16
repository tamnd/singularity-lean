/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Control.ValueTransfer
import Singularity.Frames.ConductorSupport
import Singularity.Scheme.Dimension
import Singularity.Scheme.NormalizedBlowupExists
import Singularity.Scheme.NormalizedBlowupGeneric
import Singularity.Scheme.NormalizedBlowupIso
import Singularity.Scheme.Reduction

/-!
# The normalization and the first normalized blowup

This file builds the first two maps of the proof of Theorem 12.3.1 of Volume 10 for an integral variety `X` over a field `k`, with a boundary `B` whose support contains the singular locus and has empty interior. The maps are the normalization `ν : X̃ ⟶ X` and the normalized blowup `p : X₁ ⟶ X̃` along `π = B 𝒪_X̃`.

The normalization exists by the theorem of E. Noether (`exists_isNormalization_of_locallyOfFiniteType`). The normalized blowup exists by Theorem 6.2.4 (`exists_isNormalizedBlowup`). Both maps are isomorphisms off the boundary. So their sources are again integral normal varieties of dimension at most that of `X`, regular off the inverse image of the boundary. The inverse image of `π` on `X₁` is invertible, since a normalized blowup maps generic points to generic points. These are the hypotheses on `X₁` of Proposition 12.1.4 (`TrivialFramesHaveGlobalR.exists_isBlowup_toric`) and of Steps 2 to 4 of the proof of Theorem 12.3.1 (`exists_regular_model`).

## Main results

* `Singularity.IsNormalization.isIntegral`: the normalization of an integral scheme is integral.
* `Singularity.IsNormalization.surjective`: a normalization is surjective.
* `Singularity.compl_support_comap_subset_regularLocus_of_isIso`: a map that is an isomorphism off `V(I)` keeps regularity off `V(D) ⊇ V(I)`.
* `Singularity.IsNormalizedBlowup.normalVariety`: a normalized blowup of an integral normal variety along a nowhere dense centre is an integral normal variety of no larger dimension.
* `Singularity.exists_normalization_model`: the normalization of an integral variety with a boundary.
* `Singularity.exists_normalizedBlowup_model`: the normalized blowup along the boundary, with an invertible inverse image of the boundary.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory Topology

universe u

namespace Singularity

variable {X Y : Scheme.{u}}

/-- The source of a normalization `ν : Y ⟶ X` of an integral scheme is integral. It is reduced, since its local rings are domains. The map `ν` is an isomorphism over a dense open set `U` whose inverse image is dense. That inverse image is irreducible, as it is isomorphic to `U`, so `Y` is irreducible. -/
theorem IsNormalization.isIntegral [IsIntegral X] {ν : Y ⟶ X} (hν : IsNormalization ν) :
    IsIntegral Y := by
  have := hν.isReduced
  obtain ⟨U, hU, hd, _⟩ := hν.birational
  obtain ⟨x, hx⟩ := hU.nonempty
  have : Nonempty U := ⟨⟨x, hx⟩⟩
  have : Nonempty (ν ⁻¹ᵁ U).toScheme := ⟨inv (ν ∣_ U) ⟨x, hx⟩⟩
  have : IsIntegral (ν ⁻¹ᵁ U).toScheme := isIntegral_of_isOpenImmersion ((ν ∣_ U) ≫ U.ι)
  have hirr : IsIrreducible (ν ⁻¹ᵁ U : Set Y) := by
    have h' := (IrreducibleSpace.isIrreducible_univ (ν ⁻¹ᵁ U).toScheme).image
      (ν ⁻¹ᵁ U).ι (ν ⁻¹ᵁ U).ι.continuous.continuousOn
    rwa [Set.image_univ, Scheme.Opens.range_ι] at h'
  have : IrreducibleSpace Y := by
    rw [irreducibleSpace_def]
    have h' := hirr.closure
    rwa [hd.closure_eq] at h'
  exact isIntegral_of_irreducibleSpace_of_isReduced Y

/-- A normalization `ν : Y ⟶ X` is surjective. Its image is closed, since `ν` is finite, and it contains a dense open set, over which `ν` is an isomorphism. -/
theorem IsNormalization.surjective {ν : Y ⟶ X} (hν : IsNormalization ν) :
    Function.Surjective ν.base := by
  have := hν.isFinite
  obtain ⟨U, hU, -, _⟩ := hν.birational
  have hsub : (U : Set X) ⊆ Set.range ν.base := fun x hx => by
    obtain ⟨w, hw⟩ := (ν ∣_ U).surjective ⟨x, hx⟩
    exact ⟨w.1, by rw [← morphismRestrict_base_coe, hw]⟩
  intro x
  exact closure_minimal hsub ν.isClosedMap.isClosed_range (hU.closure_eq ▸ Set.mem_univ x)

/-- Let `f : Y ⟶ X` be an isomorphism over the complement of the support of `I`, and let `X` be regular off the support of an ideal sheaf `D` with `V(I) ⊆ V(D)`. Then `Y` is regular off the support of `D 𝒪_Y`. -/
theorem compl_support_comap_subset_regularLocus_of_isIso {f : Y ⟶ X} {I D : X.IdealSheafData}
    [IsIso (f ∣_ supportCompl I)] (hID : (I.support : Set X) ⊆ D.support)
    (hD : (D.support : Set X)ᶜ ⊆ regularLocus X) :
    ((D.comap f).support : Set Y)ᶜ ⊆ regularLocus Y := fun y hy => by
  have hy' : f y ∉ D.support := fun h => hy ((mem_support_comap f D y).2 h)
  exact Reduction.mem_regularLocus_of_isIso_restrict f (supportCompl I) y
    (show f y ∉ (I.support : Set X) from fun h => hy' (hID h)) (hD hy')

/-- Let `Y` be an integral variety over `k` with integrally closed local rings, regular off the support of `D`, and let `g : Y₁ ⟶ Y` be the normalized blowup along an ideal sheaf `I` whose support is nowhere dense and lies in that of `D`. Then `Y₁` is an integral variety over `k` with integrally closed local rings, of dimension at most that of `Y`, and regular off the support of `D 𝒪_{Y₁}`. The map `g` is proper, and it is an isomorphism off the support of `I` (`IsNormalizedBlowup.isIso_restrict_supportCompl`). -/
theorem IsNormalizedBlowup.normalVariety {k : Type u} [Field k] (f : Y ⟶ Spec (.of k))
    [IsVariety Y f] [IsIntegral Y] (hY : ∀ y : Y, IsIntegrallyClosed (Y.presheaf.stalk y))
    {I D : Y.IdealSheafData} (hI : IsNowhereDense (I.support : Set Y))
    (hID : (I.support : Set Y) ⊆ D.support) (hD : (D.support : Set Y)ᶜ ⊆ regularLocus Y)
    {Y₁ : Scheme.{u}} {g : Y₁ ⟶ Y} (hg : IsNormalizedBlowup g I) :
    IsIntegral Y₁ ∧ IsVariety Y₁ (g ≫ f) ∧ (∀ y : Y₁, IsIntegrallyClosed (Y₁.presheaf.stalk y)) ∧
      topologicalKrullDim Y₁ ≤ topologicalKrullDim Y ∧
      ((D.comap g).support : Set Y₁)ᶜ ⊆ regularLocus Y₁ := by
  have := Reduction.isNoetherian_of_isVariety f
  have := IsVariety.finiteType (f := f)
  have := hg.isProper
  have := hg.isIntegral hY hI
  have := hg.isIso_restrict_supportCompl hY
  have hne : (supportCompl I : Set Y).Nonempty :=
    (interior_eq_empty_iff_dense_compl.1 (I.support.isClosed.isNowhereDense_iff.1 hI)).nonempty
  exact ⟨inferInstance, Reduction.isVariety_comp f g, fun y => (hg.isNormal y).2,
    topologicalKrullDim_le_of_isIso_restrict (g ≫ f) g (supportCompl I) hne,
    compl_support_comap_subset_regularLocus_of_isIso hID hD⟩

/-- The normalization of an integral variety with a boundary, the first map of the proof of Theorem 12.3.1. Let `X` be an integral variety over `k` and `B` an ideal sheaf on `X` whose support contains the singular locus and has empty interior. Then there is a normalization `ν : X̃ ⟶ X` such that `ν` is surjective, `X̃` is an integral variety over `k` of dimension at most that of `X`, and `X̃` is regular off the support of `π = B 𝒪_X̃`, which is nowhere dense. The map `ν` is an isomorphism off the support of `B` (`isIso_restrict_supportCompl_of_isNormalization`). -/
theorem exists_normalization_model {k : Type u} [Field k] (f : X ⟶ Spec (.of k)) [IsVariety X f]
    [IsIntegral X] {B : X.IdealSheafData} (hB : (regularLocus X)ᶜ ⊆ B.support)
    (hint : interior (B.support : Set X) = ∅) :
    ∃ (X' : Scheme.{u}) (ν : X' ⟶ X), IsNormalization ν ∧ Function.Surjective ν.base ∧
      IsIntegral X' ∧ IsVariety X' (ν ≫ f) ∧ topologicalKrullDim X' ≤ topologicalKrullDim X ∧
      ((B.comap ν).support : Set X')ᶜ ⊆ regularLocus X' ∧
      IsNowhereDense ((B.comap ν).support : Set X') := by
  have := IsVariety.finiteType (f := f)
  have := IsVariety.separated (f := f)
  have := Reduction.isNoetherian_of_isVariety f
  have := quasiSeparatedSpace_of_quasiSeparated f
  obtain ⟨X', ν, hν⟩ := exists_isNormalization_of_locallyOfFiniteType f
  have := hν.isFinite
  have := hν.isIntegral
  have := OneBlowup.isIso_restrict_supportCompl_of_isNormalization hν hB
  obtain ⟨x, hx⟩ := (interior_eq_empty_iff_dense_compl.1 hint).nonempty
  obtain ⟨z, -⟩ := (ν ∣_ supportCompl B).surjective ⟨x, hx⟩
  refine ⟨X', ν, hν, hν.surjective, inferInstance, Reduction.isVariety_comp f ν,
    topologicalKrullDim_le_of_isIso_restrict (ν ≫ f) ν (supportCompl B) ⟨x, hx⟩,
    compl_support_comap_subset_regularLocus_of_isIso subset_rfl (Set.compl_subset_comm.1 hB), ?_⟩
  rw [(B.comap ν).support.isClosed.isNowhereDense_iff, interior_eq_empty_iff_dense_compl]
  exact IsOpen.dense (B.comap ν).support.isClosed.isOpen_compl
    ⟨z.1, fun h => z.2 ((mem_support_comap ν B z.1).1 h)⟩

/-- The normalized blowup along the boundary, the second map of the proof of Theorem 12.3.1. Let `Y` be an integral variety over `k` with integrally closed local rings, and `D` an ideal sheaf on `Y` whose support is nowhere dense and off which `Y` is regular. Then there is a normalized blowup `g : Y₁ ⟶ Y` along `D` such that `D 𝒪_{Y₁}` is invertible, and `Y₁` is an integral variety over `k` with integrally closed local rings, of dimension at most that of `Y`, and regular off the support of `D 𝒪_{Y₁}`. Theorem 6.2.4 (`exists_isNormalizedBlowup`) gives `g`. -/
theorem exists_normalizedBlowup_model {k : Type u} [Field k] (f : Y ⟶ Spec (.of k))
    [IsVariety Y f] [IsIntegral Y] (hY : ∀ y : Y, IsIntegrallyClosed (Y.presheaf.stalk y))
    {D : Y.IdealSheafData} (hDn : IsNowhereDense (D.support : Set Y))
    (hD : (D.support : Set Y)ᶜ ⊆ regularLocus Y) :
    ∃ (Y₁ : Scheme.{u}) (g : Y₁ ⟶ Y), IsNormalizedBlowup g D ∧
      (∀ y : Y₁, ∃ a ∈ nonZeroDivisors (Y₁.presheaf.stalk y),
        stalkIdeal (D.comap g) y = Ideal.span {a}) ∧
      IsIntegral Y₁ ∧ IsVariety Y₁ (g ≫ f) ∧ (∀ y : Y₁, IsIntegrallyClosed (Y₁.presheaf.stalk y)) ∧
      topologicalKrullDim Y₁ ≤ topologicalKrullDim Y ∧
      ((D.comap g).support : Set Y₁)ᶜ ⊆ regularLocus Y₁ := by
  have := Reduction.isNoetherian_of_isVariety f
  have := IsVariety.finiteType (f := f)
  obtain ⟨Y₁, g, hg⟩ := exists_isNormalizedBlowup Y f D hDn
  have hinv := hg.isInvertibleInverseImage hDn
  exact ⟨Y₁, g, hg, fun y => by rw [stalkIdeal_comap]; exact hinv y,
    hg.normalVariety f hY hDn subset_rfl hD⟩

end Singularity
