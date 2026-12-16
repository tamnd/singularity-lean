/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import Singularity.Frames.NormalModel

/-!
# The normalization of a variety

Let `X` be a variety over a field `k`, possibly reducible, with irreducible components `X_1, ..., X_r` taken with the reduced structure. Each `X_i` is an integral variety, so it has a normalization `ν_i : Y_i ⟶ X_i` by the theorem of E. Noether. This file proves that the disjoint union `Y` of the `Y_i`, with the map `ν : Y ⟶ X` that is `ν_i` followed by the inclusion of `X_i` on each `Y_i`, is a normalization of `X`. This is the normalization `ν : X̃ ⟶ X` of a pair `(X, B)` in the proof of Theorem 12.3.1 of Volume 10, whose connected components are the integral normal varieties `Y_i`.

1. The local rings of `Y` are those of the `Y_i`, so they are integrally closed domains.
2. The map `ν` is proper, as a finite disjoint union of proper maps (`isProper_sigmaDesc`), and locally quasi-finite, so it is finite.
3. Let `W_i` be the complement in `X` of the components other than `X_i`, and `U_i` an open set of `X_i` over which `ν_i` is an isomorphism, with dense inverse image. Write `U_i` as the trace on `X_i` of an open set `O_i` of `X`. Over `V_i = O_i ∩ W_i` the inclusion of `X_i` is an isomorphism, so `ν` is an isomorphism over the union `U` of the `V_i` (`isIso_sigmaDesc_restrict_iSup`).
4. Each `V_i` is nonempty, since `U_i` is dense in the irreducible `X_i` and `W_i` meets `X_i`. So `U` meets each component in a nonempty open subset of it, and `U` is dense. The inverse image of `V_i` in `Y_i` is a nonempty open subset of the integral scheme `Y_i`, so it is dense, and the inverse image of `U` is dense in `Y`.

## Main results

* `Singularity.isNormalization_sigmaDesc`: the disjoint union of normalizations of the irreducible components of a reduced Noetherian scheme is a normalization.
* `Singularity.exists_isNormalization_sigmaDesc`: a variety has a normalization, the disjoint union of normalizations of its irreducible components.
* `Singularity.IsNormalization.componentVariety`: a normalization of an irreducible component is a variety of no larger dimension, on which a boundary with empty interior has nowhere dense inverse image.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology TopologicalSpace
open Singularity.Components Singularity.Reduction

universe u

namespace Singularity

variable {X : Scheme.{u}}

set_option backward.isDefEq.respectTransparency false in
/-- The normalization of a reduced Noetherian scheme. Let `X` be a reduced Noetherian scheme, and for each irreducible component `X_Z` of `X`, with the reduced structure, let `ν_Z : Y_Z ⟶ X_Z` be a normalization. Then the map from the disjoint union of the `Y_Z` to `X` that is `ν_Z` followed by the inclusion of `X_Z` on each `Y_Z` is a normalization of `X`. -/
theorem isNormalization_sigmaDesc [IsReduced X] [IsNoetherian X]
    {Y : irreducibleComponents X → Scheme.{u}}
    (ν : ∀ Z : irreducibleComponents X, Y Z ⟶ X.irreducibleComponent Z.1 Z.2)
    (hν : ∀ Z, IsNormalization (ν Z)) :
    IsNormalization (Sigma.desc fun Z => ν Z ≫ X.irreducibleComponentι Z.1 Z.2) := by
  let σ := (irreducibleComponents X : Set (Set X))
  have : Finite σ := NoetherianSpace.finite_irreducibleComponents.to_subtype
  let j : ∀ Z : σ, X.irreducibleComponent Z.1 Z.2 ⟶ X := fun Z =>
    X.irreducibleComponentι Z.1 Z.2
  let g : ∀ Z : σ, Y Z ⟶ X := fun Z => ν Z ≫ j Z
  have : ∀ Z, IsFinite (ν Z) := fun Z => (hν Z).isFinite
  refine ⟨fun y => ?_, fun y => ?_, ?_, ?_⟩
  · obtain ⟨Z, y, rfl⟩ := exists_sigmaι_eq y
    have := (hν Z).isDomain y
    let e := (asIso ((Sigma.ι Y Z).stalkMap y)).commRingCatIsoToRingEquiv
    exact e.injective.isDomain e.toRingHom
  · obtain ⟨Z, y, rfl⟩ := exists_sigmaι_eq y
    have := (hν Z).isIntegrallyClosed y
    exact IsIntegrallyClosed.of_equiv (asIso ((Sigma.ι Y Z).stalkMap y)).commRingCatIsoToRingEquiv.symm
  · have : LocallyOfFiniteType (Sigma.desc g) :=
      IsZariskiLocalAtSource.sigmaDesc (P := @LocallyOfFiniteType) fun Z => inferInstance
    have : IsLocallyNoetherian (∐ Y : Scheme.{u}) :=
      LocallyOfFiniteType.isLocallyNoetherian (Sigma.desc g)
    have : IsProper (Sigma.desc g) := isProper_sigmaDesc g
    have : LocallyQuasiFinite (Sigma.desc g) :=
      IsZariskiLocalAtSource.sigmaDesc (P := @LocallyQuasiFinite) fun Z => inferInstance
    exact IsFinite.of_isProper_of_locallyQuasiFinite _
  -- The open sets `V Z = O Z ∩ W Z` of the proof.
  choose U hU hd hiso using fun Z => (hν Z).birational
  choose O hOo hjO using fun Z => (j Z).isClosedEmbedding.isInducing.isOpen_iff.mp (U Z).isOpen
  let V : σ → X.Opens := fun Z => ⟨O Z, hOo Z⟩ ⊓ X.irreducibleComponentOpen Z.1
  have hmemU : ∀ Z x', x' ∈ U Z ↔ j Z x' ∈ O Z := fun Z x' => by
    rw [← SetLike.mem_coe, ← hjO Z]
    rfl
  have hVne : ∀ Z, ∃ x', j Z x' ∈ V Z := fun Z => by
    obtain ⟨x₀, hx₀, hx₀W⟩ := nonempty_irreducibleComponentOpen Z.2
    obtain ⟨x₀', rfl⟩ : x₀ ∈ Set.range (j Z) := by rwa [range_irreducibleComponentι]
    obtain ⟨x', hx'W, hx'U⟩ := (hU Z).inter_open_nonempty _
      ((X.irreducibleComponentOpen Z.1).isOpen.preimage (j Z).continuous) ⟨x₀', hx₀W⟩
    exact ⟨x', (hmemU Z x').mp hx'U, hx'W⟩
  refine ⟨⨆ Z, V Z, fun x => ?_, fun y => ?_, isIso_sigmaDesc_restrict_iSup g V (fun Z => ?_)
    fun Z Z' y hy => ?_⟩
  · obtain ⟨Z₀, hZ₀, hxZ₀⟩ := exists_mem_irreducibleComponents x
    obtain ⟨x', hx'⟩ := hVne ⟨Z₀, hZ₀⟩
    have hne : (Z₀ ∩ V ⟨Z₀, hZ₀⟩).Nonempty :=
      ⟨_, (range_irreducibleComponentι X Z₀ hZ₀).subset ⟨x', rfl⟩, hx'⟩
    exact closure_mono (Set.inter_subset_right.trans (le_iSup V ⟨Z₀, hZ₀⟩))
      (subset_closure_inter_of_isPreirreducible_of_isOpen hZ₀.1.2 (V _).isOpen hne hxZ₀)
  · obtain ⟨Z, y, rfl⟩ := exists_sigmaι_eq y
    have := (hν Z).isIntegral
    obtain ⟨x', hx'⟩ := hVne Z
    obtain ⟨y₀, rfl⟩ := (hν Z).surjective x'
    have hD : Dense (g Z ⁻¹' V Z) :=
      ((V Z).isOpen.preimage (g Z).continuous).dense ⟨y₀, hx'⟩
    refine closure_mono ?_
      (image_closure_subset_closure_image (Sigma.ι Y Z).continuous ⟨y, hD y, rfl⟩)
    rintro _ ⟨z, hz, rfl⟩
    show Sigma.desc g (Sigma.ι Y Z z) ∈ ⨆ Z, V Z
    rw [sigmaDesc_apply]
    exact le_iSup V Z hz
  · have := hiso Z
    exact isIso_comp_irreducibleComponentι_restrict Z.2 (ν Z) _ fun x' hx' => (hmemU Z x').mpr hx'
  · by_contra hne
    refine hy.2 ⟨Z'.1, ⟨Z'.2, fun h => hne (Subtype.ext h)⟩, ?_⟩
    have : j Z' (ν Z' y) ∈ Set.range (j Z') := ⟨_, rfl⟩
    rwa [range_irreducibleComponentι] at this

/-- The normalization of a variety. Let `X` be a variety over `k`. Then each irreducible component `X_Z` of `X`, with the reduced structure, has a normalization `ν_Z : Y_Z ⟶ X_Z`, and the map from the disjoint union of the `Y_Z` to `X` that is `ν_Z` followed by the inclusion of `X_Z` on each `Y_Z` is a normalization of `X` (`isNormalization_sigmaDesc`). -/
theorem exists_isNormalization_sigmaDesc {k : Type u} [Field k] (f : X ⟶ Spec (.of k))
    [IsVariety X f] [IsNoetherian X] :
    ∃ (Y : irreducibleComponents X → Scheme.{u})
      (ν : ∀ Z : irreducibleComponents X, Y Z ⟶ X.irreducibleComponent Z.1 Z.2),
      (∀ Z, IsNormalization (ν Z)) ∧
        IsNormalization (Sigma.desc fun Z => ν Z ≫ X.irreducibleComponentι Z.1 Z.2) := by
  have := IsVariety.reduced (f := f)
  have := IsVariety.finiteType (f := f)
  have := IsVariety.quasiCompact (f := f)
  have := IsVariety.separated (f := f)
  have hex : ∀ Z : irreducibleComponents X, ∃ (Y : Scheme.{u})
      (ν : Y ⟶ X.irreducibleComponent Z.1 Z.2), IsNormalization ν := fun Z => by
    have := quasiSeparatedSpace_of_quasiSeparated (X.irreducibleComponentι Z.1 Z.2 ≫ f)
    exact exists_isNormalization_of_locallyOfFiniteType (X.irreducibleComponentι Z.1 Z.2 ≫ f)
  choose Y ν hν using hex
  exact ⟨Y, ν, hν, isNormalization_sigmaDesc ν hν⟩

/-- A component of the normalization of a variety. Let `X` be a variety over `k`, `ν : Y ⟶ X_Z` a normalization of an irreducible component `X_Z` of `X`, and `B` an ideal sheaf on `X` whose support has empty interior. Then `Y` is a variety over `k` of dimension at most that of `X`, and the inverse image of `B` on `Y` has nowhere dense support, since a point of `X_Z` off the other components and off `B` lifts to `Y`. -/
theorem IsNormalization.componentVariety {k : Type u} [Field k] (f : X ⟶ Spec (.of k))
    [IsVariety X f] [IsNoetherian X] {Z : irreducibleComponents X} {Y : Scheme.{u}}
    {ν : Y ⟶ X.irreducibleComponent Z.1 Z.2} (hν : IsNormalization ν) {B : X.IdealSheafData}
    (hint : interior (B.support : Set X) = ∅) :
    IsVariety Y ((ν ≫ X.irreducibleComponentι Z.1 Z.2) ≫ f) ∧
      topologicalKrullDim Y ≤ topologicalKrullDim X ∧
      IsNowhereDense ((B.comap (ν ≫ X.irreducibleComponentι Z.1 Z.2)).support : Set Y) := by
  have := IsVariety.reduced (f := f)
  have := hν.isIntegral
  have := hν.isFinite
  have := isVariety_comp f (ν ≫ X.irreducibleComponentι Z.1 Z.2)
  have := IsVariety.finiteType (f := (ν ≫ X.irreducibleComponentι Z.1 Z.2) ≫ f)
  obtain ⟨U, hU, -, _⟩ := hν.birational
  refine ⟨inferInstance, (topologicalKrullDim_le_of_isIso_restrict
    ((ν ≫ X.irreducibleComponentι Z.1 Z.2) ≫ f) ν U hU.nonempty).trans
    (X.irreducibleComponentι Z.1 Z.2).isClosedEmbedding.isInducing.topologicalKrullDim_le, ?_⟩
  -- A point of `Z` off the other components and off `B`.
  obtain ⟨x, hxO, hxB⟩ : ∃ x ∈ (X.irreducibleComponentOpen Z.1 : Set X), x ∉ B.support := by
    by_contra! hsub
    obtain ⟨x, -, hxO⟩ := nonempty_irreducibleComponentOpen Z.2
    have := interior_maximal (fun x hx => hsub x hx) (X.irreducibleComponentOpen Z.1).isOpen hxO
    rwa [hint] at this
  obtain ⟨x', rfl⟩ : x ∈ Set.range (X.irreducibleComponentι Z.1 Z.2) := by
    rw [range_irreducibleComponentι]
    exact irreducibleComponentOpen_subset X Z.1 hxO
  obtain ⟨y, rfl⟩ := hν.surjective x'
  rw [(Scheme.IdealSheafData.support _).isClosed.isNowhereDense_iff,
    interior_eq_empty_iff_dense_compl]
  refine (Scheme.IdealSheafData.support _).isClosed.isOpen_compl.dense ⟨y, fun hy => hxB ?_⟩
  have := (mem_support_comap _ B y).1 hy
  rwa [Scheme.Hom.comp_apply] at this

end Singularity
