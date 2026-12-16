/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.ComponentNormalization
import Singularity.Frames.TrivialFrameIso
import Singularity.Reduction.BoundaryPair
import Singularity.Scheme.BlowupVariety
import Singularity.Scheme.ConductorResolution
import Singularity.Scheme.LocallyPrincipal
import Singularity.Scheme.NormalIsoCriterion
import Singularity.Scheme.NormalizedBlowupIntegralClosureNormal
import Singularity.Scheme.NormalizedBlowupProduct

/-!
# The trivial frame of a pair

Proposition 8.2.2 of Volume 10. Let `(X, B)` be a pair over a field `k`: `X` is a variety over `k`, possibly reducible, and `B` is an ideal sheaf on `X` whose support contains the singular locus and has empty interior. Let `ν : X̃ ⟶ X` be the normalization, `π = B 𝒪_X̃`, and `ρ : X₁ ⟶ X̃` the normalized blowup along `π`. Then:

1. `ν` is finite, `X̃` is the disjoint union of normal integral varieties over `k`, one for each irreducible component of `X`, and `ν` is an isomorphism over `X ∖ B`;
2. `ρ` is projective over every affine open set, proper, `π 𝒪_{X₁}` is invertible, and `ρ` is an isomorphism over `X̃ ∖ V(π)`;
3. `ν ∘ ρ` maps `X₁ ∖ V(π 𝒪_{X₁})` isomorphically onto `X ∖ B`, which is regular;
4. every connected component `Y` of `X₁` is integral, and `(Y, π 𝒪_Y)` is a boundary pair with invertible boundary ideal and `dim Y ≤ dim X`.

The normalization is the disjoint union of normalizations of the components (`exists_isNormalization_sigmaDesc`). The normalized blowup is the normalization of the blowup of `X̃` along `π`, which is again a variety. The normalized blowup `ρ` is the blowup of `X̃` along the integral closure of a power of `π` (Proposition 6.2.9(3)), so it is projective (`trivialFrame_isLocallyProjective`). The isomorphism claims are `trivialFrame_isIso`. For part (4), the local rings of `X₁` are domains, so no point lies on two irreducible components, and the components of the Noetherian scheme `X₁` are open. Hence they are its connected components.

## Main results

* `Singularity.connectedComponent_eq_irreducibleComponent_of_isDomain`: in a Noetherian scheme whose local rings are domains, the connected components are the irreducible components, and they are open.
* `Singularity.isBoundaryPair_opens`: a nonempty irreducible open subscheme of a normal variety regular off a nowhere dense boundary is a boundary pair.
* `Singularity.trivialFrame_isLocallyProjective`: Proposition 8.2.2(2), `ρ` is projective, from Proposition 6.2.9(3).
* `Singularity.trivialFrame_pair`: Proposition 8.2.2.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology TopologicalSpace
open Singularity.Components Singularity.Reduction

universe u

namespace Singularity

variable {X Y : Scheme.{u}}

/-- In a Noetherian scheme whose local rings are domains, every irreducible component is open: its complement is the union of the other components (`eq_of_mem_irreducibleComponents_of_isDomain`), which are finitely many and closed. -/
theorem isOpen_of_mem_irreducibleComponents_of_isDomain [IsNoetherian X]
    (hX : ∀ x : X, IsDomain (X.presheaf.stalk x)) {C : Set X} (hC : C ∈ irreducibleComponents X) :
    IsOpen C := by
  have hfin : (irreducibleComponents X \ {C}).Finite :=
    NoetherianSpace.finite_irreducibleComponents.subset Set.sdiff_subset
  have hcompl : Cᶜ = ⋃ D ∈ irreducibleComponents X \ {C}, D := by
    ext x
    simp only [Set.mem_compl_iff, Set.mem_iUnion, Set.mem_sdiff, Set.mem_singleton_iff,
      exists_prop]
    constructor
    · intro hx
      refine ⟨irreducibleComponent x, ⟨irreducibleComponent_mem_irreducibleComponents x,
        fun h => hx ?_⟩, mem_irreducibleComponent⟩
      rw [← h]
      exact mem_irreducibleComponent
    · rintro ⟨D, ⟨hD, hDC⟩, hxD⟩ hxC
      have := hX x
      exact hDC (eq_of_mem_irreducibleComponents_of_isDomain hD hC hxD hxC)
  rw [← isClosed_compl_iff, hcompl]
  exact hfin.isClosed_biUnion fun D hD => isClosed_of_mem_irreducibleComponents D hD.1

/-- In a Noetherian scheme whose local rings are domains, the connected component of a point is its irreducible component. That component is open (`isOpen_of_mem_irreducibleComponents_of_isDomain`) and closed, so it contains the connected component, and it is connected, so it lies in the connected component. -/
theorem connectedComponent_eq_irreducibleComponent_of_isDomain [IsNoetherian X]
    (hX : ∀ x : X, IsDomain (X.presheaf.stalk x)) (x : X) :
    connectedComponent x = irreducibleComponent x := by
  have hC := irreducibleComponent_mem_irreducibleComponents x
  refine le_antisymm (IsClopen.connectedComponent_subset
    ⟨isClosed_of_mem_irreducibleComponents _ hC,
      isOpen_of_mem_irreducibleComponents_of_isDomain hX hC⟩ mem_irreducibleComponent) ?_
  exact hC.1.isConnected.isPreconnected.subset_connectedComponent mem_irreducibleComponent

/-- An open piece of a normal variety is a boundary pair. Let `Y` be a Noetherian variety over `k` with integrally closed local rings, and `π` an ideal sheaf on `Y` whose support is nowhere dense and off which `Y` is regular. Let `U` be an open set of `Y` that is irreducible. Then the open subscheme `U` is integral, and `(U, π 𝒪_U)` is a boundary pair: `U` is a normal irreducible variety, the support of `π 𝒪_U` is the trace of that of `π`, which is nowhere dense, so `π 𝒪_U` is nonzero, and the regular locus of `U` is the trace of that of `Y`. -/
theorem isBoundaryPair_opens {k : Type u} [Field k] (g : Y ⟶ Spec (.of k)) [IsVariety Y g]
    [IsNoetherian Y] (hY : ∀ y : Y, IsIntegrallyClosed (Y.presheaf.stalk y))
    {π : Y.IdealSheafData} (hπ : IsNowhereDense (π.support : Set Y))
    (hreg : (π.support : Set Y)ᶜ ⊆ regularLocus Y) (U : Y.Opens)
    (hU : IsIrreducible (U : Set Y)) :
    IsIntegral U ∧ IsBoundaryPair (U.ι ≫ g) (π.comap U.ι) := by
  have := IsVariety.reduced (f := g)
  have := IsVariety.finiteType (f := g)
  have := IsVariety.quasiCompact (f := g)
  have := IsVariety.separated (f := g)
  have hirr : IrreducibleSpace U.toScheme := by
    have h := isIrreducible_preimage_of_subset_range U.ι.isEmbedding.isInducing hU
      (by rw [Scheme.Opens.range_ι])
    rw [← Scheme.Opens.range_ι U, Set.preimage_range] at h
    rw [irreducibleSpace_def]
    exact h
  have hint : IsIntegral U.toScheme := isIntegral_of_irreducibleSpace_of_isReduced U.toScheme
  have hV : IsVariety U.toScheme (U.ι ≫ g) := ⟨inferInstance, inferInstance, inferInstance,
    inferInstance⟩
  have hnd : IsNowhereDense ((π.comap U.ι).support : Set U.toScheme) := by
    rw [Scheme.IdealSheafData.support_comap, Closeds.coe_preimage]
    exact isNowhereDense_preimage_ι π.support.isClosed hπ U
  refine ⟨hint, hV, hirr, fun u => ?_, fun h => ?_, fun u hu => ?_⟩
  · have := hY (U.ι u)
    exact IsIntegrallyClosed.of_equiv (asIso (U.ι.stalkMap u)).commRingCatIsoToRingEquiv
  · rw [h, Scheme.IdealSheafData.support_bot, Closeds.coe_top, IsNowhereDense, closure_univ,
      interior_univ] at hnd
    exact Set.univ_nonempty.ne_empty hnd
  · rw [mem_regularLocus_opens_iff]
    exact hreg fun h => hu ((mem_support_comap U.ι π u).2 h)

/-- **Proposition 8.2.2(2) of Volume 10, `ρ` is projective.** Let `X̃` be a Noetherian scheme locally of finite type over a field `k` whose local rings are integrally closed domains, for example the normalization of a variety over `k`, and let `ρ : X₁ ⟶ X̃` be the normalized blowup along an ideal sheaf `π` whose support is nowhere dense. Then `ρ` is locally projective: over every affine open set of `X̃` it is `Proj` of a graded algebra generated by finitely many elements of degree `1`.

Step 3 of the proof in the book composes the projective blowup with the finite normalization and cites Appendix A.2.3 [EGA II, 6.1.11 and 5.5.5(ii)]. Here Proposition 6.2.9(3) does the work instead. `X̃` has universally finite normalizations locally (`LocallyUniversallyFiniteNormalization.of_field`), so `ρ` is itself the blowup of `X̃` along the integral closure of a power of `π` (`IsNormalizedBlowup.exists_isBlowup_integralClosurePowSheaf_of_isDomain`), and a blowup is locally projective (`IsBlowup.isLocallyProjective`). -/
theorem trivialFrame_isLocallyProjective {k : Type u} [Field k] {X' X₁ : Scheme.{u}}
    (g : X' ⟶ Spec (.of k)) [LocallyOfFiniteType g] [IsNoetherian X']
    (hD : ∀ x : X', IsDomain (X'.presheaf.stalk x))
    (hN : ∀ x : X', IsIntegrallyClosed (X'.presheaf.stalk x)) {π : X'.IdealSheafData}
    (hπ : IsNowhereDense (π.support : Set X')) {ρ : X₁ ⟶ X'} (hρ : IsNormalizedBlowup ρ π) :
    IsLocallyProjective ρ := by
  obtain ⟨e, -, he⟩ :=
    hρ.exists_isBlowup_integralClosurePowSheaf_of_isDomain (.of_field g) hD hN hπ
  exact (he e le_rfl).1.isLocallyProjective

/-- **Proposition 8.2.2 of Volume 10 (the trivial frame of a pair).** Let `X` be a variety over `k`, possibly reducible, and `B` an ideal sheaf on `X` whose support contains the singular locus and has empty interior. Then there are, for each irreducible component `X_Z` of `X`, a normalization `ν_Z : Y_Z ⟶ X_Z`, the normalization `ν : X̃ ⟶ X` from the disjoint union `X̃` of the `Y_Z` that is `ν_Z` followed by the inclusion of `X_Z` on each `Y_Z`, and a normalized blowup `ρ : X₁ ⟶ X̃` along `π = B 𝒪_X̃`, such that:

1. `ν` is a finite normalization, `X̃` is a variety over `k`, each `Y_Z` is a normal integral variety over `k`, and `ν` is an isomorphism over `X ∖ B`;
2. `ρ` is locally projective and proper, `π 𝒪_{X₁}` is invertible, and `ρ` is an isomorphism over `X̃ ∖ V(π)`;
3. `ν ∘ ρ` is an isomorphism over `X ∖ B`, the inverse image of `X ∖ B` is `X₁ ∖ V(π 𝒪_{X₁})`, and `X ∖ B` is regular;
4. `X₁` is a variety over `k` with `dim X₁ ≤ dim X`; the connected component of each point of `X₁` is its irreducible component and is open, and on it, with its open subscheme structure `Y`, `Y` is integral, `(Y, π 𝒪_Y)` is a boundary pair, `π 𝒪_Y` is invertible and `dim Y ≤ dim X`.

The normalization is `exists_isNormalization_sigmaDesc`. The normalized blowup is the normalization of the blowup `b` of `X̃` along `π`: `X̃` is a variety, since `ν` is finite, so the blowup is a variety (`IsBlowup.isVariety`) and has a normalization. The projectivity of `ρ` is `trivialFrame_isLocallyProjective`, through Proposition 6.2.9(3). The isomorphism claims are `trivialFrame_isIso`, and the invertibility is `IsNormalizedBlowup.isInvertibleInverseImage`, as `V(π)` is nowhere dense: `ν` preserves generic points. The preimage of `X ∖ B` in `X₁` is dense, since `ρ` preserves generic points, and it is isomorphic to an open set of `X`, so `dim X₁ ≤ dim X` (`topologicalKrullDim_le_of_dense`). Part (4) follows from `connectedComponent_eq_irreducibleComponent_of_isDomain` and `isBoundaryPair_opens`, as `X₁` is regular off `V(π 𝒪_{X₁})` by part (3). -/
theorem trivialFrame_pair {k : Type u} [Field k]
    (f : X ⟶ Spec (.of k)) [IsVariety X f] [IsNoetherian X] {B : X.IdealSheafData}
    (hB : (regularLocus X)ᶜ ⊆ B.support) (hint : interior (B.support : Set X) = ∅) :
    ∃ (Y : irreducibleComponents X → Scheme.{u})
      (νc : ∀ Z : irreducibleComponents X, Y Z ⟶ X.irreducibleComponent Z.1 Z.2)
      (ν : ∐ Y ⟶ X) (X₁ : Scheme.{u}) (ρ : X₁ ⟶ ∐ Y),
      ν = Sigma.desc (fun Z => νc Z ≫ X.irreducibleComponentι Z.1 Z.2) ∧
      IsNormalization ν ∧ IsFinite ν ∧ IsVariety (∐ Y) (ν ≫ f) ∧
      (∀ Z, IsNormalization (νc Z) ∧ IsIntegral (Y Z) ∧
        IsVariety (Y Z) ((νc Z ≫ X.irreducibleComponentι Z.1 Z.2) ≫ f)) ∧
      IsIso (ν ∣_ supportCompl B) ∧
      IsNormalizedBlowup ρ (B.comap ν) ∧ IsLocallyProjective ρ ∧ IsProper ρ ∧
      IsInvertibleInverseImage ρ (B.comap ν) ∧ IsIso (ρ ∣_ supportCompl (B.comap ν)) ∧
      IsIso ((ρ ≫ ν) ∣_ supportCompl B) ∧
      (ρ ≫ ν) ⁻¹ᵁ supportCompl B = supportCompl ((B.comap ν).comap ρ) ∧
      (supportCompl B : Set X) ⊆ regularLocus X ∧
      IsVariety X₁ (ρ ≫ ν ≫ f) ∧ topologicalKrullDim X₁ ≤ topologicalKrullDim X ∧
      ∀ x : X₁, connectedComponent x = irreducibleComponent x ∧ IsOpen (connectedComponent x) ∧
        ∀ U : X₁.Opens, (U : Set X₁) = connectedComponent x →
          IsIntegral U ∧ IsBoundaryPair (U.ι ≫ ρ ≫ ν ≫ f) (((B.comap ν).comap ρ).comap U.ι) ∧
          IsInvertibleInverseImage (U.ι ≫ ρ) (B.comap ν) ∧
          topologicalKrullDim U ≤ topologicalKrullDim X := by
  have := IsVariety.reduced (f := f)
  have := IsVariety.finiteType (f := f)
  have := IsVariety.quasiCompact (f := f)
  have := IsVariety.separated (f := f)
  obtain ⟨Y, νc, hνc, hν⟩ := exists_isNormalization_sigmaDesc f
  set ν := Sigma.desc fun Z => νc Z ≫ X.irreducibleComponentι Z.1 Z.2 with hνdef
  have := hν.isFinite
  have hXv : IsVariety (∐ Y) (ν ≫ f) :=
    ⟨hν.isReduced, inferInstance, inferInstance, inferInstance⟩
  have := Reduction.isNoetherian_of_isVariety (ν ≫ f)
  have := IsVariety.finiteType (f := ν ≫ f)
  -- The support of `π` is nowhere dense, since `ν` preserves generic points.
  have hBn : IsNowhereDense (B.support : Set X) := by
    rw [B.support.isClosed.isNowhereDense_iff]
    exact hint
  have hπn : IsNowhereDense ((B.comap ν).support : Set ↥(∐ Y)) := by
    rw [Scheme.IdealSheafData.support_comap, Closeds.coe_preimage]
    exact hν.preservesGenericPoints.isNowhereDense_preimage_of_isClosed B.support.isClosed hBn
  -- The normalized blowup: the normalization of the blowup of `X̃` along `π`.
  obtain ⟨Bl, b, hb⟩ := exists_isBlowup (B.comap ν)
  have := hb.isProper
  have := hb.isVariety (ν ≫ f)
  have := Reduction.isNoetherian_of_isVariety (b ≫ ν ≫ f)
  obtain ⟨W, ν', -, hνB⟩ := exists_isNormalization_sigmaDesc (b ≫ ν ≫ f)
  set ν₁ := Sigma.desc fun Z => ν' Z ≫ Bl.irreducibleComponentι Z.1 Z.2 with hν₁def
  have := hνB.isFinite
  set ρ : ∐ W ⟶ ∐ Y := ν₁ ≫ b with hρdef
  have hρ : IsNormalizedBlowup ρ (B.comap ν) := ⟨Bl, b, ν₁, hb, hνB, rfl⟩
  have hX₁v : IsVariety (∐ W) (ρ ≫ ν ≫ f) :=
    ⟨hνB.isReduced, inferInstance, inferInstance, inferInstance⟩
  have := Reduction.isNoetherian_of_isVariety (ρ ≫ ν ≫ f)
  obtain ⟨h1, -, h3, h4, h5, h6⟩ := trivialFrame_isIso hν hB hρ
  have hρn := hρ.isNowhereDense_support_comap hπn
  -- The dimension of `X₁`.
  have hdim : topologicalKrullDim ↥(∐ W) ≤ topologicalKrullDim X := by
    have := IsVariety.finiteType (f := ρ ≫ ν ≫ f)
    have := IsVariety.reduced (f := ρ ≫ ν ≫ f)
    have hd : Dense (((ρ ≫ ν) ⁻¹ᵁ supportCompl B : (∐ W).Opens) : Set ↥(∐ W)) := by
      rw [h5]
      have hn := hρn
      rw [((B.comap ν).comap ρ).support.isClosed.isNowhereDense_iff,
        interior_eq_empty_iff_dense_compl] at hn
      exact hn
    exact (topologicalKrullDim_le_of_dense (ρ ≫ ν ≫ f) ((ρ ≫ ν) ⁻¹ᵁ supportCompl B).isOpen
      hd).trans (((ρ ≫ ν) ∣_ supportCompl B).isOpenEmbedding.isInducing.topologicalKrullDim_le.trans
        (supportCompl B).ι.isOpenEmbedding.isInducing.topologicalKrullDim_le)
  -- `X₁` is regular off `V(π 𝒪_{X₁})`.
  have hreg₁ : (((B.comap ν).comap ρ).support : Set ↥(∐ W))ᶜ ⊆ regularLocus (∐ W) :=
    fun y hy => by
      have hy' : (ρ ≫ ν) y ∉ B.support := fun h => hy (by
        rw [SetLike.mem_coe, mem_support_comap, mem_support_comap, ← Scheme.Hom.comp_apply]
        exact h)
      exact Reduction.mem_regularLocus_of_isIso_restrict (ρ ≫ ν) (supportCompl B) y hy' (h6 hy')
  have hcc := connectedComponent_eq_irreducibleComponent_of_isDomain hνB.isDomain
  refine ⟨Y, νc, ν, ∐ W, ρ, rfl, hν, inferInstance, hXv,
    fun Z => ⟨hνc Z, (hνc Z).isIntegral, (IsNormalization.componentVariety f (hνc Z) hint).1⟩,
    h1, hρ, trivialFrame_isLocallyProjective (ν ≫ f) hν.isDomain hν.isIntegrallyClosed hπn hρ, hρ.isProper, hρ.isInvertibleInverseImage hπn,
    h3, h4, h5, h6, hX₁v, hdim, fun x => ⟨hcc x, ?_, fun U hU => ?_⟩⟩
  · rw [hcc x]
    exact isOpen_of_mem_irreducibleComponents_of_isDomain hνB.isDomain
      (irreducibleComponent_mem_irreducibleComponents x)
  · have hirr : IsIrreducible (U : Set ↥(∐ W)) := by
      rw [hU, hcc x]
      exact isIrreducible_irreducibleComponent
    obtain ⟨hUi, hUb⟩ := isBoundaryPair_opens (ρ ≫ ν ≫ f) hνB.isIntegrallyClosed hρn hreg₁ U hirr
    exact ⟨hUi, hUb, (hρ.isInvertibleInverseImage hπn).comp_of_isOpenImmersion U.ι,
      U.ι.isOpenEmbedding.isInducing.topologicalKrullDim_le.trans hdim⟩

end Singularity
