/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T8TraceIdeal
import Singularity.Scheme.Dimension
import Singularity.Algebra.Regular

/-!
# K1 on the scheme of a regular model

This file is a part of the Lean work on Target T8. It proves the scheme side of box S5b of milestone S16 (#686). Box S5b is the bridge from the scheme form of K1 (`Singularity.WeakPrincipalizationFour k`) to its model form (`Singularity.T8RemovalModel.WeakPrincipalizationFourModel k K`). The file follows Steps 1 to 3 of the proof of Theorem 12.14.14 and Corollary 12.14.17 of Volume 9 of the handbook.

1. Let `U` be a regular model of `K/k` with `trdeg_k K ≤ 4`, and let `F ⊆ K` be a finite set with a nonzero element. The scheme of `U` and the trace ideal sheaf of `F` satisfy the hypotheses of K1. So K1 gives a weak principalization `σ : W ⟶ U` of the trace ideal sheaf.
2. The scheme `W` is integral, and its function field is `K`. The map `σ` is the identity in `K` on all stalks of `W`, not only over the open set where `σ` is an isomorphism.
3. At each point of `W`, the set `F` is principal in the stalk, and the stalk is a regular local ring.

## Main results

* `topologicalKrullDim_modelScheme`: the dimension of the scheme of a model is `trdeg_k K`.
* `exists_isWeakPrincipalization`: Step 1. K1 gives a weak principalization of the trace ideal sheaf on the scheme of a regular model.
* `isKMap_of_genericPoint`: a map of integral schemes that is the identity in `K` on the stalk at the generic point is the identity in `K` on all stalks (`Singularity.T8ModelSchemeData.IsKMap`).
* `isIntegral_of_isIso_over`: a regular scheme over an integral scheme, with a map that is an isomorphism over a nonempty open set with dense preimage, is integral.
* `functionFieldEquivOfIsIso`, `isKMap_functionFieldEquivOfIsIso`: Step 2. The isomorphism of the function field of `W` with `K`, and the fact that `σ` is a `K`-map for it.
* `exists_functionFieldEquiv_of_isWeakPrincipalization`: Step 3 (Corollary 12.14.17). For a weak principalization of the trace ideal sheaf, `F` is principal in each stalk of `W`.
* `exists_integral_weakPrincipalization`: Steps 1 to 3 together.

## The choices

The bound on the dimension asks `Algebra.trdeg k K ≤ 4`. The statement `Singularity.T8RemovalModel.WeakPrincipalizationModelBridge` asks `Algebra.trdeg k K = 4`, which gives it. The dimension of the scheme of a model is computed on one chart `Spec A`. It is the dimension of `A`, which is `trdeg_k A = trdeg_k K`. This avoids the `k`-algebra structure of the function field.

The isomorphism of the function field of `W` with `K` is the inverse of the stalk map of `σ` at the generic point of `W`, followed by the values of the stalk of `X` at the generic point. This stalk map is an isomorphism, because the generic point of `W` lies over the open set where `σ` is an isomorphism.

## References

* The handbook, Volume 9, Theorem 12.14.14 (Steps 1 to 3) and Corollary 12.14.17.
-/

open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

namespace Singularity.T8BridgeScheme

open T8Statements T8ModelSchemeData T8ModelSchemeSeparated T8TraceIdeal

/-! ### The hypotheses of K1 for the scheme of a model -/

section Hypotheses

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {M : Set (Subalgebra k K)}
  (hM : IsModel k M)

instance instLocallyOfFiniteTypeModelToSpec : LocallyOfFiniteType (modelToSpec hM) :=
  locallyOfFiniteType_modelToSpec hM

instance instQuasiCompactModelToSpec : QuasiCompact (modelToSpec hM) :=
  quasiCompact_modelToSpec hM

instance instIsSeparatedModelToSpec : IsSeparated (modelToSpec hM) :=
  isSeparated_modelToSpec hM

/-- **The dimension of the scheme of a model.** The scheme of a model of `K/k` has dimension `trdeg_k K`. The proof computes it on one chart `Spec A`, whose dimension is `trdeg_k A = trdeg_k K`. -/
theorem topologicalKrullDim_modelScheme :
    topologicalKrullDim (modelScheme hM) = ((Algebra.trdeg k K).toENat : WithBot ℕ∞) := by
  obtain ⟨A, hA⟩ := hM.1
  have hfg : (A : Subalgebra k K).FG := (hM.2.2.1 A hA).1
  have : IsFractionRing A K := (hM.2.2.1 A hA).2
  have : Algebra.FiniteType k A := (Subalgebra.fg_iff_finiteType A).mp hfg
  have hopen := (modelChartι hM ⟨A, hA⟩).isOpenEmbedding
  have h1 := topologicalKrullDim_isOpen_eq (modelToSpec hM) hopen.isOpen_range
    ⟨_, Set.mem_range_self (zeroPrime A)⟩
  have h2 := IsHomeomorph.topologicalKrullDim_eq _ hopen.isEmbedding.toHomeomorph.isHomeomorph
  have h3 : topologicalKrullDim (Spec (CommRingCat.of A)) = ringKrullDim A :=
    PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim A
  rw [← h1, ← h2, h3, ringKrullDim_eq_toENat_trdeg k A, trdeg_eq_of_isFractionRing k A K]

/-- If `trdeg_k K ≤ 4`, then the scheme of a model of `K/k` has dimension at most 4. -/
theorem topologicalKrullDim_modelScheme_le (htr : Algebra.trdeg k K ≤ 4) :
    topologicalKrullDim (modelScheme hM) ≤ 4 := by
  rw [topologicalKrullDim_modelScheme hM]
  exact WithBot.coe_le_coe.mpr (Cardinal.toENat_le_ofNat.mpr htr)

/-- **Step 1: K1 on the scheme of a regular model.** Let `M` be a regular model of `K/k` with `trdeg_k K ≤ 4`, and let `F ⊆ K` be a finite set with a nonzero element. Then K1 (`Singularity.WeakPrincipalizationFour k`) gives a weak principalization of the trace ideal sheaf of `F` on the scheme of `M`. -/
theorem exists_isWeakPrincipalization (hK1 : WeakPrincipalizationFour k)
    (hreg : IsRegularModel M) (htr : Algebra.trdeg k K ≤ 4) (A : M) {F : Finset K}
    (hF : ∃ f ∈ F, f ≠ 0) : ∃ (W : Scheme.{u}) (σ : W ⟶ modelScheme hM),
      IsWeakPrincipalization (modelTraceIdealSheaf hM A F) σ := by
  obtain ⟨f₀, hf₀, hf0⟩ := hF
  exact hK1 (modelScheme hM) (modelToSpec hM) ((isRegularScheme_modelScheme_iff hM).mpr hreg)
    (topologicalKrullDim_modelScheme_le hM htr) _
    (interior_support_modelTraceIdealSheaf hM A hf₀ hf0)

end Hypotheses

/-! ### The values at the generic point -/

section Generic

variable {K : Type u} [Field K] {X : Scheme.{u}} [IsIntegral X]

/-- The value of an element of the stalk at the generic point is its image under `e`: the map of this stalk to the function field is the identity. -/
theorem stalkValue_genericPoint (e : X.functionField ≃+* K)
    (z : X.presheaf.stalk (genericPoint X)) : stalkValue e (genericPoint X) z = e z := by
  change e ((X.presheaf.stalkSpecializes _).hom z) = e z
  rw [TopCat.Presheaf.stalkSpecializes_refl]
  rfl

/-- The values are compatible with the specialization maps of the stalks. -/
theorem stalkValue_stalkSpecializes (e : X.functionField ≃+* K) {x x' : X} (h : x ⤳ x')
    (y : X.presheaf.stalk x') :
    stalkValue e x (X.presheaf.stalkSpecializes h y) = stalkValue e x' y := by
  change e ((X.presheaf.stalkSpecializes _) ((X.presheaf.stalkSpecializes h) y)) =
    e ((X.presheaf.stalkSpecializes _) y)
  rw [← CommRingCat.comp_apply, TopCat.Presheaf.stalkSpecializes_comp]

/-- At a point equal to the generic point, the value map of the stalk is bijective. -/
theorem stalkValue_bijective_of_eq (e : X.functionField ≃+* K) {x : X}
    (hx : x = genericPoint X) : Function.Bijective (stalkValue e x) := by
  subst hx
  refine ⟨stalkValue_injective e _, fun z => ⟨e.symm z, ?_⟩⟩
  rw [stalkValue_genericPoint, RingEquiv.apply_symm_apply]

/-- **A map that is the identity in `K` at the generic point is a `K`-map.** Let `σ : W ⟶ X` be a map of integral schemes, with isomorphisms of their function fields with `K`. If `σ` is the identity in `K` on the stalk at the generic point of `W`, then it is the identity in `K` on all stalks of `W` (`Singularity.T8ModelSchemeData.IsKMap`). The proof is the naturality of the stalk maps with the specialization to the generic point. -/
theorem isKMap_of_genericPoint {W : Scheme.{u}} [IsIntegral W] (eW : W.functionField ≃+* K)
    (e : X.functionField ≃+* K) (σ : W ⟶ X)
    (h : ∀ y, stalkValue eW (genericPoint W) (σ.stalkMap (genericPoint W) y) =
      stalkValue e (σ (genericPoint W)) y) :
    IsKMap (stalkValue eW) (stalkValue e) σ := by
  intro w y
  have hs : genericPoint W ⤳ w := (genericPoint_spec W).specializes trivial
  rw [← stalkValue_stalkSpecializes eW hs, ← Scheme.Hom.stalkSpecializes_stalkMap_apply, h,
    stalkValue_stalkSpecializes]

end Generic

/-! ### A map that is an isomorphism over a dense open set -/

section Iso

variable {K : Type u} [Field K] {W X : Scheme.{u}} (σ : W ⟶ X) (O : X.Opens)

/-- Each point of `O` is the image of a point of the preimage of `O`. -/
theorem exists_preimage_of_mem [IsIso (σ ∣_ O)] {x : X} (hx : x ∈ O) :
    ∃ w ∈ σ ⁻¹ᵁ O, σ w = x := by
  obtain ⟨w, hw⟩ := (σ ∣_ O).homeomorph.surjective ⟨x, hx⟩
  exact ⟨w.1, w.2, (morphismRestrict_base_coe σ O w).symm.trans (congrArg Subtype.val hw)⟩

/-- **The source is integral.** Let `σ : W ⟶ X` be a map to an integral scheme that is an isomorphism over a nonempty open set `O`, with a dense preimage of `O`. If `W` is regular, then `W` is integral. The preimage of `O` is irreducible and dense, and the stalks of `W` are domains. -/
theorem isIntegral_of_isIso_over [IsIntegral X] [IsIso (σ ∣_ O)] (hO : (O : Set X).Nonempty)
    (hdense : Dense (σ.base ⁻¹' O)) (hreg : IsRegularScheme W) : IsIntegral W := by
  have : ∀ w : W, IsDomain (W.presheaf.stalk w) := fun w =>
    have := hreg w
    Algebra.isDomain_of_isRegularLocalRing _
  have : IsReduced W := isReduced_of_isReduced_stalk W
  have : IrreducibleSpace W := by
    obtain ⟨x, hx⟩ := hO
    have : Nonempty O := ⟨⟨x, hx⟩⟩
    have : IsIntegral O.toScheme := isIntegral_of_isOpenImmersion O.ι
    have : IsIntegral (σ ⁻¹ᵁ O).toScheme := IsIntegral.of_isIso (inv (σ ∣_ O))
    have hirr : IsIrreducible (σ.base ⁻¹' O) :=
      isIrreducible_iff_irreducibleSpace.mpr
        (inferInstanceAs (IrreducibleSpace (σ ⁻¹ᵁ O).toScheme))
    rw [irreducibleSpace_def, Set.top_eq_univ, ← hdense.closure_eq]
    exact hirr.closure
  exact isIntegral_of_irreducibleSpace_of_isReduced W

/-- The generic point of `W` lies over `O`, if the preimage of `O` is dense. -/
theorem genericPoint_mem_preimage [IsIntegral W] (hdense : Dense (σ.base ⁻¹' O)) :
    genericPoint W ∈ σ ⁻¹ᵁ O := by
  obtain ⟨w, hw⟩ := hdense.nonempty
  exact genericPoint_mem (U := σ ⁻¹ᵁ O) hw

/-- The stalk map of `σ` at the generic point of `W` is an isomorphism. -/
theorem isIso_stalkMap_genericPoint [IsIso (σ ∣_ O)] [IsIntegral W]
    (hdense : Dense (σ.base ⁻¹' O)) : IsIso (σ.stalkMap (genericPoint W)) := by
  let x : (σ ⁻¹ᵁ O).toScheme := ⟨_, genericPoint_mem_preimage σ O hdense⟩
  have : IsOpenImmersion (σ ∣_ O) := IsOpenImmersion.of_isIso _
  have : IsIso ((σ ∣_ O).stalkMap x) := inferInstance
  exact ((MorphismProperty.isomorphisms _).arrow_mk_iso_iff (morphismRestrictStalkMap σ O x)).mp
    this

variable [IsIntegral X] [IsIso (σ ∣_ O)] [IsIntegral W] (hdense : Dense (σ.base ⁻¹' O))
include hdense

/-- The map `σ` sends the generic point of `W` to the generic point of `X`. -/
theorem map_genericPoint : σ (genericPoint W) = genericPoint X := by
  obtain ⟨w, hw⟩ := hdense.nonempty
  obtain ⟨w', -, hw'⟩ := exists_preimage_of_mem σ O (genericPoint_mem (U := O) hw)
  have h1 : σ (genericPoint W) ⤳ genericPoint X :=
    hw' ▸ ((genericPoint_spec W).specializes trivial).map σ.continuous
  have h2 : genericPoint X ⤳ σ (genericPoint W) := (genericPoint_spec X).specializes trivial
  exact (h1.antisymm h2).eq

/-- **The function field of `W`.** The isomorphism of the function field of `W` with `K`: the inverse of the stalk map of `σ` at the generic point of `W`, followed by the values of the stalk of `X` at the generic point of `X`. -/
noncomputable def functionFieldEquivOfIsIso (e : X.functionField ≃+* K) :
    W.functionField ≃+* K :=
  haveI := isIso_stalkMap_genericPoint σ O hdense
  (asIso (σ.stalkMap (genericPoint W))).symm.commRingCatIsoToRingEquiv.trans
    (RingEquiv.ofBijective _ (stalkValue_bijective_of_eq e (map_genericPoint σ O hdense)))

/-- The isomorphism of the function field of `W` with `K` sends the image of an element of the stalk of `X` to its value. -/
theorem functionFieldEquivOfIsIso_stalkMap (e : X.functionField ≃+* K)
    (y : X.presheaf.stalk (σ (genericPoint W))) :
    functionFieldEquivOfIsIso σ O hdense e (σ.stalkMap (genericPoint W) y) =
      stalkValue e (σ (genericPoint W)) y := by
  have := isIso_stalkMap_genericPoint σ O hdense
  rw [functionFieldEquivOfIsIso, RingEquiv.trans_apply, RingEquiv.ofBijective_apply]
  congr 1
  change (inv (σ.stalkMap (genericPoint W))) (σ.stalkMap (genericPoint W) y) = y
  rw [← CommRingCat.comp_apply, IsIso.hom_inv_id]
  rfl

/-- **Step 2: the map is a `K`-map.** Let `σ : W ⟶ X` be a map of integral schemes that is an isomorphism over an open set `O` with a dense preimage. Then `σ` is the identity in `K` on all stalks of `W`, for the isomorphism `functionFieldEquivOfIsIso` of the function field of `W` with `K`. -/
theorem isKMap_functionFieldEquivOfIsIso (e : X.functionField ≃+* K) :
    IsKMap (stalkValue (functionFieldEquivOfIsIso σ O hdense e)) (stalkValue e) σ :=
  isKMap_of_genericPoint _ e σ fun y => by
    rw [stalkValue_genericPoint, functionFieldEquivOfIsIso_stalkMap]

end Iso

/-! ### Weak principalizations -/

section Weak

variable {K : Type u} [Field K] {W X : Scheme.{u}} [IsIntegral X] {σ : W ⟶ X}
  {I : X.IdealSheafData}

/-- **A weak principalization is integral.** If the invertible locus of `I` is not empty, then the source of a weak principalization of `I` is integral. -/
theorem isIntegral_of_isWeakPrincipalization (hI : (invertibleLocus I).Nonempty)
    (hσ : IsWeakPrincipalization I σ) : IsIntegral W := by
  obtain ⟨O, hO, hiso⟩ := hσ.isIso_over
  rw [← hO] at hI
  exact isIntegral_of_isIso_over σ O hI (hO ▸ hσ.dense) hσ.regular

/-- **The function field of a weak principalization.** Let `σ : W ⟶ X` be a weak principalization of an ideal sheaf on an integral scheme, with `W` integral. Then there is an isomorphism of the function field of `W` with `K` for which `σ` is a `K`-map. -/
theorem exists_isKMap_of_isWeakPrincipalization [IsIntegral W] (e : X.functionField ≃+* K)
    (hσ : IsWeakPrincipalization I σ) :
    ∃ eW : W.functionField ≃+* K, IsKMap (stalkValue eW) (stalkValue e) σ := by
  obtain ⟨O, hO, hiso⟩ := hσ.isIso_over
  exact ⟨functionFieldEquivOfIsIso σ O (hO ▸ hσ.dense) e,
    isKMap_functionFieldEquivOfIsIso σ O (hO ▸ hσ.dense) e⟩

/-- **Step 3 (Corollary 12.14.17).** Let `σ : W ⟶ X` be a weak principalization of the trace ideal sheaf of `F`, with `W` integral. Then there is an isomorphism of the function field of `W` with `K` for which `σ` is a `K`-map, and `F` is principal in each stalk of `W`. -/
theorem exists_functionFieldEquiv_of_isWeakPrincipalization [IsIntegral W]
    (e : X.functionField ≃+* K) {F : Finset K}
    (hσ : IsWeakPrincipalization (traceIdealSheaf e F) σ) :
    ∃ eW : W.functionField ≃+* K, IsKMap (stalkValue eW) (stalkValue e) σ ∧
      ∀ w : W, IsPrincipalIn (stalkValue eW w) F := by
  obtain ⟨eW, hK⟩ := exists_isKMap_of_isWeakPrincipalization e hσ
  exact ⟨eW, hK, fun w =>
    isPrincipalIn_of_isInvertibleAt_of_isKMap e eW σ hK w (hσ.invertible w)⟩

/-- The generic point is in the invertible locus of the trace ideal sheaf of a set with a nonzero element. -/
theorem genericPoint_mem_invertibleLocus (e : X.functionField ≃+* K) {F : Finset K}
    (hF : ∃ f ∈ F, f ≠ 0) : genericPoint X ∈ invertibleLocus (traceIdealSheaf e F) := by
  obtain ⟨f₀, hf₀, hf0⟩ := hF
  refine mem_invertibleLocus_traceIdealSheaf e ⟨f₀, hf₀, hf0, fun g _ => ?_⟩
  exact RingHom.mem_range.mpr ((stalkValue_bijective_of_eq e rfl).2 _)

end Weak

/-! ### Steps 1 to 3 for a regular model -/

section Model

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {M : Set (Subalgebra k K)}
  (hM : IsModel k M)

/-- The invertible locus of the trace ideal sheaf on the scheme of a model is the set of the points where `F` is principal in the stalk. -/
theorem invertibleLocus_modelTraceIdealSheaf (A : M) (F : Finset K) :
    invertibleLocus (modelTraceIdealSheaf hM A F) =
      {x | IsPrincipalIn (stalkValue (modelFunctionFieldEquiv hM A) x) F} :=
  invertibleLocus_traceIdealSheaf _ F

/-- **Steps 1 to 3 of Theorem 12.14.14.** Let `M` be a regular model of `K/k` with `trdeg_k K ≤ 4`, and let `F ⊆ K` be a finite set with a nonzero element. Then K1 gives a weak principalization `σ : W ⟶ M` of the trace ideal sheaf of `F`, with these properties.
* `W` is integral, with an isomorphism `eW` of its function field with `K`.
* `σ` is the identity in `K` on all stalks of `W`.
* At each point of `W`, the set `F` is principal in the stalk, and the stalk is a regular local ring. -/
theorem exists_integral_weakPrincipalization (hK1 : WeakPrincipalizationFour k)
    (hreg : IsRegularModel M) (htr : Algebra.trdeg k K ≤ 4) (A : M) {F : Finset K}
    (hF : ∃ f ∈ F, f ≠ 0) :
    ∃ (W : Scheme.{u}) (σ : W ⟶ modelScheme hM) (_ : IsIntegral W)
      (eW : W.functionField ≃+* K),
      IsWeakPrincipalization (modelTraceIdealSheaf hM A F) σ ∧
      IsKMap (stalkValue eW) (stalkValue (modelFunctionFieldEquiv hM A)) σ ∧
      ∀ w : W, IsPrincipalIn (stalkValue eW w) F ∧ IsRegularLocalRing (W.presheaf.stalk w) := by
  obtain ⟨W, σ, hσ⟩ := exists_isWeakPrincipalization hM hK1 hreg htr A hF
  have hW : IsIntegral W :=
    isIntegral_of_isWeakPrincipalization ⟨_, genericPoint_mem_invertibleLocus _ hF⟩ hσ
  obtain ⟨eW, hK, hP⟩ := exists_functionFieldEquiv_of_isWeakPrincipalization _ hσ
  exact ⟨W, σ, hW, eW, hσ, hK, fun w => ⟨hP w, hσ.regular w⟩⟩

end Model

end Singularity.T8BridgeScheme
