/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T8KernelsQP
import Singularity.Valuation.T8ProjTwist
import Singularity.Valuation.T8LemmaSixModel
import Singularity.Valuation.T8LemmaSevenModel
import Singularity.Valuation.T8QPModelOutput
import Singularity.Valuation.T8ProjSchemeModel

/-!
# The projective bridge from the factoriality of regular local rings

This file is a part of the Lean work on Target T8. It is step B7 of the plan for the projective bridge (milestone S16, issue #686). It proves the projective bridge `T8KernelsQP.WeakPrincipalizationProjBridge k K` for a function field `K` of dimension 4 over `k`, from the hypothesis `T8LemmaSixModel.RegularLocalUFD k K`: the local rings of the regular affine models of `K/k` are factorial. This hypothesis is the theorem of Auslander and Buchsbaum [Mat, Theorem 20.3].

The bridge is the model form of Step 5 of the proof of Theorem 12.7.13 of Volume 9 (Section 12.7 of the handbook), with Lemmas 12.7.6 and 12.7.7. Let `X` be a projective normal model, let `U` be a regular model with its local rings in `X`, and let `F` be a finite set with a nonzero element. The proof has these steps.

1. The scheme of `U` is quasi-projective (step B5, `T8ProjSchemeModel.isQuasiProjectiveOver_modelScheme`). The kernel K1 (`WeakPrincipalizationFourQP k`) gives a weak principalization `W → U` of the trace ideal of `F`, with `W` quasi-projective.
2. The local rings of `W` over `U` are the local rings of the model `extendModel U T'` for a finite set `T'` (step B6, `T8QPModelOutput.exists_extendModel_localRings`). They are regular, `F` is principal in them, and over the locus where `F` is principal they are the local rings of `U`.
3. Lemma 12.7.6 (step B3, `T8LemmaSixModel.lemmaSix_model_of_regularLocalUFD`) writes `extendModel U T'` as the blowup of `U` in an ideal sheaf `J`, the trace ideal of `T'`. The ideal `J` is the unit ideal where `F` is principal.
4. Lemma 12.7.7 (step B4, `T8LemmaSevenModel.lemmaSeven_blowupModel`) extends `J` to an ideal sheaf `J'` on a projective closure `Y = projModel k T''` of `X` (`T8ProjNormalChart.exists_projModel_hasLocalRingsIn`).
5. The ideal sheaf `J'` on `Y` is a constant ideal `T₂` up to a factor (`T8ProjTwist.exists_isScaledAtCenters_const`). So the blowup of `Y` in `J'` has the local rings of `projModel k (T'' * T₂)`, which is projective.
6. The model `W` of the bridge is the normalization of `projModel k (T'' * T₂)`. It is projective normal (`T8ProjectiveModels.isProjectiveNormal_normalization_projModel`). Its local rings over `U` are the regular local rings of step 2, which are integrally closed, so the normalization does not change them. Off the closure of the locus where `F` is not principal, its local rings are those of `X`, which is normal.

The bridge has no hypothesis on the dimension, but K1 is a statement on schemes of dimension exactly 4. So the theorem here takes `Algebra.trdeg k K = 4`. The theorems of `T8KernelsQP` use the bridge only through `WeakPrincipalizationProjBridgeFour p`, which has this hypothesis.

## Main results

* `exists_extendModel_principal`: steps 1 and 2.
* `weakPrincipalizationProjBridge_of_regularLocalUFD`: the projective bridge for `K/k` of dimension 4, from `RegularLocalUFD k K`.
* `weakPrincipalizationProjBridgeFour_of_regularLocalUFD`: the bridge for each function field of dimension 4 over each field of characteristic `p`.
* `patchFour_of_kernelsQP_allFields_of_regularLocalUFD`: Target T8 from K1 and K2 over each field of characteristic `p`, and `RegularLocalUFD`, with no bridge hypothesis.

## References

* The handbook, Volume 9, Section 12.7, Lemmas 12.7.6 and 12.7.7, and Step 5 of the proof of Theorem 12.7.13.
* [Har77] R. Hartshorne, *Algebraic Geometry*, Section II.7.
* [Mat] H. Matsumura, *Commutative Ring Theory*, Theorem 20.3.
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace Singularity.T8BridgeProj

open T8Statements T8Models T8Join T8Reductions T8FundamentalRoute T8Completion T8Compactness
  T8CompactnessIdeal T8RemovalModel T8Nagata T8BlowupModelScale T8ProjectiveModels
  T8ProjNormalChart T8ProjSchemeModel T8LemmaSixModel T8LemmaSevenModel T8ProjTwist
  T8ModelSchemeData T8ModelSchemeSeparated T8ModelGlue T8TraceIdeal T8BridgeScheme T8BridgeProper
  T8ModelSchemeCenter T8SchemeCharts T8BridgeModel T8QPModelOutput T8KernelsQP

open scoped Pointwise

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

/-! ### The charts of a scheme -/

section Charts

variable {X : Scheme.{u}} [IsIntegral X] {e : X.functionField ≃+* K}
  {f : X ⟶ Spec (CommRingCat.of k)}

/-- **The stalk at a dominated point is the local ring of a chart.** Let `S` be a finite affine cover of `X`, and let `V` dominate the stalk at `x`. Then a chart `B` of `S` lies in `V`, and the local ring of `B` at the center of `V` is the stalk at `x`. -/
theorem exists_mem_schemeModel_centerLocalRing_eq (hk : IsCompatible f e) {S : Set X.Opens}
    (hS : IsFiniteAffineCover X S) {V : ValuationSubring K} {x : X}
    (hV : Dominates V (stalkValue e x)) :
    ∃ B ∈ schemeModel k e S, ∃ _ : ∀ b : B, (b : K) ∈ V,
      centerLocalRing V B = Set.range (stalkValue e x) := by
  obtain ⟨U, hUS, hxU⟩ := hS.2.2 x
  have hne : Nonempty U := ⟨⟨x, hxU⟩⟩
  have hx : x ∈ Set.range (T8SchemeCharts.chartι hk (hS.2.1 U hUS)) := by
    rw [range_chartι]
    exact hxU
  obtain ⟨P, rfl⟩ := hx
  have hrange : ((stalkValue e (T8SchemeCharts.chartι hk (hS.2.1 U hUS) P)).range : Set K) =
      localSubalgebra (chart k e U) P := by
    rw [RingHom.coe_range, ← coe_stalkSubalgebra hk, stalkSubalgebra_chartι hk (hS.2.1 U hUS) P]
  obtain ⟨hBV, hP⟩ := eq_centerPoint_of_dominates hrange hV
  subst hP
  refine ⟨chart k e U, ⟨U, hUS, hne, rfl⟩, hBV, ?_⟩
  rw [← coe_stalkSubalgebra hk]
  exact (congrArg (fun A : Subalgebra k K => (A : Set K))
    (stalkSubalgebra_chartι_center hk (hS.2.1 U hUS) V hBV)).symm

end Charts

/-! ### The local rings of the weak principalization -/

section Scheme

/-- **Steps 1 and 2: the local rings of the weak principalization.** Let `X` be a projective normal model, let `U` be a regular model with its local rings in `X`, and let `F` have a nonzero element. Let `trdeg_k K = 4`. Then K1 gives a finite set `T'` with `1 ∈ T'` such that for each valuation `V` with a center on `U` there is a chart `B ⊆ V` with these properties:
* `B` has the fraction field `K`, and its local ring at the center of `V` is regular;
* `F` is principal at the center of `V` on `B`;
* `V` has a center on `extendModel U T'`, and each chart of `extendModel U T'` in `V` has the local ring of `B` at the center of `V`;
* each chart `A ⊆ V` of `U` where `F` is principal at the center of `V` has the local ring of `B` at the center of `V`.

The chart `B` is a chart of an affine open set of the weak principalization `W` of the trace ideal of `F`. The last property holds because `W → U` is an isomorphism over the locus where `F` is principal. -/
theorem exists_extendModel_principal (hK1 : WeakPrincipalizationFourQP k)
    (htr : Algebra.trdeg k K = 4) {X U : Set (Subalgebra k K)} {T F : Finset K}
    (hX : IsCompleteNormalModel k X) (hXT : IsProjectiveNormal k X T) (hU : IsModel k U)
    (hUX : HasLocalRingsIn U X) (hreg : IsRegularModel U) (hF : ∃ f ∈ F, f ≠ 0) :
    ∃ T' : Finset K, (1 : K) ∈ T' ∧ ∀ V : ValuationSubring K, HasCenterOn V U →
      ∃ B : Subalgebra k K, ∃ hBV : ∀ b : B, (b : K) ∈ V, IsFractionRing B K ∧
        IsRegularLocalRing (Localization.AtPrime (valuationCenter V B hBV)) ∧
        IsPrincipalAtCenter V B F ∧ HasCenterOn V (extendModel U T') ∧
        (∀ D ∈ extendModel U T', (∀ d : D, (d : K) ∈ V) →
          centerLocalRing V D = centerLocalRing V B) ∧
        ∀ A ∈ U, (∀ a : A, (a : K) ∈ V) → IsPrincipalAtCenter V A F →
          centerLocalRing V A = centerLocalRing V B := by
  obtain ⟨A₀, hA₀⟩ := hU.1
  let A : U := ⟨A₀, hA₀⟩
  obtain ⟨f₀, hf₀, hf0⟩ := hF
  have hdim : topologicalKrullDim (modelScheme hU) = 4 := by
    rw [topologicalKrullDim_modelScheme hU, htr, Cardinal.toENat_ofNat]
    rfl
  obtain ⟨Ws, σ, hσ, hqp⟩ := hK1 (modelScheme hU) (modelToSpec hU)
    (isQuasiProjectiveOver_modelScheme hX hXT hU hUX) ((isRegularScheme_modelScheme_iff hU).mpr hreg)
    hdim (modelTraceIdealSheaf hU A F) (interior_support_modelTraceIdealSheaf hU A hf₀ hf0)
  have hWs : IsIntegral Ws :=
    isIntegral_of_isWeakPrincipalization ⟨_, genericPoint_mem_invertibleLocus _ ⟨f₀, hf₀, hf0⟩⟩ hσ
  obtain ⟨eW, hK, hP⟩ := exists_functionFieldEquiv_of_isWeakPrincipalization _ hσ
  have := hσ.proper
  have hk : IsCompatible (σ ≫ modelToSpec hU) eW :=
    isCompatible_comp_of_isKMap (isCompatible_modelToSpec hU A) hK
  obtain ⟨S, hS, hW⟩ := exists_isModel_schemeModel hk
  obtain ⟨T', h1, hT'⟩ := exists_extendModel_localRings hU A hK hqp
  refine ⟨T', h1, fun V hV => ?_⟩
  obtain ⟨w, hwV, hcen, hloc⟩ := hT' V hV
  obtain ⟨B, hB, hBV, hBw⟩ := exists_mem_schemeModel_centerLocalRing_eq hk hS hwV
  refine ⟨B, hBV, (hW.2.2.1 B hB).2,
    isRegularModel_schemeModel hk hσ.regular hS.2.1 B hB ⟨valuationCenter V B hBV, inferInstance⟩,
    ?_, hcen, fun D hD hDV => (hloc D hD hDV).trans hBw.symm, ?_⟩
  · -- `F` is principal at the center.
    obtain ⟨g₀, hg₀, hg0, hg⟩ := hP w
    refine ⟨g₀, hg₀, hg0, fun g hgF => ?_⟩
    rw [hBw, ← RingHom.coe_range]
    exact hg g hgF
  · -- Over the locus where `F` is principal, `W → U` is an isomorphism.
    intro C hC hCV hprin
    rw [hBw]
    have hσV : Dominates V (stalkValue (modelFunctionFieldEquiv hU A) (σ w)) := by
      refine ⟨fun y => ?_, fun y hy => ?_⟩
      · rw [← hK w y]
        exact hwV.1 _
      · rw [← hK w y]
        exact hwV.2 _ fun hu => hy (isUnit_of_map_unit (σ.stalkMap w).hom y hu)
    obtain ⟨A₂, h₂, hσw⟩ := (dominates_iff_exists_eq_modelCenter hU A).mp hσV
    have hr₂ := range_stalkValue_modelCenter hU A A₂ V h₂
    rw [← hσw] at hr₂
    have hA₂C := centerLocalRing_eq_of_isModel hU A₂.2 hC h₂ hCV
    obtain ⟨O, hO, hiso⟩ := hσ.isIso_over
    have hmem : σ w ∈ O := by
      rw [← SetLike.mem_coe, hO, invertibleLocus_modelTraceIdealSheaf]
      show IsPrincipalIn (stalkValue (modelFunctionFieldEquiv hU A) (σ w)) F
      obtain ⟨g₀, hg₀, hg0, hg⟩ := hprin
      refine ⟨g₀, hg₀, hg0, fun g hgF => ?_⟩
      have h := hg g hgF
      rw [← hA₂C, ← hr₂] at h
      exact h
    have h₃ := range_stalkValue_eq_of_isIso hK O hmem
    rw [← hA₂C, ← hr₂, ← h₃]
    exact RingHom.coe_range _

end Scheme

/-! ### The local rings of a normalization and of a closure -/

section Models

/-- Let `B` have the fraction field `K`, and let the local ring of `B` at the center of `V` be integrally closed. If a chart `E` has the same local ring at the center of `V`, then so has the normalization of `E`. -/
theorem centerLocalRing_normalizationChart_eq {V : ValuationSubring K} {E B : Subalgebra k K}
    (hBf : IsFractionRing B K) (hT : IsIntegrallyClosed (centerLocalSubalgebra V B))
    (h : centerLocalRing V E = centerLocalRing V B) :
    centerLocalRing V (normalizationChart E) = centerLocalRing V B := by
  refine (centerLocalRing_subset_of_subset
    (normalizationChart_subset_centerLocalRing hBf hT ?_)).antisymm ?_
  · rw [← h]
    exact Monomialization.subset_centerLocalRing V E
  · rw [← h]
    exact centerLocalRing_mono V (le_normalizationChart E)

/-- Let `Y` have its local rings in `X`. If `V` is in the closure of the locus of `U` where `F` is not principal, as seen on `Y`, then it is in this closure as seen on `X`. -/
theorem isInNonPrincipalClosure_of_hasLocalRingsIn {U Y X : Set (Subalgebra k K)} {F : Finset K}
    (hYX : HasLocalRingsIn Y X) {V : ValuationSubring K} (h : IsInNonPrincipalClosure V U Y F) :
    IsInNonPrincipalClosure V U X F := by
  obtain ⟨μ, hμ, C, hC, C', hC', hCV, hC'μ, hsub⟩ := h
  obtain ⟨A, hA, hAV, hCA⟩ := hYX C hC V hCV
  obtain ⟨A', hA', hA'μ, hC'A'⟩ := hYX C' hC' μ hC'μ
  refine ⟨μ, hμ, A, hA, A', hA', hAV, hA'μ, ?_⟩
  rw [← hCA, ← hC'A']
  exact hsub

end Models

/-! ### The bridge -/

section Bridge

/-- **The projective bridge from the factoriality of regular local rings.** Let `K` have dimension 4 over `k`, and let the local rings of the regular affine models of `K/k` be factorial (`RegularLocalUFD k K`, the theorem of Auslander and Buchsbaum). Then the kernel K1 over `k` gives its model form `WeakPrincipalizationFourModelProj k K`. This is Step 5 of the proof of Theorem 12.7.13 of Volume 9, with Lemmas 12.7.6 and 12.7.7. The docstring of the file gives the steps. -/
theorem weakPrincipalizationProjBridge_of_regularLocalUFD (hR : RegularLocalUFD k K)
    (htr : Algebra.trdeg k K = 4) : WeakPrincipalizationProjBridge k K := by
  classical
  intro hK1 X U F hX ⟨T, hXT⟩ hU hUX hreg hF
  -- A projective closure `Y` of `X`.
  obtain ⟨T'', h1'', hY, hXY, hYX⟩ := exists_projModel_hasLocalRingsIn hX hXT
  have hUY : HasLocalRingsIn U (projModel k T'') := hasLocalRingsIn_trans hUX hXY
  -- Steps 1 and 2.
  obtain ⟨T', h1', hT'⟩ := exists_extendModel_principal hK1 htr hX hXT hU hUX hreg hF
  -- Step 3: Lemma 12.7.6.
  obtain ⟨⟨hJ, hJU⟩, ⟨hJloc, -⟩, hJone⟩ :=
    lemmaSix_model_of_regularLocalUFD hR hU hreg h1' (one_ne_zero (α := K))
  have hJN : ∀ V : ValuationSubring K, ∀ D ∈ U, (∀ d : D, (d : K) ∈ V) →
      IsPrincipalAtCenter V D F → (1 : K) ∈ spanAt V D (traceGens D T') := by
    intro V D hD hDV hprin
    refine hJone V D hD hDV ?_
    obtain ⟨B, _, -, -, -, ⟨E, hE, hEV⟩, hloc, hiso⟩ := hT' V ⟨D, hD, hDV⟩
    obtain ⟨C, hC, t, ht, ht0, rfl⟩ := hE
    refine ⟨t, ht, ht0, fun g hg => ?_⟩
    rw [hiso D hD hDV hprin, ← hloc _ ⟨C, hC, t, ht, ht0, rfl⟩ hEV]
    exact Monomialization.subset_centerLocalRing V _ (Algebra.mem_sup_right (div_mem_projectiveChart hg t))
  -- Step 4: Lemma 12.7.7.
  obtain ⟨J', ⟨hJ', -⟩, -, hJ'eq, hJ'out⟩ :=
    lemmaSeven_blowupModel hY hU hUY hJ (fun D hD x hx => hJU D hD x hx) hJN
  -- Step 5: the ideal sheaf `J'` is a constant ideal up to a factor.
  obtain ⟨T₂, h1₂, hscale⟩ := exists_isScaledAtCenters_const h1'' hJ'
  have h1Z : (1 : K) ∈ T'' * T₂ := Finset.mem_mul.mpr ⟨1, h1'', 1, h1₂, one_mul 1⟩
  have hZsub : ∀ E ∈ projModel k (T'' * T₂), E ∈ blowupModel (projModel k T'') fun _ => T₂ := by
    intro E hE
    rw [projModel_mul] at hE
    obtain ⟨C, hC, P, ⟨t, ht, ht0, rfl⟩, rfl⟩ := hE
    exact ⟨C, hC, t, ht, ht0, rfl⟩
  have hstep : ∀ V : ValuationSubring K, ∀ E ∈ projModel k (T'' * T₂),
      (∀ e : E, (e : K) ∈ V) → ∃ E₁ ∈ blowupModel (projModel k T'') J',
        (∀ e : E₁, (e : K) ∈ V) ∧ centerLocalRing V E = centerLocalRing V E₁ := by
    intro V E hE hEV
    have hEb := hZsub E hE
    obtain ⟨C, hC, t, -, -, rfl⟩ := hZsub E hE
    have hCV : ∀ c : C, (c : K) ∈ V := fun c => hEV ⟨c, Algebra.mem_sup_left c.2⟩
    obtain ⟨E₁, hE₁, hE₁V⟩ := (isProperBirational_blowupModel hJ').2 V ⟨C, hC, hCV⟩
    exact ⟨E₁, hE₁, hE₁V, (centerLocalRing_blowupModel_eq_of_isScaledAtCenters hY
      (isIdealSheaf_const ⟨1, h1₂, one_ne_zero⟩) hscale hE₁ hEb hE₁V hEV).symm⟩
  -- Step 6: the normalization of `projModel k (T'' * T₂)`.
  have hAT : projectiveChart k T'' 1 ≤ Algebra.adjoin k ((T'' * T₂ : Finset K) : Set K) := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨x, hx, rfl⟩
    refine Algebra.subset_adjoin ?_
    show x / 1 ∈ ((T'' * T₂ : Finset K) : Set K)
    rw [div_one]
    exact Finset.mem_mul.mpr ⟨x, hx, 1, h1₂, mul_one x⟩
  have hZ : IsModel k (projModel k (T'' * T₂)) :=
    isModel_projModel h1Z (hY.2.2.1 _ ⟨1, h1'', one_ne_zero, rfl⟩) hAT
  have hW := isCompleteNormalModel_normalization hZ fun V hV => hasCenterOn_projModel h1Z hV
  have hNV : ∀ {V : ValuationSubring K} {E : Subalgebra k K},
      (∀ c : normalizationChart E, (c : K) ∈ V) → ∀ e : E, (e : K) ∈ V :=
    fun hC e => hC ⟨e, le_normalizationChart _ e.2⟩
  refine ⟨normalization (projModel k (T'' * T₂)), hW,
    ⟨T'' * T₂, isProjectiveNormal_normalization_projModel h1Z⟩, ?_, ?_, ?_⟩
  · -- The model dominates `X`.
    rintro _ ⟨E, hE, rfl⟩ V hCV
    have hEV := hNV hCV
    obtain ⟨C, hC, t, -, -, rfl⟩ := hZsub E hE
    have hC'V : ∀ c : C, (c : K) ∈ V := fun c => hEV ⟨c, Algebra.mem_sup_left c.2⟩
    obtain ⟨A, hA, -, hCA⟩ := hYX C hC V hC'V
    refine ⟨A, hA, fun a ha => ?_⟩
    have h : a ∈ centerLocalRing V C := by
      rw [hCA]
      exact Monomialization.subset_centerLocalRing V A ha
    exact centerLocalRing_mono V ((le_sup_left : C ≤ C ⊔ _).trans (le_normalizationChart _)) h
  · -- Regular centers over `U`, and `F` is principal there.
    intro V hV
    obtain ⟨B, hBV, hBf, hBreg, hBprin, -, hBloc, -⟩ := hT' V hV
    have hBT : IsIntegrallyClosed (centerLocalSubalgebra V B) :=
      isIntegrallyClosed_centerLocalSubalgebra_of_isRegular hBV hBreg
    have hWB : ∀ C ∈ normalization (projModel k (T'' * T₂)), (∀ c : C, (c : K) ∈ V) →
        centerLocalRing V C = centerLocalRing V B := by
      rintro _ ⟨E, hE, rfl⟩ hCV
      obtain ⟨E₁, hE₁, hE₁V, hEE₁⟩ := hstep V E hE (hNV hCV)
      obtain ⟨E₂, hE₂, hE₂V⟩ := (isProperBirational_blowupModel hJ).2 V hV
      obtain ⟨D, hD, hDV, hE₂D⟩ := hJloc E₂ hE₂ V hE₂V
      refine centerLocalRing_normalizationChart_eq hBf hBT ?_
      rw [hEE₁, hJ'eq V E₁ hE₁ E₂ hE₂ hE₁V hE₂V, hE₂D, hBloc D hD hDV]
    refine ⟨?_, fun C hC hCV => ?_⟩
    · have hk : ∀ c : k, algebraMap k K c ∈ V := by
        obtain ⟨A, -, hAV⟩ := hV
        exact fun c => hAV ⟨_, A.algebraMap_mem c⟩
      obtain ⟨C, hC, hCV⟩ := hW.2.2.1 V hk
      exact ⟨C, hC, hCV, isRegularLocalRing_of_centerLocalRing_eq hBV hCV (hWB C hC hCV).symm hBreg⟩
    · obtain ⟨f, hf, hf0, hg⟩ := hBprin
      refine ⟨f, hf, hf0, fun g hgF => ?_⟩
      rw [hWB C hC hCV]
      exact hg g hgF
  · -- Off the closure of the locus where `F` is not principal, the local rings are those of `X`.
    intro V hn C hC D hD hCV hDV
    obtain ⟨E, hE, rfl⟩ := hC
    obtain ⟨E₁, hE₁, hE₁V, hEE₁⟩ := hstep V E hE (hNV hCV)
    have hn' : ¬ IsInNonPrincipalClosure V U (projModel k T'') F := fun h =>
      hn (isInNonPrincipalClosure_of_hasLocalRingsIn hYX h)
    obtain ⟨C₀, hC₀, g, -, -, hE₁eq⟩ := id hE₁
    have hC₀V : ∀ c : C₀, (c : K) ∈ V := fun c => hE₁V ⟨c, by
      rw [hE₁eq]
      exact Algebra.mem_sup_left c.2⟩
    have h4 := hJ'out V hn' E₁ hE₁ C₀ hC₀ hE₁V hC₀V
    obtain ⟨A, hA, hAV, hC₀A⟩ := hYX C₀ hC₀ V hC₀V
    have hAD : centerLocalRing V A = centerLocalRing V D :=
      (centerLocalRing_subset_of_subset (hX.2.2.2 A hA D hD V hAV hDV)).antisymm
        (centerLocalRing_subset_of_subset (hX.2.2.2 D hD A hA V hDV hAV))
    have : IsIntegrallyClosed D := (hX.2.1 D hD).2
    refine centerLocalRing_normalizationChart_eq (hX.2.1 D hD).1.2
      (isIntegrallyClosed_centerLocalSubalgebra D hDV) ?_
    rw [hEE₁, h4, hC₀A, hAD]

end Bridge

/-! ### Corollaries -/

section Corollaries

/-- **The projective bridge in dimension 4 from the factoriality of regular local rings.** If `RegularLocalUFD k K` holds for each function field `K` of dimension 4 over each field `k` of characteristic `p`, then the projective bridge holds for all these fields (`WeakPrincipalizationProjBridgeFour p`). -/
theorem weakPrincipalizationProjBridgeFour_of_regularLocalUFD {p : ℕ}
    (hR : ∀ (k K : Type u) [Field k] [CharP k p] [Field K] [Algebra k K],
      IsFunctionField k K → Algebra.trdeg k K = 4 → RegularLocalUFD k K) :
    WeakPrincipalizationProjBridgeFour.{u} p :=
  fun k K _ _ _ _ hK htr => weakPrincipalizationProjBridge_of_regularLocalUFD (hR k K hK htr) htr

/-- **Target T8 over every field with no bridge hypothesis.** K1 and K2 over every field of characteristic `p`, and the factoriality of the regular local rings of the function fields of dimension 4, give `PatchFour p`. The projective bridge is a theorem here (`weakPrincipalizationProjBridge_of_regularLocalUFD`). -/
theorem patchFour_of_kernelsQP_allFields_of_regularLocalUFD {p : ℕ}
    (hK1 : WeakPrincipalizationFourQPAllFields.{u} p)
    (hR : ∀ (k K : Type u) [Field k] [CharP k p] [Field K] [Algebra k K],
      IsFunctionField k K → Algebra.trdeg k K = 4 → RegularLocalUFD k K)
    (hK2 : KernelTwoFourProjectiveAllFields.{u} p) : PatchFour.{u} p :=
  patchFour_of_kernelsQP_allFields hK1 (weakPrincipalizationProjBridgeFour_of_regularLocalUFD hR) hK2

end Corollaries

end Singularity.T8BridgeProj
