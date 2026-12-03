/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T8SchemeCharts
import Singularity.Valuation.T8BridgeGlue
import Singularity.Valuation.T8ModelSchemeCenter
import Singularity.Algebra.RegularIntegrallyClosed

/-!
# The model of a weak principalization over a regular model

This file is a part of the Lean work on Target T8. It proves one step of box S5b of milestone S16 (#686). It builds the model `W_U` over the regular open set `Ũ` in the proof of Theorem 12.14.14 of Volume 9 of the handbook.

Let `U` be a regular model of `K/k` with `trdeg_k K ≤ 4`, and let `F ⊆ K` be a finite set with a nonzero element. The kernel K1 gives a weak principalization `σ : W ⟶ U` of the trace ideal sheaf of `F` on the scheme of `U` (`T8BridgeScheme.exists_integral_weakPrincipalization`). The scheme `W` is integral and regular, and `σ` is proper and the identity in `K` on the stalks. Then `W` is a variety over `k`, and the charts of a finite affine cover of `W` form a Zariski model `W_U` (`T8SchemeCharts.exists_isModel_schemeModel`). This file proves that `W_U` has the properties that the gluing step needs (`exists_bridgeModel`).

* The charts of `W_U` are integrally closed, since the stalks of `W` are regular local rings.
* `W_U` dominates `U`, since `σ` is the identity in `K` on the stalks.
* Each valuation with a center on `U` has a regular center on `W_U`, since `σ` is proper and `W` is regular.
* The ideal that `F` generates is principal at each center on `W_U`, since it is principal in each stalk of `W`.
* At a valuation whose center on `U` is a point where `F` is principal, the local ring of `W_U` is the local ring of `U`, since `σ` is an isomorphism over the locus where `F` is principal.

## Main results

* `isCompatible_comp_of_isKMap`, `isCompatible_modelToSpec`: the map `W ⟶ Spec k` is compatible with the isomorphism of the function field of `W` with `K`.
* `coe_stalkSubalgebra`: the local ring of a point is the set of the values of the stalk.
* `exists_range_eq_centerLocalRing`: the center of a valuation on a chart is a point of the variety.
* `exists_mem_schemeModel_of_dominates`: a valuation that dominates a stalk contains a chart.
* `exists_bridgeModel`: the model `W_U` and its properties.

## References

* The handbook, Volume 9, Theorem 12.14.14 and Proposition 12.2.15.
-/

open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

namespace Singularity.T8BridgeModel

open T8Statements T8Join T8ModelGlue T8Models T8ModelSchemeData T8ModelSchemeSeparated
  T8ModelSchemeMaps T8ModelSchemeNormal T8TraceIdeal T8BridgeScheme T8BridgeProper
  T8ModelSchemeCenter T8SchemeCharts T8CompactnessIdeal

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

/-! ### The compatibility with `k` -/

section Compatible

/-- **A `K`-map keeps the compatibility with `k`.** Let `g : X ⟶ Spec k` be compatible with `e`, and let `σ : W ⟶ X` be the identity in `K` on the stalks. Then `σ ≫ g` is compatible with `eW`. -/
theorem isCompatible_comp_of_isKMap {X W : Scheme.{u}} [IsIntegral X] [IsIntegral W]
    {e : X.functionField ≃+* K} {eW : W.functionField ≃+* K} {g : X ⟶ Spec (CommRingCat.of k)}
    (hg : IsCompatible g e) {σ : W ⟶ X} (hσ : IsKMap (stalkValue eW) (stalkValue e) σ) :
    IsCompatible (σ ≫ g) eW := by
  intro c
  set s := g.appTop ((Scheme.ΓSpecIso (CommRingCat.of k)).inv c)
  have h₁ : (σ ≫ g).appTop ((Scheme.ΓSpecIso (CommRingCat.of k)).inv c) = σ.appTop s := by
    rw [Scheme.Hom.comp_appTop]
    rfl
  rw [h₁, ← stalkValue_genericPoint eW]
  have h₂ := (congrArg (stalkValue eW (genericPoint W))
    (Scheme.Hom.germ_stalkMap_apply σ ⊤ (genericPoint W) trivial s)).symm.trans
    (hσ (genericPoint W) _)
  refine h₂.trans ?_
  have h₃ := congrArg (fun φ : Γ(X, ⊤) →+* K => φ s)
    (stalkValue_germ e ⊤ (x := σ (genericPoint W)) trivial)
  refine h₃.trans ?_
  exact hg c

/-- The value of a global section at the generic point is the value of its germ at any point. -/
theorem apply_germ_eq_stalkValue {X : Scheme.{u}} [IsIntegral X] (e : X.functionField ≃+* K)
    (x : X) (s : Γ(X, ⊤)) :
    e (X.presheaf.germ ⊤ (genericPoint X) trivial s) =
      stalkValue e x (X.presheaf.germ ⊤ x trivial s) :=
  (RingHom.congr_fun (stalkValue_germ e ⊤ (x := x) trivial) s).symm

/-- **The scheme of a model is compatible with `k`.** For each chart `A`, the structure map of the scheme of a model `M` is compatible with the isomorphism `modelFunctionFieldEquiv hM A` of the function field with `K`. -/
theorem isCompatible_modelToSpec {M : Set (Subalgebra k K)} (hM : IsModel k M) (A : M) :
    IsCompatible (modelToSpec hM) (modelFunctionFieldEquiv hM A) := by
  intro c
  rw [apply_germ_eq_stalkValue _ (modelChartι hM A (zeroPrime (A : Subalgebra k K))),
    stalkValue_eq_modelValues hM A, ← isKMap_modelChartι hM A]
  refine (congrArg (specValues _ _)
    (Scheme.Hom.germ_stalkMap_apply (modelChartι hM A) ⊤ _ trivial _)).trans ?_
  refine (specValues_germ (A : Subalgebra k K) _ _).trans ?_
  have h₃ : (modelChartι hM A).appTop ((modelToSpec hM).appTop
      ((Scheme.ΓSpecIso (CommRingCat.of k)).inv c)) =
      (T8ModelScheme.structureMorphism (A : Subalgebra k K)).appTop
        ((Scheme.ΓSpecIso (CommRingCat.of k)).inv c) := by
    rw [← modelChartι_modelToSpec hM A, Scheme.Hom.comp_appTop]
    rfl
  refine (congrArg (fun z => (((Scheme.ΓSpecIso (CommRingCat.of (A : Subalgebra k K))).hom z :
    (A : Subalgebra k K)) : K)) h₃).trans ?_
  have h₄ := congrArg (fun φ => φ.hom ((Scheme.ΓSpecIso (CommRingCat.of k)).inv c))
    (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (algebraMap k (A : Subalgebra k K))))
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h₄
  rw [T8ModelScheme.structureMorphism, h₄]
  simp

end Compatible

/-! ### The charts of a variety and its points -/

section Charts

variable {X : Scheme.{u}} [IsIntegral X] {e : X.functionField ≃+* K}
  {f : X ⟶ Spec (CommRingCat.of k)}

/-- **The local ring of a point is the set of the values of the stalk.** -/
theorem coe_stalkSubalgebra (hk : IsCompatible f e) (x : X) :
    (stalkSubalgebra k e x : Set K) = Set.range (stalkValue e x) := by
  have : Nonempty (⊤ : X.Opens) := ⟨⟨x, trivial⟩⟩
  let B : Subalgebra k K :=
    { carrier := Set.range (stalkToK e x)
      mul_mem' := by
        rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
        exact ⟨a * b, map_mul _ _ _⟩
      add_mem' := by
        rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
        exact ⟨a + b, map_add _ _ _⟩
      algebraMap_mem' := fun c => ⟨X.presheaf.germ ⊤ x trivial (kMap f ⊤ c),
        (stalkToK_germ e ⊤ trivial _).trans (toK_kMap hk ⊤ c)⟩ }
  have h : stalkSubalgebra k e x = B :=
    le_antisymm (Algebra.adjoin_le fun _ hz => hz) Algebra.subset_adjoin
  rw [h]
  rfl

/-- **The center of a valuation on a chart is a point.** Let `B ⊆ V` be a chart of the model of a finite set `S` of affine open sets. Then the stalk at some point has the local ring of `B` at the center of `V` as its image in `K`. -/
theorem exists_range_eq_centerLocalRing (hk : IsCompatible f e) {S : Set X.Opens}
    (hSa : ∀ U ∈ S, IsAffineOpen U) {B : Subalgebra k K} (hB : B ∈ schemeModel k e S)
    {V : ValuationSubring K} (hBV : ∀ b : B, (b : K) ∈ V) :
    ∃ x : X, ((stalkValue e x).range : Set K) = centerLocalRing V B := by
  obtain ⟨U, hUS, hU, rfl⟩ := hB
  refine ⟨T8SchemeCharts.chartι hk (hSa U hUS)
    (⟨valuationCenter V (chart k e U) hBV, inferInstance⟩ : PrimeSpectrum (chart k e U)), ?_⟩
  rw [← coe_centerLocalSubalgebra, ← stalkSubalgebra_chartι_center hk (hSa U hUS) V hBV,
    coe_stalkSubalgebra hk]
  exact RingHom.coe_range _

/-- **A valuation that dominates a stalk contains a chart.** Let `S` be a finite affine cover. If `V` dominates the stalk at `x`, then `V` contains the chart of a member of `S` that contains `x`. -/
theorem exists_mem_schemeModel_of_dominates (hk : IsCompatible f e) {S : Set X.Opens}
    (hS : IsFiniteAffineCover X S) {V : ValuationSubring K} {x : X}
    (hV : Dominates V (stalkValue e x)) : ∃ B ∈ schemeModel k e S, ∀ b : B, (b : K) ∈ V := by
  obtain ⟨U, hUS, hxU⟩ := hS.2.2 x
  have hne : Nonempty U := ⟨⟨x, hxU⟩⟩
  have hx : x ∈ Set.range (T8SchemeCharts.chartι hk (hS.2.1 U hUS)) := by
    rw [range_chartι]
    exact hxU
  obtain ⟨P, rfl⟩ := hx
  refine ⟨chart k e U, ⟨U, hUS, hne, rfl⟩, fun b => ?_⟩
  have hb : (b : K) ∈ (stalkSubalgebra k e (T8SchemeCharts.chartι hk (hS.2.1 U hUS) P) :
      Set K) := by
    rw [stalkSubalgebra_chartι hk (hS.2.1 U hUS) P]
    exact le_localSubalgebra _ P b.2
  rw [coe_stalkSubalgebra hk] at hb
  obtain ⟨z, hz⟩ := hb
  rw [← hz]
  exact hV.1 z

end Charts

/-! ### The model over the regular open set -/

section Model

/-- **The model `W_U` of Theorem 12.14.14.** Let `U` be a regular model of `K/k` with `trdeg_k K ≤ 4`, and let `F ⊆ K` be a finite set with a nonzero element. With the kernel K1, there is a model `W` with these properties.
* The charts of `W` are integrally closed.
* `W` dominates `U`.
* Each valuation with a center on `U` has a regular center on `W`, and `F` is principal at each center of this valuation on `W`.
* Let `V` have a center on `U` where `F` is principal. Then the local ring of `W` at the center of `V` is the local ring of `U`.

The model `W` is given by the charts of a finite affine cover of a weak principalization `σ : W ⟶ U` of the trace ideal sheaf of `F`. -/
theorem exists_bridgeModel (hK1 : WeakPrincipalizationFour k) (htr : Algebra.trdeg k K ≤ 4)
    {U : Set (Subalgebra k K)} {F : Finset K} (hU : IsModel k U) (hUreg : IsRegularModel U)
    (hF : ∃ f ∈ F, f ≠ 0) :
    ∃ W : Set (Subalgebra k K), IsModel k W ∧ (∀ A ∈ W, IsIntegrallyClosed A) ∧
      ModelDominates W U ∧
      (∀ V : ValuationSubring K, HasCenterOn V U → HasRegularCenterOn V W ∧
        ∀ C ∈ W, (∀ c : C, (c : K) ∈ V) → IsPrincipalAtCenter V C F) ∧
      ∀ V : ValuationSubring K,
        (∀ A ∈ U, (∀ a : A, (a : K) ∈ V) → IsPrincipalAtCenter V A F) →
        ∀ C ∈ W, ∀ B ∈ U, (∀ c : C, (c : K) ∈ V) → (∀ b : B, (b : K) ∈ V) →
          centerLocalRing V C = centerLocalRing V B := by
  obtain ⟨A₀, hA₀⟩ := hU.1
  let A : U := ⟨A₀, hA₀⟩
  obtain ⟨Ws, σ, hWs, eW, hσ, hK, hP⟩ :=
    exists_integral_weakPrincipalization hU hK1 hUreg htr A hF
  have := hσ.proper
  have hk : IsCompatible (σ ≫ modelToSpec hU) eW :=
    isCompatible_comp_of_isKMap (isCompatible_modelToSpec hU A) hK
  obtain ⟨S, hS, hW⟩ := exists_isModel_schemeModel hk
  have hNorm : IsNormalScheme Ws := fun w => by
    have := (hP w).2
    exact ⟨Singularity.Algebra.isDomain_of_isRegularLocalRing _,
      Singularity.Algebra.isIntegrallyClosed_of_isRegularLocalRing _⟩
  refine ⟨schemeModel k eW S, hW, isNormalModel_schemeModel hk hNorm hS.2.1, ?_, ?_, ?_⟩
  · -- `W` dominates `U`.
    intro B hB V hBV
    obtain ⟨w, hw⟩ := exists_range_eq_centerLocalRing hk hS.2.1 hB hBV
    obtain ⟨A', y, hy⟩ : ∃ (A' : U) (y : Spec (CommRingCat.of (A' : Subalgebra k K))),
        modelChartι hU A' y = σ w :=
      T8ModelSchemeData.exists_chartι_eq (fun A : U => (A : Subalgebra k K)) (fg_of_isModel hU)
        (σ w)
    refine ⟨A', A'.2, fun z hz => ?_⟩
    have h₁ : z ∈ (modelLocalRing hU (σ w) : Set K) := by
      rw [← hy, modelLocalRing_modelChartι]
      exact le_localSubalgebra _ (T8ModelSchemeGlue.prime y) hz
    rw [← range_stalkValue hU A] at h₁
    rw [← hw]
    exact range_stalkValue_le_of_isKMap hK w h₁
  · -- Regular centers, and the principal ideal at the centers.
    rintro V ⟨B, hB, hBV⟩
    refine ⟨?_, fun C hC hCV => ?_⟩
    · obtain ⟨w, -, hwV, -⟩ := exists_center_modelCenter hU A hK ⟨B, hB⟩ V hBV
      obtain ⟨B', hB', hB'V⟩ := exists_mem_schemeModel_of_dominates hk hS hwV
      exact ⟨B', hB', hB'V, isRegularModel_schemeModel hk hσ.regular hS.2.1 B' hB'
        ⟨valuationCenter V B' hB'V, inferInstance⟩⟩
    · obtain ⟨w, hw⟩ := exists_range_eq_centerLocalRing hk hS.2.1 hC hCV
      obtain ⟨f₀, hf₀, hf0, hg⟩ := (hP w).1
      refine ⟨f₀, hf₀, hf0, fun g hgF => ?_⟩
      rw [← hw]
      exact hg g hgF
  · -- Over the locus where `F` is principal, `W` has the local rings of `U`.
    intro V hprin C hC B hB hCV hBV
    obtain ⟨w, hw⟩ := exists_range_eq_centerLocalRing hk hS.2.1 hC hCV
    have hwV : Dominates V (stalkValue eW w) :=
      dominates_of_range_eq_centerLocalRing (stalkValue_injective eW w) hCV hw
    have hσV : Dominates V (stalkValue (modelFunctionFieldEquiv hU A) (σ w)) := by
      refine ⟨fun y => ?_, fun y hy => ?_⟩
      · rw [← hK w y]
        exact hwV.1 _
      · rw [← hK w y]
        exact hwV.2 _ fun hu => hy (isUnit_of_map_unit (σ.stalkMap w).hom y hu)
    obtain ⟨A₂, h₂, hσw⟩ := (dominates_iff_exists_eq_modelCenter hU A).mp hσV
    have hr₂ := range_stalkValue_modelCenter hU A A₂ V h₂
    rw [← hσw] at hr₂
    obtain ⟨O, hO, hiso⟩ := hσ.isIso_over
    have hmem : σ w ∈ O := by
      rw [← SetLike.mem_coe, hO, invertibleLocus_modelTraceIdealSheaf]
      show IsPrincipalIn (stalkValue (modelFunctionFieldEquiv hU A) (σ w)) F
      obtain ⟨f₀, hf₀, hf0, hg⟩ := hprin A₂ A₂.2 h₂
      refine ⟨f₀, hf₀, hf0, fun g hgF => ?_⟩
      have h := hg g hgF
      rw [← hr₂] at h
      exact h
    have h₃ := range_stalkValue_eq_of_isIso hK O hmem
    rw [← hw, ← centerLocalRing_eq_of_isModel hU A₂.2 hB h₂ hBV, ← hr₂, h₃]

end Model

end Singularity.T8BridgeModel
