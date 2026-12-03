/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T8ModelSchemeMaps
import Singularity.Valuation.T8BridgeProper

/-!
# The centers of valuations on the scheme of a model

This file is a part of the Lean work on Target T8. It proves one step of box S5b of milestone S16 (#686). It is part 1 of the dictionary between the models of Zariski and schemes, Proposition 12.14.5 of Volume 9 of the handbook. The file `Singularity/Valuation/T8ModelSchemeData.lean` glues the charts `Spec A` of a model `M` into one scheme, the scheme of the model. This file shows that the stalk of this scheme at a point is the local ring of the point, as a subring of `K`. It then matches the points of the scheme with the centers of valuations.

There are two ways to see a stalk of the scheme of a model in `K`. The first is `Singularity.T8ModelSchemeMaps.modelValues`, built from the charts. The second is `Singularity.T8TraceIdeal.stalkValue e`, the map to the function field followed by an isomorphism `e` of the function field with `K`. The file `Singularity/Valuation/T8ModelSchemeSeparated.lean` builds such an isomorphism `modelFunctionFieldEquiv hM A` from a chart `A`. The two ways agree (`stalkValue_modelFunctionFieldEquiv`). The proof compares the two maps on the sections over the open set of a chart. The value of a section at a point of the chart is the section itself, an element of `A`, at each point. The stalk is a localization of the sections, so the two maps agree. In particular the isomorphism of the function field with `K` does not depend on the chart (`modelFunctionFieldEquiv_eq`).

Let `A ⊆ V` be a chart, for a valuation ring `V` of `K`. The center of `V` on the scheme is the image in the scheme of the prime `m_V ∩ A` of `A` (`modelCenter`). Its stalk is the local ring of `A` at the center of `V` (`range_stalkValue_modelCenter`). This is the hypothesis `hx` of `Singularity.T8BridgeProper.exists_center_of_universallyClosed`. Conversely, if `V` dominates the stalk at a point `x` of the chart `Spec A`, then `A ⊆ V` and `x` is the center of `V` (`eq_modelCenter_of_dominates`). So a valuation has a center on the model if and only if it dominates the stalk at a point of the scheme (`hasCenterOn_iff_exists_dominates`).

## Main definitions

* `modelCenter hM A V h`: the center of `V` on the scheme of a model, for a chart `A ⊆ V`.

## Main results

* `stalkValue_modelFunctionFieldEquiv`: the values of the stalks through the function field are the values from the charts.
* `modelFunctionFieldEquiv_eq`: the isomorphism of the function field with `K` does not depend on the chart.
* `range_stalkValue`: the stalk at a point is its local ring in `K`.
* `range_stalkValue_modelCenter`: the stalk at the center of `V` is the local ring of `A` at the center of `V`.
* `exists_center_modelCenter`: `Singularity.T8BridgeProper.exists_center_of_universallyClosed` for the scheme of a model.
* `eq_modelCenter_of_dominates`: if `V` dominates the stalk at a point of a chart `A`, then `A ⊆ V` and the point is the center of `V`.
* `dominates_iff_exists_eq_modelCenter`: `V` dominates the stalk at `x` if and only if `x` is the center of `V` on a chart.
* `hasCenterOn_iff_exists_dominates`: `V` has a center on the model if and only if it dominates the stalk at a point.

## The choices

The domination is `Singularity.T8BridgeProper.Dominates`, a property of a ring map to `K`. The values of the stalks are those of `Singularity.T8TraceIdeal.stalkValue`, for the isomorphism `modelFunctionFieldEquiv hM A'` of any chart `A'`. The stalk is a localization of the sections over an affine open set by `AlgebraicGeometry.IsAffineOpen.isLocalization_stalk` of Mathlib. The open set is the image of a chart.

## References

* [Har] R. Hartshorne, *Algebraic geometry*, Graduate Texts in Mathematics 52, 1977, Chapter II, Section 4.
* [ZS60] O. Zariski and P. Samuel, *Commutative algebra, Volume II*, 1960, Chapter VI, Section 17.
* The handbook, Volume 9, Proposition 12.14.5, part 1.
-/

open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

namespace Singularity.T8ModelSchemeCenter

open T8Statements T8CompactnessIdeal T8ModelGlue T8ModelSchemeGlue T8ModelSchemeData
  T8ModelSchemeSeparated T8ModelSchemeMaps T8TraceIdeal T8BridgeScheme T8BridgeProper

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

/-! ### The values of the stalks -/

section Values

/-- A family of values in `K` does not change when a point is replaced by an equal point. -/
theorem values_stalkCongr {X : Scheme.{u}} (v : ∀ x : X, X.presheaf.stalk x →+* K) {x x' : X}
    (h : x = x') (s : X.presheaf.stalk x) :
    v x' ((X.presheaf.stalkCongr (.of_eq h)).hom s) = v x s := by
  subst h
  simp [TopCat.Presheaf.stalkCongr, TopCat.Presheaf.stalkSpecializes_refl]

variable {M : Set (Subalgebra k K)} (hM : IsModel k M)

/-- Each point of a chart lies over the image of the chart. -/
theorem top_le_preimage_opensRange (A : M) :
    (⊤ : (Spec (CommRingCat.of (A : Subalgebra k K))).Opens) ≤
      modelChartι hM A ⁻¹ᵁ (modelChartι hM A).opensRange :=
  fun y _ => ⟨y, rfl⟩

/-- **The value of a section over a chart.** Let `t` be a section over the image of the chart `Spec A`. At each point of this image, the value of the germ of `t` is `t` itself, as an element of `A`. -/
theorem modelValues_germ (A : M) (t : Γ(modelScheme hM, (modelChartι hM A).opensRange))
    {x : modelScheme hM} (hx : x ∈ (modelChartι hM A).opensRange) :
    modelValues hM x ((modelScheme hM).presheaf.germ _ x hx t) =
      (((Scheme.ΓSpecIso (CommRingCat.of (A : Subalgebra k K))).hom
        ((Spec (CommRingCat.of (A : Subalgebra k K))).presheaf.map
          (homOfLE (top_le_preimage_opensRange hM A)).op ((modelChartι hM A).app _ t)) :
            (A : Subalgebra k K)) : K) := by
  have hx' : ∃ y, modelChartι hM A y = x := hx
  obtain ⟨y, rfl⟩ := hx'
  rw [← isKMap_modelChartι hM A y, Scheme.Hom.germ_stalkMap_apply,
    ← TopCat.Presheaf.germ_res_apply _ (homOfLE (top_le_preimage_opensRange hM A)) y trivial,
    specValues_germ]

/-- At the generic point, the values through the function field are the values from the charts. -/
theorem stalkValue_genericPoint_eq (A' : M)
    (z : (modelScheme hM).presheaf.stalk (genericPoint (modelScheme hM))) :
    stalkValue (modelFunctionFieldEquiv hM A') (genericPoint (modelScheme hM)) z =
      modelValues hM (genericPoint (modelScheme hM)) z := by
  rw [stalkValue_genericPoint]
  have h := genericPoint_modelScheme hM A'
  change specValues (A' : Subalgebra k K) (zeroPrime (A' : Subalgebra k K))
    ((modelChartι hM A').stalkMap _ (((modelScheme hM).presheaf.stalkCongr (.of_eq h)).hom z)) = _
  rw [isKMap_modelChartι, values_stalkCongr (modelValues hM) h]

/-- **The values through the function field are the values from the charts.** For each chart `A'`, the values of the stalks of the scheme of a model through the isomorphism `modelFunctionFieldEquiv hM A'` of the function field with `K` are the values `modelValues hM` from the charts. The stalk at a point of a chart is a localization of the sections over the image of the chart, and the two maps agree on these sections. -/
theorem stalkValue_eq_modelValues (A' : M) (x : modelScheme hM) :
    stalkValue (modelFunctionFieldEquiv hM A') x = modelValues hM x := by
  obtain ⟨A, y, rfl⟩ : ∃ A y, modelChartι hM A y = x :=
    exists_chartι_eq (fun A : M => (A : Subalgebra k K)) (fg_of_isModel hM) x
  set U := (modelChartι hM A).opensRange
  have hU : IsAffineOpen U := isAffineOpen_opensRange (modelChartι hM A)
  have hx : modelChartι hM A y ∈ U := ⟨y, rfl⟩
  have hξ : genericPoint (modelScheme hM) ∈ U :=
    ⟨zeroPrime _, (genericPoint_modelScheme hM A).symm⟩
  have key : ∀ t, stalkValue (modelFunctionFieldEquiv hM A') _
      ((modelScheme hM).presheaf.germ U _ hx t) =
      modelValues hM _ ((modelScheme hM).presheaf.germ U _ hx t) := by
    intro t
    have h1 := congrArg (fun g => g t) (stalkValue_germ (modelFunctionFieldEquiv hM A') U hx)
    simp only [RingHom.comp_apply] at h1
    rw [h1, modelValues_germ hM A t hx, ← modelValues_germ hM A t hξ,
      ← stalkValue_genericPoint_eq hM A', stalkValue_genericPoint]
    rfl
  let := (modelScheme hM).presheaf.algebra_section_stalk (⟨_, hx⟩ : U)
  have := hU.isLocalization_stalk ⟨_, hx⟩
  refine IsLocalization.ringHom_ext (hU.primeIdealOf ⟨_, hx⟩).asIdeal.primeCompl
    (RingHom.ext fun t => ?_)
  simp only [RingHom.comp_apply]
  exact key t

/-- The values of the stalks through the function field are the values from the charts, as families. -/
theorem stalkValue_modelFunctionFieldEquiv (A' : M) :
    stalkValue (modelFunctionFieldEquiv hM A') = modelValues hM :=
  funext (stalkValue_eq_modelValues hM A')

/-- **The isomorphism of the function field with `K` does not depend on the chart.** -/
theorem modelFunctionFieldEquiv_eq (A B : M) :
    modelFunctionFieldEquiv hM A = modelFunctionFieldEquiv hM B := by
  ext z
  rw [← stalkValue_genericPoint, ← stalkValue_genericPoint, stalkValue_eq_modelValues,
    stalkValue_eq_modelValues]

/-- The image of the values from the charts at a point is the local ring of the point in `K`. -/
theorem range_modelValues (x : modelScheme hM) :
    ((modelValues hM x).range : Set K) = modelLocalRing hM x := by
  obtain ⟨A, y, rfl⟩ : ∃ A y, modelChartι hM A y = x :=
    exists_chartι_eq (fun A : M => (A : Subalgebra k K)) (fg_of_isModel hM) x
  rw [modelLocalRing_modelChartι]
  ext z
  constructor
  · rintro ⟨s, rfl⟩
    rw [← isKMap_modelChartι hM A y s]
    exact (stalkEquiv _ y _).2
  · intro hz
    obtain ⟨s, hs⟩ := ((ConcreteCategory.isIso_iff_bijective
      ((modelChartι hM A).stalkMap y)).mp inferInstance).2 ((stalkEquiv _ y).symm ⟨z, hz⟩)
    refine ⟨s, ?_⟩
    rw [← isKMap_modelChartι hM A y s, hs, specValues_apply, RingEquiv.apply_symm_apply]

/-- **The stalk at a point is its local ring.** For each chart `A'`, the image of the stalk at `x` in `K`, through the isomorphism `modelFunctionFieldEquiv hM A'`, is the local ring of `x` in `K`. -/
theorem range_stalkValue (A' : M) (x : modelScheme hM) :
    ((stalkValue (modelFunctionFieldEquiv hM A') x).range : Set K) = modelLocalRing hM x := by
  rw [stalkValue_eq_modelValues, range_modelValues]

end Values

/-! ### The center of a valuation -/

section Center

variable {M : Set (Subalgebra k K)} (hM : IsModel k M)

/-- **The center of a valuation on the scheme of a model.** For a chart `A ⊆ V`, the image in the scheme of the prime `m_V ∩ A` of `A`. -/
noncomputable def modelCenter (A : M) (V : ValuationSubring K)
    (h : ∀ a : (A : Subalgebra k K), (a : K) ∈ V) : modelScheme hM :=
  modelChartι hM A (centerPoint V (A : Subalgebra k K) h)

/-- The local ring of the center of `V` is the local ring of `A` at the center of `V`. -/
theorem modelLocalRing_modelCenter (A : M) (V : ValuationSubring K)
    (h : ∀ a : (A : Subalgebra k K), (a : K) ∈ V) :
    (modelLocalRing hM (modelCenter hM A V h) : Set K) =
      centerLocalRing V (A : Subalgebra k K) := by
  rw [centerLocalRing_eq V (A : Subalgebra k K) h]
  exact congrArg (fun S : Subalgebra k K => (S : Set K))
    (modelLocalRing_modelChartι hM A (centerPoint V (A : Subalgebra k K) h))

/-- **The stalk at the center of a valuation.** For a chart `A ⊆ V` and each chart `A'`, the image in `K` of the stalk at the center of `V` is the local ring of `A` at the center of `V`. -/
theorem range_stalkValue_modelCenter (A' A : M) (V : ValuationSubring K)
    (h : ∀ a : (A : Subalgebra k K), (a : K) ∈ V) :
    ((stalkValue (modelFunctionFieldEquiv hM A') (modelCenter hM A V h)).range : Set K) =
      centerLocalRing V (A : Subalgebra k K) := by
  rw [range_stalkValue, modelLocalRing_modelCenter]

/-- A valuation ring `V` dominates the stalk at its center on a chart `A ⊆ V`. -/
theorem dominates_modelCenter (A' A : M) (V : ValuationSubring K)
    (h : ∀ a : (A : Subalgebra k K), (a : K) ∈ V) :
    Dominates V (stalkValue (modelFunctionFieldEquiv hM A') (modelCenter hM A V h)) :=
  dominates_of_range_eq_centerLocalRing (stalkValue_injective _ _) h
    (range_stalkValue_modelCenter hM A' A V h)

/-- **Centers lift to a universally closed `K`-map to the scheme of a model.** Let `σ : W ⟶ X` be a universally closed map of integral schemes to the scheme `X` of a model, that is the identity in `K` on the stalks. Let `A ⊆ V` be a chart. Then there is a point `w` of `W` over the center of `V` on `X`, such that `V` dominates the stalk at `w`, and this stalk contains the local ring of `A` at the center of `V`. If `σ` is an isomorphism over an open set that contains the center, the stalk at `w` is this local ring. -/
theorem exists_center_modelCenter {W : Scheme.{u}} [IsIntegral W] {eW : W.functionField ≃+* K}
    {σ : W ⟶ modelScheme hM} [UniversallyClosed σ] (A' : M)
    (hσ : IsKMap (stalkValue eW) (stalkValue (modelFunctionFieldEquiv hM A')) σ) (A : M)
    (V : ValuationSubring K) (h : ∀ a : (A : Subalgebra k K), (a : K) ∈ V) :
    ∃ w : W, σ w = modelCenter hM A V h ∧ Dominates V (stalkValue eW w) ∧
      centerLocalRing V (A : Subalgebra k K) ⊆ ((stalkValue eW w).range : Set K) ∧
      ∀ (O : (modelScheme hM).Opens) [IsIso (σ ∣_ O)], modelCenter hM A V h ∈ O →
        ((stalkValue eW w).range : Set K) = centerLocalRing V (A : Subalgebra k K) :=
  exists_center_of_universallyClosed hσ h (range_stalkValue_modelCenter hM A' A V h)

end Center

/-! ### The converse -/

section Converse

/-- **A dominated local ring of a chart is the local ring at the center.** Let `φ : R → K` be an injective ring map whose image is the local ring `A_P` of a chart `A` at a prime `P`. If `V` dominates `φ`, then `A ⊆ V` and `P` is the center `m_V ∩ A` of `V`. -/
theorem eq_centerPoint_of_dominates {R : Type*} [CommRing R] {φ : R →+* K}
    {V : ValuationSubring K} {A : Subalgebra k K} {P : PrimeSpectrum A}
    (hrange : (φ.range : Set K) = localSubalgebra A P) (hV : Dominates V φ) :
    ∃ h : ∀ a : A, (a : K) ∈ V, P = centerPoint V A h := by
  have hmem : ∀ z ∈ localSubalgebra A P, z ∈ V := by
    intro z hz
    have hz' : z ∈ (φ.range : Set K) := hrange ▸ hz
    obtain ⟨s, rfl⟩ := hz'
    exact hV.1 s
  have hAV : ∀ a : A, (a : K) ∈ V := fun a => hmem _ (le_localSubalgebra A P a.2)
  refine ⟨hAV, PrimeSpectrum.ext (Ideal.ext fun a => ?_)⟩
  change a ∈ P.asIdeal ↔ a ∈ valuationCenter V A hAV
  constructor
  · intro ha
    rw [mem_valuationCenter_iff']
    have ha' : (a : K) ∈ (φ.range : Set K) := hrange ▸ le_localSubalgebra A P a.2
    obtain ⟨s, hs⟩ := ha'
    rw [← hs]
    refine hV.2 s fun hu => ?_
    obtain ⟨u, rfl⟩ := hu
    have h1 : φ ↑u * φ ↑u⁻¹ = 1 := by rw [← map_mul, Units.mul_inv, map_one]
    rw [hs] at h1
    have hinv : (a : K)⁻¹ ∈ (φ.range : Set K) := ⟨_, eq_inv_of_mul_eq_one_right h1⟩
    rw [hrange] at hinv
    exact (not_mem_iff_inv_mem A P).mpr ⟨left_ne_zero_of_mul_eq_one h1, hinv⟩ ha
  · intro ha
    by_contra hP
    obtain ⟨h0, hinv⟩ := (not_mem_iff_inv_mem A P).mp hP
    exact not_mem_valuationCenter_of_inv_mem h0 (hmem _ hinv) ha

variable {M : Set (Subalgebra k K)} (hM : IsModel k M)

/-- **A dominated point of a chart is the center.** Let `x` be a point of the chart `Spec A` of the scheme of a model. If `V` dominates the stalk at `x`, then `A ⊆ V` and `x` is the center of `V`. -/
theorem eq_modelCenter_of_dominates (A' : M) {V : ValuationSubring K} {x : modelScheme hM}
    (hV : Dominates V (stalkValue (modelFunctionFieldEquiv hM A') x)) (A : M)
    {y : Spec (CommRingCat.of (A : Subalgebra k K))} (hy : modelChartι hM A y = x) :
    ∃ h : ∀ a : (A : Subalgebra k K), (a : K) ∈ V, x = modelCenter hM A V h := by
  subst hy
  have hrange : ((stalkValue (modelFunctionFieldEquiv hM A') (modelChartι hM A y)).range :
      Set K) = localSubalgebra (A : Subalgebra k K) (prime y) := by
    rw [range_stalkValue, modelLocalRing_modelChartι]
  obtain ⟨h, hP⟩ := eq_centerPoint_of_dominates hrange hV
  exact ⟨h, by rw [modelCenter, ← hP]⟩

/-- If `V` dominates the stalk at a point `x` of the chart `Spec A`, then `A ⊆ V` and the stalk at `x` is the local ring of `A` at the center of `V`. -/
theorem range_stalkValue_of_dominates (A' : M) {V : ValuationSubring K} {x : modelScheme hM}
    (hV : Dominates V (stalkValue (modelFunctionFieldEquiv hM A') x)) (A : M)
    {y : Spec (CommRingCat.of (A : Subalgebra k K))} (hy : modelChartι hM A y = x) :
    ∃ _ : ∀ a : (A : Subalgebra k K), (a : K) ∈ V,
      ((stalkValue (modelFunctionFieldEquiv hM A') x).range : Set K) =
        centerLocalRing V (A : Subalgebra k K) := by
  obtain ⟨h, rfl⟩ := eq_modelCenter_of_dominates hM A' hV A hy
  exact ⟨h, range_stalkValue_modelCenter hM A' A V h⟩

/-- **The dominated points are the centers.** A valuation ring `V` dominates the stalk at a point `x` of the scheme of a model if and only if `x` is the center of `V` on a chart `A ⊆ V`. -/
theorem dominates_iff_exists_eq_modelCenter (A' : M) {V : ValuationSubring K}
    {x : modelScheme hM} :
    Dominates V (stalkValue (modelFunctionFieldEquiv hM A') x) ↔
      ∃ (A : M) (h : ∀ a : (A : Subalgebra k K), (a : K) ∈ V), x = modelCenter hM A V h := by
  constructor
  · intro hV
    obtain ⟨A, y, hy⟩ : ∃ A y, modelChartι hM A y = x :=
      exists_chartι_eq (fun A : M => (A : Subalgebra k K)) (fg_of_isModel hM) x
    obtain ⟨h, hx⟩ := eq_modelCenter_of_dominates hM A' hV A hy
    exact ⟨A, h, hx⟩
  · rintro ⟨A, h, rfl⟩
    exact dominates_modelCenter hM A' A V h

/-- **A valuation has a center on a model if and only if it dominates a stalk.** A valuation ring `V` contains a chart of the model `M` if and only if `V` dominates the stalk at a point of the scheme of `M`. -/
theorem hasCenterOn_iff_exists_dominates (A' : M) {V : ValuationSubring K} :
    HasCenterOn V M ↔
      ∃ x : modelScheme hM, Dominates V (stalkValue (modelFunctionFieldEquiv hM A') x) := by
  constructor
  · rintro ⟨A, hA, h⟩
    exact ⟨_, dominates_modelCenter hM A' ⟨A, hA⟩ V h⟩
  · rintro ⟨x, hV⟩
    obtain ⟨A, h, -⟩ := (dominates_iff_exists_eq_modelCenter hM A').mp hV
    exact ⟨A, A.2, h⟩

end Converse

end Singularity.T8ModelSchemeCenter
