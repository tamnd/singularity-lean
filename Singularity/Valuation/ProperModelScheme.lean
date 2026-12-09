/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.Valuation.AffineCenter
import Singularity.Monomialization.Valuation.ModelLimit
import Singularity.Valuation.T8ModelSchemeProper
import Singularity.Valuation.T8ModelSchemeCenter

/-!
# The scheme of a proper model of Zariski and Samuel

The proper models of Zariski and Samuel that `Singularity/Monomialization/Valuation/ModelLimit.lean` uses for Proposition 4.2.5 of Volume 10 of the handbook are finite sets of affine models in `K` (`Singularity.Monomialization.IsProperModel`). This file glues the spectra of the charts of such a model into a scheme, and shows that the scheme is an integral variety, proper over `k`, with function field `K`. Its points are the points of the model (`Singularity.Monomialization.ModelPoint`), and the centre of a valuation `V` of `K/k` on the scheme is the point `centerPoint 𝒜 V` of the model.

The gluing and the valuative criterion are not proved again here. The Lean work on Target T8 glues the charts of a model in the sense of `Singularity.T8Statements.IsModel` (`Singularity.T8ModelSchemeData.modelScheme`) and proves that the scheme of a complete model is proper (`Singularity.T8ModelSchemeProper.isProper_modelToSpec`). A proper model of Zariski and Samuel is a complete model in this sense, and conversely (`IsProperModel.isCompleteModel`, `IsProperModel.of_isCompleteModel`). The two conditions are the same: a valuation ring of `K` that contains a chart contains `k`, so it is a point of `ZR(K/k)`.

## Main results

* `IsProperModel.isModel`, `IsProperModel.isCompleteModel`, `IsProperModel.of_isCompleteModel`, `isProperModel_iff_isCompleteModel`: a proper model of Zariski and Samuel is a complete model of Target T8, and conversely.
* `ProperModel.scheme`, `ProperModel.toSpec`, `ProperModel.chartι`: the scheme glued from the charts `Spec A`, its structure morphism to `Spec k`, and the open immersions of the charts. The charts cover the scheme (`ProperModel.exists_chartι_eq`), and on a chart the structure morphism is the map `Spec A ⟶ Spec k` (`ProperModel.chartι_toSpec`).
* `ProperModel.isIntegral_scheme`, `ProperModel.isVariety_scheme`, `ProperModel.isProper_toSpec`: the scheme is an integral variety, proper over `k`.
* `ProperModel.functionFieldEquiv`, `ProperModel.functionFieldEquiv_eq`: the function field of the scheme is `K`, through any chart, and the isomorphism does not depend on the chart.
* `ProperModel.localRing_injective`, `ProperModel.toModelPoint_bijective`, `ProperModel.modelPointEquiv`: a point of the scheme is determined by its local ring in `K`, and these local rings are the points of the model.
* `ProperModel.center`, `ProperModel.localRing_center`, `ProperModel.toModelPoint_center`, `ProperModel.dominates_iff_eq_center`: the centre of `V` on the scheme is the only point whose stalk `V` dominates, and it is the point `centerPoint 𝒜 V` of the model.
* `ProperModel.isCenter_iff_eq_center`, `ProperModel.existsUnique_isCenter`: the centre of `V` is its only centre on the scheme in the sense of `Singularity.Scheme.IsCenter`, for `V` as a valuation ring of the function field.

## The choices

The Target T8 files take the universe of `k` and `K` to be the universe of the scheme, so this file takes `k` and `K` in one universe `u`. A chart is a `k`-subalgebra `A` with a proof that `A` is a chart, not an element of the subtype of charts. The scheme, its structure morphism, its charts, its function field and its local rings are abbreviations for the Target T8 objects, so the instances of Target T8 apply to them.

The Target T8 files import modules of the archive, so this file is not part of the main line, and the files of `Singularity/Monomialization` cannot import it.

## What is not proved

We do not show that the bijection between the points of the scheme and the points of the model is a homeomorphism. We do not compare the morphisms of schemes between the schemes of two proper models with the relation `𝒜 ≤ ℬ` of `Singularity.Monomialization.ProperModel`.

## References

* [ZS60] O. Zariski and P. Samuel, *Commutative algebra, Volume II*, 1960, Chapter VI, Section 17.
* The handbook, Volume 10, Proposition 4.2.5, and Volume 9, Proposition 12.14.5.
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace Singularity.Monomialization

open T8Statements T8FundamentalLocus

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

/-- A valuation ring of `K` that contains a `k`-subalgebra of `K` contains `k`. -/
theorem algebraMap_mem_of_forall_mem {A : Subalgebra k K} {V : ValuationSubring K}
    (h : ∀ a : A, (a : K) ∈ V) (c : k) : algebraMap k K c ∈ V :=
  h (algebraMap k A c)

/-- A chart in the valuation ring of a point `V` of `ZR(K/k)` lies in `V`. -/
theorem forall_mem_of_le_pointSubalgebra {A : Subalgebra k K} {V : ZariskiRiemann k K}
    (h : A ≤ pointSubalgebra V) (a : A) : (a : K) ∈ V.toValuationSubring :=
  mem_pointSubalgebra.mp (h a.2)

namespace IsProperModel

variable {𝒜 : Finset (Subalgebra k K)}

/-- **A proper model of Zariski and Samuel is a model of Target T8.** A valuation ring that contains two charts contains `k`, so it is a point of `ZR(K/k)`, and the charts give the same local ring at its centre. -/
theorem isModel (h : IsProperModel 𝒜) : IsModel k (𝒜 : Set (Subalgebra k K)) := by
  refine ⟨?_, 𝒜.finite_toSet, h.isAffineModel, fun A hA B hB V hAV hBV => ?_⟩
  · obtain ⟨A, hA, -⟩ := h.complete ⟨⊤, fun _ => ValuationSubring.mem_top _⟩
    exact ⟨A, hA⟩
  · exact h.separated ⟨V, algebraMap_mem_of_forall_mem hAV⟩ A hA B hB
      (fun a ha => hAV ⟨a, ha⟩) (fun b hb => hBV ⟨b, hb⟩)

/-- **A proper model of Zariski and Samuel is a complete model of Target T8.** -/
theorem isCompleteModel (h : IsProperModel 𝒜) : IsCompleteModel k (𝒜 : Set (Subalgebra k K)) := by
  refine ⟨h.isModel, fun V hV => ?_⟩
  obtain ⟨A, hA, hAV⟩ := h.complete ⟨V, hV⟩
  exact ⟨A, hA, fun a => hAV a.2⟩

/-- **A complete model of Target T8 is a proper model of Zariski and Samuel.** -/
theorem of_isCompleteModel (h : IsCompleteModel k (𝒜 : Set (Subalgebra k K))) :
    IsProperModel 𝒜 where
  isAffineModel := h.1.2.2.1
  complete V := by
    obtain ⟨A, hA, hAV⟩ := h.2 V.toValuationSubring V.algebraMap_mem
    exact ⟨A, hA, fun a ha => hAV ⟨a, ha⟩⟩
  separated V A hA B hB hAV hBV :=
    h.1.2.2.2 A hA B hB V.toValuationSubring (fun a => hAV a.2) (fun b => hBV b.2)

end IsProperModel

/-- **The proper models of Zariski and Samuel are the complete models of Target T8.** -/
theorem isProperModel_iff_isCompleteModel {𝒜 : Finset (Subalgebra k K)} :
    IsProperModel 𝒜 ↔ IsCompleteModel k (𝒜 : Set (Subalgebra k K)) :=
  ⟨IsProperModel.isCompleteModel, IsProperModel.of_isCompleteModel⟩

namespace ProperModel

variable (𝒜 : ProperModel k K)

/-! ### The scheme of a proper model -/

/-- **The scheme of a proper model.** It is glued from the spectra `Spec A` of the charts `A`, along the overlaps `Spec (A ⊔ B)`. -/
noncomputable abbrev scheme : Scheme.{u} :=
  T8ModelSchemeData.modelScheme 𝒜.isProperModel.isModel

/-- The structure morphism of the scheme of a proper model to `Spec k`. -/
noncomputable abbrev toSpec : 𝒜.scheme ⟶ Spec (CommRingCat.of k) :=
  T8ModelSchemeSeparated.modelToSpec 𝒜.isProperModel.isModel

/-- The open immersion of the chart `Spec A` in the scheme of a proper model. -/
noncomputable abbrev chartι {A : Subalgebra k K} (hA : A ∈ 𝒜.charts) :
    Spec (CommRingCat.of A) ⟶ 𝒜.scheme :=
  T8ModelSchemeData.modelChartι 𝒜.isProperModel.isModel ⟨A, hA⟩

/-- **The charts cover the scheme.** -/
theorem exists_chartι_eq (x : 𝒜.scheme) :
    ∃ (A : Subalgebra k K) (hA : A ∈ 𝒜.charts) (y : Spec (CommRingCat.of A)), 𝒜.chartι hA y = x := by
  obtain ⟨⟨A, hA⟩, y, hy⟩ := T8ModelSchemeData.exists_chartι_eq
    (fun A : (𝒜.charts : Set (Subalgebra k K)) => (A : Subalgebra k K))
    (T8ModelSchemeData.fg_of_isModel 𝒜.isProperModel.isModel) x
  exact ⟨A, hA, y, hy⟩

/-- On the chart `Spec A`, the structure morphism of the scheme is the map `Spec A ⟶ Spec k`. -/
theorem chartι_toSpec {A : Subalgebra k K} (hA : A ∈ 𝒜.charts) :
    𝒜.chartι hA ≫ 𝒜.toSpec = T8ModelScheme.structureMorphism A :=
  T8ModelSchemeSeparated.modelChartι_modelToSpec _ ⟨A, hA⟩

/-- **The scheme of a proper model is a variety over `k`.** It is reduced, separated, quasi-compact and of finite type over `k`. -/
instance isVariety_scheme : IsVariety 𝒜.scheme 𝒜.toSpec :=
  T8ModelSchemeSeparated.isVariety_modelScheme _

/-- **The scheme of a proper model is integral.** -/
instance isIntegral_scheme : IsIntegral 𝒜.scheme :=
  T8ModelSchemeSeparated.isIntegral_modelScheme _

/-- **The scheme of a proper model is proper over `k`.** This is the valuative criterion of properness, through the completeness of the model. -/
instance isProper_toSpec : IsProper 𝒜.toSpec :=
  T8ModelSchemeProper.isProper_modelToSpec _ 𝒜.isProperModel.isCompleteModel

/-! ### The function field -/

/-- **The function field of the scheme of a proper model is `K`.** The isomorphism comes from the chart `Spec A`, whose function field is the fraction field `K` of `A`. -/
noncomputable abbrev functionFieldEquiv {A : Subalgebra k K} (hA : A ∈ 𝒜.charts) :
    𝒜.scheme.functionField ≃+* K :=
  T8ModelSchemeSeparated.modelFunctionFieldEquiv 𝒜.isProperModel.isModel ⟨A, hA⟩

/-- The isomorphism of the function field with `K` does not depend on the chart. -/
theorem functionFieldEquiv_eq {A B : Subalgebra k K} (hA : A ∈ 𝒜.charts) (hB : B ∈ 𝒜.charts) :
    𝒜.functionFieldEquiv hA = 𝒜.functionFieldEquiv hB :=
  T8ModelSchemeCenter.modelFunctionFieldEquiv_eq _ _ _

/-! ### Points and centres -/

/-- The local ring in `K` of a point of the scheme of a proper model. On a chart `Spec A`, the local ring of a prime `P` is `A_P`. -/
noncomputable abbrev localRing (x : 𝒜.scheme) : Subalgebra k K :=
  T8ModelSchemeData.modelLocalRing 𝒜.isProperModel.isModel x

/-- **A point of the scheme is determined by its local ring in `K`.** -/
theorem localRing_injective : Function.Injective 𝒜.localRing :=
  T8ModelSchemeData.modelLocalRing_injective _

/-- **The centre of a valuation on the scheme.** The image of the centre `m_V ∩ A` of `V` on a chart `A` in `V`. -/
noncomputable def center (V : ZariskiRiemann k K) : 𝒜.scheme :=
  T8ModelSchemeCenter.modelCenter 𝒜.isProperModel.isModel
    ⟨_, (𝒜.isProperModel.complete V).choose_spec.1⟩ V.toValuationSubring
    (forall_mem_of_le_pointSubalgebra (𝒜.isProperModel.complete V).choose_spec.2)

/-- **The local ring of the centre of `V` is the local ring of the centre of `V` on the model.** -/
theorem localRing_center (V : ZariskiRiemann k K) :
    (𝒜.localRing (𝒜.center V) : Set K) = centerOn 𝒜.charts V := by
  rw [localRing, center, T8ModelSchemeCenter.modelLocalRing_modelCenter]
  exact (𝒜.isProperModel.centerOn_eq (𝒜.isProperModel.complete V).choose_spec.1
    (𝒜.isProperModel.complete V).choose_spec.2).symm

/-- The centre of `V` is the centre of `V` on any chart `A` in `V`. -/
theorem center_eq_modelCenter (V : ZariskiRiemann k K) {A : Subalgebra k K} (hA : A ∈ 𝒜.charts)
    (hAV : A ≤ pointSubalgebra V) :
    𝒜.center V = T8ModelSchemeCenter.modelCenter 𝒜.isProperModel.isModel ⟨A, hA⟩
      V.toValuationSubring (forall_mem_of_le_pointSubalgebra hAV) := by
  refine 𝒜.localRing_injective (SetLike.coe_injective ?_)
  rw [localRing_center, localRing, T8ModelSchemeCenter.modelLocalRing_modelCenter]
  exact 𝒜.isProperModel.centerOn_eq hA hAV

/-- **The centre of `V` is the only point whose stalk `V` dominates.** -/
theorem dominates_iff_eq_center {A : Subalgebra k K} (hA : A ∈ 𝒜.charts) (V : ZariskiRiemann k K)
    (x : 𝒜.scheme) :
    T8BridgeProper.Dominates V.toValuationSubring
        (T8TraceIdeal.stalkValue (𝒜.functionFieldEquiv hA) x) ↔ x = 𝒜.center V := by
  refine (T8ModelSchemeCenter.dominates_iff_exists_eq_modelCenter _ _).trans ⟨?_, ?_⟩
  · rintro ⟨B, h, rfl⟩
    exact (𝒜.center_eq_modelCenter V B.2 fun b hb => h ⟨b, hb⟩).symm
  · rintro rfl
    exact ⟨_, _, 𝒜.center_eq_modelCenter V (𝒜.isProperModel.complete V).choose_spec.1
      (𝒜.isProperModel.complete V).choose_spec.2⟩

/-- The local ring of each point of the scheme is the local ring of the centre of a valuation on the model. -/
theorem exists_localRing_eq (x : 𝒜.scheme) :
    ∃ V : ZariskiRiemann k K, centerOn 𝒜.charts V = 𝒜.localRing x := by
  obtain ⟨A, hA, P, rfl⟩ := 𝒜.exists_chartι_eq x
  obtain ⟨V, hAV, hP⟩ := T8ModelScheme.exists_centerPoint_eq A P
  have hW : A ≤ pointSubalgebra (⟨V, algebraMap_mem_of_forall_mem hAV⟩ : ZariskiRiemann k K) :=
    fun a ha => hAV ⟨a, ha⟩
  refine ⟨⟨V, algebraMap_mem_of_forall_mem hAV⟩, ?_⟩
  rw [𝒜.isProperModel.centerOn_eq hA hW, ← hP]
  exact (T8ModelSchemeCenter.modelLocalRing_modelCenter _ ⟨A, hA⟩ V hAV).symm

/-- The point of the model given by a point of the scheme: its local ring in `K`. -/
noncomputable def toModelPoint (x : 𝒜.scheme) : ModelPoint 𝒜 :=
  ⟨𝒜.localRing x, 𝒜.exists_localRing_eq x⟩

/-- **The points of the scheme are the points of the model.** -/
theorem toModelPoint_bijective : Function.Bijective 𝒜.toModelPoint := by
  refine ⟨fun x y h => 𝒜.localRing_injective (SetLike.coe_injective (congrArg ModelPoint.ring h)),
    fun p => ?_⟩
  obtain ⟨V, hV⟩ := p.exists_eq
  exact ⟨𝒜.center V, ModelPoint.ext ((𝒜.localRing_center V).trans hV)⟩

/-- The bijection between the points of the scheme of a proper model and the points of the model. -/
noncomputable def modelPointEquiv : 𝒜.scheme ≃ ModelPoint 𝒜 :=
  Equiv.ofBijective _ 𝒜.toModelPoint_bijective

/-- The centre of `V` on the scheme is the centre `centerPoint 𝒜 V` of `V` on the model. -/
theorem toModelPoint_center (V : ZariskiRiemann k K) :
    𝒜.toModelPoint (𝒜.center V) = centerPoint 𝒜 V :=
  ModelPoint.ext (𝒜.localRing_center V)

/-! ### Centres in the sense of Definition 4.2.1 -/

/-- **The centre of `V` is its only centre on the scheme.** For `V` as a valuation ring of the function field through the chart `A`, a point `x` is a centre of `V` in the sense of `Singularity.Scheme.IsCenter` if and only if `x` is the point `center V`. -/
theorem isCenter_iff_eq_center {A : Subalgebra k K} (hA : A ∈ 𝒜.charts) (V : ZariskiRiemann k K)
    (x : 𝒜.scheme) :
    Singularity.Scheme.IsCenter
        (V.toValuationSubring.comap (𝒜.functionFieldEquiv hA : 𝒜.scheme.functionField →+* K)) x ↔
      x = 𝒜.center V := by
  rw [← 𝒜.dominates_iff_eq_center hA V x]
  refine and_congr Iff.rfl (forall_congr' fun f => ?_)
  rw [valuation_comap_lt_one_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  rfl

/-- **A valuation of `K/k` has exactly one centre on the scheme of a proper model.** -/
theorem existsUnique_isCenter {A : Subalgebra k K} (hA : A ∈ 𝒜.charts) (V : ZariskiRiemann k K) :
    ∃! x : 𝒜.scheme, Singularity.Scheme.IsCenter
      (V.toValuationSubring.comap (𝒜.functionFieldEquiv hA : 𝒜.scheme.functionField →+* K)) x :=
  ⟨𝒜.center V, (𝒜.isCenter_iff_eq_center hA V _).2 rfl,
    fun x hx => (𝒜.isCenter_iff_eq_center hA V x).1 hx⟩

end ProperModel

end Singularity.Monomialization
