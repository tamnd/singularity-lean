/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T8Join
import Singularity.Valuation.T8RegularLocus
import Singularity.Valuation.Uniformization.MonomialGroundField
import Singularity.Valuation.Chevalley

/-!
# The reductions of the patching problem to the fundamental theorem

Target T8, boxes E3, E5, E7 of milestone S16 (#686), and box E8. The boxes E5, E6 and E7 are in `Singularity/Valuation/T8FundamentalRoute.lean`. Target T8 is Conjecture 2.9.7 of Volume 9 of the handbook (`Singularity.T8Statements.PatchFour`). The models are the models of Zariski of `Singularity/Valuation/T8Statements.lean`: finite sets of affine charts of the function field `K`.

This file compares the two kinds of models of the project. A model (`IsModel`) is a separated model. A complete normal model (`IsCompleteNormalModel`) is a model that is also complete and normal. `Fund_4` (`FundamentalTheoremInDim p 4`) is about complete normal models. `PatchFour` and `TwoModelsFour` are about models. The file proves the following.

* Box E8 (Proposition 12.1.7 of Volume 9). Over an algebraically closed field, `Fund_4` and local uniformization for the valuations with a center on `M` give the conclusion of `PatchFour` for `M`. The compactness step is proved here, from the theorem of Zariski that `ZR(K/A)` is quasi-compact.
* The bridge from `Fund_4` to `TwoModelsFour` over an algebraically closed field, and a converse.
* Box E3. `LU_4^-` and `Fund_4` give a regular complete normal model that dominates a given complete normal model.

The gap between models and complete normal models is isolated in two named statements. Both are known theorems.

* `CompleteNormalCompletion k K`: each model `X` has a complete normal model `X̄` that is the normalization of a compactification of `X`. This is the theorem of Nagata on compactification, with the finiteness of the normalization.
* `ModelRestriction k K`: the open subscheme of a model `W` where a rational map to a model `S` is a morphism is a model. This is the openness of the domain of definition of a rational map.

## Main definitions

* `IsSeparatedModel M`: the condition of separatedness of a set of charts.
* `HasLocalRingsIn Y W`: each local ring of `Y` at the center of a valuation is a local ring of `W`. For a model `Y`, this says that `Y` is an open subscheme of `W`.
* `IsNormalCompletion X X̄`: the complete normal model `X̄` is the normalization of a compactification of `X`.
* `FundamentalPair k K`: the conclusion of `Fund_n` for the function field `K/k`.
* `PatchFourAlgClosed p`, `TwoModelsFourAlgClosed p`: `PatchFour p` and `TwoModelsFour p` over algebraically closed fields.

## Main results

* `isRegularModel_of_forall`: a separated model is regular if each valuation with a center on it has a regular center on it.
* `isCompleteNormalModel_iff`: a complete normal model is a model that is normal and complete.
* `exists_finset_of_isModel`: the compactness step. If each valuation with a center on the model `M` has `LU^-`, then finitely many affine models carry a regular center of each of these valuations.
* `exists_regularOn_finset`: `Fund_n`, applied once for each chart of a finite set.
* `patchFour_conclusion_of_fundamentalPair`, `patchFourAlgClosed_of_fundamentalTheoremInDim`: box E8.
* `twoModelsFour_conclusion_of_fundamentalPair`, `twoModelsFourAlgClosed_of_fundamentalTheoremInDim`: the bridge from `Fund_4` to `TwoModelsFour`.
* `fundamentalPair_conclusion_of_twoModelsFour_conclusion`: the converse, for two complete normal models that dominate a common model.
* `exists_regular_completeNormalModel`, `exists_regular_of_weakLocalUniformization_fundamental`: box E3.

## The choices

The handbook asks for projective models in `Fund_4`. The file `Singularity/Statements/Fundamental.lean` uses complete normal models of Zariski. This file uses the same models.

The compactness step does not need box C1. The set of the valuations with a center on a chart `A` is the image of `ZR(K/A)` in `ZR(K/k)`, and `ZR(K/A)` is quasi-compact (`ZariskiRiemann.compactSpace`). The set of the valuations with a regular center on an affine model is open (`T8RegularLocus.isOpen_regularCenterSet`).

The proof of box E8 follows the proof of Proposition 12.1.7 of Volume 9. Let `M` be a model. Its normal completion `M̄` is a complete normal model. Finitely many affine models `A_1, ..., A_m` carry a regular center of each valuation with a center on `M`. Let `Ā_i` be a normal completion of `A_i`. Then `Fund_4`, applied to `M̄` and `Ā_1`, then to the result and `Ā_2`, and so on, gives a complete normal model `W` that dominates `M̄`, such that each valuation with a center on `M` has a regular center on `W`. The model `W` maps to `M` on the open set above `M`. This open set is the model `Y` of the conclusion. The handbook takes a blowup instead of the normal completion. The two choices give the same result.

## References

* The handbook, Volume 9, Section 12.1, Proposition 12.1.7 (`Fund_4` and compactness give `Patch_4` over an algebraically closed field).
* The handbook, Volume 9, Part 3, Section 3.24 (`Fund_4`, `LU_4^-` and Theorem 3.24.4).
* The handbook, Volume 3, Theorem 1.5.3 (the Zariski-Riemann space is quasi-compact) and Proposition 4.1.2.
* [Nag62] M. Nagata, *Imbedding of an abstract variety in a complete variety*, J. Math. Kyoto Univ. 2 (1962).
* [EGA I] A. Grothendieck and J. Dieudonne, *Elements de geometrie algebrique I*, Proposition 7.2.1 (the domain of definition of a rational map).
* [ZS60] O. Zariski and P. Samuel, *Commutative algebra, Volume II*, 1960, Chapter VI, Section 17.
-/

universe u

namespace Singularity.T8Reductions

open T8Statements T8Models T8Join

section Model

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-! ### Separated models and the local ring at the center -/

/-- The set `M` of subalgebras of `K` is separated: if a valuation `V` contains two charts `A` and `A'` of `M`, then `A` is contained in the local ring of `A'` at the center of `V`. Models and complete normal models are separated. -/
def IsSeparatedModel (M : Set (Subalgebra k K)) : Prop :=
  ∀ A ∈ M, ∀ A' ∈ M, ∀ V : ValuationSubring K, (∀ a : A, (a : K) ∈ V) →
    (∀ a : A', (a : K) ∈ V) → (A : Set K) ⊆ centerLocalRing V A'

/-- A model is separated. -/
theorem isSeparatedModel_of_isModel {M : Set (Subalgebra k K)} (hM : IsModel k M) :
    IsSeparatedModel M :=
  hM.2.2.2

/-- A complete normal model is separated. -/
theorem isSeparatedModel_of_isCompleteNormalModel {M : Set (Subalgebra k K)}
    (hM : IsCompleteNormalModel k M) : IsSeparatedModel M :=
  hM.2.2.2

/-- The center of a valuation on a separated model is unique. -/
theorem centerLocalRing_eq_of_isSeparatedModel {M : Set (Subalgebra k K)}
    (hM : IsSeparatedModel M) {V : ValuationSubring K} {A A' : Subalgebra k K} (hA : A ∈ M)
    (hA' : A' ∈ M) (hAV : ∀ a : A, (a : K) ∈ V) (hA'V : ∀ a : A', (a : K) ∈ V) :
    centerLocalRing V A = centerLocalRing V A' :=
  (centerLocalRing_subset_of_subset (hM A hA A' hA' V hAV hA'V)).antisymm
    (centerLocalRing_subset_of_subset (hM A' hA' A hA V hA'V hAV))

/-- For a chart `A ⊆ V`, the local ring of `A` at the center of `V` is the subring `T_A` of `Singularity.centerSubring`. -/
theorem centerLocalRing_eq_centerSubring {V : ValuationSubring K} {A : Subalgebra k K}
    (hA : ∀ a : A, (a : K) ∈ V) :
    centerLocalRing V A = (centerSubring V A.toSubring : Set K) := by
  ext z
  constructor
  · rintro ⟨a, ha, s, hs, hs0, hsV, rfl⟩
    have hunit : IsUnit (⟨s, hA ⟨s, hs⟩⟩ : V) :=
      IsUnit.of_mul_eq_one ⟨s⁻¹, hsV⟩ (Subtype.ext (mul_inv_cancel₀ hs0))
    exact SetLike.mem_coe.mpr (mem_centerSubring.mpr
      ⟨a, ha, s, hs, (V.valuation_eq_one_iff _).mp hunit, div_mul_cancel₀ a hs0⟩)
  · intro hz
    obtain ⟨a, ha, c, hc, hc1, hzc⟩ := mem_centerSubring.mp (SetLike.mem_coe.mp hz)
    have hc0 : c ≠ 0 := by
      rintro rfl
      rw [map_zero] at hc1
      exact zero_ne_one hc1
    refine ⟨a, ha, c, hc, hc0, (V.valuation_le_one_iff _).mp ?_, eq_div_of_mul_eq hc0 hzc⟩
    rw [map_inv₀, hc1, inv_one]

/-- Let `A ⊆ V` and `B ⊆ V` be charts with the same local ring at the center of `V`. If the local ring of `A` is regular, then the local ring of `B` is regular. -/
theorem isRegularLocalRing_of_centerLocalRing_eq {V : ValuationSubring K} {A B : Subalgebra k K}
    (hA : ∀ a : A, (a : K) ∈ V) (hB : ∀ b : B, (b : K) ∈ V)
    (h : centerLocalRing V A = centerLocalRing V B)
    (hreg : IsRegularLocalRing (Localization.AtPrime (valuationCenter V A hA))) :
    IsRegularLocalRing (Localization.AtPrime (valuationCenter V B hB)) := by
  have hT : centerSubring V A.toSubring = centerSubring V B.toSubring := by
    apply SetLike.coe_injective
    rw [← centerLocalRing_eq_centerSubring hA, ← centerLocalRing_eq_centerSubring hB, h]
  have h1 := (isRegularLocalRing_localization_iff A hA).mp hreg
  exact (isRegularLocalRing_localization_iff B hB).mpr
    (IsRegularLocalRing.of_ringEquiv (RingEquiv.subringCongr hT))

/-- On a separated model, a regular center does not depend on the chart. If `V` has a regular center on `M` and `V` contains the chart `B`, then the local ring of `B` at the center of `V` is regular. -/
theorem isRegular_of_hasRegularCenterOn {M : Set (Subalgebra k K)} (hM : IsSeparatedModel M)
    {V : ValuationSubring K} (h : HasRegularCenterOn V M) {B : Subalgebra k K} (hB : B ∈ M)
    (hBV : ∀ b : B, (b : K) ∈ V) :
    IsRegularLocalRing (Localization.AtPrime (valuationCenter V B hBV)) := by
  obtain ⟨A, hA, hAV, hreg⟩ := h
  exact isRegularLocalRing_of_centerLocalRing_eq hAV hBV
    (centerLocalRing_eq_of_isSeparatedModel hM hA hB hAV hBV) hreg

/-- A separated model `M` is regular if each valuation with a center on `M` has a regular center on `M`. Each prime `P` of a chart `A` is the center of a valuation (theorem of Chevalley), and the local ring `A_P` is the local ring of `A` at this center. -/
theorem isRegularModel_of_forall {M : Set (Subalgebra k K)} (hM : IsSeparatedModel M)
    (h : ∀ V : ValuationSubring K, HasCenterOn V M → HasRegularCenterOn V M) :
    IsRegularModel M := by
  rintro A hA ⟨I, hI⟩
  obtain ⟨V, -, hAV, hmem⟩ := @exists_valuationSubring_of_isPrime K _ A.toSubring I hI
  have hAV' : ∀ a : A, (a : K) ∈ V := fun a => hAV a.2
  have heq : valuationCenter V A hAV' = I := by
    ext b
    rw [mem_valuationCenter_iff']
    exact (hmem b).symm
  have hreg := isRegular_of_hasRegularCenterOn hM (h V ⟨A, hA, hAV'⟩) hA hAV'
  subst heq
  exact hreg

/-! ### Models and complete normal models -/

/-- A valuation with a center on a model contains the image of `k`. -/
theorem algebraMap_mem_of_hasCenterOn {M : Set (Subalgebra k K)} {V : ValuationSubring K}
    (h : HasCenterOn V M) (c : k) : algebraMap k K c ∈ V := by
  obtain ⟨A, -, hA⟩ := h
  exact hA ⟨algebraMap k K c, A.algebraMap_mem c⟩

/-- Each valuation of `K/k` has a center on a complete normal model. -/
theorem hasCenterOn_of_isCompleteNormalModel {M : Set (Subalgebra k K)}
    (hM : IsCompleteNormalModel k M) {V : ValuationSubring K}
    (hV : ∀ c : k, algebraMap k K c ∈ V) : HasCenterOn V M :=
  hM.2.2.1 V hV

/-- A complete normal model is a model. It is not empty, because the trivial valuation `K` has a center on it. -/
theorem isModel_of_isCompleteNormalModel {M : Set (Subalgebra k K)}
    (hM : IsCompleteNormalModel k M) : IsModel k M := by
  obtain ⟨A, hA, -⟩ := hM.2.2.1 ⊤ fun _ => ValuationSubring.mem_top _
  exact ⟨⟨A, hA⟩, hM.1, fun B hB => (hM.2.1 B hB).1, hM.2.2.2⟩

/-- A complete normal model is a model whose charts are integrally closed, such that each valuation of `K/k` has a center on it. -/
theorem isCompleteNormalModel_iff {M : Set (Subalgebra k K)} :
    IsCompleteNormalModel k M ↔ IsModel k M ∧ (∀ A ∈ M, IsIntegrallyClosed A) ∧
      ∀ V : ValuationSubring K, (∀ c : k, algebraMap k K c ∈ V) → HasCenterOn V M :=
  ⟨fun h => ⟨isModel_of_isCompleteNormalModel h, fun A hA => (h.2.1 A hA).2, h.2.2.1⟩,
    fun ⟨hM, hI, hC⟩ => ⟨hM.2.1, fun A hA => ⟨hM.2.2.1 A hA, hI A hA⟩, hC, hM.2.2.2⟩⟩

/-- A complete normal model that dominates a model `M` is proper and birational over `M`. -/
theorem isProperBirational_of_isCompleteNormalModel {W M : Set (Subalgebra k K)}
    (hW : IsCompleteNormalModel k W) (hWM : ModelDominates W M) : IsProperBirational W M :=
  ⟨hWM, fun _ hV => hW.2.2.1 _ (algebraMap_mem_of_hasCenterOn hV)⟩

/-! ### Open submodels and normal completions -/

/-- Each local ring of `Y` at the center of a valuation is a local ring of `W`: for each chart `D` of `Y` and each valuation `V ⊇ D`, there is a chart `C ⊆ V` of `W` with the same local ring at the center of `V`. For a model `Y`, this says that `Y` is an open subscheme of `W`, up to the identity of `K`. -/
def HasLocalRingsIn (Y W : Set (Subalgebra k K)) : Prop :=
  ∀ D ∈ Y, ∀ V : ValuationSubring K, (∀ d : D, (d : K) ∈ V) →
    ∃ C ∈ W, (∀ c : C, (c : K) ∈ V) ∧ centerLocalRing V D = centerLocalRing V C

/-- If `Y` has its local rings in a separated model `W`, then a valuation with a center on `Y` and a regular center on `W` has a regular center on `Y`. -/
theorem hasRegularCenterOn_of_hasLocalRingsIn {Y W : Set (Subalgebra k K)}
    (hW : IsSeparatedModel W) (hYW : HasLocalRingsIn Y W) {V : ValuationSubring K}
    (hV : HasCenterOn V Y) (hreg : HasRegularCenterOn V W) : HasRegularCenterOn V Y := by
  obtain ⟨D, hD, hDV⟩ := hV
  obtain ⟨C, hC, hCV, hDC⟩ := hYW D hD V hDV
  exact ⟨D, hD, hDV, isRegularLocalRing_of_centerLocalRing_eq hCV hDV hDC.symm
    (isRegular_of_hasRegularCenterOn hW hreg hC hCV)⟩

/-- The complete normal model `X̄` is a normal completion of the model `X`: it is the normalization of a compactification of `X`.

* `X̄` is a complete normal model.
* Above `X`, the model `X̄` maps to `X`: if a valuation `V` has a center on `X` and contains a chart `C` of `X̄`, then a chart of `X` is contained in the local ring of `C` at the center of `V`.
* At a regular point of `X`, the map `X̄ → X` is an isomorphism: if `V` has a regular center on `X`, then the local rings of `X̄` and of `X` at the center of `V` are the same. A regular local ring is normal, so the normalization does not change it. -/
def IsNormalCompletion (X Xbar : Set (Subalgebra k K)) : Prop :=
  IsCompleteNormalModel k Xbar ∧
    (∀ C ∈ Xbar, ∀ V : ValuationSubring K, (∀ c : C, (c : K) ∈ V) → HasCenterOn V X →
      ∃ A ∈ X, (A : Set K) ⊆ centerLocalRing V C) ∧
    ∀ V : ValuationSubring K, HasRegularCenterOn V X → ∀ C ∈ Xbar, ∀ A ∈ X,
      (∀ c : C, (c : K) ∈ V) → (∀ a : A, (a : K) ∈ V) →
        centerLocalRing V C = centerLocalRing V A

variable (k K) in
/-- Each model `X` of `K/k` has a normal completion. This is a known theorem: the theorem of Nagata embeds the separated variety `X` as an open set in a complete variety `X'` ([Nag62]), and the normalization `X̄` of `X'` is finite over `X'` ([ZS60, Chapter V, Section 4, Theorem 9]). The affine charts of `X̄` form a complete normal model. Over `X` the map `X̄ → X'` is the normalization of `X`, which is an isomorphism at the normal points of `X`, and so at the regular points. -/
def CompleteNormalCompletion : Prop :=
  ∀ X : Set (Subalgebra k K), IsModel k X → ∃ Xbar : Set (Subalgebra k K), IsNormalCompletion X Xbar

variable (k K) in
/-- The restriction of a model to the open set above another model. Let `S` and `W` be models, such that each valuation with a center on `S` has a center on `W`, and such that the rational map `W ⇢ S` is defined at the center of each such valuation: if `V` has a center on `S` and contains a chart `C` of `W`, then a chart of `S` is contained in the local ring of `C` at the center of `V`. Then the open set `Y` of `W` above `S` is a model, it has its local rings in `W`, and it is proper and birational over `S`.

This is a known theorem. The domain of definition of a rational map from a reduced scheme to a separated scheme is open ([EGA I, Proposition 7.2.1]), and the map is a morphism on it. Here this open set is the set of the centers on `W` of the valuations with a center on `S`. It is quasi-compact, so it is covered by finitely many basic open sets `Spec C[1/f]` of the charts `C` of `W`. The valuative criterion gives properness over `S`. -/
def ModelRestriction : Prop :=
  ∀ S W : Set (Subalgebra k K), IsModel k S → IsModel k W →
    (∀ V : ValuationSubring K, HasCenterOn V S → HasCenterOn V W) →
    (∀ V : ValuationSubring K, HasCenterOn V S → ∀ C ∈ W, (∀ c : C, (c : K) ∈ V) →
      ∃ A ∈ S, (A : Set K) ⊆ centerLocalRing V C) →
    ∃ Y : Set (Subalgebra k K), IsModel k Y ∧ IsProperBirational Y S ∧ HasLocalRingsIn Y W

/-- If the model `X` is complete, then a normal completion of `X` dominates `X`. -/
theorem modelDominates_of_isNormalCompletion {X Xbar : Set (Subalgebra k K)}
    (h : IsNormalCompletion X Xbar)
    (hX : ∀ V : ValuationSubring K, (∀ c : k, algebraMap k K c ∈ V) → HasCenterOn V X) :
    ModelDominates Xbar X := fun C hC V hCV =>
  h.2.1 C hC V hCV (hX V fun c => hCV ⟨algebraMap k K c, C.algebraMap_mem c⟩)

/-- A valuation with a regular center on `X` has a regular center on a normal completion of `X`. -/
theorem hasRegularCenterOn_of_isNormalCompletion {X Xbar : Set (Subalgebra k K)}
    (h : IsNormalCompletion X Xbar) {V : ValuationSubring K} (hV : HasRegularCenterOn V X) :
    HasRegularCenterOn V Xbar := by
  obtain ⟨A, hA, hAV, hreg⟩ := hV
  obtain ⟨C, hC, hCV⟩ := h.1.2.2.1 V (algebraMap_mem_of_hasCenterOn ⟨A, hA, hAV⟩)
  exact ⟨C, hC, hCV, isRegularLocalRing_of_centerLocalRing_eq hAV hCV
    (h.2.2 V ⟨A, hA, hAV, hreg⟩ C hC A hA hCV hAV).symm hreg⟩

/-- Let `W` dominate a normal completion `X̄` of `X`. If `V` has a center on `X` and contains a chart `C` of `W`, then a chart of `X` is contained in the local ring of `C` at the center of `V`: the map `W → X̄ → X` is defined at the center of `V`. -/
theorem exists_subset_of_isNormalCompletion {X Xbar W : Set (Subalgebra k K)}
    (h : IsNormalCompletion X Xbar) (hWX : ModelDominates W Xbar) {V : ValuationSubring K}
    (hV : HasCenterOn V X) {C : Subalgebra k K} (hC : C ∈ W) (hCV : ∀ c : C, (c : K) ∈ V) :
    ∃ A ∈ X, (A : Set K) ⊆ centerLocalRing V C := by
  obtain ⟨D, hD, hDV, hDC⟩ := exists_center_of_modelDominates hWX hC hCV
  obtain ⟨A, hA, hAD⟩ := h.2.1 D hD V hDV hV
  exact ⟨A, hA, hAD.trans hDC⟩

/-- Let `Y` have its local rings in a model `W` that dominates a normal completion of `X`. If each valuation with a center on `Y` has a center on `X`, then `Y` dominates `X`. -/
theorem modelDominates_of_hasLocalRingsIn {X Xbar W Y : Set (Subalgebra k K)}
    (h : IsNormalCompletion X Xbar) (hWX : ModelDominates W Xbar) (hYW : HasLocalRingsIn Y W)
    (hYX : ∀ V : ValuationSubring K, HasCenterOn V Y → HasCenterOn V X) :
    ModelDominates Y X := by
  intro D hD V hDV
  obtain ⟨C, hC, hCV, hDC⟩ := hYW D hD V hDV
  obtain ⟨A, hA, hAC⟩ := exists_subset_of_isNormalCompletion h hWX (hYX V ⟨D, hD, hDV⟩) hC hCV
  refine ⟨A, hA, ?_⟩
  rw [hDC]
  exact hAC

/-! ### The compactness step -/

/-- The map `ZR(K/A) → ZR(K/k)` for a `k`-subalgebra `A` of `K`. A valuation that contains `A` contains `k`. Its image is the set of the valuations that contain `A`. -/
def toZariskiRiemann (A : Subalgebra k K) (w : ZariskiRiemann A K) : ZariskiRiemann k K :=
  ZariskiRiemann.mk w.toValuationSubring fun c => w.algebraMap_mem (algebraMap k A c)

/-- The map `ZR(K/A) → ZR(K/k)` is continuous: the inverse image of a basic open set `U(F)` is the basic open set `U(F)` of `ZR(K/A)`. -/
theorem continuous_toZariskiRiemann (A : Subalgebra k K) : Continuous (toZariskiRiemann A) := by
  refine continuous_generateFrom_iff.mpr ?_
  rintro _ ⟨F, rfl⟩
  exact ZariskiRiemann.isOpen_basicOpen F

/-- The compactness step for one chart. Let `A` be a `k`-subalgebra of `K`. If each valuation that contains `A` has `LU^-`, then there are finitely many affine models such that each valuation that contains `A` has a regular center on one of them. The proof uses that `ZR(K/A)` is quasi-compact. -/
theorem exists_finset_of_subalgebra (A : Subalgebra k K)
    (hLU : ∀ V : ValuationSubring K, (∀ a : A, (a : K) ∈ V) → HasRegularCenter k V ∅) :
    ∃ t : Finset (Subalgebra k K), (∀ B ∈ t, IsAffineModel B) ∧
      ∀ V : ValuationSubring K, (∀ a : A, (a : K) ∈ V) →
        HasRegularCenterOn V (t : Set (Subalgebra k K)) := by
  classical
  have hex : ∀ w : ZariskiRiemann A K, ∃ B : Subalgebra k K, IsAffineModel B ∧
      toZariskiRiemann A w ∈ regularCenterSet B := by
    intro w
    obtain ⟨B, h, hB, -, hreg⟩ := hLU w.toValuationSubring fun a => w.algebraMap_mem a
    exact ⟨B, hB, h, hreg⟩
  choose B hB hwB using hex
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun w => toZariskiRiemann A ⁻¹' regularCenterSet (B w))
    (fun w => (T8RegularLocus.isOpen_regularCenterSet (B w) (hB w).1).preimage
      (continuous_toZariskiRiemann A))
    (fun w _ => Set.mem_iUnion.mpr ⟨w, hwB w⟩)
  refine ⟨t.image B, fun C hC => ?_, fun V hV => ?_⟩
  · obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hC
    exact hB w
  · obtain ⟨w, hw, h, hreg⟩ := by
      simpa only [Set.mem_iUnion, Set.mem_preimage] using
        ht (Set.mem_univ (ZariskiRiemann.mk (A := A) V hV))
    exact ⟨B w, Finset.mem_image_of_mem B hw, h, hreg⟩

/-- The compactness step for a model (box C1 for the valuations with a center on a finite set of charts). Let `M` be a finite set of `k`-subalgebras of `K`. If each valuation with a center on `M` has `LU^-`, then there are finitely many affine models such that each valuation with a center on `M` has a regular center on one of them. -/
theorem exists_finset_of_isModel {M : Set (Subalgebra k K)} (hM : M.Finite)
    (hLU : ∀ V : ValuationSubring K, HasCenterOn V M → HasRegularCenter k V ∅) :
    ∃ t : Finset (Subalgebra k K), (∀ B ∈ t, IsAffineModel B) ∧
      ∀ V : ValuationSubring K, HasCenterOn V M →
        HasRegularCenterOn V (t : Set (Subalgebra k K)) := by
  classical
  have h : ∀ A ∈ M, ∃ t : Finset (Subalgebra k K), (∀ B ∈ t, IsAffineModel B) ∧
      ∀ V : ValuationSubring K, (∀ a : A, (a : K) ∈ V) →
        HasRegularCenterOn V (t : Set (Subalgebra k K)) :=
    fun A hA => exists_finset_of_subalgebra A fun V hV => hLU V ⟨A, hA, hV⟩
  choose! t ht htV using h
  refine ⟨hM.toFinset.biUnion t, fun B hB => ?_, fun V hV => ?_⟩
  · obtain ⟨A, hA, hBA⟩ := Finset.mem_biUnion.mp hB
    exact ht A (hM.mem_toFinset.mp hA) B hBA
  · obtain ⟨A, hA, hAV⟩ := hV
    obtain ⟨B, hB, hBV, hreg⟩ := htV A hA V hAV
    exact ⟨B, Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨A, hM.mem_toFinset.mpr hA, hB⟩),
      hBV, hreg⟩

/-- The compactness step for all the valuations of `K/k` (Volume 3, Proposition 4.1.2, from `LU^-` alone). If each valuation of `K/k` has `LU^-`, then there are finitely many affine models such that each valuation of `K/k` has a regular center on one of them. -/
theorem exists_finset_of_weakLU
    (hLU : ∀ V : ValuationSubring K, (∀ c : k, algebraMap k K c ∈ V) → HasRegularCenter k V ∅) :
    ∃ t : Finset (Subalgebra k K), (∀ B ∈ t, IsAffineModel B) ∧
      ∀ V : ValuationSubring K, (∀ c : k, algebraMap k K c ∈ V) →
        HasRegularCenterOn V (t : Set (Subalgebra k K)) := by
  have hbot : ∀ V : ValuationSubring K, (∀ c : k, algebraMap k K c ∈ V) →
      ∀ a : (⊥ : Subalgebra k K), (a : K) ∈ V := by
    rintro V hV ⟨a, ha⟩
    obtain ⟨c, rfl⟩ := Algebra.mem_bot.mp ha
    exact hV c
  obtain ⟨t, ht, htV⟩ := exists_finset_of_subalgebra (⊥ : Subalgebra k K)
    fun V hV => hLU V fun c => hV (algebraMap k _ c)
  exact ⟨t, ht, fun V hV => htV V (hbot V hV)⟩

/-! ### The fundamental theorem for one function field -/

variable (k K) in
/-- The conclusion of `Fund_n` for the function field `K/k`: for two complete normal models `M₀` and `M₁`, there is a complete normal model `W` that dominates `M₀` and `M₁`, such that each valuation with a regular center on `M₀` or on `M₁` has a regular center on `W`.

This statement takes complete models `M₀` and `M₁`. Definition 12.6.1 of Volume 9 takes projective normal models `M₀` and `M₁` and gives a projective normal model `W`. The complete form is not known to follow from the projective form and the kernel K1. The faithful form is `T8KernelsQP.FundamentalPairProjective`. -/
def FundamentalPair : Prop :=
  ∀ M₀ M₁ : Set (Subalgebra k K), IsCompleteNormalModel k M₀ → IsCompleteNormalModel k M₁ →
    ∃ W : Set (Subalgebra k K), IsCompleteNormalModel k W ∧ ModelDominates W M₀ ∧
      ModelDominates W M₁ ∧ ∀ V : ValuationSubring K,
        HasRegularCenterOn V M₀ ∨ HasRegularCenterOn V M₁ → HasRegularCenterOn V W

/-- `Fund_n`, applied once for each member of a finite set `t` of affine models. Let `M₀` be a complete normal model. Then there is a complete normal model `W` that dominates `M₀`, such that each valuation with a regular center on `M₀` or on a member of `t` has a regular center on `W`. Each member of `t` is replaced by a normal completion. -/
theorem exists_regularOn_finset (hF : FundamentalPair k K) (hN : CompleteNormalCompletion k K)
    {M₀ : Set (Subalgebra k K)} (h₀ : IsCompleteNormalModel k M₀) (t : Finset (Subalgebra k K))
    (ht : ∀ B ∈ t, IsAffineModel B) :
    ∃ W : Set (Subalgebra k K), IsCompleteNormalModel k W ∧ ModelDominates W M₀ ∧
      ∀ V : ValuationSubring K, HasRegularCenterOn V M₀ ∨
        HasRegularCenterOn V (t : Set (Subalgebra k K)) → HasRegularCenterOn V W := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    refine ⟨M₀, h₀, Fidelity.modelDominates_refl M₀, fun V hV => ?_⟩
    rcases hV with hV | ⟨B, hB, -⟩
    · exact hV
    · simp at hB
  | @insert A t hAt ih =>
    obtain ⟨W, hW, hWM, hWreg⟩ := ih fun B hB => ht B (Finset.mem_insert_of_mem hB)
    obtain ⟨Abar, hAbar⟩ := hN {A} (isModel_singleton (ht A (Finset.mem_insert_self A t)))
    obtain ⟨W', hW', hW'W, -, hW'reg⟩ := hF W Abar hW hAbar.1
    refine ⟨W', hW', modelDominates_trans hW'W hWM, fun V hV => ?_⟩
    rcases hV with hV | ⟨B, hB, hBV, hreg⟩
    · exact hW'reg V (Or.inl (hWreg V (Or.inl hV)))
    · rcases Finset.mem_insert.mp (Finset.mem_coe.mp hB) with rfl | hB
      · exact hW'reg V (Or.inr
          (hasRegularCenterOn_of_isNormalCompletion hAbar ⟨B, Set.mem_singleton _, hBV, hreg⟩))
      · exact hW'reg V (Or.inl (hWreg V (Or.inr ⟨B, Finset.mem_coe.mpr hB, hBV, hreg⟩)))

/-! ### Box E8: the fundamental theorem gives the patching statement -/

/-- Box E8 (Proposition 12.1.7 of Volume 9), for one function field. Assume the conclusion of `Fund_n` for `K/k`, the existence of normal completions and the restriction of models. Let `M` be a model such that each valuation with a center on `M` has `LU^-`. Then there is a regular model `W` that is proper and birational over `M`. This is the conclusion of `PatchFour` for `M`. -/
theorem patchFour_conclusion_of_fundamentalPair (hF : FundamentalPair k K)
    (hN : CompleteNormalCompletion k K) (hR : ModelRestriction k K)
    {M : Set (Subalgebra k K)} (hM : IsModel k M)
    (hLU : ∀ V : ValuationSubring K, HasCenterOn V M → HasRegularCenter k V ∅) :
    ∃ W : Set (Subalgebra k K), IsModel k W ∧ IsProperBirational W M ∧ IsRegularModel W := by
  obtain ⟨t, ht, htV⟩ := exists_finset_of_isModel hM.2.1 hLU
  obtain ⟨Mbar, hMbar⟩ := hN M hM
  obtain ⟨W, hW, hWM, hWreg⟩ := exists_regularOn_finset hF hN hMbar.1 t ht
  obtain ⟨Y, hY, hYM, hYW⟩ := hR M W hM (isModel_of_isCompleteNormalModel hW)
    (fun V hV => hasCenterOn_of_isCompleteNormalModel hW (algebraMap_mem_of_hasCenterOn hV))
    (fun V hV C hC hCV => exists_subset_of_isNormalCompletion hMbar hWM hV hC hCV)
  refine ⟨Y, hY, hYM, isRegularModel_of_forall (isSeparatedModel_of_isModel hY) fun V hV => ?_⟩
  exact hasRegularCenterOn_of_hasLocalRingsIn (isSeparatedModel_of_isCompleteNormalModel hW) hYW
    hV (hWreg V (Or.inr (htV V (hasCenterOn_of_modelDominates hYM.1 hV))))

/-! ### The bridge from the fundamental theorem to the problem on two models -/

/-- The conclusion of `Fund_n` for `K/k` gives the conclusion of `TwoModelsFour` for `K/k`, with normal completions and the restriction of models. Let `X₁` and `X₂` be proper and birational over `S`. Let `W` be the model of `Fund_n` for normal completions of `X₁` and `X₂`. The open set of `W` above `S` is the model `Y`. -/
theorem twoModelsFour_conclusion_of_fundamentalPair (hF : FundamentalPair k K)
    (hN : CompleteNormalCompletion k K) (hR : ModelRestriction k K)
    {S X₁ X₂ : Set (Subalgebra k K)} (hS : IsModel k S) (hX₁ : IsModel k X₁) (hX₂ : IsModel k X₂)
    (h₁ : IsProperBirational X₁ S) (h₂ : IsProperBirational X₂ S) :
    ∃ Y : Set (Subalgebra k K), IsModel k Y ∧ IsProperBirational Y S ∧ ModelDominates Y X₁ ∧
      ModelDominates Y X₂ ∧ ∀ V : ValuationSubring K,
        HasRegularCenterOn V X₁ ∨ HasRegularCenterOn V X₂ → HasRegularCenterOn V Y := by
  obtain ⟨X₁bar, hX₁bar⟩ := hN X₁ hX₁
  obtain ⟨X₂bar, hX₂bar⟩ := hN X₂ hX₂
  obtain ⟨W, hW, hWX₁, hWX₂, hWreg⟩ := hF X₁bar X₂bar hX₁bar.1 hX₂bar.1
  have hS' : ∀ V : ValuationSubring K, HasCenterOn V S → ∀ C ∈ W, (∀ c : C, (c : K) ∈ V) →
      ∃ A ∈ S, (A : Set K) ⊆ centerLocalRing V C := by
    intro V hV C hC hCV
    obtain ⟨A₁, hA₁, hA₁C⟩ :=
      exists_subset_of_isNormalCompletion hX₁bar hWX₁ (h₁.2 V hV) hC hCV
    obtain ⟨A, hA, hAA₁⟩ :=
      h₁.1 A₁ hA₁ V fun a => centerLocalRing_subset_valuationSubring hCV (hA₁C a.2)
    exact ⟨A, hA, hAA₁.trans (centerLocalRing_subset_of_subset hA₁C)⟩
  obtain ⟨Y, hY, hYS, hYW⟩ := hR S W hS (isModel_of_isCompleteNormalModel hW)
    (fun V hV => hasCenterOn_of_isCompleteNormalModel hW (algebraMap_mem_of_hasCenterOn hV)) hS'
  have hYS' : ∀ V : ValuationSubring K, HasCenterOn V Y → HasCenterOn V S :=
    fun V hV => hasCenterOn_of_modelDominates hYS.1 hV
  refine ⟨Y, hY, hYS, modelDominates_of_hasLocalRingsIn hX₁bar hWX₁ hYW
    (fun V hV => h₁.2 V (hYS' V hV)), modelDominates_of_hasLocalRingsIn hX₂bar hWX₂ hYW
    (fun V hV => h₂.2 V (hYS' V hV)), fun V hV => ?_⟩
  have hc : HasCenterOn V S := by
    rcases hV with ⟨B, hB, hBV, -⟩ | ⟨B, hB, hBV, -⟩
    · exact hasCenterOn_of_modelDominates h₁.1 ⟨B, hB, hBV⟩
    · exact hasCenterOn_of_modelDominates h₂.1 ⟨B, hB, hBV⟩
  refine hasRegularCenterOn_of_hasLocalRingsIn (isSeparatedModel_of_isCompleteNormalModel hW) hYW
    (hYS.2 V hc) (hWreg V ?_)
  rcases hV with hV | hV
  · exact Or.inl (hasRegularCenterOn_of_isNormalCompletion hX₁bar hV)
  · exact Or.inr (hasRegularCenterOn_of_isNormalCompletion hX₂bar hV)

/-- The converse direction. Let `M₀` and `M₁` be complete normal models that dominate a common model `S`. The conclusion of `TwoModelsFour` for `S`, `M₀` and `M₁` gives the conclusion of `Fund_n` for `M₀` and `M₁`, with normal completions. The model `Y` of `TwoModelsFour` is complete, because it is proper over `S` and `M₀` is complete. Its normal completion is the model `W` of `Fund_n`. -/
theorem fundamentalPair_conclusion_of_twoModelsFour_conclusion
    (hN : CompleteNormalCompletion k K) {S M₀ M₁ : Set (Subalgebra k K)}
    (h₀ : IsCompleteNormalModel k M₀) (h₀S : ModelDominates M₀ S)
    (h : ∃ Y : Set (Subalgebra k K), IsModel k Y ∧ IsProperBirational Y S ∧ ModelDominates Y M₀ ∧
      ModelDominates Y M₁ ∧ ∀ V : ValuationSubring K,
        HasRegularCenterOn V M₀ ∨ HasRegularCenterOn V M₁ → HasRegularCenterOn V Y) :
    ∃ W : Set (Subalgebra k K), IsCompleteNormalModel k W ∧ ModelDominates W M₀ ∧
      ModelDominates W M₁ ∧ ∀ V : ValuationSubring K,
        HasRegularCenterOn V M₀ ∨ HasRegularCenterOn V M₁ → HasRegularCenterOn V W := by
  obtain ⟨Y, hY, hYS, hYM₀, hYM₁, hYreg⟩ := h
  obtain ⟨Ybar, hYbar⟩ := hN Y hY
  have hYc : ∀ V : ValuationSubring K, (∀ c : k, algebraMap k K c ∈ V) → HasCenterOn V Y :=
    fun V hV => hYS.2 V (hasCenterOn_of_modelDominates h₀S (h₀.2.2.1 V hV))
  have hYbarY := modelDominates_of_isNormalCompletion hYbar hYc
  exact ⟨Ybar, hYbar.1, modelDominates_trans hYbarY hYM₀, modelDominates_trans hYbarY hYM₁,
    fun V hV => hasRegularCenterOn_of_isNormalCompletion hYbar (hYreg V hV)⟩

/-! ### Box E3: a regular complete normal model -/

/-- Box E3, for one function field. Assume the conclusion of `Fund_n` for `K/k` and the existence of normal completions. If each valuation of `K/k` has `LU^-`, then each complete normal model `M₀` is dominated by a regular complete normal model. -/
theorem exists_regular_completeNormalModel (hF : FundamentalPair k K)
    (hN : CompleteNormalCompletion k K) {M₀ : Set (Subalgebra k K)}
    (h₀ : IsCompleteNormalModel k M₀)
    (hLU : ∀ V : ValuationSubring K, (∀ c : k, algebraMap k K c ∈ V) → HasRegularCenter k V ∅) :
    ∃ W : Set (Subalgebra k K), IsCompleteNormalModel k W ∧ IsRegularModel W ∧
      ModelDominates W M₀ := by
  obtain ⟨t, ht, htV⟩ := exists_finset_of_weakLU hLU
  obtain ⟨W, hW, hWM, hWreg⟩ := exists_regularOn_finset hF hN h₀ t ht
  refine ⟨W, hW, isRegularModel_of_forall (isSeparatedModel_of_isCompleteNormalModel hW)
    fun V hV => hWreg V (Or.inr (htV V (algebraMap_mem_of_hasCenterOn hV))), hWM⟩

end Model

/-! ### The statements over algebraically closed fields -/

/-- `Fund_n` is the conclusion `FundamentalPair k K` for each algebraically closed field `k` of characteristic `p` and each function field `K` of dimension `n` over `k`. -/
theorem fundamentalTheoremInDim_iff {p n : ℕ} :
    FundamentalTheoremInDim.{u} p n ↔
      ∀ (k K : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K],
        IsFunctionField k K → Algebra.trdeg k K = n → FundamentalPair k K :=
  Iff.rfl

/-- `PatchFour p` over algebraically closed fields (Conjecture 2.9.7 of Volume 9 for an algebraically closed field `k`). This is the target of the assembly A1 of milestone S16. It is open for each prime `p`. -/
def PatchFourAlgClosed (p : ℕ) : Prop :=
  ∀ (k K : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K],
    IsFunctionField k K → Algebra.trdeg k K = 4 → ∀ M : Set (Subalgebra k K), IsModel k M →
      (∀ V : ValuationSubring K, HasCenterOn V M → HasLocalUniformization k V) →
        ∃ W : Set (Subalgebra k K), IsModel k W ∧ IsProperBirational W M ∧ IsRegularModel W

/-- `TwoModelsFour p` over algebraically closed fields (Conjecture 2.9.9 of Volume 9 for an algebraically closed field `k`). It is open for each prime `p`. -/
def TwoModelsFourAlgClosed (p : ℕ) : Prop :=
  ∀ (k K : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K],
    IsFunctionField k K → Algebra.trdeg k K = 4 → ∀ S X₁ X₂ : Set (Subalgebra k K), IsModel k S →
      IsModel k X₁ → IsModel k X₂ → IsProperBirational X₁ S → IsProperBirational X₂ S →
        ∃ Y : Set (Subalgebra k K), IsModel k Y ∧ IsProperBirational Y S ∧ ModelDominates Y X₁ ∧
          ModelDominates Y X₂ ∧ ∀ V : ValuationSubring K,
            HasRegularCenterOn V X₁ ∨ HasRegularCenterOn V X₂ → HasRegularCenterOn V Y

/-- `PatchFour p` gives `PatchFour p` over algebraically closed fields. -/
theorem patchFourAlgClosed_of_patchFour {p : ℕ} (h : PatchFour.{u} p) :
    PatchFourAlgClosed.{u} p := by
  intro k K _ _ _ _ _ hK htr M hM hLU
  exact h k K hK htr M hM hLU

/-- `TwoModelsFour p` gives `TwoModelsFour p` over algebraically closed fields. -/
theorem twoModelsFourAlgClosed_of_twoModelsFour {p : ℕ} (h : TwoModelsFour.{u} p) :
    TwoModelsFourAlgClosed.{u} p := by
  intro k K _ _ _ _ _ hK htr S X₁ X₂ hS hX₁ hX₂ h₁ h₂
  exact h k K hK htr S X₁ X₂ hS hX₁ hX₂ h₁ h₂

/-- Box E8 (Proposition 12.1.7 of Volume 9). `Fund_4` gives `PatchFour p` over algebraically closed fields, with the two known statements `CompleteNormalCompletion` and `ModelRestriction`. The compactness is proved (`exists_finset_of_isModel`). -/
theorem patchFourAlgClosed_of_fundamentalTheoremInDim {p : ℕ}
    (hF : FundamentalTheoremInDim.{u} p 4)
    (hN : ∀ (k K : Type u) [Field k] [Field K] [Algebra k K], IsFunctionField k K →
      CompleteNormalCompletion k K)
    (hR : ∀ (k K : Type u) [Field k] [Field K] [Algebra k K], IsFunctionField k K →
      ModelRestriction k K) :
    PatchFourAlgClosed.{u} p := by
  intro k K _ _ _ _ _ hK htr M hM hLU
  exact patchFour_conclusion_of_fundamentalPair (hF k K hK htr) (hN k K hK) (hR k K hK) hM
    fun V hV => by simpa using hLU V hV ∅ (by simp)

/-- The bridge from `Fund_4` to `TwoModelsFour p` over algebraically closed fields, with the two known statements `CompleteNormalCompletion` and `ModelRestriction`. -/
theorem twoModelsFourAlgClosed_of_fundamentalTheoremInDim {p : ℕ}
    (hF : FundamentalTheoremInDim.{u} p 4)
    (hN : ∀ (k K : Type u) [Field k] [Field K] [Algebra k K], IsFunctionField k K →
      CompleteNormalCompletion k K)
    (hR : ∀ (k K : Type u) [Field k] [Field K] [Algebra k K], IsFunctionField k K →
      ModelRestriction k K) :
    TwoModelsFourAlgClosed.{u} p := by
  intro k K _ _ _ _ _ hK htr S X₁ X₂ hS hX₁ hX₂ h₁ h₂
  exact twoModelsFour_conclusion_of_fundamentalPair (hF k K hK htr) (hN k K hK) (hR k K hK)
    hS hX₁ hX₂ h₁ h₂

/-- Box E3. `LU_4^-` and `Fund_4` give, for each complete normal model `M₀` of a function field of dimension 4 over an algebraically closed field, a regular complete normal model that dominates `M₀`. The existence of normal completions is the known statement `CompleteNormalCompletion`. -/
theorem exists_regular_of_weakLocalUniformization_fundamental {p : ℕ}
    (hLU : WeakLocalUniformizationInDim.{u} p 4) (hF : FundamentalTheoremInDim.{u} p 4)
    (k K : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K]
    (hK : IsFunctionField k K) (htr : Algebra.trdeg k K = 4) (hN : CompleteNormalCompletion k K)
    {M₀ : Set (Subalgebra k K)} (h₀ : IsCompleteNormalModel k M₀) :
    ∃ W : Set (Subalgebra k K), IsCompleteNormalModel k W ∧ IsRegularModel W ∧
      ModelDominates W M₀ :=
  exists_regular_completeNormalModel (hF k K hK htr) hN h₀ (hLU k K hK htr)

end Singularity.T8Reductions
