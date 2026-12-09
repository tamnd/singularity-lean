/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T8Reductions
import Singularity.Valuation.Uniformization.Divisorial
import Singularity.Statements.Principalization

/-!
# The route to the fundamental theorem in dimension 4

Target T8, boxes E3, E5, E7 of milestone S16 (#686), and box E6. This file continues `Singularity/Valuation/T8Reductions.lean`. It states the condition (A^w) of Volume 9 of the handbook in the language of the models of Zariski, and it proves Theorem 12.7.13 of Volume 9 in this language: weak principalization and (A^w) give `Fund_4`. The steps of the proof that need weak principalization are isolated in named statements.

The points of a model are the centers of valuations (theorem of Chevalley). The local ring of a model `W` at the center of `V` is `centerLocalRing V C` for a chart `C ⊆ V` of `W`. The file uses this dictionary.

* The rational map `X ⇢ Y` is defined at the center of `V` on `X` if a chart of `Y` is contained in the local ring of `X` at this center (`IsDefinedAt`). The fundamental locus `Φ` of `X ⇢ Y` is the set of the centers where the map is not defined.
* The center of `V` on `W` lies in the closure of the center of `μ` on `W` if the local ring at the center of `V` is contained in the local ring at the center of `μ` (`CenterSpecializes`).
* An open set `Ũ` of the model `W` is a model `U` whose local rings are local rings of `W` (`HasLocalRingsIn U W`). The center of `V` on `W` lies in `Ũ` if `V` has a center on `U`.

The closure of a set `G` of points of a noetherian scheme is the set of the specializations of the points of `G`. So the center of `V` lies in the closure of `Φ ∩ Ũ` if and only if there is a valuation `μ` with a center on `U`, at which the map is not defined, whose center specializes to the center of `V` (`IsInFundamentalClosure`).

## Main definitions

* `IsDefinedAt V X Y`, `CenterSpecializes V μ W`, `IsInFundamentalClosure V U X Y`: the dictionary above.
* `IsCutkoskyData V₀ V₁ V₂ V₃`: the properties of the models `V_2` and `V_3` of Construction 12.7.11 that the proof uses.
* `WeakPatchingCondition V₀ V₁ V₂ V₃ N₀`: the condition (A^w)(N₀) of Definition 12.7.12.
* `FundamentalOn M₀ M₁ N₀`: the statement `Fund_4(N₀)` of Definition 12.7.12.
* `RemovalStep k K`: Step 5 of the proof of Theorem 12.7.13, the removal of the fundamental locus over `Ũ`. Open.
* `KernelTwo k K`, `KernelTwoFinite k K`: the kernel K2 (Conjecture 12.1.10) and its form for finite sets. Open.
* `PrincipalizationGivesRemoval p`, `KernelTwoFour p`: the forms of `RemovalStep` and of K2 for all function fields of dimension 4. Open.
* `IsDivisorialValuation k V`: the residue field of `V` has transcendence degree `trdeg_k K - 1`.

## Main results

* `hasRegularCenterOn_join_left`, `hasRegularCenterOn_join_right`: Lemma 12.7.8. If `X ⇢ Y` is defined at a regular center on `X`, then the join of `X` and `Y` has the same local ring there.
* `fundamentalOn_of_weakPatchingCondition`: box E5, Theorem 12.7.13, part 2. With `RemovalStep`, the condition (A^w)(N₀) gives `Fund_4(N₀)`. Part 1 is the case `N₀ = Set.univ`.
* `fundamentalPair_of_kernelTwo`, `fundamentalTheoremInDim_of_kernelTwo`: weak principalization and K2 give `Fund_4` (Proposition 12.1.12).
* `weakPatchingCondition_of_isRegularModel`, `fundamentalOn_of_isRegularModel`: Remark 12.7.14, part 3. If `V_0` is regular, then (A^w) holds.
* `weakPrincipalizationFour_of_embeddedResolution_of_isAlgClosed`: box E6. Theorem 3.29.11 applies over each algebraically closed field.
* `fundamentalTheoremInDim_of_embeddedResolution`, `patchFourAlgClosed_of_embeddedResolution`: Corollary 12.7.31, parts 1 and 2, in this language.
* `exists_divisorial_centers`, `fundamentalOn_of_divisorial`: box E7, Proposition 12.7.18. For finitely many divisorial valuations, `Fund_4(N₀)` holds with no kernel.

## The choices

The file does not construct the models `V_2` and `V_3` of Construction 12.7.11. The structure `IsCutkoskyData` keeps the properties that Steps 5 and 6 use: `V_2` and `V_3` are complete normal models, `V_2` dominates `V_0` and `V_1`, `V_3` dominates `V_1`, a valuation with a regular center on `V_0` has a regular center on `V_2` (property 1), and a valuation with a regular center on `V_1` has a regular center on `V_3`, at which `V_3 ⇢ V_2` is defined (property 3). The kernel K2 asks for such models with (A^w).

Step 6 takes the normalization `V_5` of the join of `V_4` and `V_3`. Here `V_5` is a normal completion of the join (`CompleteNormalCompletion`, a known statement of `Singularity/Valuation/T8Reductions.lean`). The three cases of the proof are the cases of the proof in the handbook.

The chain criterion of `Singularity/Scheme/PatchingChains.lean` is the topological form of (A^w) on the points of `V_2`. The project has no scheme attached to a model of Zariski, so this file does not translate the criterion.

## References

* The handbook, Volume 9, Section 12.1, Proposition 12.1.12 (K1 and K2 give `Fund_4`).
* The handbook, Volume 9, Section 12.7: Lemma 12.7.8, Construction 12.7.11, Definition 12.7.12, Theorem 12.7.13, Remark 12.7.14, Proposition 12.7.18, Corollary 12.7.31.
* The handbook, Volume 9, Section 3.29, Theorem 3.29.11 (`Emb_3^bd,iso` gives `Princ_4^w`).
* [Cut09] S. D. Cutkosky, *Resolution of singularities for 3-folds in positive characteristic*, Amer. J. Math. 131 (2009).
-/

universe u

namespace Singularity.T8FundamentalRoute

open T8Statements T8Models T8Join T8Reductions


/-! ### The weak patching condition in the language of models -/

section Route

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- The rational map `X ⇢ Y` is defined at the center of `V` on `X`: for each chart `C ⊆ V` of `X`, a chart of `Y` is contained in the local ring of `C` at the center of `V`. Then the map sends the center of `V` on `X` to the center of `V` on `Y`. -/
def IsDefinedAt (V : ValuationSubring K) (X Y : Set (Subalgebra k K)) : Prop :=
  ∀ C ∈ X, (∀ c : C, (c : K) ∈ V) → ∃ D ∈ Y, (D : Set K) ⊆ centerLocalRing V C

/-- The center of `V` on `W` lies in the closure of the center of `μ` on `W`: the local ring of `W` at the center of `V` is contained in the local ring of `W` at the center of `μ`. -/
def CenterSpecializes (V μ : ValuationSubring K) (W : Set (Subalgebra k K)) : Prop :=
  ∃ C ∈ W, ∃ C' ∈ W, (∀ c : C, (c : K) ∈ V) ∧ (∀ c : C', (c : K) ∈ μ) ∧
    centerLocalRing V C ⊆ centerLocalRing μ C'

/-- The center of `V` on `X` lies in the closure of `Φ ∩ Ũ`, where `Φ` is the fundamental locus of `X ⇢ Y` and `Ũ` is the open set of `X` given by `U`: there is a valuation `μ` with a center on `U`, such that `X ⇢ Y` is not defined at the center of `μ`, and such that the center of `V` lies in the closure of the center of `μ`. -/
def IsInFundamentalClosure (V : ValuationSubring K) (U X Y : Set (Subalgebra k K)) : Prop :=
  ∃ μ : ValuationSubring K, HasCenterOn μ U ∧ ¬ IsDefinedAt μ X Y ∧ CenterSpecializes V μ X

/-- The properties of the models `V_2` and `V_3` of Construction 12.7.11 of Volume 9 for the pair `V_0`, `V_1` that the proof of Theorem 12.7.13 uses.

* `V_2` and `V_3` are complete normal models.
* `V_2` dominates `V_0` and `V_1`, and `V_3` dominates `V_1`.
* A valuation with a regular center on `V_0` has a regular center on `V_2` (the set `π⁻¹(U_0)` is regular, property 1).
* A valuation with a regular center on `V_1` has a regular center on `V_3`, and `V_3 ⇢ V_2` is defined at it (property 3). -/
structure IsCutkoskyData (V₀ V₁ V₂ V₃ : Set (Subalgebra k K)) : Prop where
  isCompleteNormalModel_two : IsCompleteNormalModel k V₂
  isCompleteNormalModel_three : IsCompleteNormalModel k V₃
  modelDominates_two_zero : ModelDominates V₂ V₀
  modelDominates_two_one : ModelDominates V₂ V₁
  modelDominates_three_one : ModelDominates V₃ V₁
  regular_zero : ∀ V : ValuationSubring K, HasRegularCenterOn V V₀ → HasRegularCenterOn V V₂
  regular_one : ∀ V : ValuationSubring K, HasRegularCenterOn V V₁ →
    HasRegularCenterOn V V₃ ∧ IsDefinedAt V V₃ V₂

/-- The condition (A^w)(N₀) of Definition 12.7.12 of Volume 9, in the language of models. There is an open set `Ũ` of `V_2`, given by a model `U`, with these properties.

* `Ũ` is regular, so it lies in the regular locus `U_2` of `V_2`.
* `L_0 ⊆ Ũ`: each `V ∈ N₀` with a regular center on `V_0` and no regular center on `V_1` has a center on `U`.
* The closure of `Φ ∩ Ũ` meets `A_0` only inside `Ũ`: let `V ∈ N₀` have a regular center on `V_1` and no center on `U`. Then the center of `V` on `V_2` does not lie in the closure of `Φ ∩ Ũ`, where `Φ` is the fundamental locus of `V_2 ⇢ V_3`.

The set `N` of the handbook is the set of the valuations with a regular center on `V_0` or on `V_1`. The set `L_0` asks for `V ∈ N₀ ∩ N`. -/
def WeakPatchingCondition (V₀ V₁ V₂ V₃ : Set (Subalgebra k K)) (N₀ : Set (ValuationSubring K)) :
    Prop :=
  ∃ U : Set (Subalgebra k K), IsModel k U ∧ HasLocalRingsIn U V₂ ∧ IsRegularModel U ∧
    (∀ V ∈ N₀, HasRegularCenterOn V V₀ → ¬ HasRegularCenterOn V V₁ → HasCenterOn V U) ∧
    ∀ V ∈ N₀, HasRegularCenterOn V V₁ → ¬ HasCenterOn V U → ¬ IsInFundamentalClosure V U V₂ V₃

/-- (A^w)(N₀) for a smaller set of valuations follows from (A^w)(N₀). -/
theorem WeakPatchingCondition.mono {V₀ V₁ V₂ V₃ : Set (Subalgebra k K)}
    {N₀ N₁ : Set (ValuationSubring K)} (h : WeakPatchingCondition V₀ V₁ V₂ V₃ N₀) (hN : N₁ ⊆ N₀) :
    WeakPatchingCondition V₀ V₁ V₂ V₃ N₁ := by
  obtain ⟨U, hU, hUV, hUreg, hL, hA⟩ := h
  exact ⟨U, hU, hUV, hUreg, fun V hV => hL V (hN hV), fun V hV => hA V (hN hV)⟩

variable (k K) in
/-- Step 5 of the proof of Theorem 12.7.13 of Volume 9, the removal of the fundamental locus over `Ũ`. Let `V_2` and `V_3` be complete normal models, and let `Ũ` be a regular open set of `V_2`, given by a model `U`. Then there is a complete normal model `V_4` that dominates `V_2` with these properties.

* Over `Ũ`, the model `V_4` is regular and `V_4 ⇢ V_3` is a morphism: each valuation with a center on `U` has a regular center on `V_4`, at which `V_4 ⇢ V_3` is defined.
* `V_4 → V_2` is an isomorphism outside the closure of `Φ ∩ Ũ`: if the center of `V` on `V_2` does not lie in this closure, then `V_4` and `V_2` have the same local ring at the center of `V`.

This statement is open. The handbook derives it from `Princ_4^w` (Step 5, with Lemmas 12.7.6, 12.7.7 and 12.7.9 and the normalization), and `Princ_4^w` is the open kernel K1. The translation of the models of Zariski into schemes is not formalized. -/
def RemovalStep : Prop :=
  ∀ V₂ V₃ U : Set (Subalgebra k K), IsCompleteNormalModel k V₂ → IsCompleteNormalModel k V₃ →
    IsModel k U → HasLocalRingsIn U V₂ → IsRegularModel U →
    ∃ V₄ : Set (Subalgebra k K), IsCompleteNormalModel k V₄ ∧ ModelDominates V₄ V₂ ∧
      (∀ V : ValuationSubring K, HasCenterOn V U →
        HasRegularCenterOn V V₄ ∧ IsDefinedAt V V₄ V₃) ∧
      ∀ V : ValuationSubring K, ¬ IsInFundamentalClosure V U V₂ V₃ → ∀ C ∈ V₄, ∀ D ∈ V₂,
        (∀ c : C, (c : K) ∈ V) → (∀ d : D, (d : K) ∈ V) →
          centerLocalRing V C = centerLocalRing V D

/-! ### The join at a point where the rational map is defined -/

/-- If the chart `D` is contained in the local ring of `C` at the center of `V`, then `C ⊔ D` has the same local ring at the center of `V` as `C`. -/
theorem centerLocalRing_sup_eq {V : ValuationSubring K} {C D : Subalgebra k K}
    (hD : (D : Set K) ⊆ centerLocalRing V C) :
    centerLocalRing V (C ⊔ D) = centerLocalRing V C :=
  (centerLocalRing_subset_of_subset
    (sup_subset_centerLocalRing (Monomialization.subset_centerLocalRing V C) hD)).antisymm
    (centerLocalRing_mono V (le_sup_left (a := C) (b := D)))

/-- If `V ⊇ C` and `D` is contained in the local ring of `C` at the center of `V`, then `V ⊇ C ⊔ D`. -/
theorem sup_subset_of_subset_centerLocalRing {V : ValuationSubring K} {C D : Subalgebra k K}
    (hCV : ∀ c : C, (c : K) ∈ V) (hD : (D : Set K) ⊆ centerLocalRing V C) :
    ∀ a : (C ⊔ D : Subalgebra k K), (a : K) ∈ V :=
  sup_subset_valuationSubring hCV fun d => centerLocalRing_subset_valuationSubring hCV (hD d.2)

/-- Lemma 12.7.8 of Volume 9. If `V` has a regular center on `X` and `X ⇢ Y` is defined at it, then `V` has a regular center on the join of `X` and `Y`, with the same local ring. -/
theorem hasRegularCenterOn_join_left {X Y : Set (Subalgebra k K)} {V : ValuationSubring K}
    (hreg : HasRegularCenterOn V X) (hdef : IsDefinedAt V X Y) :
    HasRegularCenterOn V (join X Y) := by
  obtain ⟨C, hC, hCV, hregC⟩ := hreg
  obtain ⟨D, hD, hDC⟩ := hdef C hC hCV
  have hCD := sup_subset_of_subset_centerLocalRing hCV hDC
  exact ⟨C ⊔ D, sup_mem_join hC hD, hCD,
    isRegularLocalRing_of_centerLocalRing_eq hCV hCD (centerLocalRing_sup_eq hDC).symm hregC⟩

/-- Lemma 12.7.8 of Volume 9, with the roles exchanged. If `V` has a regular center on `Y` and `Y ⇢ X` is defined at it, then `V` has a regular center on the join of `X` and `Y`. -/
theorem hasRegularCenterOn_join_right {X Y : Set (Subalgebra k K)} {V : ValuationSubring K}
    (hreg : HasRegularCenterOn V Y) (hdef : IsDefinedAt V Y X) :
    HasRegularCenterOn V (join X Y) := by
  obtain ⟨C, hC, hCV, hregC⟩ := hreg
  obtain ⟨D, hD, hDC⟩ := hdef C hC hCV
  have hCD := sup_subset_of_subset_centerLocalRing hCV hDC
  have hmem : C ⊔ D ∈ join X Y := by
    rw [sup_comm]
    exact sup_mem_join hD hC
  exact ⟨C ⊔ D, hmem, hCD,
    isRegularLocalRing_of_centerLocalRing_eq hCV hCD (centerLocalRing_sup_eq hDC).symm hregC⟩

end Route

/-! ### The statement Fund_4(N0) and box E7 -/

section Finite

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- `(Fund_4)(N₀)` of Definition 12.7.12 of Volume 9, in the language of models of Zariski. Let `M₀` and `M₁` be complete normal models and let `N₀` be a set of valuations. There is a complete normal model `W` that dominates `M₀` and `M₁`, such that each valuation in `N₀` with a regular center on `M₀` or on `M₁` has a regular center on `W`. -/
def FundamentalOn (M₀ M₁ : Set (Subalgebra k K)) (N₀ : Set (ValuationSubring K)) : Prop :=
  ∃ W : Set (Subalgebra k K), IsCompleteNormalModel k W ∧ ModelDominates W M₀ ∧
    ModelDominates W M₁ ∧ ∀ V ∈ N₀, HasRegularCenterOn V M₀ ∨ HasRegularCenterOn V M₁ →
      HasRegularCenterOn V W

/-- `(Fund_4)(N₀)` for a smaller set of valuations follows from `(Fund_4)(N₀)`. -/
theorem FundamentalOn.mono {M₀ M₁ : Set (Subalgebra k K)} {N₀ N₁ : Set (ValuationSubring K)}
    (h : FundamentalOn M₀ M₁ N₀) (hN : N₁ ⊆ N₀) : FundamentalOn M₀ M₁ N₁ := by
  obtain ⟨W, hW, hW₀, hW₁, hreg⟩ := h
  exact ⟨W, hW, hW₀, hW₁, fun V hV => hreg V (hN hV)⟩

/-- The conclusion of `Fund_n` for `K/k` is `(Fund_4)(N₀)` for the set of all valuations, for each pair of complete normal models. -/
theorem fundamentalPair_iff :
    FundamentalPair k K ↔ ∀ M₀ M₁ : Set (Subalgebra k K), IsCompleteNormalModel k M₀ →
      IsCompleteNormalModel k M₁ → FundamentalOn M₀ M₁ Set.univ := by
  constructor
  · intro h M₀ M₁ h₀ h₁
    obtain ⟨W, hW, hW₀, hW₁, hreg⟩ := h M₀ M₁ h₀ h₁
    exact ⟨W, hW, hW₀, hW₁, fun V _ => hreg V⟩
  · intro h M₀ M₁ h₀ h₁
    obtain ⟨W, hW, hW₀, hW₁, hreg⟩ := h M₀ M₁ h₀ h₁
    exact ⟨W, hW, hW₀, hW₁, fun V => hreg V (Set.mem_univ V)⟩

/-- Two complete normal models are dominated by a third one: the normal completion of their join. -/
theorem exists_isCompleteNormalModel_dominating (hN : CompleteNormalCompletion k K)
    {X Y : Set (Subalgebra k K)} (hX : IsCompleteNormalModel k X)
    (hY : IsCompleteNormalModel k Y) :
    ∃ W : Set (Subalgebra k K), IsCompleteNormalModel k W ∧ ModelDominates W X ∧
      ModelDominates W Y := by
  obtain ⟨J, hJ⟩ := hN (join X Y)
    (isModel_join (isModel_of_isCompleteNormalModel hX) (isModel_of_isCompleteNormalModel hY))
  have hJJ := modelDominates_of_isNormalCompletion hJ fun V hV =>
    hasCenterOn_join_iff.mpr ⟨hX.2.2.1 V hV, hY.2.2.1 V hV⟩
  exact ⟨J, hJ.1, modelDominates_trans hJJ (modelDominates_join_left X Y),
    modelDominates_trans hJJ (modelDominates_join_right X Y)⟩

/-- Let `W` dominate a separated model `M`. If the local ring of a chart `C` of `M` at the center of `V` is `V`, then the local ring of each chart `B ⊆ V` of `W` at the center of `V` is `V`. The local ring of `W` at the center of `V` lies between the local ring of `M` and `V`. -/
theorem centerLocalRing_eq_of_modelDominates {W M : Set (Subalgebra k K)}
    (hM : IsSeparatedModel M) (hWM : ModelDominates W M) {V : ValuationSubring K}
    {C B : Subalgebra k K} (hC : C ∈ M) (hCV : ∀ c : C, (c : K) ∈ V)
    (hCeq : centerLocalRing V C = (V : Set K)) (hB : B ∈ W) (hBV : ∀ b : B, (b : K) ∈ V) :
    centerLocalRing V B = (V : Set K) := by
  obtain ⟨A, hA, hAV, hAB⟩ := exists_center_of_modelDominates hWM hB hBV
  refine (centerLocalRing_subset_valuationSubring hBV).antisymm ?_
  rw [← hCeq, centerLocalRing_eq_of_isSeparatedModel hM hC hA hCV hAV]
  exact hAB

/-- The valuation `V` is the local ring of `W` at its center: there is a chart `C ⊆ V` of `W` whose local ring at the center of `V` is `V`, and this local ring is regular. For a divisorial valuation `V`, the center is the generic point of a prime divisor of `W`. -/
def HasDivisorialCenterOn (V : ValuationSubring K) (W : Set (Subalgebra k K)) : Prop :=
  ∃ C ∈ W, ∃ h : ∀ c : C, (c : K) ∈ V, centerLocalRing V C = (V : Set K) ∧
    IsRegularLocalRing (Localization.AtPrime (valuationCenter V C h))

/-- A divisorial center on a separated model `M` stays a divisorial center on each complete normal model that dominates `M`. -/
theorem hasDivisorialCenterOn_of_modelDominates {W M : Set (Subalgebra k K)}
    (hM : IsSeparatedModel M) (hW : IsCompleteNormalModel k W) (hWM : ModelDominates W M)
    {V : ValuationSubring K} (h : HasDivisorialCenterOn V M) : HasDivisorialCenterOn V W := by
  obtain ⟨C, hC, hCV, hCeq, hreg⟩ := h
  obtain ⟨B, hB, hBV⟩ := hW.2.2.1 V (algebraMap_mem_of_hasCenterOn ⟨C, hC, hCV⟩)
  have hBeq := centerLocalRing_eq_of_modelDominates hM hWM hC hCV hCeq hB hBV
  exact ⟨B, hB, hBV, hBeq,
    isRegularLocalRing_of_centerLocalRing_eq hCV hBV (hCeq.trans hBeq.symm) hreg⟩

/-- A divisorial center on `X` is a divisorial center on a normal completion of `X`. -/
theorem hasDivisorialCenterOn_of_isNormalCompletion {X Xbar : Set (Subalgebra k K)}
    (h : IsNormalCompletion X Xbar) {V : ValuationSubring K} (hX : HasDivisorialCenterOn V X) :
    HasDivisorialCenterOn V Xbar := by
  obtain ⟨A, hA, hAV, hAeq, hreg⟩ := hX
  obtain ⟨C, hC, hCV⟩ := h.1.2.2.1 V (algebraMap_mem_of_hasCenterOn ⟨A, hA, hAV⟩)
  have heq := h.2.2 V ⟨A, hA, hAV, hreg⟩ C hC A hA hCV hAV
  exact ⟨C, hC, hCV, heq.trans hAeq, isRegularLocalRing_of_centerLocalRing_eq hAV hCV heq.symm hreg⟩

end Finite

section Divisorial

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

variable (k) in
/-- The valuation `V` of `K/k` is divisorial: the residue field of `V` has transcendence degree `trdeg_k K - 1` over `k`. These are the valuations of the prime divisors of the models of `K` (Volume 9, Section 12.7). -/
def IsDivisorialValuation (V : ValuationSubring K) : Prop :=
  ∃ (_ : Algebra k V) (_ : IsScalarTower k V K),
    Algebra.trdeg k (IsLocalRing.ResidueField V) + 1 = Algebra.trdeg k K

/-- A divisorial valuation `V` is the local ring of an affine model at the center of `V`, and this local ring is regular. The ring `V` is essentially of finite type over `k`. -/
theorem exists_affine_centerLocalRing_eq (hK : IsFunctionField k K) {V : ValuationSubring K}
    (hV : IsDivisorialValuation k V) :
    ∃ A : Subalgebra k K, IsAffineModel A ∧ ∃ h : ∀ a : A, (a : K) ∈ V,
      centerLocalRing V A = (V : Set K) ∧
        IsRegularLocalRing (Localization.AtPrime (valuationCenter V A h)) := by
  classical
  obtain ⟨_, _, htr⟩ := hV
  have hess : Algebra.EssFiniteType k V :=
    essFiniteType_of_trdeg_le_trdeg_residueField_add_one hK V htr.ge
  obtain ⟨σ, hσ⟩ := (Algebra.essFiniteType_iff k V).mp hess
  obtain ⟨A, h, hA, hsA, hreg⟩ := hasLocalUniformization_of_essFiniteType (k := k) V
    (σ.image fun x : V => (x : K)) (by
      intro x hx
      obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp hx
      exact y.2)
  have hsub : ∀ x ∈ Algebra.adjoin k (σ : Set V), (x : K) ∈ A := by
    intro x hx
    have hmap : IsScalarTower.toAlgHom k V K x ∈
        (Algebra.adjoin k (σ : Set V)).map (IsScalarTower.toAlgHom k V K) := ⟨x, hx, rfl⟩
    rw [AlgHom.map_adjoin] at hmap
    refine Algebra.adjoin_le ?_ hmap
    rintro _ ⟨y, hy, rfl⟩
    exact hsA (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_coe.mp hy)))
  refine ⟨A, hA, h, (centerLocalRing_subset_valuationSubring h).antisymm fun v hv => ?_, hreg⟩
  obtain ⟨t, ht, htu, hvt⟩ := hσ ⟨v, hv⟩
  have ht1 : V.valuation (t : K) = 1 := (V.valuation_eq_one_iff t).mp htu
  have ht0 : (t : K) ≠ 0 := by
    intro h0
    rw [h0, map_zero] at ht1
    exact zero_ne_one ht1
  refine ⟨((⟨v, hv⟩ * t : V) : K), hsub _ hvt, t, hsub _ ht, ht0,
    (V.valuation_le_one_iff _).mp (by rw [map_inv₀, ht1, inv_one]), ?_⟩
  exact (mul_div_cancel_right₀ v ht0).symm

/-- Box E7 (Proposition 12.7.18 of Volume 9). Let `M₀` and `M₁` be complete normal models and let `s` be a finite set of divisorial valuations. Then there is a complete normal model `W` that dominates `M₀` and `M₁` on which each valuation of `s` is the local ring at its center. In particular each valuation of `s` has a regular center on `W`. The proof uses only normal completions and joins. -/
theorem exists_divisorial_centers (hK : IsFunctionField k K) (hN : CompleteNormalCompletion k K)
    {M₀ M₁ : Set (Subalgebra k K)} (h₀ : IsCompleteNormalModel k M₀)
    (h₁ : IsCompleteNormalModel k M₁) (s : Finset (ValuationSubring K))
    (hs : ∀ V ∈ s, IsDivisorialValuation k V) :
    ∃ W : Set (Subalgebra k K), IsCompleteNormalModel k W ∧ ModelDominates W M₀ ∧
      ModelDominates W M₁ ∧ ∀ V ∈ s, HasDivisorialCenterOn V W := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨W, hW, hW₀, hW₁⟩ := exists_isCompleteNormalModel_dominating hN h₀ h₁
    exact ⟨W, hW, hW₀, hW₁, fun V hV => by simp at hV⟩
  | @insert V s hVs ih =>
    obtain ⟨W, hW, hW₀, hW₁, hWs⟩ := ih fun V' hV' => hs V' (Finset.mem_insert_of_mem hV')
    obtain ⟨A, hA, hAV, hAeq, hreg⟩ :=
      exists_affine_centerLocalRing_eq hK (hs V (Finset.mem_insert_self V s))
    obtain ⟨Abar, hAbar⟩ := hN {A} (isModel_singleton hA)
    obtain ⟨W', hW', hW'W, hW'A⟩ := exists_isCompleteNormalModel_dominating hN hW hAbar.1
    refine ⟨W', hW', modelDominates_trans hW'W hW₀, modelDominates_trans hW'W hW₁,
      fun V' hV' => ?_⟩
    rcases Finset.mem_insert.mp hV' with rfl | hV'
    · exact hasDivisorialCenterOn_of_modelDominates
        (isSeparatedModel_of_isCompleteNormalModel hAbar.1) hW' hW'A
        (hasDivisorialCenterOn_of_isNormalCompletion hAbar
          ⟨A, Set.mem_singleton A, hAV, hAeq, hreg⟩)
    · exact hasDivisorialCenterOn_of_modelDominates
        (isSeparatedModel_of_isCompleteNormalModel hW) hW' hW'W (hWs V' hV')

/-- Box E7: `(Fund_4)(N₀)` holds for each finite set `N₀` of divisorial valuations, with normal completions (Proposition 12.7.18 of Volume 9). -/
theorem fundamentalOn_of_divisorial (hK : IsFunctionField k K) (hN : CompleteNormalCompletion k K)
    {M₀ M₁ : Set (Subalgebra k K)} (h₀ : IsCompleteNormalModel k M₀)
    (h₁ : IsCompleteNormalModel k M₁) (s : Finset (ValuationSubring K))
    (hs : ∀ V ∈ s, IsDivisorialValuation k V) :
    FundamentalOn M₀ M₁ (s : Set (ValuationSubring K)) := by
  obtain ⟨W, hW, hW₀, hW₁, hWs⟩ := exists_divisorial_centers hK hN h₀ h₁ s hs
  refine ⟨W, hW, hW₀, hW₁, fun V hV _ => ?_⟩
  obtain ⟨C, hC, hCV, -, hreg⟩ := hWs V (Finset.mem_coe.mp hV)
  exact ⟨C, hC, hCV, hreg⟩

end Divisorial

/-! ### Box E5: weak principalization and (A^w) give the fundamental theorem -/

section Theorem

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- Box E5, Theorem 12.7.13 of Volume 9, part 2, in the language of models. Assume the existence of normal completions and Step 5 (`RemovalStep`). Let `V_2` and `V_3` be models as in Construction 12.7.11 for `V_0` and `V_1`, and let a finite or infinite set `N₀` of valuations satisfy (A^w)(N₀). Then `Fund_4(N₀)` holds for `V_0` and `V_1`.

The model `W` is a normal completion `V_5` of the join of the model `V_4` of Step 5 and `V_3` (Step 6). Let `V ∈ N₀` have a regular center on `V_0` or on `V_1`.

* Cases (a) and (b): `V` has a center on `U`. Then `V` has a regular center on `V_4`, at which `V_4 ⇢ V_3` is defined, and Lemma 12.7.8 applies.
* Case (c): `V` has no center on `U`. Then `V` has a regular center on `V_1` by (A^w), so it has a regular center on `V_3`, at which `V_3 ⇢ V_2` is defined. Its center on `V_2` is outside the closure of `Φ ∩ Ũ`, so `V_4` and `V_2` have the same local ring there. So `V_3 ⇢ V_4` is defined at the center of `V`, and Lemma 12.7.8 applies with the roles exchanged. -/
theorem fundamentalOn_of_weakPatchingCondition (hN : CompleteNormalCompletion k K)
    (hR : RemovalStep k K) {V₀ V₁ V₂ V₃ : Set (Subalgebra k K)} {N₀ : Set (ValuationSubring K)}
    (hdat : IsCutkoskyData V₀ V₁ V₂ V₃) (hA : WeakPatchingCondition V₀ V₁ V₂ V₃ N₀) :
    FundamentalOn V₀ V₁ N₀ := by
  obtain ⟨U, hU, hUV₂, hUreg, hL, hAcl⟩ := hA
  have h₃ := hdat.isCompleteNormalModel_three
  obtain ⟨V₄, h₄, h₄₂, h₄U, h₄iso⟩ :=
    hR V₂ V₃ U hdat.isCompleteNormalModel_two h₃ hU hUV₂ hUreg
  obtain ⟨V₅, h₅⟩ := hN (join V₄ V₃)
    (isModel_join (isModel_of_isCompleteNormalModel h₄) (isModel_of_isCompleteNormalModel h₃))
  have h₅J := modelDominates_of_isNormalCompletion h₅ fun V hV =>
    hasCenterOn_join_iff.mpr ⟨h₄.2.2.1 V hV, h₃.2.2.1 V hV⟩
  refine ⟨V₅, h₅.1, modelDominates_trans h₅J (modelDominates_trans
    (modelDominates_join_left V₄ V₃) (modelDominates_trans h₄₂ hdat.modelDominates_two_zero)),
    modelDominates_trans h₅J (modelDominates_trans (modelDominates_join_right V₄ V₃)
      hdat.modelDominates_three_one), fun V hV hreg => ?_⟩
  refine hasRegularCenterOn_of_isNormalCompletion h₅ ?_
  by_cases hVU : HasCenterOn V U
  · obtain ⟨hreg₄, hdef₄⟩ := h₄U V hVU
    exact hasRegularCenterOn_join_left hreg₄ hdef₄
  · have hreg₁ : HasRegularCenterOn V V₁ := by
      by_contra hn
      rcases hreg with hreg₀ | hreg₁
      · exact hVU (hL V hV hreg₀ hn)
      · exact hn hreg₁
    obtain ⟨hreg₃, hdef₃⟩ := hdat.regular_one V hreg₁
    have hiso := h₄iso V (hAcl V hV hreg₁ hVU)
    refine hasRegularCenterOn_join_right hreg₃ fun C hC hCV => ?_
    obtain ⟨D, hD, hDC⟩ := hdef₃ C hC hCV
    have hDV : ∀ d : D, (d : K) ∈ V := fun d =>
      centerLocalRing_subset_valuationSubring hCV (hDC d.2)
    obtain ⟨B, hB, hBV⟩ := h₄.2.2.1 V (algebraMap_mem_of_hasCenterOn ⟨C, hC, hCV⟩)
    refine ⟨B, hB, ?_⟩
    calc (B : Set K) ⊆ centerLocalRing V B := Monomialization.subset_centerLocalRing V B
      _ = centerLocalRing V D := hiso B hB D hD hBV hDV
      _ ⊆ centerLocalRing V C := centerLocalRing_subset_of_subset hDC

/-- Theorem 12.7.13 of Volume 9, part 1: (A^w) for the set of all valuations gives the conclusion of `Fund_4` for `V_0` and `V_1`. -/
theorem fundamentalOn_univ_of_weakPatchingCondition (hN : CompleteNormalCompletion k K)
    (hR : RemovalStep k K) {V₀ V₁ V₂ V₃ : Set (Subalgebra k K)}
    (hdat : IsCutkoskyData V₀ V₁ V₂ V₃) (hA : WeakPatchingCondition V₀ V₁ V₂ V₃ Set.univ) :
    ∃ W : Set (Subalgebra k K), IsCompleteNormalModel k W ∧ ModelDominates W V₀ ∧
      ModelDominates W V₁ ∧ ∀ V : ValuationSubring K,
        HasRegularCenterOn V V₀ ∨ HasRegularCenterOn V V₁ → HasRegularCenterOn V W := by
  obtain ⟨W, hW, hW₀, hW₁, hreg⟩ := fundamentalOn_of_weakPatchingCondition hN hR hdat hA
  exact ⟨W, hW, hW₀, hW₁, fun V => hreg V (Set.mem_univ V)⟩

/-- Remark 12.7.14 of Volume 9, part 3. If the complete normal model `V_2` is regular, then (A^w)(N₀) holds with `Ũ = V_2`. -/
theorem weakPatchingCondition_of_isRegularModel {V₀ V₁ V₂ V₃ : Set (Subalgebra k K)}
    {N₀ : Set (ValuationSubring K)} (h₂ : IsCompleteNormalModel k V₂) (hreg : IsRegularModel V₂) :
    WeakPatchingCondition V₀ V₁ V₂ V₃ N₀ := by
  refine ⟨V₂, isModel_of_isCompleteNormalModel h₂, fun D hD V hDV => ⟨D, hD, hDV, rfl⟩, hreg,
    fun V _ hV₀ _ => ?_, fun V _ hV₁ hVU => (hVU ?_).elim⟩
  · obtain ⟨A, hA, hAV, -⟩ := hV₀
    exact h₂.2.2.1 V (algebraMap_mem_of_hasCenterOn ⟨A, hA, hAV⟩)
  · obtain ⟨A, hA, hAV, -⟩ := hV₁
    exact h₂.2.2.1 V (algebraMap_mem_of_hasCenterOn ⟨A, hA, hAV⟩)

/-- Remark 12.7.14 of Volume 9, part 3. If `V_0` is regular, then `V_2` is regular: a valuation with a center on `V_2` has a center on `V_0`, so it has a regular center on `V_0` and on `V_2`. -/
theorem isRegularModel_of_isCutkoskyData {V₀ V₁ V₂ V₃ : Set (Subalgebra k K)}
    (hdat : IsCutkoskyData V₀ V₁ V₂ V₃) (hreg : IsRegularModel V₀) : IsRegularModel V₂ :=
  isRegularModel_of_forall (isSeparatedModel_of_isCompleteNormalModel hdat.isCompleteNormalModel_two)
    fun V hV => hdat.regular_zero V (hasRegularCenterOn_of_isRegularModel hreg
      (hasCenterOn_of_modelDominates hdat.modelDominates_two_zero hV))

/-- Remark 12.7.14 of Volume 9, part 3, and Exercise 2 of Section 12.7. If `V_0` is regular, then `Fund_4(N₀)` holds for each set `N₀`, with `RemovalStep`. -/
theorem fundamentalOn_of_isRegularModel (hN : CompleteNormalCompletion k K)
    (hR : RemovalStep k K) {V₀ V₁ V₂ V₃ : Set (Subalgebra k K)} {N₀ : Set (ValuationSubring K)}
    (hdat : IsCutkoskyData V₀ V₁ V₂ V₃) (hreg : IsRegularModel V₀) : FundamentalOn V₀ V₁ N₀ :=
  fundamentalOn_of_weakPatchingCondition hN hR hdat (weakPatchingCondition_of_isRegularModel
    hdat.isCompleteNormalModel_two (isRegularModel_of_isCutkoskyData hdat hreg))

variable (k K) in
/-- The kernel K2 (Conjecture 12.1.10 of Volume 9) for the function field `K/k`, in the language of models. For each pair of complete normal models `V_0` and `V_1`, there are models `V_2` and `V_3` as in Construction 12.7.11 that satisfy (A^w) for the set of all valuations. This statement is open. The handbook asks that the choices of the construction can be made so that (A^w) holds. -/
def KernelTwo : Prop :=
  ∀ V₀ V₁ : Set (Subalgebra k K), IsCompleteNormalModel k V₀ → IsCompleteNormalModel k V₁ →
    ∃ V₂ V₃ : Set (Subalgebra k K), IsCutkoskyData V₀ V₁ V₂ V₃ ∧
      WeakPatchingCondition V₀ V₁ V₂ V₃ Set.univ

variable (k K) in
/-- The kernel K2 for finite sets of valuations (Definition 12.7.12 of Volume 9): for each pair of complete normal models `V_0` and `V_1` and each finite set `N₀` of valuations, there are models `V_2` and `V_3` as in Construction 12.7.11 that satisfy (A^w)(N₀). This statement is open. -/
def KernelTwoFinite : Prop :=
  ∀ V₀ V₁ : Set (Subalgebra k K), IsCompleteNormalModel k V₀ → IsCompleteNormalModel k V₁ →
    ∀ N₀ : Finset (ValuationSubring K), ∃ V₂ V₃ : Set (Subalgebra k K),
      IsCutkoskyData V₀ V₁ V₂ V₃ ∧ WeakPatchingCondition V₀ V₁ V₂ V₃ (N₀ : Set (ValuationSubring K))

/-- K2 gives its form for finite sets. -/
theorem kernelTwoFinite_of_kernelTwo (h : KernelTwo k K) : KernelTwoFinite k K := by
  intro V₀ V₁ h₀ h₁ N₀
  obtain ⟨V₂, V₃, hdat, hA⟩ := h V₀ V₁ h₀ h₁
  exact ⟨V₂, V₃, hdat, hA.mono (Set.subset_univ _)⟩

/-- Proposition 12.1.12 of Volume 9 for one function field: with normal completions, Step 5 and K2 give the conclusion of `Fund_n`. -/
theorem fundamentalPair_of_kernelTwo (hN : CompleteNormalCompletion k K) (hR : RemovalStep k K)
    (h2 : KernelTwo k K) : FundamentalPair k K := fun V₀ V₁ h₀ h₁ => by
  obtain ⟨V₂, V₃, hdat, hA⟩ := h2 V₀ V₁ h₀ h₁
  exact fundamentalOn_univ_of_weakPatchingCondition hN hR hdat hA

/-- Theorem 12.7.13 of Volume 9, part 2, for one function field: with normal completions and Step 5, the form of K2 for finite sets gives `Fund_4(N₀)` for each finite set `N₀`. -/
theorem fundamentalOn_of_kernelTwoFinite (hN : CompleteNormalCompletion k K)
    (hR : RemovalStep k K) (h2 : KernelTwoFinite k K) {V₀ V₁ : Set (Subalgebra k K)}
    (h₀ : IsCompleteNormalModel k V₀) (h₁ : IsCompleteNormalModel k V₁)
    (N₀ : Finset (ValuationSubring K)) : FundamentalOn V₀ V₁ (N₀ : Set (ValuationSubring K)) := by
  obtain ⟨V₂, V₃, hdat, hA⟩ := h2 V₀ V₁ h₀ h₁ N₀
  exact fundamentalOn_of_weakPatchingCondition hN hR hdat hA

end Theorem

/-! ### The statements over algebraically closed fields and box E6 -/

/-- Step 5 for all function fields of dimension 4: over an algebraically closed field `k` of characteristic `p`, `Princ_4^w(k)` gives `RemovalStep k K` for each function field `K` of dimension 4 over `k`. This statement is open as a statement of the project. The handbook proves it (Step 5 of the proof of Theorem 12.7.13), but the proof is not in a journal, and the translation of the models of Zariski into schemes is not formalized. -/
def PrincipalizationGivesRemoval (p : ℕ) : Prop :=
  ∀ (k K : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K],
    IsFunctionField k K → Algebra.trdeg k K = 4 → WeakPrincipalizationFour k → RemovalStep k K

/-- The kernel K2 (Conjecture 12.1.10 of Volume 9) for all function fields of dimension 4 over algebraically closed fields of characteristic `p`. It is open for each prime `p`. -/
def KernelTwoFour (p : ℕ) : Prop :=
  ∀ (k K : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K],
    IsFunctionField k K → Algebra.trdeg k K = 4 → KernelTwo k K

/-- Proposition 12.1.12 of Volume 9 (Theorem 12.7.13, last sentence): K1 and K2 give `Fund_4`, with normal completions and Step 5. -/
theorem fundamentalTheoremInDim_of_kernelTwo {p : ℕ}
    (hP : ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharP k p], WeakPrincipalizationFour k)
    (hPR : PrincipalizationGivesRemoval.{u} p) (h2 : KernelTwoFour.{u} p)
    (hN : ∀ (k K : Type u) [Field k] [Field K] [Algebra k K], IsFunctionField k K →
      CompleteNormalCompletion k K) :
    FundamentalTheoremInDim.{u} p 4 := by
  intro k K _ _ _ _ _ hK htr
  exact fundamentalPair_of_kernelTwo (hN k K hK) (hPR k K hK htr (hP k)) (h2 k K hK htr)

/-- Box E6. Theorem 3.29.11 of Volume 9 (`weakPrincipalization_of_embeddedResolution`) applies over each algebraically closed field, because such a field is infinite and perfect. So `Emb_3^bd,iso(k)` gives `Princ_4^w(k)`. The theorem is not proved here. -/
theorem weakPrincipalizationFour_of_embeddedResolution_of_isAlgClosed
    (h6 : weakPrincipalization_of_embeddedResolution.{u}) (k : Type u) [Field k] [IsAlgClosed k]
    (hemb : EmbeddedResolutionThreefoldBoundaryIso k) : WeakPrincipalizationFour k :=
  h6 k hemb

/-- Corollary 12.7.31 of Volume 9, part 1, in the language of models. Theorem 3.29.11, `Emb_3^bd,iso` over the algebraically closed fields of characteristic `p`, Step 5 and K2 give `Fund_4`, with normal completions. -/
theorem fundamentalTheoremInDim_of_embeddedResolution {p : ℕ}
    (h6 : weakPrincipalization_of_embeddedResolution.{u})
    (hemb : ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharP k p],
      EmbeddedResolutionThreefoldBoundaryIso k)
    (hPR : PrincipalizationGivesRemoval.{u} p) (h2 : KernelTwoFour.{u} p)
    (hN : ∀ (k K : Type u) [Field k] [Field K] [Algebra k K], IsFunctionField k K →
      CompleteNormalCompletion k K) :
    FundamentalTheoremInDim.{u} p 4 := by
  refine fundamentalTheoremInDim_of_kernelTwo ?_ hPR h2 hN
  intro k _ _ _
  exact weakPrincipalizationFour_of_embeddedResolution_of_isAlgClosed h6 k (hemb k)

/-- Corollary 12.7.31 of Volume 9, part 2, in the language of models. Theorem 3.29.11, `Emb_3^bd,iso` over the algebraically closed fields of characteristic `p`, Step 5 and K2 give `PatchFour p` over algebraically closed fields, with the two known statements `CompleteNormalCompletion` and `ModelRestriction`. The last step is box E8. -/
theorem patchFourAlgClosed_of_embeddedResolution {p : ℕ}
    (h6 : weakPrincipalization_of_embeddedResolution.{u})
    (hemb : ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharP k p],
      EmbeddedResolutionThreefoldBoundaryIso k)
    (hPR : PrincipalizationGivesRemoval.{u} p) (h2 : KernelTwoFour.{u} p)
    (hN : ∀ (k K : Type u) [Field k] [Field K] [Algebra k K], IsFunctionField k K →
      CompleteNormalCompletion k K)
    (hR : ∀ (k K : Type u) [Field k] [Field K] [Algebra k K], IsFunctionField k K →
      ModelRestriction k K) :
    PatchFourAlgClosed.{u} p :=
  patchFourAlgClosed_of_fundamentalTheoremInDim
    (fundamentalTheoremInDim_of_embeddedResolution h6 hemb hPR h2 hN) hN hR

end Singularity.T8FundamentalRoute
