/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T8Completion
import Singularity.Valuation.T8FundamentalRoute

/-!
# The assembly of Target T8 without the completion hypothesis

Target T8, box A1n of milestone S16 (#686). Box E5 (`fundamentalTheoremInDim_of_kernelTwo` in `Singularity/Valuation/T8FundamentalRoute.lean`) and box A1 (`Singularity/Valuation/T8Assembly.lean`) take the named statement `CompleteNormalCompletion k K` for each function field as a hypothesis. This file removes this hypothesis. It uses the results of box E9 (`Singularity/Valuation/T8Completion.lean`).

Box E5 uses normal completions only for the join of two complete normal models. This join is a complete model. The normalization of a complete model is a normal completion of the model, with no compactification (`isNormalCompletion_normalization_of_complete`). So box E5 needs no hypothesis on completions.

The bridge from `Fund_4` to `TwoModelsFour` uses all three conditions of a normal completion for two general models `X₁` and `X₂`. Here the third condition is local. A valuation with a regular center on `X₁` has a regular center on one chart `A` of `X₁`, and the affine model `A` has a normal completion (`exists_isNormalCompletion_singleton`). So `Fund_4` is applied once more for each chart of `X₁` and of `X₂`, as in box E8. The first two conditions come from `exists_completion_of_isModel`. So the bridge does not need the theorem of Nagata.

## Main results

* `fundamentalOn_of_weakPatchingCondition'`: box E5, Theorem 12.7.13 of Volume 9, part 2, with `RemovalStep` and no hypothesis on completions.
* `fundamentalTheoremInDim_of_kernelTwo'`: K1, Step 5 and K2 give `Fund_4` (Proposition 12.1.12).
* `twoModelsFour_conclusion_of_fundamentalPair'`, `twoModelsFourAlgClosed_of_fundamentalTheoremInDim''`: `Fund_4` alone gives `TwoModelsFour p` over algebraically closed fields.
* `patchFourAlgClosed_of_kernels'`, `twoModelsFourAlgClosed_of_kernels'`: box A1n. K1, Step 5 and K2 give `PatchFourAlgClosed p` and `TwoModelsFourAlgClosed p`, with no other hypothesis.

K1, Step 5 and K2 are open.

## References

* The handbook, Volume 9, Section 12.1, Propositions 12.1.7 and 12.1.12, Corollary 12.1.13.
* The handbook, Volume 9, Section 12.7, Theorem 12.7.13.
-/

universe u

namespace Singularity.T8AssemblyNoCompletion

open T8Statements T8Models T8Join T8Reductions T8FundamentalRoute T8Completion

section Completion

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

/-- The normalization of a complete model `X` is a normal completion of `X`. The model `X` is its own compactification. -/
theorem isNormalCompletion_normalization_of_complete {X : Set (Subalgebra k K)}
    (hX : IsModel k X)
    (hc : ∀ V : ValuationSubring K, (∀ c : k, algebraMap k K c ∈ V) → HasCenterOn V X) :
    IsNormalCompletion X (normalization X) :=
  isNormalCompletion_normalization hX subset_rfl hX hc

/-- The join of two complete normal models has a normal completion: the normalization of the join. -/
theorem isNormalCompletion_normalization_join {X Y : Set (Subalgebra k K)}
    (hX : IsCompleteNormalModel k X) (hY : IsCompleteNormalModel k Y) :
    IsNormalCompletion (join X Y) (normalization (join X Y)) :=
  isNormalCompletion_normalization_of_complete
    (isModel_join (isModel_of_isCompleteNormalModel hX) (isModel_of_isCompleteNormalModel hY))
    fun V hV => hasCenterOn_join_iff.mpr ⟨hX.2.2.1 V hV, hY.2.2.1 V hV⟩

end Completion

/-! ### Box E5 without the completion hypothesis -/

section Theorem

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

/-- Box E5, Theorem 12.7.13 of Volume 9, part 2, with Step 5 (`RemovalStep`) and no hypothesis on completions. Let `V_2` and `V_3` be models as in Construction 12.7.11 for `V_0` and `V_1`, and let a set `N₀` of valuations satisfy (A^w)(N₀). Then `Fund_4(N₀)` holds for `V_0` and `V_1`. The proof is the proof of `T8FundamentalRoute.fundamentalOn_of_weakPatchingCondition`. The model `V_5` is the normalization of the join of `V_4` and `V_3`. -/
theorem fundamentalOn_of_weakPatchingCondition' (hR : RemovalStep k K)
    {V₀ V₁ V₂ V₃ : Set (Subalgebra k K)} {N₀ : Set (ValuationSubring K)}
    (hdat : IsCutkoskyData V₀ V₁ V₂ V₃) (hA : WeakPatchingCondition V₀ V₁ V₂ V₃ N₀) :
    FundamentalOn V₀ V₁ N₀ := by
  obtain ⟨U, hU, hUV₂, hUreg, hL, hAcl⟩ := hA
  have h₃ := hdat.isCompleteNormalModel_three
  obtain ⟨V₄, h₄, h₄₂, h₄U, h₄iso⟩ :=
    hR V₂ V₃ U hdat.isCompleteNormalModel_two h₃ hU hUV₂ hUreg
  have h₅ := isNormalCompletion_normalization_join h₄ h₃
  have h₅J := modelDominates_of_isNormalCompletion h₅ fun V hV =>
    hasCenterOn_join_iff.mpr ⟨h₄.2.2.1 V hV, h₃.2.2.1 V hV⟩
  refine ⟨normalization (join V₄ V₃), h₅.1, modelDominates_trans h₅J (modelDominates_trans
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

/-- Proposition 12.1.12 of Volume 9 for one function field: Step 5 and K2 give the conclusion of `Fund_n`, with no hypothesis on completions. -/
theorem fundamentalPair_of_kernelTwo' (hR : RemovalStep k K) (h2 : KernelTwo k K) :
    FundamentalPair k K := fun V₀ V₁ h₀ h₁ => by
  obtain ⟨V₂, V₃, hdat, hA⟩ := h2 V₀ V₁ h₀ h₁
  obtain ⟨W, hW, hW₀, hW₁, hreg⟩ := fundamentalOn_of_weakPatchingCondition' hR hdat hA
  exact ⟨W, hW, hW₀, hW₁, fun V => hreg V (Set.mem_univ V)⟩

end Theorem

/-- Proposition 12.1.12 of Volume 9 (Theorem 12.7.13, last sentence): K1, Step 5 and K2 give `Fund_4`, with no hypothesis on completions. -/
theorem fundamentalTheoremInDim_of_kernelTwo' {p : ℕ}
    (hP : ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharP k p], WeakPrincipalizationFour k)
    (hPR : PrincipalizationGivesRemoval.{u} p) (h2 : KernelTwoFour.{u} p) :
    FundamentalTheoremInDim.{u} p 4 := by
  intro k K _ _ _ _ _ hK htr
  exact fundamentalPair_of_kernelTwo' (hPR k K hK htr (hP k)) (h2 k K hK htr)

/-! ### The bridge to the problem on two models without the theorem of Nagata -/

section TwoModels

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

/-- The conclusion of `Fund_n` for `K/k` gives the conclusion of `TwoModelsFour` for `K/k`, with no other hypothesis. Let `X₁` and `X₂` be proper and birational over `S`. Let `X̄₁` and `X̄₂` be complete normal models that map to `X₁` and `X₂` above `X₁` and `X₂` (`exists_completion_of_isModel`). `Fund_n` gives a model `W₀` that dominates `X̄₁` and `X̄₂`. Then `Fund_n` is applied once for each chart `A` of `X₁` and of `X₂`, with the normal completion of `A` (`exists_regularOn_finset'`). This gives a model `W`. A valuation with a regular center on `X₁` or on `X₂` has a regular center on a chart, so it has a regular center on `W`. The open set of `W` above `S` is the model `Y`. -/
theorem twoModelsFour_conclusion_of_fundamentalPair' (hF : FundamentalPair k K)
    {S X₁ X₂ : Set (Subalgebra k K)} (hS : IsModel k S) (hX₁ : IsModel k X₁) (hX₂ : IsModel k X₂)
    (h₁ : IsProperBirational X₁ S) (h₂ : IsProperBirational X₂ S) :
    ∃ Y : Set (Subalgebra k K), IsModel k Y ∧ IsProperBirational Y S ∧ ModelDominates Y X₁ ∧
      ModelDominates Y X₂ ∧ ∀ V : ValuationSubring K,
        HasRegularCenterOn V X₁ ∨ HasRegularCenterOn V X₂ → HasRegularCenterOn V Y := by
  classical
  obtain ⟨X₁bar, hX₁bar, hX₁barX₁⟩ := exists_completion_of_isModel hX₁
  obtain ⟨X₂bar, hX₂bar, hX₂barX₂⟩ := exists_completion_of_isModel hX₂
  obtain ⟨W₀, hW₀, hW₀X₁, hW₀X₂, -⟩ := hF X₁bar X₂bar hX₁bar hX₂bar
  obtain ⟨W, hW, hWW₀, hWreg⟩ := exists_regularOn_finset' hF hW₀
    (hX₁.2.1.toFinset ∪ hX₂.2.1.toFinset) fun B hB => by
      rcases Finset.mem_union.mp hB with hB | hB
      · exact hX₁.2.2.1 B (hX₁.2.1.mem_toFinset.mp hB)
      · exact hX₂.2.2.1 B (hX₂.2.1.mem_toFinset.mp hB)
  have hsub : ∀ {X Xbar : Set (Subalgebra k K)}, ModelDominates W Xbar →
      (∀ C ∈ Xbar, ∀ V : ValuationSubring K, (∀ c : C, (c : K) ∈ V) → HasCenterOn V X →
        ∃ A ∈ X, (A : Set K) ⊆ centerLocalRing V C) →
      ∀ V : ValuationSubring K, HasCenterOn V X → ∀ C ∈ W, (∀ c : C, (c : K) ∈ V) →
        ∃ A ∈ X, (A : Set K) ⊆ centerLocalRing V C := by
    intro X Xbar hWX hXbarX V hV C hC hCV
    obtain ⟨D, hD, hDV, hDC⟩ := exists_center_of_modelDominates hWX hC hCV
    obtain ⟨A, hA, hAD⟩ := hXbarX D hD V hDV hV
    exact ⟨A, hA, hAD.trans hDC⟩
  have hsub₁ := hsub (modelDominates_trans hWW₀ hW₀X₁) hX₁barX₁
  have hsub₂ := hsub (modelDominates_trans hWW₀ hW₀X₂) hX₂barX₂
  have hS' : ∀ V : ValuationSubring K, HasCenterOn V S → ∀ C ∈ W, (∀ c : C, (c : K) ∈ V) →
      ∃ A ∈ S, (A : Set K) ⊆ centerLocalRing V C := by
    intro V hV C hC hCV
    obtain ⟨A₁, hA₁, hA₁C⟩ := hsub₁ V (h₁.2 V hV) C hC hCV
    obtain ⟨A, hA, hAA₁⟩ :=
      h₁.1 A₁ hA₁ V fun a => centerLocalRing_subset_valuationSubring hCV (hA₁C a.2)
    exact ⟨A, hA, hAA₁.trans (centerLocalRing_subset_of_subset hA₁C)⟩
  obtain ⟨Y, hY, hYS, hYW⟩ := modelRestriction S W hS (isModel_of_isCompleteNormalModel hW)
    (fun V hV => hasCenterOn_of_isCompleteNormalModel hW (algebraMap_mem_of_hasCenterOn hV)) hS'
  have hYS' : ∀ V : ValuationSubring K, HasCenterOn V Y → HasCenterOn V S :=
    fun V hV => hasCenterOn_of_modelDominates hYS.1 hV
  have hdom : ∀ {X : Set (Subalgebra k K)}, IsProperBirational X S →
      (∀ V : ValuationSubring K, HasCenterOn V X → ∀ C ∈ W, (∀ c : C, (c : K) ∈ V) →
        ∃ A ∈ X, (A : Set K) ⊆ centerLocalRing V C) → ModelDominates Y X := by
    intro X hXS hXW D hD V hDV
    obtain ⟨C, hC, hCV, hDC⟩ := hYW D hD V hDV
    obtain ⟨A, hA, hAC⟩ := hXW V (hXS.2 V (hYS' V ⟨D, hD, hDV⟩)) C hC hCV
    refine ⟨A, hA, ?_⟩
    rw [hDC]
    exact hAC
  refine ⟨Y, hY, hYS, hdom h₁ hsub₁, hdom h₂ hsub₂, fun V hV => ?_⟩
  have hc : HasCenterOn V S := by
    rcases hV with ⟨B, hB, hBV, -⟩ | ⟨B, hB, hBV, -⟩
    · exact hasCenterOn_of_modelDominates h₁.1 ⟨B, hB, hBV⟩
    · exact hasCenterOn_of_modelDominates h₂.1 ⟨B, hB, hBV⟩
  refine hasRegularCenterOn_of_hasLocalRingsIn (isSeparatedModel_of_isCompleteNormalModel hW) hYW
    (hYS.2 V hc) (hWreg V (Or.inr ?_))
  rcases hV with ⟨B, hB, hBV, hreg⟩ | ⟨B, hB, hBV, hreg⟩
  · exact ⟨B, Finset.mem_coe.mpr (Finset.mem_union_left _ (hX₁.2.1.mem_toFinset.mpr hB)),
      hBV, hreg⟩
  · exact ⟨B, Finset.mem_coe.mpr (Finset.mem_union_right _ (hX₂.2.1.mem_toFinset.mpr hB)),
      hBV, hreg⟩

end TwoModels

/-- The bridge from `Fund_4` to `TwoModelsFour p` over algebraically closed fields, with no other hypothesis. Unlike `T8Completion.twoModelsFourAlgClosed_of_fundamentalTheoremInDim'`, it does not use the theorem of Nagata. -/
theorem twoModelsFourAlgClosed_of_fundamentalTheoremInDim'' {p : ℕ}
    (hF : FundamentalTheoremInDim.{u} p 4) : TwoModelsFourAlgClosed.{u} p := by
  intro k K _ _ _ _ _ hK htr S X₁ X₂ hS hX₁ hX₂ h₁ h₂
  exact twoModelsFour_conclusion_of_fundamentalPair' (hF k K hK htr) hS hX₁ hX₂ h₁ h₂

/-! ### Box A1n: the assembly -/

/-- Box A1n. Corollary 12.1.13 of Volume 9 over algebraically closed fields: the kernels K1 and K2, with Step 5, give Target T8 for one model over each algebraically closed field of characteristic `p`. There is no other hypothesis. -/
theorem patchFourAlgClosed_of_kernels' {p : ℕ}
    (hK1 : ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharP k p], WeakPrincipalizationFour k)
    (hPR : PrincipalizationGivesRemoval.{u} p) (hK2 : KernelTwoFour.{u} p) :
    PatchFourAlgClosed.{u} p :=
  patchFourAlgClosed_of_fundamentalTheoremInDim' (fundamentalTheoremInDim_of_kernelTwo' hK1 hPR hK2)

/-- Box A1n. The kernels K1 and K2, with Step 5, give the problem on two models over each algebraically closed field of characteristic `p`. There is no other hypothesis. -/
theorem twoModelsFourAlgClosed_of_kernels' {p : ℕ}
    (hK1 : ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharP k p], WeakPrincipalizationFour k)
    (hPR : PrincipalizationGivesRemoval.{u} p) (hK2 : KernelTwoFour.{u} p) :
    TwoModelsFourAlgClosed.{u} p :=
  twoModelsFourAlgClosed_of_fundamentalTheoremInDim''
    (fundamentalTheoremInDim_of_kernelTwo' hK1 hPR hK2)

end Singularity.T8AssemblyNoCompletion

