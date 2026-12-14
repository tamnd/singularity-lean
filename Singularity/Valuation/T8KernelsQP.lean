/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Statements.PrincipalizationQP
import Singularity.Valuation.T8KernelTwoTrivial
import Singularity.Valuation.T8AnyField
import Singularity.Valuation.T8ProjectiveModels

/-!
# The faithful kernels of Target T8: the projective form of the route through Fund_4

Target T8, milestone S16, issue #686. This file states the kernels K1 and K2 and the fundamental theorem `Fund_4` in the projective form of the handbook, over one arbitrary field `k`, and proves Target T8 from them.

* The kernel K1 is `WeakPrincipalizationFourQP k` of `Singularity/Statements/PrincipalizationQP.lean` (Definition 12.7.10, part 1, of Volume 9): `U` is regular and quasi-projective over `k`, and the output `W` is quasi-projective over `k`.
* The kernel K2 is `KernelTwoProjective k K` (Conjecture 12.8.19): the models `V_0`, `V_1`, `V_2` and `V_3` are all normal and projective.
* The fundamental theorem is `FundamentalPairProjective k K` (Definition 12.6.1): projective inputs and a projective output.
* Step 5 of Theorem 12.7.13 is `RemovalStepProjective k K`: projective models `V_2` and `V_3` give a projective model `V_4`.

The old statements `T8RemovalModel.KernelTwoProj` and `T8Reductions.FundamentalPair` take complete models `V_0` and `V_1`. With `V_0 = V_1 = X`, `KernelTwoProj` asks for the statement `RegChow_4` (`T8KernelTwoTrivial.regularProjectiveChow_of_kernelTwoProj`, #900), which is open in characteristic `p`. The statements of this file have projective models `V_0` and `V_1`, as the handbook has. So they do not ask for `RegChow_4`. With Step 5, `KernelTwoProjective` is equivalent to `FundamentalPairProjective` (`kernelTwoProjective_iff`): it asserts nothing beyond the handbook `Fund_4`.

The route uses no theorem of Nagata. Its place is taken by one known statement, the projective bridge `WeakPrincipalizationProjBridge`: an admissible projective modification over a regular open set of a projective model extends to a projective modification of the model (Lemmas 12.7.6 and 12.7.7 of Volume 9 and [Har77, II.7.10]).

## Main definitions

* `WeakPrincipalizationFourModelProj k K`: the model form of K1 with a projective normal model `X` and a projective normal output.
* `WeakPrincipalizationProjBridge k K`: K1 over `k` gives the model form. Known mathematics, proved in dimension 4 (`T8RegularLocalUFD.weakPrincipalizationProjBridge`).
* `RemovalStepProjective k K`: Step 5 of Theorem 12.7.13 with projective models `V_2`, `V_3` and `V_4`.
* `IsCutkoskyDataProjective`: the data of Construction 12.7.11 with projective models `V_2` and `V_3`.
* `KernelTwoProjective k K`: the kernel K2, Conjecture 12.8.19, over the field `k`. Open.
* `FundamentalPairProjective k K`: `Fund_4`, Definition 12.6.1, over the field `k`.
* `KernelTwoFourProjectiveAllFields p`, `KernelTwoFourProjective p`, `WeakPrincipalizationProjBridgeFour p`: the kernel K2 and the bridge for all function fields of dimension 4, over all fields or over the algebraically closed fields of characteristic `p`.

## Main results

* `removalStepProjective_of_model`: Step 5 from the model form of K1 (box S5a in the projective form).
* `fundamentalOn_of_weakPatchingConditionProjective`, `fundamentalPairProjective_of_kernelTwoProjective`: box E5 (Theorem 12.7.13, part 2) with a projective output.
* `kernelTwoProjective_of_fundamentalPairProjective`, `kernelTwoProjective_iff`: the trivial pair (Proposition 3.67.3, part 2). With Step 5, K2 is equivalent to `Fund_4`.
* `exists_regularOn_finset_proj`, `patchFour_conclusion_of_fundamentalPairProjective`: box E8 (Proposition 12.1.7) inside projective models.
* `patchFour_conclusion_of_kernelsQP`: Target T8 for one model over one field `k`, from K1 over `k`, the bridge and K2 for `K/k`.
* `patchFour_of_kernelsQP_allFields`, `patchFourAlgClosed_of_kernelsQP`, `patchFourOfAlgClosed_of_kernelsQP_allFields`: Target T8 over all fields, over the algebraically closed fields (Corollary 12.7.31, part 2), and the box K5.

## The choices

All statements are for one field `k` and one extension `K` of `k`. No statement asks that `k` is algebraically closed, except the statements with `AlgClosed` in the name. The proofs of Step 5, E5 and E8 are the proofs of `T8RemovalModel.removalStepProj_of_model`, `T8RemovalModel.fundamentalOn_of_weakPatchingConditionProj` and `T8Completion.patchFour_conclusion_of_fundamentalPair'`, with one more conjunct: the models stay projective. The facts on projective models come from `Singularity/Valuation/T8ProjectiveModels.lean`: the normalization of the join of two projective models is projective (`T8ProjectiveModels.isProjectiveNormal_normalization_join`, the lemma of Segre), and each model and each affine model has a projective normal completion (`T8ProjectiveModels.exists_completion_of_isModel_proj` and `T8ProjectiveModels.exists_isNormalCompletion_singleton_proj`).

Step 5 uses projectivity three times. `V_3` is projective, so the ideal of its coordinates gives the rational map to `V_3`. `V_2` is projective, so the regular open set `Ũ` of `V_2` is quasi-projective, and K1 applies to it. K1 gives a projective morphism, so `V_4` is projective. Step 6 (box E5) needs this to make its output projective, and box E8 needs it to iterate.

A projective normal model is `IsProjectiveNormal k Y T` of `Singularity/Valuation/T8RemovalModel.lean`: the normalization of the projective closure of `Spec k[T]`, with `1 ∈ T`. Over any field this is the usual notion: embed a normal projective variety by the sections `s_0, ..., s_n` of a very ample sheaf, and take `T = {s_i / s_0}`.

The bridge `WeakPrincipalizationProjBridge` is a named hypothesis of the theorems of this file. Its proof translates the models of Zariski into schemes. Let `X` be projective and normal, `Ũ ⊆ X` regular and open, and `I` the fractional ideal of `F` on `Ũ`. Then `Ũ` is quasi-projective, and K1 gives a projective `σ : W → Ũ`. By Lemma 12.7.6, `σ` is the blowup of an ideal `J` with `V(J)` in the non-principal locus `N`. By Lemma 12.7.7, part 2, `J` extends to `J̄` on `X` with `V(J̄) ⊆ N̄`. The normalization of the blowup of `J̄` is projective [Har77, II.7.10], equal to `W` over `Ũ` and to `X` outside `N̄`. Mathlib has no blowups and no projective morphisms, so the project does not follow this proof. It proves the bridge in dimension 4 on the models of Zariski: `T8BridgeProj.weakPrincipalizationProjBridge_of_regularLocalUFD` uses the factoriality of regular local rings, and `T8RegularLocalUFD.regularLocalUFD` proves this factoriality, so `T8RegularLocalUFD.weakPrincipalizationProjBridge` has no hypothesis other than the dimension.

## References

* The handbook, Volume 9: Definition 12.6.1 (`Fund_4`), Lemmas 12.7.6, 12.7.7 and 12.7.9, Definition 12.7.10 (the kernel K1), Construction 12.7.11, Definition 12.7.12, Theorem 12.7.13, Conjecture 12.8.19 (the kernel K2), Proposition 12.1.7, Corollary 12.7.31 and Proposition 3.67.3.
* [Har77] R. Hartshorne, *Algebraic geometry*, Graduate Texts in Math. 52, Springer, 1977.
-/

universe u

namespace Singularity.T8KernelsQP

open T8Statements T8Models T8Join T8Reductions T8FundamentalRoute T8Completion
  T8CompactnessIdeal T8AssemblyNoCompletion T8RemovalModel T8KernelTwoTrivial T8AnyField
  T8ProjectiveModels

open scoped Pointwise

/-! ### The model form of K1 and the projective bridge -/

section Definitions

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

variable (k K) in
/-- The model form of the kernel K1 with a projective normal model `X` and a projective normal output. Let `X` be a projective normal model, let `Ũ` be a regular open set of `X`, given by a model `U`, and let `F` be a finite subset of `K` with a nonzero element. Then there is a projective normal model `W` that dominates `X` with these properties.

* Over `Ũ`, the model `W` is regular, and the ideal that `F` generates is principal.
* `W → X` is an isomorphism outside the closure of the set of the centers on `U` where the ideal is not principal. -/
def WeakPrincipalizationFourModelProj : Prop :=
  ∀ (X U : Set (Subalgebra k K)) (F : Finset K), IsCompleteNormalModel k X →
    (∃ T : Finset K, IsProjectiveNormal k X T) → IsModel k U →
    HasLocalRingsIn U X → IsRegularModel U → (∃ f ∈ F, f ≠ 0) →
    ∃ W : Set (Subalgebra k K), IsCompleteNormalModel k W ∧
      (∃ T' : Finset K, IsProjectiveNormal k W T') ∧ ModelDominates W X ∧
      (∀ V : ValuationSubring K, HasCenterOn V U → HasRegularCenterOn V W ∧
        ∀ C ∈ W, (∀ c : C, (c : K) ∈ V) → IsPrincipalAtCenter V C F) ∧
      ∀ V : ValuationSubring K, ¬ IsInNonPrincipalClosure V U X F → ∀ C ∈ W, ∀ D ∈ X,
        (∀ c : C, (c : K) ∈ V) → (∀ d : D, (d : K) ∈ V) →
          centerLocalRing V C = centerLocalRing V D

variable (k K) in
/-- **The projective bridge** (box S5b in the projective form). The kernel K1 over `k` (`WeakPrincipalizationFourQP k`) gives the model form `WeakPrincipalizationFourModelProj k K`.

For a function field `K` of dimension 4 over `k` this is known mathematics: Lemmas 12.7.6, 12.7.7 and 12.7.9 of Volume 9, [Har77, II.7.10, II.7.17 and Exercise II.5.15], the finiteness of the normalization and the factoriality of regular local rings. The docstring of the file gives the proof. It uses no theorem of Nagata. `Singularity.T8RegularLocalUFD.weakPrincipalizationProjBridge` proves it for every function field `K` of dimension 4 over every field `k`, with no hypothesis. For `K` of another dimension it is not proved, and the proof of Target T8 does not need it. -/
def WeakPrincipalizationProjBridge : Prop :=
  WeakPrincipalizationFourQP k → WeakPrincipalizationFourModelProj k K

variable (k K) in
/-- **Step 5 of Theorem 12.7.13 of Volume 9 in the projective form.** Let `V_2` and `V_3` be projective normal models, and let `Ũ` be a regular open set of `V_2`, given by a model `U`. Then there is a projective normal model `V_4` that dominates `V_2`, regular over `Ũ`, such that `V_4 ⇢ V_3` is a morphism over `Ũ`, and `V_4 → V_2` is an isomorphism outside the closure of `Φ ∩ Ũ`, where `Φ` is the fundamental locus of `V_2 ⇢ V_3`. -/
def RemovalStepProjective : Prop :=
  ∀ V₂ V₃ U : Set (Subalgebra k K), IsCompleteNormalModel k V₂ →
    (∃ T : Finset K, IsProjectiveNormal k V₂ T) → IsCompleteNormalModel k V₃ →
    (∃ T : Finset K, IsProjectiveNormal k V₃ T) →
    IsModel k U → HasLocalRingsIn U V₂ → IsRegularModel U →
    ∃ V₄ : Set (Subalgebra k K), IsCompleteNormalModel k V₄ ∧
      (∃ T : Finset K, IsProjectiveNormal k V₄ T) ∧ ModelDominates V₄ V₂ ∧
      (∀ V : ValuationSubring K, HasCenterOn V U →
        HasRegularCenterOn V V₄ ∧ IsDefinedAt V V₄ V₃) ∧
      ∀ V : ValuationSubring K, ¬ IsInFundamentalClosure V U V₂ V₃ → ∀ C ∈ V₄, ∀ D ∈ V₂,
        (∀ c : C, (c : K) ∈ V) → (∀ d : D, (d : K) ∈ V) →
          centerLocalRing V C = centerLocalRing V D

/-- The data of Construction 12.7.11 of Volume 9 (`IsCutkoskyData`) with projective normal models `V_2` and `V_3`. In the handbook, `V_0` and `V_1` are projective, and Construction 12.7.11 makes `V_2` and `V_3` projective. -/
structure IsCutkoskyDataProjective (V₀ V₁ V₂ V₃ : Set (Subalgebra k K)) : Prop
    extends IsCutkoskyData V₀ V₁ V₂ V₃ where
  projective_two : ∃ T : Finset K, IsProjectiveNormal k V₂ T
  projective_three : ∃ T : Finset K, IsProjectiveNormal k V₃ T

variable (k K) in
/-- **The kernel K2, Conjecture 12.8.19 of Volume 9, over the field `k`.** For each pair of projective normal models `V_0` and `V_1`, there are projective normal models `V_2` and `V_3` as in Construction 12.7.11 that satisfy (A^w) (Definition 12.7.12) for the set of all valuations. This statement is open. -/
def KernelTwoProjective : Prop :=
  ∀ V₀ V₁ : Set (Subalgebra k K),
    IsCompleteNormalModel k V₀ → (∃ T : Finset K, IsProjectiveNormal k V₀ T) →
    IsCompleteNormalModel k V₁ → (∃ T : Finset K, IsProjectiveNormal k V₁ T) →
    ∃ V₂ V₃ : Set (Subalgebra k K), IsCutkoskyDataProjective V₀ V₁ V₂ V₃ ∧
      WeakPatchingCondition V₀ V₁ V₂ V₃ Set.univ

variable (k K) in
/-- **`Fund_n`, Definition 12.6.1 of Volume 9, for the function field `K/k`.** For two projective normal models `M₀` and `M₁`, there is a projective normal model `W` that dominates `M₀` and `M₁`, such that each valuation with a regular center on `M₀` or on `M₁` has a regular center on `W`. The statement `T8KernelTwoTrivial.FundamentalPairProj` has complete models `M₀` and `M₁`. -/
def FundamentalPairProjective : Prop :=
  ∀ M₀ M₁ : Set (Subalgebra k K),
    IsCompleteNormalModel k M₀ → (∃ T : Finset K, IsProjectiveNormal k M₀ T) →
    IsCompleteNormalModel k M₁ → (∃ T : Finset K, IsProjectiveNormal k M₁ T) →
    ∃ W : Set (Subalgebra k K), IsCompleteNormalModel k W ∧
      (∃ T : Finset K, IsProjectiveNormal k W T) ∧ ModelDominates W M₀ ∧ ModelDominates W M₁ ∧
        ∀ V : ValuationSubring K,
          HasRegularCenterOn V M₀ ∨ HasRegularCenterOn V M₁ → HasRegularCenterOn V W

end Definitions

/-! ### Step 5 in the projective form -/

section RemovalStep

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

/-- **Step 5 of Theorem 12.7.13 of Volume 9 in the projective form** (box S5a). `WeakPrincipalizationFourModelProj k K` gives `RemovalStepProjective k K`. Let `V_3` be the normalization of the projective closure of `Spec k[T]`. Apply the model form of K1 to the projective model `V_2`, the open set `Ũ` and `T`. This gives a projective normal model `V_4`.

* Over `Ũ`, the model `V_4` is regular and the ideal that `T` generates is principal. The charts of `V_4` are integrally closed, so `V_4 ⇢ V_3` is defined there (`exists_le_of_isPrincipalAtCenter`).
* The closure of the non-principal locus lies in the closure of `Φ ∩ Ũ` (`isInFundamentalClosure_of_isInNonPrincipalClosure`). So `V_4 → V_2` is an isomorphism outside the closure of `Φ ∩ Ũ`. -/
theorem removalStepProjective_of_model (h : WeakPrincipalizationFourModelProj k K) :
    RemovalStepProjective k K := by
  rintro V₂ V₃ U h₂ h₂p - ⟨T, hP⟩ hU hUV hUreg
  obtain ⟨W, hW, hWp, hW₂, hWU, hWiso⟩ :=
    h V₂ U T h₂ h₂p hU hUV hUreg ⟨1, hP.1, one_ne_zero⟩
  refine ⟨W, hW, hWp, hW₂, fun V hV => ⟨(hWU V hV).1, fun C hC hCV => ?_⟩, fun V hV => ?_⟩
  · obtain ⟨hCaff, hCic⟩ := hW.2.1 C hC
    have := hCic
    exact exists_le_of_isPrincipalAtCenter hP hCaff.2 hCV ((hWU V hV).2 C hC hCV)
  · exact hWiso V fun hn => hV (isInFundamentalClosure_of_isInNonPrincipalClosure hP hUV hn)

/-- K1 over `k` and the projective bridge give Step 5 in the projective form. -/
theorem removalStepProjective_of_kernelOne (hK1 : WeakPrincipalizationFourQP k)
    (hB : WeakPrincipalizationProjBridge k K) : RemovalStepProjective k K :=
  removalStepProjective_of_model (hB hK1)

end RemovalStep

/-! ### Box E5 in the projective form -/

section Fundamental

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

/-- **Box E5, Theorem 12.7.13 of Volume 9, part 2, in the projective form.** Let `V_0`, `V_1`, `V_2` and `V_3` be data as in Construction 12.7.11 with projective normal models `V_2` and `V_3`, that satisfy (A^w)(N₀). Then `(Fund_4)(N₀)` holds with a projective normal output. Step 5 gives a projective normal model `V_4`, and the output is the normalization of `join V_4 V_3`. It is projective by the lemma of Segre (`T8ProjectiveModels.isProjectiveNormal_normalization_join`). The rest of the proof is the proof of `T8RemovalModel.fundamentalOn_of_weakPatchingConditionProj`. -/
theorem fundamentalOn_of_weakPatchingConditionProjective (hR : RemovalStepProjective k K)
    {V₀ V₁ V₂ V₃ : Set (Subalgebra k K)} {N₀ : Set (ValuationSubring K)}
    (hdat : IsCutkoskyDataProjective V₀ V₁ V₂ V₃)
    (hA : WeakPatchingCondition V₀ V₁ V₂ V₃ N₀) :
    ∃ W : Set (Subalgebra k K), IsCompleteNormalModel k W ∧
      (∃ T : Finset K, IsProjectiveNormal k W T) ∧ ModelDominates W V₀ ∧ ModelDominates W V₁ ∧
        ∀ V ∈ N₀, HasRegularCenterOn V V₀ ∨ HasRegularCenterOn V V₁ → HasRegularCenterOn V W := by
  classical
  obtain ⟨U, hU, hUV₂, hUreg, hL, hAcl⟩ := hA
  have h₃ := hdat.isCompleteNormalModel_three
  obtain ⟨T₃, hT₃⟩ := hdat.projective_three
  obtain ⟨V₄, h₄, ⟨T₄, hT₄⟩, h₄₂, h₄U, h₄iso⟩ :=
    hR V₂ V₃ U hdat.isCompleteNormalModel_two hdat.projective_two h₃ ⟨T₃, hT₃⟩ hU hUV₂ hUreg
  have h₅ := isNormalCompletion_normalization_join h₄ h₃
  have h₅J := modelDominates_of_isNormalCompletion h₅ fun V hV =>
    hasCenterOn_join_iff.mpr ⟨h₄.2.2.1 V hV, h₃.2.2.1 V hV⟩
  refine ⟨normalization (join V₄ V₃), h₅.1,
    ⟨T₄ * T₃, isProjectiveNormal_normalization_join hT₄ hT₃⟩,
    modelDominates_trans h₅J (modelDominates_trans (modelDominates_join_left V₄ V₃)
      (modelDominates_trans h₄₂ hdat.modelDominates_two_zero)),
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

/-- **Box E5 in the projective form** (Proposition 12.1.12 of Volume 9 for one function field). Step 5 in the projective form and K2 give `Fund_4` (`FundamentalPairProjective`). -/
theorem fundamentalPairProjective_of_kernelTwoProjective (hR : RemovalStepProjective k K)
    (h2 : KernelTwoProjective k K) :
    FundamentalPairProjective k K := fun V₀ V₁ h₀ h₀p h₁ h₁p => by
  obtain ⟨V₂, V₃, hdat, hA⟩ := h2 V₀ V₁ h₀ h₀p h₁ h₁p
  obtain ⟨W, hW, hWp, hW₀, hW₁, hreg⟩ :=
    fundamentalOn_of_weakPatchingConditionProjective hR hdat hA
  exact ⟨W, hW, hWp, hW₀, hW₁, fun V => hreg V (Set.mem_univ V)⟩

/-- **The trivial pair in the projective form** (Proposition 3.67.3, part 2, of Volume 9). `Fund_4` gives K2: for projective normal models `V_0` and `V_1`, take `W` from `Fund_4` and the trivial pair `V_2 = V_3 = W`. -/
theorem kernelTwoProjective_of_fundamentalPairProjective (h : FundamentalPairProjective k K) :
    KernelTwoProjective k K := by
  intro V₀ V₁ h₀ h₀p h₁ h₁p
  obtain ⟨W, hW, hT, hW₀, hW₁, hreg⟩ := h V₀ V₁ h₀ h₀p h₁ h₁p
  exact ⟨W, W, ⟨isCutkoskyData_self hW hW₀ hW₁ hreg, hT, hT⟩,
    weakPatchingCondition_self hW (fun V hV => hreg V (Or.inl hV)) Set.univ⟩

/-- **K2 is `Fund_4` modulo Step 5.** With Step 5 in the projective form, `KernelTwoProjective` is equivalent to `FundamentalPairProjective`, the handbook `Fund_4` (Definition 12.6.1 of Volume 9). One direction is box E5, and the other is the trivial pair. So K2 asserts nothing beyond what K1 and the handbook K2 give through Theorem 12.7.13. -/
theorem kernelTwoProjective_iff (hR : RemovalStepProjective k K) :
    KernelTwoProjective k K ↔ FundamentalPairProjective k K :=
  ⟨fundamentalPairProjective_of_kernelTwoProjective hR,
    kernelTwoProjective_of_fundamentalPairProjective⟩

/-- `Fund_4` with complete inputs and a projective output (`T8KernelTwoTrivial.FundamentalPairProj`) gives `FundamentalPairProjective`: the projective inputs are a special case. -/
theorem fundamentalPairProjective_of_fundamentalPairProj (h : FundamentalPairProj k K) :
    FundamentalPairProjective k K :=
  fun M₀ M₁ h₀ _ h₁ _ => h M₀ M₁ h₀ h₁

end Fundamental

/-! ### Box E8 inside projective models -/

section Patch

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

/-- `Fund_4` (`FundamentalPairProjective`), applied once for each member of a finite set `t` of affine models. Let `M₀` be a projective normal model. Then there is a projective normal model `W` that dominates `M₀`, such that each valuation with a regular center on `M₀` or on a member of `t` has a regular center on `W`. Each member of `t` is replaced by a projective normal completion (`T8ProjectiveModels.exists_isNormalCompletion_singleton_proj`), so each input of `Fund_4` is projective. -/
theorem exists_regularOn_finset_proj (hF : FundamentalPairProjective k K)
    {M₀ : Set (Subalgebra k K)} (h₀ : IsCompleteNormalModel k M₀)
    (h₀p : ∃ T : Finset K, IsProjectiveNormal k M₀ T) (t : Finset (Subalgebra k K))
    (ht : ∀ B ∈ t, IsAffineModel B) :
    ∃ W : Set (Subalgebra k K), IsCompleteNormalModel k W ∧
      (∃ T : Finset K, IsProjectiveNormal k W T) ∧ ModelDominates W M₀ ∧
      ∀ V : ValuationSubring K, HasRegularCenterOn V M₀ ∨
        HasRegularCenterOn V (t : Set (Subalgebra k K)) → HasRegularCenterOn V W := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    refine ⟨M₀, h₀, h₀p, modelDominates_refl M₀, fun V hV => ?_⟩
    rcases hV with hV | ⟨B, hB, -⟩
    · exact hV
    · simp at hB
  | @insert A t hAt ih =>
    obtain ⟨W, hW, hWp, hWM, hWreg⟩ := ih fun B hB => ht B (Finset.mem_insert_of_mem hB)
    obtain ⟨Abar, hAbar, hAbarp⟩ :=
      exists_isNormalCompletion_singleton_proj (ht A (Finset.mem_insert_self A t))
    obtain ⟨W', hW', hW'p, hW'W, -, hW'reg⟩ := hF W Abar hW hWp hAbar.1 hAbarp
    refine ⟨W', hW', hW'p, modelDominates_trans hW'W hWM, fun V hV => ?_⟩
    rcases hV with hV | ⟨B, hB, hBV, hreg⟩
    · exact hW'reg V (Or.inl (hWreg V (Or.inl hV)))
    · rcases Finset.mem_insert.mp (Finset.mem_coe.mp hB) with rfl | hB
      · exact hW'reg V (Or.inr
          (hasRegularCenterOn_of_isNormalCompletion hAbar ⟨B, Set.mem_singleton _, hBV, hreg⟩))
      · exact hW'reg V (Or.inl (hWreg V (Or.inr ⟨B, Finset.mem_coe.mpr hB, hBV, hreg⟩)))

/-- **Box E8 (Proposition 12.1.7 of Volume 9) inside projective models.** Let `M` be a model such that each valuation with a center on `M` has `LU^-`. Then `Fund_4` (`FundamentalPairProjective`) gives a regular model `W` that is proper and birational over `M`. The proof is the proof of `T8Completion.patchFour_conclusion_of_fundamentalPair'`. The first input `M̄` is projective (`T8ProjectiveModels.exists_completion_of_isModel_proj`), the completions of the affine charts are projective, and each output of `Fund_4` is projective. So each call of `Fund_4` has projective inputs. -/
theorem patchFour_conclusion_of_fundamentalPairProjective (hF : FundamentalPairProjective k K)
    {M : Set (Subalgebra k K)} (hM : IsModel k M)
    (hLU : ∀ V : ValuationSubring K, HasCenterOn V M → HasRegularCenter k V ∅) :
    ∃ W : Set (Subalgebra k K), IsModel k W ∧ IsProperBirational W M ∧ IsRegularModel W := by
  obtain ⟨t, ht, htV⟩ := exists_finset_of_isModel hM.2.1 hLU
  obtain ⟨Mbar, hMbar, hMbarp, hMbarM⟩ := exists_completion_of_isModel_proj hM
  obtain ⟨W, hW, -, hWM, hWreg⟩ := exists_regularOn_finset_proj hF hMbar hMbarp t ht
  obtain ⟨Y, hY, hYM, hYW⟩ := modelRestriction M W hM (isModel_of_isCompleteNormalModel hW)
    (fun V hV => hasCenterOn_of_isCompleteNormalModel hW (algebraMap_mem_of_hasCenterOn hV))
    (fun V hV C hC hCV => by
      obtain ⟨D, hD, hDV, hDC⟩ := exists_center_of_modelDominates hWM hC hCV
      obtain ⟨A, hA, hAD⟩ := hMbarM D hD V hDV hV
      exact ⟨A, hA, hAD.trans hDC⟩)
  refine ⟨Y, hY, hYM, isRegularModel_of_forall (isSeparatedModel_of_isModel hY) fun V hV => ?_⟩
  exact hasRegularCenterOn_of_hasLocalRingsIn (isSeparatedModel_of_isCompleteNormalModel hW) hYW
    hV (hWreg V (Or.inr (htV V (hasCenterOn_of_modelDominates hYM.1 hV))))

/-- **Target T8 for one model over one field, from the faithful kernels.** Let `k` be an arbitrary field. K1 over `k` (`WeakPrincipalizationFourQP k`), the projective bridge for `K/k` and K2 for `K/k` (`KernelTwoProjective k K`) give the conclusion of Target T8 for each model `M` of `K/k` whose valuations have local uniformization. -/
theorem patchFour_conclusion_of_kernelsQP (hK1 : WeakPrincipalizationFourQP k)
    (hB : WeakPrincipalizationProjBridge k K) (hK2 : KernelTwoProjective k K)
    {M : Set (Subalgebra k K)} (hM : IsModel k M)
    (hLU : ∀ V : ValuationSubring K, HasCenterOn V M → HasLocalUniformization k V) :
    ∃ W : Set (Subalgebra k K), IsModel k W ∧ IsProperBirational W M ∧ IsRegularModel W :=
  patchFour_conclusion_of_fundamentalPairProjective
    (fundamentalPairProjective_of_kernelTwoProjective
      (removalStepProjective_of_kernelOne hK1 hB) hK2)
    hM fun V hV => by simpa using hLU V hV ∅ (by simp)

end Patch

/-! ### The kernels for all function fields of dimension 4 -/

/-- The kernel K2 (`KernelTwoProjective`) for each function field of dimension 4 over each field of characteristic `p`. The handbook states K2 over algebraically closed fields. Over the other fields this is a new open statement. -/
def KernelTwoFourProjectiveAllFields (p : ℕ) : Prop :=
  ∀ (k K : Type u) [Field k] [CharP k p] [Field K] [Algebra k K],
    IsFunctionField k K → Algebra.trdeg k K = 4 → KernelTwoProjective k K

/-- The kernel K2 (`KernelTwoProjective`) for each function field of dimension 4 over each algebraically closed field of characteristic `p`. This is Conjecture 12.8.19 of Volume 9. It is open for each prime `p`. -/
def KernelTwoFourProjective (p : ℕ) : Prop :=
  ∀ (k K : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K],
    IsFunctionField k K → Algebra.trdeg k K = 4 → KernelTwoProjective k K

/-- The projective bridge (`WeakPrincipalizationProjBridge`) for each function field of dimension 4 over each field of characteristic `p`. This is known mathematics, and not a gap in the proof. The docstring of the file gives the proof. It is a hypothesis of the theorems below, and `Singularity.T8RegularLocalUFD.weakPrincipalizationProjBridgeFour` proves it for each `p` with no hypothesis. -/
def WeakPrincipalizationProjBridgeFour (p : ℕ) : Prop :=
  ∀ (k K : Type u) [Field k] [CharP k p] [Field K] [Algebra k K],
    IsFunctionField k K → Algebra.trdeg k K = 4 → WeakPrincipalizationProjBridge k K

/-- K2 over every field gives K2 over the algebraically closed fields. -/
theorem kernelTwoFourProjective_of_allFields {p : ℕ}
    (h : KernelTwoFourProjectiveAllFields.{u} p) : KernelTwoFourProjective.{u} p :=
  fun k K _ _ _ _ _ hK htr => h k K hK htr

/-! ### Target T8 over all fields and over the algebraically closed fields -/

/-- **Target T8 over every field, from the faithful kernels.** K1 and K2 over every field of characteristic `p`, and the projective bridge over every field of characteristic `p`, give `PatchFour p`. The proof works over each field directly, with no descent from the algebraic closure. -/
theorem patchFour_of_kernelsQP_allFields {p : ℕ}
    (hK1 : WeakPrincipalizationFourQPAllFields.{u} p) (hB : WeakPrincipalizationProjBridgeFour.{u} p)
    (hK2 : KernelTwoFourProjectiveAllFields.{u} p) : PatchFour.{u} p := by
  intro k K _ _ _ _ hK htr M hM hLU
  exact patchFour_conclusion_of_kernelsQP (hK1 k) (hB k K hK htr)
    (hK2 k K hK htr) hM hLU

/-- **Target T8 over the algebraically closed fields, from the faithful kernels** (Corollary 12.7.31, part 2, of Volume 9). K1 (Definition 12.7.10), the projective bridge and K2 (Conjecture 12.8.19) over each algebraically closed field of characteristic `p` give `PatchFourAlgClosed p`. -/
theorem patchFourAlgClosed_of_kernelsQP {p : ℕ}
    (hK1 : ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharP k p], WeakPrincipalizationFourQP k)
    (hB : ∀ (k K : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K],
      IsFunctionField k K → Algebra.trdeg k K = 4 → WeakPrincipalizationProjBridge k K)
    (hK2 : KernelTwoFourProjective.{u} p) : PatchFourAlgClosed.{u} p := by
  intro k K _ _ _ _ _ hK htr M hM hLU
  exact patchFour_conclusion_of_kernelsQP (hK1 k) (hB k K hK htr)
    (hK2 k K hK htr) hM hLU

/-- **The box K5 from the faithful kernels over every field.** K1, the projective bridge and K2 over every field of characteristic `p` give `PatchFourOfAlgClosed p`. They give `PatchFour p` directly, so the hypothesis `PatchFourAlgClosed p` is not used. -/
theorem patchFourOfAlgClosed_of_kernelsQP_allFields {p : ℕ}
    (hK1 : WeakPrincipalizationFourQPAllFields.{u} p) (hB : WeakPrincipalizationProjBridgeFour.{u} p)
    (hK2 : KernelTwoFourProjectiveAllFields.{u} p) : PatchFourOfAlgClosed.{u} p :=
  fun _ => patchFour_of_kernelsQP_allFields hK1 hB hK2

end Singularity.T8KernelsQP
