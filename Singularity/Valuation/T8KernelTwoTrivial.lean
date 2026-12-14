/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T8BridgeGlue
import Singularity.Valuation.T8RegularLocus

/-!
# The kernel K2 in the language of models and the trivial pair

Target T8, milestone S16, issue #686, kernel K2. The kernel K2 is Conjecture 12.1.10 of Volume 9 of the handbook. The file `Singularity/Valuation/T8FundamentalRoute.lean` states it as `KernelTwo`, and the file `Singularity/Valuation/T8RemovalModel.lean` states its projective form `KernelTwoProj` and `KernelTwoFourProj`. This file shows that these statements are existence statements with no content of their own beyond the fundamental theorem `Fund_4`. This is the form in the language of models of Proposition 3.67.3, part 2, of the handbook: `Fund_4` holds if and only if some admissible pair has an empty fundamental locus.

The trivial pair is the pair `V_2 = V_3 = W`, where `W` is given by `Fund_4` for `V_0` and `V_1`.

* The rational map `W ⇢ W` is defined at each center (`isDefinedAt_self`). So the fundamental locus of `W ⇢ W` is empty, and the closure clause of (A^w) holds for each open set (`not_isInFundamentalClosure_self`).
* The regular locus of a complete normal model `W` is an open set of `W`, given by a regular model `U` (`exists_regularLocusModel`). Each valuation with a regular center on `W` has a center on `U`. So the clause `L_0 ⊆ Ũ` of (A^w) holds.

So `Fund_4` gives K2 (`kernelTwo_of_fundamentalPair`), and `Fund_4` with a projective normal output gives K2 in the projective form (`kernelTwoProj_of_fundamentalPairProj`). Box E5 (`T8RemovalModel.fundamentalPair_of_kernelTwoProj`) gives the converse with Step 5. So with Step 5 in the projective form (`RemovalStepProj`), K2 in the projective form is equivalent to `Fund_4` with a projective normal output (`kernelTwoProj_iff_fundamentalPairProj`).

The projective form of K2 takes complete models `V_0` and `V_1`, but it asks for a projective normal model `V_3`. With `V_0 = V_1 = X`, it gives a projective normal model that dominates `X` and keeps each regular point of `X` regular (`regularProjectiveChow_of_kernelTwoProj`). This is the statement `RegChow_4` (`RegularProjectiveChowFour`) in dimension 4. The handbook form of K2 has projective models `V_0` and `V_1`, so it does not ask for this. As far as we know, `RegChow_4` is open in characteristic `p > 0`. It follows from Chow's lemma and principalization by projective morphisms on regular separated varieties of dimension 4, but this principalization is not known in characteristic `p`.

## Main definitions

* `FundamentalPairProj k K`: the conclusion of `Fund_n` with a projective normal output.
* `RegularProjectiveChow k K`: each complete normal model has a projective normal model that dominates it, at which each regular center stays regular.
* `RegularProjectiveChowFour p`: the statement `RegChow_4`, `RegularProjectiveChow k K` for each function field `K` of dimension 4 over an algebraically closed field `k` of characteristic `p`. Open.

## Main results

* `exists_regularLocusModel`: the regular locus of a complete normal model is an open submodel.
* `isDefinedAt_self`, `not_isInFundamentalClosure_self`: the fundamental locus of `W ⇢ W` is empty.
* `isCutkoskyData_self`, `weakPatchingCondition_self`: the trivial pair is admissible and satisfies (A^w).
* `kernelTwo_of_fundamentalPair`, `kernelTwoProj_of_fundamentalPairProj`: `Fund_4` gives K2.
* `kernelTwo_iff_fundamentalPair`: with Step 5, K2 is equivalent to `Fund_4`.
* `kernelTwoProj_iff_fundamentalPairProj`, `kernelTwoProj_iff_fundamentalPair_and_regularProjectiveChow`: with Step 5 in the projective form, K2 in the projective form is equivalent to `Fund_4` with a projective normal output, and to `Fund_4` together with `RegularProjectiveChow`.
* `regularProjectiveChow_of_kernelTwoProj`, `regularProjectiveChowFour_of_kernelTwoFourProj`: K2 in the projective form gives `RegChow_4`.

## The choices

The regular locus of a chart is open for each base field (`T8RegularLocus.isOpen_regularLocus_of_fg`). So the file needs no hypothesis that `k` is perfect. The charts of the regular locus are the basic open sets `D(s)` of the charts of `W` (`T8BridgeGlue.basicChart`), for finitely many generators `s` of the ideal of the singular locus of each chart.

The statement `RegularProjectiveChowFour` is a definition of a proposition. No theorem on the route to Target T8 takes it as a hypothesis. It records what the projective form of K2 asks for in addition to the handbook form.

## References

* The handbook, Volume 9, Section 3.67, Definition 3.67.1 (admissible pairs) and Proposition 3.67.3.
* The handbook, Volume 9, Section 12.1, Conjecture 12.1.10 (the kernel K2) and Proposition 12.1.12.
* The handbook, Volume 9, Section 12.7, Construction 12.7.11, Definition 12.7.12 (the condition (A^w)) and Theorem 12.7.13.
-/

universe u

namespace Singularity.T8KernelTwoTrivial

open IsLocalRing
open T8Statements T8Models T8Reductions T8FundamentalRoute T8RemovalModel T8CompactnessIdeal
  T8BridgeGlue T8RegularLocus

/-! ### The regular locus of a complete normal model -/

section RegularLocus

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

/-- The trivial valuation `K` has a regular center on each chart: the local ring at the generic point is a field. -/
theorem isRegularLocalRing_valuationCenter_top {C : Subalgebra k K}
    (h : ∀ c : C, (c : K) ∈ (⊤ : ValuationSubring K)) :
    IsRegularLocalRing (Localization.AtPrime (valuationCenter ⊤ C h)) := by
  have hle : valuationCenter ⊤ C h ≤ ⊥ := by
    intro c hc
    rw [Ideal.mem_bot]
    by_contra hc0
    exact not_mem_valuationCenter_of_inv_mem (h := h) (fun h0 => hc0 (Subtype.ext h0))
      (ValuationSubring.mem_top _) hc
  have hmax : maximalIdeal (Localization.AtPrime (valuationCenter ⊤ C h)) = ⊥ := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal]
    exact le_bot_iff.mp ((Ideal.map_mono hle).trans_eq (Ideal.map_bot))
  have hf := isField_iff_maximalIdeal_eq.mpr hmax
  let := hf.toField
  infer_instance

/-- The regular locus of one chart. Let `C` be a chart of the complete normal model `W`. There is a finite set `S` of nonzero elements of `C` such that a valuation `V ⊇ C` has a regular center on `C` if and only if some `s ∈ S` is a unit of `V`. So the basic open sets `D(s)` for `s ∈ S` cover the regular locus of `Spec C`. The elements of `S` generate the ideal of the singular locus. -/
theorem exists_finset_regularLocus {W : Set (Subalgebra k K)} (hW : IsCompleteNormalModel k W)
    {C : Subalgebra k K} (hC : C ∈ W) :
    ∃ S : Finset K, (∀ s ∈ S, s ∈ C ∧ s ≠ 0) ∧ ∀ (V : ValuationSubring K)
      (hCV : ∀ c : C, (c : K) ∈ V),
        IsRegularLocalRing (Localization.AtPrime (valuationCenter V C hCV)) ↔ ∃ s ∈ S, s⁻¹ ∈ V := by
  classical
  have hCa := (hW.2.1 C hC).1
  have : IsNoetherianRing C := isNoetherianRing_of_fg hCa.1
  obtain ⟨J, hJ⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal _).mp
    (isOpen_regularLocus_of_isAffineModel C hCa).isClosed_compl
  obtain ⟨S₀, hS₀⟩ := (IsNoetherian.noetherian J : J.FG)
  refine ⟨(S₀.image Subtype.val).filter (· ≠ 0), ?_, fun V hCV => ?_⟩
  · intro s hs
    obtain ⟨hs', hs0⟩ := Finset.mem_filter.mp hs
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hs'
    exact ⟨t.2, hs0⟩
  have h1 : (⟨valuationCenter V C hCV, inferInstance⟩ : PrimeSpectrum C) ∈
      {P : PrimeSpectrum C | IsRegularLocalRing (Localization.AtPrime P.asIdeal)}ᶜ ↔
        (J : Set C) ⊆ valuationCenter V C hCV := by
    rw [hJ, PrimeSpectrum.mem_zeroLocus]
  have hmem : IsRegularLocalRing (Localization.AtPrime (valuationCenter V C hCV)) ↔
      ¬ J ≤ valuationCenter V C hCV := by
    constructor
    · intro hreg hle
      exact h1.mpr hle hreg
    · intro hn
      by_contra hreg
      exact hn (h1.mp hreg)
  rw [hmem, ← hS₀, Submodule.span_le]
  constructor
  · intro hn
    obtain ⟨t, ht, htP⟩ := Set.not_subset.mp hn
    obtain ⟨ht0, htV⟩ := ne_zero_and_inv_mem_of_not_mem_valuationCenter htP
    exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ ht, ht0⟩, htV⟩
  · rintro ⟨s, hs, hsV⟩ hsub
    obtain ⟨hs', hs0⟩ := Finset.mem_filter.mp hs
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs'
    exact not_mem_valuationCenter_of_inv_mem hs0 hsV (hsub ht)

/-- **Lemma A of research note k2.** The regular locus of a complete normal model `W` is an open submodel. There is a model `U` with these properties.
* `U` has its local rings in `W`, so it is an open set of `W`.
* `U` is regular.
* Each valuation with a regular center on `W` has a center on `U`.

The charts of `U` are the basic open sets `D(s)` of the charts `C` of `W` that cover the regular locus of `Spec C` (`exists_finset_regularLocus`). The base field need not be perfect. -/
theorem exists_regularLocusModel {W : Set (Subalgebra k K)} (hW : IsCompleteNormalModel k W) :
    ∃ U : Set (Subalgebra k K), IsModel k U ∧ HasLocalRingsIn U W ∧ IsRegularModel U ∧
      ∀ V : ValuationSubring K, HasRegularCenterOn V W → HasCenterOn V U := by
  classical
  have hWm := isModel_of_isCompleteNormalModel hW
  choose! S hS hSiff using fun C (hC : C ∈ W) => exists_finset_regularLocus hW hC
  set U : Set (Subalgebra k K) := ⋃ C ∈ W, ⋃ s ∈ S C, {basicChart C s} with hU
  have hmem : ∀ D, D ∈ U ↔ ∃ C ∈ W, ∃ s ∈ S C, D = basicChart C s := by
    intro D
    simp only [hU, Set.mem_iUnion, Set.mem_singleton_iff, exists_prop]
  have hloc : HasLocalRingsIn U W := by
    intro D hD V hDV
    obtain ⟨C, hC, s, hs, rfl⟩ := (hmem D).mp hD
    have := (hW.2.1 C hC).2
    exact ⟨C, hC, (forall_mem_basicChart_iff.mp hDV).1,
      centerLocalRing_basicChart (hW.2.1 C hC).1.2 (hS C hC s hs).1 (hS C hC s hs).2 hDV⟩
  have hcenter : ∀ V : ValuationSubring K, HasRegularCenterOn V W → HasCenterOn V U := by
    rintro V ⟨C, hC, hCV, hreg⟩
    obtain ⟨s, hs, hsV⟩ := (hSiff C hC V hCV).mp hreg
    exact ⟨basicChart C s, (hmem _).mpr ⟨C, hC, s, hs, rfl⟩,
      forall_mem_basicChart_iff.mpr ⟨hCV, hsV⟩⟩
  have hsep : IsSeparatedModel U := by
    intro D hD D' hD' V hDV hD'V
    obtain ⟨C, hC, hCV, hDC⟩ := hloc D hD V hDV
    obtain ⟨C', hC', hC'V, hD'C'⟩ := hloc D' hD' V hD'V
    calc (D : Set K) ⊆ centerLocalRing V D := Monomialization.subset_centerLocalRing V D
      _ = centerLocalRing V C := hDC
      _ = centerLocalRing V C' := centerLocalRing_eq_of_isModel hWm hC hC' hCV hC'V
      _ = centerLocalRing V D' := hD'C'.symm
  refine ⟨U, ⟨?_, ?_, ?_, hsep⟩, hloc, ?_, hcenter⟩
  · obtain ⟨C, hC, hCV⟩ := hW.2.2.1 ⊤ fun _ => ValuationSubring.mem_top _
    obtain ⟨D, hD, -⟩ := hcenter ⊤ ⟨C, hC, hCV, isRegularLocalRing_valuationCenter_top hCV⟩
    exact ⟨D, hD⟩
  · exact hW.1.biUnion fun C _ => (S C).finite_toSet.biUnion fun s _ => Set.finite_singleton _
  · intro D hD
    obtain ⟨C, hC, s, -, rfl⟩ := (hmem D).mp hD
    exact isAffineModel_basicChart (hW.2.1 C hC).1 s
  · refine isRegularModel_of_forall hsep fun V hV => ?_
    obtain ⟨D, hD, hDV⟩ := hV
    obtain ⟨C, hC, s, hs, rfl⟩ := (hmem D).mp hD
    obtain ⟨hCV, hsV⟩ := forall_mem_basicChart_iff.mp hDV
    exact hasRegularCenterOn_of_hasLocalRingsIn (isSeparatedModel_of_isCompleteNormalModel hW)
      hloc ⟨_, hD, hDV⟩ ⟨C, hC, hCV, (hSiff C hC V hCV).mpr ⟨s, hs, hsV⟩⟩

end RegularLocus

/-! ### The trivial pair -/

section TrivialPair

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

/-- **Lemma B of research note k2.** The rational map `W ⇢ W` is defined at each center: the chart `C` is contained in its own local ring. -/
theorem isDefinedAt_self (V : ValuationSubring K) (W : Set (Subalgebra k K)) :
    IsDefinedAt V W W :=
  fun C hC _ => ⟨C, hC, Monomialization.subset_centerLocalRing V C⟩

/-- The fundamental locus of `W ⇢ W` is empty. So no center lies in the closure of its intersection with an open set `Ũ`. -/
theorem not_isInFundamentalClosure_self (V : ValuationSubring K) (U W : Set (Subalgebra k K)) :
    ¬ IsInFundamentalClosure V U W W :=
  fun ⟨μ, _, hn, _⟩ => hn (isDefinedAt_self μ W)

/-- The trivial pair `V_2 = V_3 = W` is admissible (Definition 3.67.1 of Volume 9). Let `W` be a complete normal model that dominates `V_0` and `V_1`, such that each valuation with a regular center on `V_0` or on `V_1` has a regular center on `W`. Then `V_2 = V_3 = W` satisfies `IsCutkoskyData`. -/
theorem isCutkoskyData_self {V₀ V₁ W : Set (Subalgebra k K)} (hW : IsCompleteNormalModel k W)
    (hW₀ : ModelDominates W V₀) (hW₁ : ModelDominates W V₁)
    (hreg : ∀ V : ValuationSubring K,
      HasRegularCenterOn V V₀ ∨ HasRegularCenterOn V V₁ → HasRegularCenterOn V W) :
    IsCutkoskyData V₀ V₁ W W where
  isCompleteNormalModel_two := hW
  isCompleteNormalModel_three := hW
  modelDominates_two_zero := hW₀
  modelDominates_two_one := hW₁
  modelDominates_three_one := hW₁
  regular_zero V h := hreg V (Or.inl h)
  regular_one V h := ⟨hreg V (Or.inr h), isDefinedAt_self V W⟩

/-- The trivial pair satisfies (A^w)(N₀) for each set `N₀` (Definition 12.7.12 of Volume 9). Take for `Ũ` the regular locus of `W` (`exists_regularLocusModel`). A valuation with a regular center on `V_0` has a regular center on `W`, so it has a center on `Ũ`. The closure clause holds because the fundamental locus of `W ⇢ W` is empty. -/
theorem weakPatchingCondition_self {V₀ V₁ W : Set (Subalgebra k K)}
    (hW : IsCompleteNormalModel k W)
    (hreg₀ : ∀ V : ValuationSubring K, HasRegularCenterOn V V₀ → HasRegularCenterOn V W)
    (N₀ : Set (ValuationSubring K)) : WeakPatchingCondition V₀ V₁ W W N₀ := by
  obtain ⟨U, hU, hUW, hUreg, hUc⟩ := exists_regularLocusModel hW
  exact ⟨U, hU, hUW, hUreg, fun V _ h₀ _ => hUc V (hreg₀ V h₀),
    fun V _ _ _ => not_isInFundamentalClosure_self V U W⟩

end TrivialPair

/-! ### K2 and the fundamental theorem -/

section Kernel

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

variable (k K) in
/-- The conclusion of `Fund_n` for the function field `K/k` with a projective normal output: for two complete normal models `M₀` and `M₁`, there is a complete normal model `W` that is the normalization of the projective closure of `Spec k[T]` for a finite set `T`, that dominates `M₀` and `M₁`, such that each valuation with a regular center on `M₀` or on `M₁` has a regular center on `W`. -/
def FundamentalPairProj : Prop :=
  ∀ M₀ M₁ : Set (Subalgebra k K), IsCompleteNormalModel k M₀ → IsCompleteNormalModel k M₁ →
    ∃ W : Set (Subalgebra k K), IsCompleteNormalModel k W ∧
      (∃ T : Finset K, IsProjectiveNormal k W T) ∧ ModelDominates W M₀ ∧ ModelDominates W M₁ ∧
        ∀ V : ValuationSubring K,
          HasRegularCenterOn V M₀ ∨ HasRegularCenterOn V M₁ → HasRegularCenterOn V W

variable (k K) in
/-- Each complete normal model `X` of `K/k` has a projective normal model `Y` that dominates `X`, such that each valuation with a regular center on `X` has a regular center on `Y`. So `Y → X` is a projective birational morphism that is an isomorphism over the regular locus of `X`, up to normalization. This is Chow's lemma with control of the regular locus. -/
def RegularProjectiveChow : Prop :=
  ∀ X : Set (Subalgebra k K), IsCompleteNormalModel k X →
    ∃ Y : Set (Subalgebra k K), IsCompleteNormalModel k Y ∧
      (∃ T : Finset K, IsProjectiveNormal k Y T) ∧ ModelDominates Y X ∧
        ∀ V : ValuationSubring K, HasRegularCenterOn V X → HasRegularCenterOn V Y

/-- `Fund_4` with a projective normal output gives `Fund_4`. -/
theorem fundamentalPair_of_fundamentalPairProj (h : FundamentalPairProj k K) :
    FundamentalPair k K := fun M₀ M₁ h₀ h₁ => by
  obtain ⟨W, hW, -, hW₀, hW₁, hreg⟩ := h M₀ M₁ h₀ h₁
  exact ⟨W, hW, hW₀, hW₁, hreg⟩

/-- **The trivial pair, Proposition 3.67.3, part 2, of Volume 9.** `Fund_4` gives K2. For complete normal models `V_0` and `V_1`, take `W` from `Fund_4` and the trivial pair `V_2 = V_3 = W`. -/
theorem kernelTwo_of_fundamentalPair (h : FundamentalPair k K) : KernelTwo k K := by
  intro V₀ V₁ h₀ h₁
  obtain ⟨W, hW, hW₀, hW₁, hreg⟩ := h V₀ V₁ h₀ h₁
  exact ⟨W, W, isCutkoskyData_self hW hW₀ hW₁ hreg,
    weakPatchingCondition_self hW (fun V hV => hreg V (Or.inl hV)) Set.univ⟩

/-- **The trivial pair in the projective form.** `Fund_4` with a projective normal output gives K2 in the projective form. -/
theorem kernelTwoProj_of_fundamentalPairProj (h : FundamentalPairProj k K) :
    KernelTwoProj k K := by
  intro V₀ V₁ h₀ h₁
  obtain ⟨W, hW, hT, hW₀, hW₁, hreg⟩ := h V₀ V₁ h₀ h₁
  exact ⟨W, W, ⟨isCutkoskyData_self hW hW₀ hW₁ hreg, hT⟩,
    weakPatchingCondition_self hW (fun V hV => hreg V (Or.inl hV)) Set.univ⟩

/-- With Step 5 (`RemovalStep`), K2 is equivalent to `Fund_4`. One direction is box E5 (`T8AssemblyNoCompletion.fundamentalPair_of_kernelTwo'`), and the other is the trivial pair. -/
theorem kernelTwo_iff_fundamentalPair (hR : RemovalStep k K) :
    KernelTwo k K ↔ FundamentalPair k K :=
  ⟨T8AssemblyNoCompletion.fundamentalPair_of_kernelTwo' hR, kernelTwo_of_fundamentalPair⟩

/-- **K2 in the projective form gives `RegularProjectiveChow`.** Apply K2 in the projective form to `V_0 = V_1 = X`. Then `V_3` is a projective normal model that dominates `X`, and each valuation with a regular center on `X` has a regular center on `V_3`. -/
theorem regularProjectiveChow_of_kernelTwoProj (h : KernelTwoProj k K) :
    RegularProjectiveChow k K := by
  intro X hX
  obtain ⟨V₂, V₃, hdat, -⟩ := h X X hX hX
  exact ⟨V₃, hdat.isCompleteNormalModel_three, hdat.projective_three,
    hdat.modelDominates_three_one, fun V hV => (hdat.regular_one V hV).1⟩

/-- `Fund_4` and `RegularProjectiveChow` give `Fund_4` with a projective normal output. Take `W` from `Fund_4`, and then `Y` from `RegularProjectiveChow` for `W`. -/
theorem fundamentalPairProj_of_fundamentalPair (hF : FundamentalPair k K)
    (hC : RegularProjectiveChow k K) : FundamentalPairProj k K := by
  intro M₀ M₁ h₀ h₁
  obtain ⟨W, hW, hW₀, hW₁, hreg⟩ := hF M₀ M₁ h₀ h₁
  obtain ⟨Y, hY, hT, hYW, hregY⟩ := hC W hW
  exact ⟨Y, hY, hT, modelDominates_trans hYW hW₀, modelDominates_trans hYW hW₁,
    fun V hV => hregY V (hreg V hV)⟩

/-- **K2 in the projective form is `Fund_4` with a projective normal output.** With Step 5 in the projective form (`RemovalStepProj`), K2 in the projective form is equivalent to `FundamentalPairProj`. One direction is box E5 (`T8RemovalModel.fundamentalPair_of_kernelTwoProj`) together with `regularProjectiveChow_of_kernelTwoProj`. The other direction is the trivial pair. -/
theorem kernelTwoProj_iff_fundamentalPairProj (hR : RemovalStepProj k K) :
    KernelTwoProj k K ↔ FundamentalPairProj k K :=
  ⟨fun h => fundamentalPairProj_of_fundamentalPair (fundamentalPair_of_kernelTwoProj hR h)
    (regularProjectiveChow_of_kernelTwoProj h), kernelTwoProj_of_fundamentalPairProj⟩

/-- With Step 5 in the projective form, K2 in the projective form is equivalent to `Fund_4` together with `RegularProjectiveChow`. -/
theorem kernelTwoProj_iff_fundamentalPair_and_regularProjectiveChow (hR : RemovalStepProj k K) :
    KernelTwoProj k K ↔ FundamentalPair k K ∧ RegularProjectiveChow k K :=
  ⟨fun h => ⟨fundamentalPair_of_kernelTwoProj hR h, regularProjectiveChow_of_kernelTwoProj h⟩,
    fun h => kernelTwoProj_of_fundamentalPairProj (fundamentalPairProj_of_fundamentalPair h.1 h.2)⟩

end Kernel

/-! ### The statement RegChow_4 -/

/-- **The statement `RegChow_4`.** For each algebraically closed field `k` of characteristic `p` and each function field `K` of dimension 4 over `k`, each complete normal model of `K/k` has a projective normal model that dominates it, at which each regular center stays regular (`RegularProjectiveChow k K`).

This is a definition of a proposition. As far as we know it is open for each prime `p`. In characteristic 0 it follows from Chow's lemma and the principalization of Hironaka. In dimension at most 3 it follows from resolution of singularities. K2 in the projective form gives it (`regularProjectiveChowFour_of_kernelTwoFourProj`). No theorem on the route to Target T8 takes it as a hypothesis. -/
def RegularProjectiveChowFour (p : ℕ) : Prop :=
  ∀ (k K : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K],
    IsFunctionField k K → Algebra.trdeg k K = 4 → RegularProjectiveChow k K

/-- K2 in the projective form for all function fields of dimension 4 (`KernelTwoFourProj`) gives `RegChow_4`. So the hypothesis `KernelTwoFourProj` of `T8RemovalModel.patchFourAlgClosed_of_kernelsProj` contains `RegChow_4`, which the handbook form of K2 does not ask for. -/
theorem regularProjectiveChowFour_of_kernelTwoFourProj {p : ℕ} (h : KernelTwoFourProj.{u} p) :
    RegularProjectiveChowFour.{u} p := by
  intro k K _ _ _ _ _ hK htr
  exact regularProjectiveChow_of_kernelTwoProj (h k K hK htr)

end Singularity.T8KernelTwoTrivial
