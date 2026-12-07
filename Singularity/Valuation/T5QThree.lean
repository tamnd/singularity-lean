/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T5RSplit
import Singularity.Valuation.T5TwoAgainstOne
import Singularity.Valuation.T5PerfectDensity
import Singularity.Valuation.T5CompletionKrullDim

/-!
# The class Q3 and the statement (N1), for Target T5

This file is a step to Target T5 (milestone S13, issue #678). It reduces the statement (N1) (`T5TauAlgebraic.ClassONOneCl`, the leaf R-CP3.1 of the proof tree) to the statement that the class Q3 of Definition 9.101.1, part 1, of the handbook is empty. With this reduction, the top theorem of Target T5 has only leaf hypotheses.

## The proof of (N1) in the handbook

The handbook proves (N1) in Corollary 9.105.51, part 4, by Corollary 9.101.27, parts 2 and 3:

* Theorem 9.105.50 (Krasner approximability under (H)) gives `X_1 = ∅` (Corollary 9.105.51, part 1). With the fact (F4) of Section 9.101 (Corollary 9.93.9, part 6, and Corollary 9.12.3, part 3), each field of Q3 lies in `X_1`, so Q3 is empty (Corollary 9.105.51, part 2).
* Corollary 9.101.27, part 3: given CP2', Q3 is empty if and only if (N1) holds. The fields of (O1-K) have bi-closed data, because CP2' gives M on them and M gives bi-closed data (Corollary 9.46.3).

Lean has no form of Theorem 9.105.50. Its proof uses the completion `F̂`, the `p`-bases of `F̂`, the Galois tower of `t₁` over `L` and the budget `χ` of Corollary 9.105.48. So this file states its consequence, Q3 = ∅, as the named statement `ClassQThreeEmpty`, and it proves the rest of the argument.

## The form of Q3 = ∅ in Lean

A field of (O) with `F ⊆ cl(t₂)` and `F ⊄ cl(t₁)` lies in (O1) (fact (F2)). It lies in (O1-K) or in (O1-W), and in (O1-W) it lies in Q3 (Definition 9.101.1, part 1). So Q3 = ∅ says that `t₁` is Krasner approximable over `L = L_{t₂}`. By Lemma 9.98.4 this is the condition CKA(`k(x, t₂)`, `t₁`), which is the Lean form `IsKrasnerApproximable` over `k(x, t₂)` of `T5CPTwoPrime.krasnerClassGeTwo`. The handbook takes each class for all data of T5-R, so for both orders of `t₁` and `t₂` (Theorem 9.11.10). Lean has no form of Theorem 9.11.10, so `ClassQThreeEmpty` asks for (O) in one of the two orders.

## Main results

* `ClassQThreeEmpty`: the statement Q3 = ∅ (Corollary 9.105.51, part 2).
* `classONOneCl_of_classQThreeEmpty`: (N1) from CP2' and Q3 = ∅ (Corollary 9.101.27, part 3, and Corollary 9.105.51, part 4).
* `classQThreeEmpty_of_classONOneCl`, `classONOneCl_iff_classQThreeEmpty`: the converse, and the equivalence of Corollary 9.101.27, part 3.
* `classONOneCl_of_settingH`: (N1) from the QF chain, `T5CompletionFlatness.CompletionNormal` and Q3 = ∅.
* `targetT5_of_classORBiM'`: Target T5 with leaf hypotheses only. (N1), `T5CompletionFlatness.CompletionKrullDim` (`T5CompletionKrullDim.completionKrullDim`) and (SEP-NG) at `τ = 1` (`T5PerfectDensity.separableNoGoodPairTauOne_holds`) are not hypotheses.

## What stays open

The statement `ClassQThreeEmpty` is open in Lean. It is the consequence of Theorem 9.105.50 and the fact (F4), and Lean has no form of the completion `F̂`, its `p`-bases or the budget `χ`.
-/

open IntermediateField

universe u

namespace Singularity

namespace T5QThree

open T5ClassO T5Assembly T5FrobeniusLadder T5CPTwoPrime T5RSplit

/-! ### The statement Q3 = ∅ -/

section Statements

/-- **The class Q3 is empty** (Volume 9, Corollary 9.105.51, part 2, of the handbook, from Theorem 9.105.50 and the fact (F4) of Section 9.101). Let `F` lie in (O) in one of the two orders of `t₁` and `t₂`, with `F ⊆ cl(t₂)` and `F ⊄ cl(t₁)`. Then `t₁` is Krasner approximable over `k(x, t₂)`. By Lemma 9.98.4 this is the condition that `t₁` is Krasner approximable over `L = L_{t₂}`. So `F` lies in (O1-K), and not in (O1-W). The class Q3 of Definition 9.101.1, part 1, is the class of the fields of (O1-W) with `F ⊄ cl(t₁)`, so this statement says that Q3 is empty, for all data of T5-R in both orders. This is a definition of a proposition, not an axiom. It is open in Lean, because Lean has no form of Theorem 9.105.50. -/
def ClassQThreeEmpty (p : ℕ) : Prop :=
  p.Prime → ∀ (k F Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
    [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
    [IsScalarTower k F Ω] (V : ValuationSubring F) (W : ValuationSubring Ω),
    W.comap (algebraMap F Ω) = V → (∀ a : k, algebraMap k F a ∈ V) → ringKrullDim V = 1 →
      ∀ (m : ℕ) (x : Fin m → F) (t₁ t₂ : F),
        (IsClassO k V W x t₁ t₂ ∨ IsClassO k V W x t₂ t₁) →
        IsInClosure k F W (baseIn k Ω x t₂) → ¬ IsInClosure k F W (baseIn k Ω x t₁) →
          IsKrasnerApproximable W.valuation
            (adjoin k (algebraMap F Ω '' insert t₂ (Set.range x))) (algebraMap F Ω t₁)

end Statements

/-! ### (N1) from Q3 = ∅ -/

section Reduction

variable {p : ℕ}

/-- **M on a field of (O) that is Krasner approximable in one order** (Volume 9, Corollary 9.100.17, of the handbook, with the fact (F7) of Section 9.101). Let `T5CPTwoPrime.CorollaryInputs` hold (CP2'). Then M(`F`) holds for each field `F` of (O) with `t₁` Krasner approximable over `k(x, t₂)` or `t₂` Krasner approximable over `k(x, t₁)`. The field is in `T5CPTwoPrime.krasnerClassGeTwo`, because `λ₂ < ∞` gives `m ≥ 2` (Theorem 9.2.4, part 1). -/
theorem hasPropertyM_of_isClassO_of_krasner (h : CorollaryInputs.{u} p) (hp : p.Prime)
    {k F Ω : Type u} [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
    [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
    [IsScalarTower k F Ω] {V : ValuationSubring F} {W : ValuationSubring Ω}
    (hW : W.comap (algebraMap F Ω) = V) (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hV : ringKrullDim V = 1) {m : ℕ} {x : Fin m → F} {t₁ t₂ : F}
    (hO : IsClassO k V W x t₁ t₂)
    (hKr : IsKrasnerApproximable W.valuation
        (adjoin k (algebraMap F Ω '' insert t₂ (Set.range x))) (algebraMap F Ω t₁) ∨
      IsKrasnerApproximable W.valuation
        (adjoin k (algebraMap F Ω '' insert t₁ (Set.range x))) (algebraMap F Ω t₂)) :
    HasPropertyM k V := by
  have hd : IsRationalSecondLevel k V x t₁ t₂ := hO.1
  have hm : 2 ≤ m := T5LambdaTwoInfinite.two_le_of_hasFiniteDistance_second hk hV
    ⟨hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.1, hd.2.2.2.2.1, hd.2.2.2.2.2.2⟩ hd.2.2.2.2.2.1
  exact propertyMKrasner_of_inputs h hp k F Ω V W hW hk hV m x t₁ t₂ hd (And.intro hm hKr)

/-- **(N1) from CP2' and Q3 = ∅** (Volume 9, Corollary 9.101.27, part 3, and Corollary 9.105.51, part 4, of the handbook). Let `T5CPTwoPrime.CorollaryInputs` hold (CP2'), and let Q3 be empty (`ClassQThreeEmpty`). Then (N1) holds. Let `F` lie in (O) with `τ_x(F) = 1`. Then `F ⊆ cl(t₁)` or `F ⊆ cl(t₂)` (Lemma 9.8.5, with Theorem 9.8.4 proved in `T5TwoAgainstOne`). If the data are not bi-closed, `F` lies in the closure of one generator and not in the closure of the other. Q3 = ∅, in the order that puts `F` in `cl(t₂)`, makes the other generator Krasner approximable. Then CP2' gives M(`F`) (`hasPropertyM_of_isClassO_of_krasner`), and M(`F`) gives bi-closed data (Corollary 9.46.3). This is a contradiction. -/
theorem classONOneCl_of_classQThreeEmpty (h : CorollaryInputs.{u} p)
    (hQ : ClassQThreeEmpty.{u} p) : T5TauAlgebraic.ClassONOneCl.{u} p := by
  intro hp k F Ω _ _ _ _ _ _ _ _ _ _ _ V W hW hk hV m x t₁ t₂ hO hτ
  by_cases h₁ : IsInClosure k F W (baseIn k Ω x t₁)
  · by_cases h₂ : IsInClosure k F W (baseIn k Ω x t₂)
    · exact ⟨h₁, h₂⟩
    · have hKr := hQ hp k F Ω V W hW hk hV m x t₂ t₁ (Or.inr hO) h₁ h₂
      exact isBiClosed_of_isClassO_of_hasPropertyM hW hV hO
        (hasPropertyM_of_isClassO_of_krasner h hp hW hk hV hO (Or.inr hKr))
  · obtain ⟨c, hc⟩ := hτ.1
    have h₂ : IsInClosure k F W (baseIn k Ω x t₂) :=
      (T5TwoAgainstOne.hasTauOne_of_isInClosure hp hW hk hV hO.1.2.2.2.2.2.2 hc).resolve_left h₁
    have hKr := hQ hp k F Ω V W hW hk hV m x t₁ t₂ (Or.inl hO) h₂ h₁
    exact isBiClosed_of_isClassO_of_hasPropertyM hW hV hO
      (hasPropertyM_of_isClassO_of_krasner h hp hW hk hV hO (Or.inl hKr))

/-- **Q3 = ∅ from (N1)** (Volume 9, Corollary 9.101.27, part 3, of the handbook). Let (N1) hold. Then Q3 is empty, with no further hypothesis. A field of (O) with `F ⊆ cl(t₂)` has `τ(F) = 1`, so (N1) makes its data bi-closed. So `F ⊆ cl(t₁)`, and the hypothesis `F ⊄ cl(t₁)` of `ClassQThreeEmpty` never holds. -/
theorem classQThreeEmpty_of_classONOneCl (hN1 : T5TauAlgebraic.ClassONOneCl.{u} p) :
    ClassQThreeEmpty.{u} p := by
  intro hp k F Ω _ _ _ _ _ _ _ _ _ _ _ V W hW hk hV m x t₁ t₂ hO h₂ h₁
  have hN := T5TauAlgebraic.classONOne_of_classONOneCl hN1
  rcases hO with hO | hO
  · exact absurd (hN hp k F Ω V W hW hk hV m x t₁ t₂ hO (Or.inr h₂)).1 h₁
  · exact absurd (hN hp k F Ω V W hW hk hV m x t₂ t₁ hO (Or.inl h₂)).2 h₁

/-- **Corollary 9.101.27, part 3, in Lean form** (Volume 9 of the handbook). Let `T5CPTwoPrime.CorollaryInputs` hold (CP2'). Then Q3 is empty (`ClassQThreeEmpty`) if and only if (N1) holds (`T5TauAlgebraic.ClassONOneCl`). -/
theorem classONOneCl_iff_classQThreeEmpty (h : CorollaryInputs.{u} p) :
    T5TauAlgebraic.ClassONOneCl.{u} p ↔ ClassQThreeEmpty.{u} p :=
  ⟨classQThreeEmpty_of_classONOneCl, classONOneCl_of_classQThreeEmpty h⟩

/-- **(N1) from the QF chain and Q3 = ∅** (Volume 9, Corollary 9.105.51, part 4, of the handbook). The QF chain (`T5RSplit.QFChainSettingH`, leaf R-L9100), `T5CompletionFlatness.CompletionNormal` and the proved statement `T5CompletionFlatness.CompletionKrullDim` (`T5CompletionKrullDim.completionKrullDim`) give CP2' (`T5RSplit.corollaryInputs_of_settingH`). With Q3 = ∅, (N1) holds. -/
theorem classONOneCl_of_settingH (hQF : QFChainSettingH.{u} p)
    (h5 : ∀ (k : Type u) [Field k], T5CompletionFlatness.CompletionNormal.{u, u} k)
    (hQ : ClassQThreeEmpty.{u} p) : T5TauAlgebraic.ClassONOneCl.{u} p :=
  classONOneCl_of_classQThreeEmpty
    (corollaryInputs_of_settingH hQF h5 T5CompletionKrullDim.completionKrullDim) hQ

end Reduction

/-! ### The top theorem with leaf hypotheses only -/

section Top

variable {p : ℕ}

/-- **Target T5 from the leaves of the proof tree, with no (N1)** (Volume 9 of the handbook: Corollary 9.105.53, part 2, Corollary 9.105.51, part 4, Corollary 9.100.17, Theorem 9.87.5, Theorem 9.51.2, Corollary 9.99.15 and Theorem 9.112.9). This is `T5RSplit.targetT5_of_classORBiM` with (N1) from Q3 = ∅ (`classONOneCl_of_settingH`), `T5CompletionFlatness.CompletionKrullDim` from `T5CompletionKrullDim.completionKrullDim` and (SEP-NG) at `τ = 1` from `T5PerfectDensity.separableNoGoodPairTauOne_holds`. The hypotheses are the leaves that Lean does not prove:

* `hO2`: (O2) is empty (`T5ClassO.ClassOTwoEmpty`, leaf R-CP1).
* `hQ3`: Q3 is empty (`ClassQThreeEmpty`, Corollary 9.105.51, part 2, from Theorem 9.105.50).
* `hR`: M on `R_bi` (`T5RSplit.ClassORBiM`, leaf R-CP3).
* `hQF`: the QF chain (`T5RSplit.QFChainSettingH`, leaf R-L9100).
* `h5`: the completion statement `T5CompletionFlatness.CompletionNormal` (EGA IV 7.8.3, used by Theorem 9.87.5 in R-L9100).
* `hCC`: the completion coordinate (`T5ClosureCoordinate.CompletionCoordinateIn`, leaf T5-HR.2).
* `hS`: (SEP) on cell 2 (`T5TermSepHR.SeparableCellTwo`, leaf HR-SEP2).
* `h₂`: (SEP-NG) at `τ = 2` (`T5SepNG.SeparableNoGoodPairTauTwo`, leaf HR-NG2).

This is not a proof of Target T5: the hypotheses are not proved. The hypothesis `hQF` fails in the situation of the handbook (`T5QFChain.not_qfSettingH_of_level`); `T5QFChain.targetT5_of_qfChainChoices'` is this theorem with the corrected leaf `T5QFChain.QFChainChoices`. -/
theorem targetT5_of_classORBiM' (hO2 : ClassOTwoEmpty.{u} p) (hQ3 : ClassQThreeEmpty.{u} p)
    (hR : ClassORBiM.{u} p) (hQF : QFChainSettingH.{u} p)
    (h5 : ∀ (k : Type u) [Field k], T5CompletionFlatness.CompletionNormal.{u, u} k)
    (hCC : T5ClosureCoordinate.CompletionCoordinateIn.{u} p)
    (hS : T5TermSepHR.SeparableCellTwo.{u} p) (h₂ : T5SepNG.SeparableNoGoodPairTauTwo.{u} p) :
    PropertyMSecondLevel.{u} p ∧ T5SepNG.HenselianRationalTargetT5.{u} p :=
  targetT5_of_classORBiM hO2 (classONOneCl_of_settingH hQF h5 hQ3) hR hQF h5
    T5CompletionKrullDim.completionKrullDim hCC hS h₂
    (T5PerfectDensity.separableNoGoodPairTauOne_holds p)

end Top

end T5QThree

end Singularity
