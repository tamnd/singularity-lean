/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T5ExchangeOfLevels
import Singularity.Valuation.T5ExchangeBase

/-!
# The descent of Target T5 with no open hypothesis

This file is a step to Target T5 of the milestone S13 (issue #678). It puts together the proved parts of the descent of Target T5. The hypotheses of the descent are now all proved:

* Theorem 3.47.2 (`Singularity.T4Final.rationalFieldM_holds`);
* the exchange of the levels, box C1 (`Singularity.T5ExchangeOfLevels.exchangeOfLevels_holds`);
* the separability of Step 2 of the proof of Lemma P4, that is Theorem P (`Singularity.T5PerturbSeparable.perturbationSeparable_holds`);
* Corollaries P' and P'' (`Singularity.T5ExchangeBase.exchangeBasePropertyM_holds`).

So the structures `Singularity.T5Transcendental.T5DescentRemainingHypotheses p`, `Singularity.T5AssemblyDischarged.T5DescentOpenHypotheses p` and `Singularity.T5Assembly.T5DescentHypotheses p` hold for each `p`. The case of algebraic type of Part T5-R (box A3) and Part T5-R (box A1) then follow from the second level exchange alone. The second level exchange is false at `τ = 1` (handbook Theorem 9.71.8), so this reduction is vacuous.

## Main results

* `Singularity.T5Descent.t5DescentHypotheses_holds`: the hypotheses of the descent hold for each `p`.
* `Singularity.T5Descent.propertyMSecondLevelAlgebraic_of_secondLevelExchange`: the second level exchange gives the case of algebraic type.
* `Singularity.T5Descent.propertyMSecondLevel_of_secondLevelExchange`: the second level exchange gives Part T5-R.
* The second level exchange is false at `τ = 1` (handbook Theorem 9.71.8), so the two theorems above are vacuous. The live form of the case of algebraic type is `Singularity.T5CellThree.propertyMSecondLevelAlgebraic_of_weakSecondLevelExchange`.
* `Singularity.T5Descent.hasPropertyM_of_oneStepCase`: the weak form of the second level exchange gives M(`F`) in the class where the first exchange stops (box G7).

## What is not proved

* The second level exchange (`Singularity.T5Assembly.SecondLevelExchange`, box G8) is not proved. It is false at `τ = 1` (handbook Theorem 9.71.8). So the case of algebraic type and Part T5-R are not proved here.
* Part T5-HR of Target T5 is not proved here.

## References

* Volume 9, Sections 3.57 to 3.59 of the handbook.
-/

universe u

namespace Singularity

namespace T5Descent

/-- **The remaining hypotheses of the descent hold** for each `p`: box C1 and Corollaries P' and P''. -/
theorem t5DescentRemainingHypotheses_holds (p : ℕ) :
    T5Transcendental.T5DescentRemainingHypotheses.{u} p :=
  ⟨T5ExchangeOfLevels.exchangeOfLevels_holds p, T5ExchangeBase.exchangeBasePropertyM_holds p⟩

/-- **The open hypotheses of the descent hold** for each `p`. -/
theorem t5DescentOpenHypotheses_holds (p : ℕ) :
    T5AssemblyDischarged.T5DescentOpenHypotheses.{u} p :=
  (t5DescentRemainingHypotheses_holds p).toT5DescentOpenHypotheses

/-- **The hypotheses of the descent hold** for each `p`. -/
theorem t5DescentHypotheses_holds (p : ℕ) : T5Assembly.T5DescentHypotheses.{u} p :=
  (t5DescentOpenHypotheses_holds p).toT5DescentHypotheses

variable {p : ℕ}

/-- **The case of algebraic type from the second level exchange** (box A3 of the plan in a conditional form). The only hypothesis is the statement SLE. This is not a proof of the case of algebraic type: the statement SLE is not proved.

vacuous: the hypothesis is false (handbook Theorem 9.71.8). The live form is `Singularity.T5CellThree.propertyMSecondLevelAlgebraic_of_weakSecondLevelExchange`. -/
theorem propertyMSecondLevelAlgebraic_of_secondLevelExchange
    (hE : T5Assembly.SecondLevelExchange.{u} p) : PropertyMSecondLevelAlgebraic.{u} p :=
  T5Assembly.propertyMSecondLevelAlgebraic_of_hypotheses (t5DescentHypotheses_holds p) hE

/-- **Part T5-R from the second level exchange** (box A1 of the plan in a conditional form). The case of transcendental type is proved (`Singularity.T5Transcendental.propertyMSecondLevelTranscendental_holds`), so the statement SLE alone gives `Singularity.PropertyMSecondLevel p`. This is not a proof of Part T5-R: the statement SLE is not proved.

vacuous: the hypothesis is false (handbook Theorem 9.71.8). The live form is `Singularity.T5FrobeniusGrading.propertyMSecondLevel_of_hypotheses`. -/
theorem propertyMSecondLevel_of_secondLevelExchange
    (hE : T5Assembly.SecondLevelExchange.{u} p) : PropertyMSecondLevel.{u} p :=
  propertyMSecondLevel_of_cases (propertyMSecondLevelAlgebraic_of_secondLevelExchange hE)
    (T5Transcendental.propertyMSecondLevelTranscendental_holds p)

/-- **The class where the first exchange stops** (box G7 of the plan in a conditional form). The only hypothesis is the weak form of the second level exchange. This is not a proof of box G7: the weak form is not proved. -/
theorem hasPropertyM_of_oneStepCase (hO : T5Assembly.SecondLevelExchangeOneStep.{u} p)
    (hp : p.Prime) {k F Ω : Type u} [Field k] [IsAlgClosed k] [CharP k p] [Field F]
    [Algebra k F] [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω]
    [Algebra k Ω] [IsScalarTower k F Ω] {V : ValuationSubring F} {W : ValuationSubring Ω}
    (hW : W.comap (algebraMap F Ω) = V) (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hV : ringKrullDim V = 1) {m : ℕ} {x : Fin m → F} {t₁ t₂ : F}
    (hd : IsRationalSecondLevel k V x t₁ t₂)
    (ha : IsAlgebraicApproximationType V (IntermediateField.adjoin k (insert t₁ (Set.range x))) t₂)
    {η : Ω} (hη : T5Assembly.IsOneStepCase k W x t₁ t₂ η) : HasPropertyM k V :=
  T5Assembly.hasPropertyM_of_oneStepCase (t5DescentHypotheses_holds p) hO hp hW hk hV hd ha hη

end T5Descent

end Singularity
