/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T5AssemblyDischarged
import Singularity.Valuation.T5PerturbSeparable
import Singularity.Valuation.T4Final

/-!
# The case of transcendental type of Target T5

This file is a step to Target T5 of the milestone S13 (issue #678). `Singularity.T4Final.rationalFieldM_holds` proves Volume 9, Theorem 3.47.2 of the handbook (`Singularity.T4Assembly.RationalFieldM p`), and `Singularity.T5PerturbSeparable.perturbationSeparable_holds` proves Step 2 of the proof of Lemma P4. So two of the four open hypotheses of the descent in `Singularity.T5AssemblyDischarged.T5DescentOpenHypotheses` are proved. This file removes them.

## The proof

1. **The transcendental case.** Target T9 is proved, so `Singularity.T5AssemblyDischarged.t5TranscendentalHypotheses_of_rationalFieldM` gives `Singularity.T5Assembly.T5TranscendentalHypotheses p` from `RationalFieldM p`. Then `Singularity.T5AssemblyDischarged.propertyMSecondLevelTranscendental_of_rationalFieldM` gives `Singularity.PropertyMSecondLevelTranscendental p` (Volume 9, Corollary 3.59.11 of the handbook, box A2 of the plan of Target T5).
2. **The descent.** The structure `T5DescentRemainingHypotheses p` has the two hypotheses of the descent that are not proved: the exchange of the levels (box C1) and Corollaries P' and P''. With `RationalFieldM p` and the separability, it gives `T5DescentOpenHypotheses p`.

## Main results

* `Singularity.T5Transcendental.t5TranscendentalHypotheses_holds`: the hypotheses of the transcendental case hold for each `p`.
* `Singularity.T5Transcendental.propertyMSecondLevelTranscendental_holds`: Part T5-R of Target T5 in the case of transcendental type holds for each `p` (box A2 of the plan).
* `Singularity.T5Transcendental.hasPropertyM_of_not_hasFiniteDistance`: the case `λ₁ = ∞` (cell 1 of the plan) from the exchange of the levels alone.
* `Singularity.T5Transcendental.propertyMSecondLevelAlgebraic_of_remaining`: the case of algebraic type (box A3 of the plan) from `T5DescentRemainingHypotheses p` and the second level exchange. The second level exchange is false at `τ = 1` (handbook Theorem 9.71.8), so this theorem is vacuous.

## What is not proved

* The exchange of the levels (`Singularity.T5Assembly.ExchangeOfLevels`), Corollaries P' and P'' (`Singularity.T5Assembly.ExchangeBasePropertyM`) and the second level exchange are not proved here. So the case of algebraic type and Target T5 are not proved here.
* Part T5-HR of Target T5 is not proved here.

## References

* Volume 9, Section 3.47 of the handbook (Theorem 3.47.2).
* Volume 9, Section 3.59 of the handbook (Corollary 3.59.11).
-/

universe u

namespace Singularity

namespace T5Transcendental

/-- **The hypotheses of the transcendental case of Target T5.** The structure `Singularity.T5Assembly.T5TranscendentalHypotheses p` holds for each `p`. Target T9 is proved, and `Singularity.T4Final.rationalFieldM_holds` proves Theorem 3.47.2. -/
theorem t5TranscendentalHypotheses_holds (p : ℕ) : T5Assembly.T5TranscendentalHypotheses.{u} p :=
  T5AssemblyDischarged.t5TranscendentalHypotheses_of_rationalFieldM (T4Final.rationalFieldM_holds p)

/-- **Part T5-R of Target T5 in the case of transcendental type** (box A2 of the plan of Target T5, Volume 9, Corollary 3.59.11 of the handbook). The statement `Singularity.PropertyMSecondLevelTranscendental p` holds for each `p`. -/
theorem propertyMSecondLevelTranscendental_holds (p : ℕ) :
    PropertyMSecondLevelTranscendental.{u} p :=
  T5AssemblyDischarged.propertyMSecondLevelTranscendental_of_rationalFieldM
    (T4Final.rationalFieldM_holds p)

/-- **The remaining hypotheses of the descent.** The two hypotheses of `Singularity.T5AssemblyDischarged.T5DescentOpenHypotheses p` that this file does not prove: the exchange of the levels (box C1) and Corollaries P' and P''. `Singularity.T5Descent.t5DescentRemainingHypotheses_holds` proves them. -/
structure T5DescentRemainingHypotheses (p : ℕ) : Prop where
  /-- Lemma 3.57.3 for cell 1 (box C1). -/
  exchangeOfLevels : T5Assembly.ExchangeOfLevels.{u} p
  /-- Corollaries P' and P''. -/
  exchangeBase : T5Assembly.ExchangeBasePropertyM.{u} p

variable {p : ℕ}

/-- **The open hypotheses of the descent from the remaining hypotheses.** Theorem 3.47.2 (`Singularity.T4Final.rationalFieldM_holds`) and the separability (`Singularity.T5PerturbSeparable.perturbationSeparable_holds`) are proved. -/
theorem T5DescentRemainingHypotheses.toT5DescentOpenHypotheses
    (h : T5DescentRemainingHypotheses.{u} p) : T5AssemblyDischarged.T5DescentOpenHypotheses.{u} p where
  rational := T4Final.rationalFieldM_holds p
  exchangeOfLevels := h.exchangeOfLevels
  separable := T5PerturbSeparable.perturbationSeparable_holds
  exchangeBase := h.exchangeBase

/-- **The case `λ₁ = ∞`** (cell 1 of the plan, Proposition 9.2.1 of Part 9 of the handbook). The same as `Singularity.T5AssemblyDischarged.hasPropertyM_of_not_hasFiniteDistance`, with no hypothesis for Theorem 3.47.2, because it is proved. -/
theorem hasPropertyM_of_not_hasFiniteDistance (hR1 : T5Assembly.ExchangeOfLevels.{u} p)
    (hp : p.Prime) {k F : Type u} [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
    {V : ValuationSubring F} (hk : ∀ a : k, algebraMap k F a ∈ V) (hV : ringKrullDim V = 1)
    {m : ℕ} {x : Fin m → F} {t₁ t₂ : F} (hd : IsRationalSecondLevel k V x t₁ t₂)
    (hlam : ¬ HasFiniteDistance V (IntermediateField.adjoin k (Set.range x)) t₁) :
    HasPropertyM k V :=
  T5AssemblyDischarged.hasPropertyM_of_not_hasFiniteDistance hR1 (T4Final.rationalFieldM_holds p)
    hp hk hV hd hlam

/-- **The case of algebraic type** (box A3 of the plan in a conditional form). The remaining hypotheses of the descent and the second level exchange give `Singularity.PropertyMSecondLevelAlgebraic p`. This is not a proof of the case of algebraic type: the hypotheses are not proved.

vacuous: the hypothesis is false (handbook Theorem 9.71.8). The live form is `Singularity.T5CellThree.propertyMSecondLevelAlgebraic_of_weakSecondLevelExchange`. -/
theorem propertyMSecondLevelAlgebraic_of_remaining (h : T5DescentRemainingHypotheses.{u} p)
    (hE : T5Assembly.SecondLevelExchange.{u} p) : PropertyMSecondLevelAlgebraic.{u} p :=
  T5AssemblyDischarged.propertyMSecondLevelAlgebraic_of_hypotheses h.toT5DescentOpenHypotheses hE

end T5Transcendental

end Singularity
