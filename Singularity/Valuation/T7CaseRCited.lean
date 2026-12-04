/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T7GoodRing
import Singularity.Valuation.T3RationalMProof

/-!
# Case R of the step of Target T7 from quoted inputs

This module is part of the Lean work on Target T7 (milestone S14, issue #685), Level 7 and box A5. It uses Volume 9, Sections 2.8, 3.50 and 11.8 of the handbook.

Before this module, case R of the step of Target T7 in the form M needed the open named statement `Singularity.T3Assembly.RationalM` (Theorem 7.5.30). The module `Singularity.Valuation.T3RationalMProof` (Target T3, box R1) proves `RationalM p r` from `Singularity.T3RationalMProof.LimitStepFactsRF r`. That statement is quoted from the literature ([Nar21, Proposition 3.5], [NN, Section 7], [Kuh10, Theorem 1.1]). It is a named hypothesis, not an axiom.

Here we put the two results together. Each theorem below takes only `LimitStepFactsRF`, so the results of `Singularity.Valuation.T7GoodRing` that took `RationalM` now rest only on quoted results.

## Main results

* `T7CaseRCited.propertyMOfGoodRing`: Proposition 3.50.7 (`PropertyMOfGoodRing`).
* `T7CaseRCited.propertyMRamifiedRadicalStep`: the ramified radical step (Lemma 3.50.10 with Proposition 3.50.7).
* `T7CaseRCited.propertyMPthRootStepRamified`: case R of the step of Target T7 in the form M (Proposition 2.8.17, box A5, first part).
* `T7CaseRCited.propertyMPthRootStep_iff_defect`: the form M of Target T7 holds if and only if it holds in case D (Theorem 11.8.7).

## What stays open

The quoted input `LimitStepFactsRF` is not proved in Lean. Case D of the step, that is the defect case, stays open. It is the core of Target T7.
-/

namespace Singularity

namespace T7CaseRCited

open T3RationalMProof

universe u

/-- **Proposition 3.50.7 from quoted inputs.** The named statement `Singularity.PropertyMOfGoodRing` follows from the quoted input `LimitStepFactsRF`. -/
theorem propertyMOfGoodRing (p m : ℕ) [Fact p.Prime] (h : LimitStepFactsRF.{u} m) :
    PropertyMOfGoodRing.{u} p m :=
  T7GoodRing.propertyMOfGoodRing p m (rationalM_of_limitStepFactsRF h)

/-- **The ramified radical step from quoted inputs.** The named statement `Singularity.PropertyMRamifiedRadicalStep` follows from the quoted input `LimitStepFactsRF`. -/
theorem propertyMRamifiedRadicalStep (p r : ℕ) [Fact p.Prime] (h : LimitStepFactsRF.{u} r) :
    PropertyMRamifiedRadicalStep.{u} p r :=
  T7GoodRing.propertyMRamifiedRadicalStep p r (rationalM_of_limitStepFactsRF h)

/-- **Case R of the step of Target T7 from quoted inputs** (box A5, first part, Proposition 2.8.17). The named statement `Singularity.PropertyMPthRootStepRamified` follows from the quoted input `LimitStepFactsRF`. -/
theorem propertyMPthRootStepRamified (p r : ℕ) [Fact p.Prime] (h : LimitStepFactsRF.{u} r) :
    PropertyMPthRootStepRamified.{u} p r :=
  T7GoodRing.propertyMPthRootStepRamified p r (rationalM_of_limitStepFactsRF h)

/-- **The step of Target T7 is the step of case D, from quoted inputs** (Theorem 11.8.7). Given the quoted input `LimitStepFactsRF`, the form M of Target T7 holds if and only if it holds in case D. -/
theorem propertyMPthRootStep_iff_defect (p r : ℕ) [Fact p.Prime] (h : LimitStepFactsRF.{u} r) :
    PropertyMPthRootStep.{u} p r ↔ PropertyMPthRootStepDefect.{u} p r :=
  T7GoodRing.propertyMPthRootStep_iff_defect p r (rationalM_of_limitStepFactsRF h)

end T7CaseRCited

end Singularity
