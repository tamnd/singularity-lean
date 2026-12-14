/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T1Assembly
import Singularity.Valuation.T1SubCaseTwoB
import Singularity.Valuation.T1ConjugateSwap

/-!
# Target T1 from Case 1 of the dominant index theorem

This file is part of the Lean proof of Target T1 (milestone S10, issue #509). Target T1 is a case of local uniformization in characteristic `p`: a function field `K` of transcendence degree `r + 1` over an algebraically closed field `k` with a valuation of rank 1, residue field `k` and value group `ℤ ^ r`. The statement is `Singularity.LocalUniformizationDefectOneFinitelyGenerated`.

The file `Singularity/Valuation/T1Assembly.lean` deduces Target T1 from six open hypotheses (`Singularity.T1Assembly.localUniformizationDefectOneFinitelyGenerated_of_open`). Other files now prove five of them for a prime `p`. This file puts these results together. For a prime `p`, only Case 1 of the dominant index theorem off the values is left.

## The proved hypotheses

* `OddPartObstruction` (Volume 9, Theorem 5.7.9, Step 2): `Singularity.T1OddPart.oddPartObstruction_holds`.
* `CaseTwoOffValue` (Volume 9, Theorem 4.4.4, the proof, Case 2): `Singularity.T1SubCaseTwoB.caseTwoOffValue_holds`.
* `BaseAlgebraicallyMaximal` (Volume 5, Corollary 4.5.6): `Singularity.T1DominanceOffCases.baseAlgebraicallyMaximal_holds`.
* `ConjugateApproximation` (Volume 9, Lemmas 4.5.8 and 4.5.11): `Singularity.T1ConjugateSwap.conjugateApproximation_holds`.
* `SwapCoordinate` (Volume 9, Lemma 4.5.10): `Singularity.T1ConjugateSwap.swapCoordinate_holds`.

## Main results

* `Singularity.T1Final.localUniformizationDefectOneFinitelyGenerated_of_caseOneDichotomy`: for a prime `p`, the hypothesis `CaseOneDichotomy p r` gives the statement of Target T1.
* `Singularity.T1Final.localUniformizationDefectOneFinitelyGenerated_of_caseOne`: for a prime `p`, the hypotheses `CaseOneIrrational p r` and `CaseOneRational p r` give the statement of Target T1.

## The hypotheses that are left

The two Case 1 statements are the only hypotheses left for Target T1.

* `Singularity.T1CaseOne.CaseOneIrrational`: Volume 9, Theorem 4.4.4, the proof, Case 1, when the values `w(θ₀ - b)` with `b ∈ B` have no greatest lower bound.
* `Singularity.T1CaseOne.CaseOneRational`: Volume 9, Theorem 4.4.4, the proof, Case 1, when the greatest lower bound is `w(ϖ)` and is not a value of `B`.

Together they give `Singularity.T1DominanceOffValue.CaseOneDichotomy` (`Singularity.T1CaseOne.caseOneDichotomy_of_cases`).

## What is not proved

* `CaseOneIrrational`, `CaseOneRational` and `CaseOneDichotomy` are not proved here.
* Target T1 is not proved. Local uniformization in characteristic `p` in dimension 4 or more is open, and this file does not prove it.

## References

* The handbook, Volume 9, Section 4.4 (Theorem 4.4.2, Theorem 4.4.4), Section 4.5 (Lemmas 4.5.8, 4.5.10, 4.5.11) and Section 5.7 (Theorem 5.7.9). Volume 5, Corollary 4.5.6.
-/

namespace Singularity

namespace T1Final

universe u

/-- **Target T1 from the dichotomy of Case 1.** For a prime `p`, the hypothesis `CaseOneDichotomy p r` (Volume 9, Theorem 4.4.4, the proof, Case 1) gives the statement of Target T1 for the rational rank `r` (`Singularity.LocalUniformizationDefectOneFinitelyGenerated`).

The other five open hypotheses of `Singularity.T1Assembly.localUniformizationDefectOneFinitelyGenerated_of_open` are proved. So `CaseOneDichotomy` is the only hypothesis left for Target T1. This is not a proof of Target T1, because `CaseOneDichotomy` is not proved. -/
theorem localUniformizationDefectOneFinitelyGenerated_of_caseOneDichotomy (p r : ℕ)
    [Fact p.Prime] (h₁ : T1DominanceOffValue.CaseOneDichotomy.{u} p r) :
    LocalUniformizationDefectOneFinitelyGenerated.{u} p r :=
  T1Assembly.localUniformizationDefectOneFinitelyGenerated_of_open
    (T1OddPart.oddPartObstruction_holds p r) h₁ (T1SubCaseTwoB.caseTwoOffValue_holds p r)
    (T1DominanceOffCases.baseAlgebraicallyMaximal_holds p r)
    (T1ConjugateSwap.conjugateApproximation_holds p r) (T1ConjugateSwap.swapCoordinate_holds p r)

/-- **Target T1 from the two cases of Case 1.** For a prime `p`, the hypotheses `CaseOneIrrational p r` and `CaseOneRational p r` (Volume 9, Theorem 4.4.4, the proof, Case 1) give the statement of Target T1 for the rational rank `r` (`Singularity.LocalUniformizationDefectOneFinitelyGenerated`).

These two Case 1 statements are the only hypotheses left for Target T1. All the other parts of the descent are proved. This is not a proof of Target T1, because the two statements are not proved. -/
theorem localUniformizationDefectOneFinitelyGenerated_of_caseOne (p r : ℕ) [Fact p.Prime]
    (hI : T1CaseOne.CaseOneIrrational.{u} p r) (hR : T1CaseOne.CaseOneRational.{u} p r) :
    LocalUniformizationDefectOneFinitelyGenerated.{u} p r :=
  localUniformizationDefectOneFinitelyGenerated_of_caseOneDichotomy p r
    (T1CaseOne.caseOneDichotomy_of_cases hI hR)

end T1Final

end Singularity
