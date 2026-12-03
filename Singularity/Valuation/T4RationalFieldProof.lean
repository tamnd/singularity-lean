/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T4RationalField
import Singularity.Valuation.T4CompletionPrinciple
import Singularity.Valuation.T4Perturbation
import Singularity.Valuation.T4HenselianRational
import Singularity.Valuation.T1PropertyM

/-!
# The property M of the rational field `k(x, z)` for Target T4

This file is a step to Target T4 of the milestone S12 (issue #676), the complete case over the first level (Volume 9, Theorem 3.57.5 and Corollary 3.57.6 of the handbook). It proves box F2 of issue #676: the named statement `Singularity.T4Assembly.RationalFieldM p` (Volume 9, Theorem 3.47.2 of the handbook, in the immediate case) for each `p`. The statement has the hypothesis that `p` is prime. With F2, the three named statements of `Singularity.T4Assembly.T4Hypotheses p` are proved, so the file also proves boxes A1, A2 and A3 of issue #676 with no named hypothesis.

## The proof

1. **The bridge.** `Singularity.T4RationalField.rationalFieldM_of_propertyM` (box F1 and the bridge for box F2) proves `RationalFieldM p` from the statement of Target T1 for the property M, `Singularity.PropertyMDefectOneFinitelyGenerated p r` for each `r`, under the hypothesis that `p` is prime.
2. **Target T1 for the property M.** `Singularity.T1PropertyM.propertyMDefectOneFinitelyGenerated_holds` proves `PropertyMDefectOneFinitelyGenerated p r` for each prime `p` and each `r` (issue #509, box A4).
3. **The assembly.** `Singularity.T4CompletionPrinciple.completionPrinciple_holds` proves `CompletionPrinciple p`, and `Singularity.T4Perturbation.perturbationInClosure_holds` proves `PerturbationInClosure p`. With `RationalFieldM p` this gives `T4Hypotheses p`. Then `Singularity.T4Assembly.propertyMCompleteFirstLevel_of_hypotheses` and `Singularity.T4Assembly.localUniformizationCompleteFirstLevel_of_hypotheses` give `PropertyMCompleteFirstLevel p` and `LocalUniformizationCompleteFirstLevel p`, and `Singularity.T4HenselianRational.henselianRationalCompleteFirstLevel_of_perturbation` gives `HenselianRationalCompleteFirstLevel p`.

## Main results

* `Singularity.T4RationalFieldProof.rationalFieldM_holds`: the named statement `RationalFieldM p` holds for each `p` (box F2).
* `Singularity.T4RationalFieldProof.t4Hypotheses_holds`: the structure `T4Hypotheses p` of the named statements holds for each `p`.
* `Singularity.T4RationalFieldProof.propertyMCompleteFirstLevel_holds`: `PropertyMCompleteFirstLevel p` holds for each `p` (box A1).
* `Singularity.T4RationalFieldProof.localUniformizationCompleteFirstLevel_holds`: `LocalUniformizationCompleteFirstLevel p` holds for each `p` (box A2).
* `Singularity.T4RationalFieldProof.henselianRationalCompleteFirstLevel_holds`: `HenselianRationalCompleteFirstLevel p` holds for each `p` (box A3).

## What is not proved

* The closure form of Target T4 (box A4, `t₁` in a valued extension `Ω` of `F`) and the case of dimension 4 (box A5) are not proved here.
* The handbook proves Theorem 3.47.2 for each field of Setting RF (Definition 3.46.1). The named statement `RationalFieldM` takes `k(x, z)` immediate over `k(x)`, so the value group is finitely generated. The other cases of Setting RF are not treated here.

## References

* Volume 9, Section 3.47 of the handbook (Theorem 3.47.2).
* Volume 9, Section 3.57 of the handbook (Theorem 3.57.5 and Corollary 3.57.6).
* Volume 9, Corollary 5.9.4 of the handbook, part 1 (Target T1 for the property M).
-/

universe u

namespace Singularity

namespace T4RationalFieldProof

/-- **The property M for the rational field `k(x, z)`** (box F2 of issue #676, Volume 9, Theorem 3.47.2 of the handbook in the immediate case). The named statement `Singularity.T4Assembly.RationalFieldM p` holds for each `p`. The bridge `Singularity.T4RationalField.rationalFieldM_of_propertyM` reduces it to the statement of Target T1 for the property M, and `Singularity.T1PropertyM.propertyMDefectOneFinitelyGenerated_holds` proves that statement for each prime `p`. -/
theorem rationalFieldM_holds (p : ℕ) : T4Assembly.RationalFieldM.{u} p :=
  T4RationalField.rationalFieldM_of_propertyM fun hp r => by
    have := Fact.mk hp
    exact T1PropertyM.propertyMDefectOneFinitelyGenerated_holds.{u} p r

/-- **The named statements of Target T4 hold.** The three named statements of `Singularity.T4Assembly.T4Hypotheses p` are proved: `CompletionPrinciple p` (Theorem 3.45.12), `PerturbationInClosure p` (Lemmas 3.57.3 and 3.57.4) and `RationalFieldM p` (Theorem 3.47.2). -/
theorem t4Hypotheses_holds (p : ℕ) : T4Assembly.T4Hypotheses.{u} p :=
  ⟨T4CompletionPrinciple.completionPrinciple_holds p, T4Perturbation.perturbationInClosure_holds p,
    rationalFieldM_holds p⟩

/-- **Target T4 with the conclusion M** (box A1 of issue #676, Volume 9, Theorem 3.57.5 of the handbook). The statement `Singularity.PropertyMCompleteFirstLevel p` holds for each `p`. -/
theorem propertyMCompleteFirstLevel_holds (p : ℕ) : PropertyMCompleteFirstLevel.{u} p :=
  T4Assembly.propertyMCompleteFirstLevel_of_hypotheses (t4Hypotheses_holds p)

/-- **Target T4 with the conclusion local uniformization** (box A2 of issue #676, Volume 9, Corollary 3.57.6 of the handbook). The statement `Singularity.LocalUniformizationCompleteFirstLevel p` holds for each `p`. -/
theorem localUniformizationCompleteFirstLevel_holds (p : ℕ) :
    LocalUniformizationCompleteFirstLevel.{u} p :=
  T4Assembly.localUniformizationCompleteFirstLevel_of_hypotheses (t4Hypotheses_holds p)

/-- **The henselian rationality of `F`** (box A3 of issue #676, Volume 9, Theorem 3.57.5 of the handbook, the first part). The statement `Singularity.T4Assembly.HenselianRationalCompleteFirstLevel p` holds for each `p`. -/
theorem henselianRationalCompleteFirstLevel_holds (p : ℕ) :
    T4Assembly.HenselianRationalCompleteFirstLevel.{u} p :=
  T4HenselianRational.henselianRationalCompleteFirstLevel_of_perturbation
    (T4Perturbation.perturbationInClosure_holds p)

end T4RationalFieldProof

end Singularity
