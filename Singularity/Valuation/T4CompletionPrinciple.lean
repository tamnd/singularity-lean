/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.CompletionPrinciple
import Singularity.Valuation.T4Assembly

/-!
# The completion principle for Target T4

This file is a step to Target T4 of the milestone S12 (issue #676). It proves the named statements `Singularity.T4Assembly.PurelyTranscendentalStep p` (Volume 9, Proposition 3.45.10 of the handbook) and `Singularity.T4Assembly.CompletionPrinciple p` (Volume 9, Theorem 3.45.12 of the handbook). These are the boxes C1 to C5 (Level 2) of issue #676.

## The proof

The field `K` is a function field over `k`, so `K` has finite transcendence degree over `E`. So the set `Y`, which is algebraically independent over `E`, is finite. The theorem `Singularity.hasPropertyM_adjoin_of_algebraicIndependent` of `Singularity/Valuation/CompletionPrinciple.lean` then gives the property M for `E(Y)`. This is `PurelyTranscendentalStep`. The theorem `Singularity.T4Assembly.completionPrinciple_of_purelyTranscendentalStep` gives `CompletionPrinciple` from it.

The proof does not use that `k` is algebraically closed, the characteristic, the rank of `V` or the residue field of `V`.

## Main results

* `Singularity.T4CompletionPrinciple.purelyTranscendentalStep_holds`: the named statement `PurelyTranscendentalStep p` holds (Proposition 3.45.10).
* `Singularity.T4CompletionPrinciple.completionPrinciple_holds`: the named statement `CompletionPrinciple p` holds (Theorem 3.45.12).

## What is not proved

* The other two named statements of `Singularity.T4Assembly.T4Hypotheses`, `PerturbationInClosure` and `RationalFieldM`, are not proved here. `Singularity.T4Perturbation.perturbationInClosure_holds` and `Singularity.T4Final.rationalFieldM_holds` prove them. `Singularity/Valuation/T4Final.lean` proves Target T4 with no hypothesis.

## References

* The handbook, Volume 9, Section 3.45: Proposition 3.45.10 and Theorem 3.45.12.
-/

universe u

namespace Singularity

namespace T4CompletionPrinciple

/-- **The purely transcendental step** (Volume 9, Proposition 3.45.10 of the handbook). The named statement `Singularity.T4Assembly.PurelyTranscendentalStep p` holds for each `p`. -/
theorem purelyTranscendentalStep_holds (p : ℕ) : T4Assembly.PurelyTranscendentalStep.{u} p := by
  intro k K _ _ _ _ _ V _ _ hK _ _ E Y hE hY hM
  have : Algebra.EssFiniteType k K := IntermediateField.fg_top_iff.mp hK
  have : Algebra.EssFiniteType E K := Algebra.EssFiniteType.of_comp k E K
  have : Finite Y := finite_of_algebraicIndependent hY
  exact hasPropertyM_adjoin_of_algebraicIndependent (Set.toFinite Y) hY hE hM

/-- **The completion principle** (Volume 9, Theorem 3.45.12 of the handbook). The named statement `Singularity.T4Assembly.CompletionPrinciple p` holds for each `p`. -/
theorem completionPrinciple_holds (p : ℕ) : T4Assembly.CompletionPrinciple.{u} p :=
  T4Assembly.completionPrinciple_of_purelyTranscendentalStep (purelyTranscendentalStep_holds p)

end T4CompletionPrinciple

end Singularity
