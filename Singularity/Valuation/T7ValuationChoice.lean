/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T7ValuationChoice.Quantifiers
import Singularity.Valuation.T7ValuationChoice.Twists
import Singularity.Valuation.T7ValuationChoice.Generators
import Singularity.Valuation.T7ValuationChoice.TwoGenerators

/-!
# Choosing the valuation and the second order tie for Target T7

This is the root file of the folder `Singularity/Valuation/T7ValuationChoice`. It is part of the Lean work on Target T7, box B7 of issue #685. It imports the files of the folder.

* `Singularity.Valuation.T7ValuationChoice.Quantifiers`: Proposition 11.63.1. The Props of the inseparable step quantify over each valuation, so each of them is the statement for every fixed valuation, and the statement for one valuation does not give it.
* `Singularity.Valuation.T7ValuationChoice.Twists`: the monomial twists of Lemma 11.63.2 and the arithmetic parts of Theorem 11.63.3, Example 11.63.6 and Exercises 1 and 2.
* `Singularity.Valuation.T7ValuationChoice.Generators`: Lemma 11.63.4 and Exercise 4. The generator of `K^p(b)` does not matter.
* `Singularity.Valuation.T7ValuationChoice.TwoGenerators`: the algebra of Proposition 11.63.5, parts 2 to 5, Example 11.63.7 and Exercises 3 and 5.

* Target: T7, Level 7, box B7.
* Handbook: Volume 9, Section 11.63.
* Status: the quantifier logic, the twists, the algebra, the valuation inequalities and the arithmetic are proved. The geometry (the extension of the twist to `E(a^(1/p))`, the transport of good rings and steps, the regular local ring of Proposition 11.63.5, part 1, `Δ ≠ 0`, Lemma 11.53.1, Lemma 11.62.1, Corollary 11.62.5 and Theorem 11.35.3) is not in Lean. Where it is used, it enters as an explicit hypothesis. Problem 11.63.9 is open.
-/
