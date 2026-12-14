/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T7HenselianDescent.Descent
import Singularity.Valuation.T7HenselianDescent.Tower
import Singularity.Valuation.T7HenselianDescent.Codim
import Singularity.Valuation.T7HenselianDescent.Curve

/-!
# Henselian descent and codimension one subfields for Target T7

This is the root file of the folder `Singularity/Valuation/T7HenselianDescent`. It is part of the Lean work on Target T7, box B7 of issue #685. It imports the files of the folder.

* `Singularity.Valuation.T7HenselianDescent.Descent`: the algebraic core of Section 11.59 of Volume 9 of the handbook, descent inside the henselization. This covers Lemma 11.59.1, the principal case of Theorem 11.59.2, Lemma 11.59.4, Definition 11.59.5, Proposition 11.59.6 and Example 11.59.7.
* `Singularity.Valuation.T7HenselianDescent.Tower`: the Kummer and arithmetic core of Section 11.59, Hensel-Kummer towers. This covers Theorem 11.59.8, part 1, Theorem 11.59.9 with condition (D), Corollary 11.59.10 and Example 11.59.11.
* `Singularity.Valuation.T7HenselianDescent.Codim`: the arithmetic core of Section 11.60, first part. This covers Theorem 11.60.1, Corollaries 11.60.2 and 11.60.4, and Example 11.60.5.
* `Singularity.Valuation.T7HenselianDescent.Curve`: the algebraic core of Section 11.60, second part. This covers Propositions 11.60.6 and 11.60.7.

* Target: T7, Level 7, box B7.
* Handbook: Volume 9, Sections 11.59 and 11.60.
* Status: the algebraic, lattice, valuation, Galois and arithmetic parts are proved. The henselization, étale maps, the Abhyankar inequality, the defect formula, the valuation of [Kuh10c], blow-ups, the cohomology of plane curves and the genus are not in Lean and enter as explicit hypotheses.
-/
