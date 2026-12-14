/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T7KummerChart.Plane
import Singularity.Valuation.T7KummerChart.Toric

/-!
# Kummer charts for Target T7

This is the root file of the folder `Singularity/Valuation/T7KummerChart`. It is part of the Lean work on Target T7, box B7 of issue #685. It imports the files of the folder.

* `Singularity.Valuation.T7KummerChart.Plane`: the algebraic core of Section 11.56 of Volume 9 of the handbook, the plane cubic element and Kummer subfields. This covers Lemma 11.56.2 for `n = 2` and `n = 3`, the algebraic parts of Theorems 11.56.3 and 11.56.4, Example 11.56.5 and the exercises.
* `Singularity.Valuation.T7KummerChart.Toric`: the algebraic core of Section 11.58 of Volume 9 of the handbook, tame transfer by a toric Kummer chart. This covers the algebraic steps of Theorem 11.58.1, Lemma 11.58.3, the arithmetic of Proposition 11.58.5, Corollary 11.58.6 by the criterion of Eisenstein, Theorem 11.58.7, Corollary 11.58.8, the examples and the exercises.

* Target: T7, Level 7, box B7.
* Handbook: Volume 9, Sections 11.56 and 11.58.
* Status: the algebraic and arithmetic parts are proved. The geometry (blow-ups, charts, toric processes, the henselization, the theorem of Ostrowski) is not in Lean and enters as explicit hypotheses.
-/
