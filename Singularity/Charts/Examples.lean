/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Examples.AbhyankarPoint
import Singularity.Charts.Examples.CorankOne
import Singularity.Charts.Examples.CorankOneDerivations
import Singularity.Charts.Examples.CorankOneGauss
import Singularity.Charts.Examples.CorankOneLevelZero
import Singularity.Charts.Examples.CorankOneLevels
import Singularity.Charts.Examples.CorankOneLevelOne
import Singularity.Charts.Examples.CorankOneRadius
import Singularity.Charts.Examples.CorankOneSolution
import Singularity.Charts.Examples.ResidueTorus
import Singularity.Charts.Examples.TerminalPair

/-!
# Worked examples of stable charts

Examples from Chapters 20 and 21 of Volume 10 of the handbook: the monomial chart `(k[x, y]_{(x, y)}; x; y; )` at the corank one point of Example 18.3.9, Example 20.1.10(1), the first part of the worked example 20.4.6 (`Examples/CorankOne.lean`), its radius `r(α) = |x|`, Example 20.1.10(2) (`Examples/CorankOneRadius.lean`), the levels of Step 1 and clause (3a) (`Examples/CorankOneLevels.lean`), the Gauss element of Step 1 with `c ≠ r(α)` and the invariants of `K(u)` (`Examples/CorankOneGauss.lean`), Steps 2 to 4 of the worked example 20.4.6 at level `0` (`Examples/CorankOneLevelZero.lean`), Steps 5 and 6 and the flow of Step 7 at level `1` (`Examples/CorankOneLevelOne.lean`), the solution of the tuple of Example 21.2.3 that the charts of both levels give (`Examples/CorankOneSolution.lean`), the chart `(k[y, w]_{(y)}; y; ; w)` at the residue-transcendental torus of Example 21.2.2, with a torus flow stable at it (`Examples/ResidueTorus.lean`), and the datum and solution at the Abhyankar point `x = t`, `y = t^{√2}` of Steps 1 to 7 of Example 21.1.9 (`Examples/AbhyankarPoint.lean`). From Chapter 17: the corank and the terminal pair `(k(x), y)` of the corank one point, Example 17.2.6(1), (2) and (4) (`Examples/TerminalPair.lean`), and the bounds on the derivations `∂_x` and `∂_y` of `k(x, y)`, Example 17.2.6(3) (`Examples/CorankOneDerivations.lean`).
-/
