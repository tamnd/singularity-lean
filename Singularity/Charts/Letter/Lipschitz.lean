/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Letter.Lipschitz.Action
import Singularity.Charts.Letter.Lipschitz.Compose
import Singularity.Charts.Letter.Lipschitz.Fold
import Singularity.Charts.Letter.Lipschitz.Solution
import Singularity.Charts.Letter.Lipschitz.Symbol

/-!
# Equivariant Lipschitz actions

Block B3.5 of round R1 of Statement C (issue #1435): the actions of Henselian points are equivariant
under the isometric automorphisms, Lipschitz in the point, and closed under composition.

* `Singularity.Charts.Letter.Lipschitz.Solution`: Hensel solutions move by at most the move of the
  point, and Henselian functions are `1`-Lipschitz in the point.
* `Singularity.Charts.Letter.Lipschitz.Action`: Henselian point actions keep points, commute with
  the isometric `k`-automorphisms and are `θ`-Lipschitz for every `0 ≤ θ < 1`.
* `Singularity.Charts.Letter.Lipschitz.Symbol`: coefficients lifted to symbols of a free ring, for
  solving Hensel systems with Henselian coefficients.
* `Singularity.Charts.Letter.Lipschitz.Compose`: the composite of two Henselian point actions, when
  the first keeps the leading terms.
* `Singularity.Charts.Letter.Lipschitz.Fold`: folds of same-graded inverse pairs, and the export
  `Singularity.Charts.Letter.ActionsEquivariantLipschitzComposable`.
-/
