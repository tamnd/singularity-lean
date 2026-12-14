/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.HahnAlgClosed.GaussValue
import Singularity.Valuation.HahnAlgClosed.NewtonStep
import Singularity.Valuation.HahnAlgClosed.Basic
import Singularity.Valuation.HahnAlgClosed.Consequences

/-!
# The Hahn field over an algebraically closed field is algebraically closed

This module collects the files of the Lean work on Target T5 (milestone S13, issue #678) that prove Lemma 9.9.1, part 1, of the handbook (Volume 9; [Kap42], MacLane): for an algebraically closed field `K` of any characteristic, the Hahn field `HahnSeries ℝ K` is algebraically closed. So the named statement `Singularity.T5CoefficientCriterion.HahnAlgClosed` holds (`Singularity.T5HahnAlgClosed.hahnAlgClosed`).

## Files

* `Singularity.Valuation.HahnAlgClosed.GaussValue`: the Gauss value of a polynomial over the Hahn field, and the tropical polynomial `F_a` of `P` at `a`, which does not change near `a`.
* `Singularity.Valuation.HahnAlgClosed.NewtonStep`: the Newton step. The first slope `g` of the Newton polygon and a root `z` of the residual polynomial give `v(Q(z t^g)) > v(Q(0))`.
* `Singularity.Valuation.HahnAlgClosed.Basic`: Zorn's lemma on good series gives a root of each nonconstant polynomial, so `HahnSeries ℝ K` is algebraically closed.
* `Singularity.Valuation.HahnAlgClosed.Consequences`: Lemma 9.9.1, part 2, and the existence of `F_ex` from `ClosureFormFails` alone, without the hypothesis `HahnAlgClosed`.
-/
