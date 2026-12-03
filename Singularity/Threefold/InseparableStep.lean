/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Threefold.InseparableStep.Equation
import Singularity.Threefold.InseparableStep.Clean
import Singularity.Threefold.InseparableStep.Weierstrass
import Singularity.Threefold.InseparableStep.Noether
import Singularity.Threefold.InseparableStep.Generator
import Singularity.Threefold.InseparableStep.CompleteNoether
import Singularity.Threefold.InseparableStep.Chart
import Singularity.Threefold.InseparableStep.Point
import Singularity.Threefold.InseparableStep.PointClean
import Singularity.Threefold.InseparableStep.CleaningPBasis
import Singularity.Threefold.InseparableStep.PointExtension
import Singularity.Threefold.InseparableStep.PointStalk
import Singularity.Threefold.InseparableStep.PurelyInseparableStepStatement

/-!
# The inseparable step of Cossart-Piltant

This module collects the files on Steps 2 and 3 of the reduction of Cossart-Piltant, Volume 6, Proposition 2.2.1 of the handbook: the reduction of a purely inseparable step of degree `p` to one equation `z ^ p + g`, and the order of `g` after one blowup. It also collects the statement of Target T7, one purely inseparable step of degree `p`.

## Files

* `Singularity.Threefold.InseparableStep.Equation`: the equation `z ^ p + g` of a purely inseparable step of degree `p` (Step 3).
* `Singularity.Threefold.InseparableStep.Clean`: the cleaning of `z ^ p + g` by `z ↦ z + φ` for power series (Step 3).
* `Singularity.Threefold.InseparableStep.Weierstrass`: the Weierstrass form `z ^ p + g` of an equation of degree `p` in characteristic `p` (Volume 6, Theorem 1.2.6 and Proposition 2.2.1).
* `Singularity.Threefold.InseparableStep.Noether`: the choice of the hypersurface by Noether normalization of a finitely generated domain (Step 2).
* `Singularity.Threefold.InseparableStep.Generator`: a birational generator `z` of a finite extension, with `R[z] ≅ R[X]/(F)` and `c A ⊆ R[z]` (Step 2).
* `Singularity.Threefold.InseparableStep.CompleteNoether`: the Noether normalization of a complete local ring ([Mat89, Theorem 29.4], equicharacteristic case, Volume 6, Theorem 2.2.4) and the birational generator over `K[[X_1, ..., X_d]]` (Volume 6, Corollary 2.2.5).
* `Singularity.Threefold.InseparableStep.Chart`: the equation `z ^ p + g` after one blowup, at the origin of a chart, for power series (Step 3).
* `Singularity.Threefold.InseparableStep.Point`: the equation `z ^ p + g` after one blowup, at a `k`-rational point of the exceptional divisor, for power series (Step 3).
* `Singularity.Threefold.InseparableStep.PointClean`: one cleaning step of `g'` at a `k`-rational point of the exceptional divisor (Step 3).
* `Singularity.Threefold.InseparableStep.CleaningPBasis`: the cleaning of `z ^ p + g` over an imperfect field with a Frobenius projection, for example the coordinate on the monomial `1` of a finite `p`-basis (Volume 6, Theorem 2.3.7).
* `Singularity.Threefold.InseparableStep.PointExtension`: the equation `z ^ p + g` at a closed point of the exceptional divisor with a larger residue field (Step 3).
* `Singularity.Threefold.InseparableStep.PointStalk`: the base change model and the local ring of the blowup scheme at a closed point with a larger residue field: the local map from the stalk to `K[[x]]` and the bound on the order in the stalk (Step 3).
* `Singularity.Threefold.InseparableStep.PurelyInseparableStepStatement`: the statement of Target T7 of the milestone HR4, one purely inseparable step of degree `p`, and its cases R and D.

## References

* [Mat89] H. Matsumura, Commutative Ring Theory, Cambridge University Press, 1989.
-/
