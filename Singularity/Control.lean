/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Control.BoundarySection
import Singularity.Control.Gauss
import Singularity.Control.GaussPoint
import Singularity.Control.LogRegular
import Singularity.Control.Step
import Singularity.Control.TaylorCoeff
import Singularity.Control.Transitivity

/-!
# Control

Chapter 9 of Volume 10 of the handbook: log regular points, log Taylor maps, Taylor coefficient ideals and control of a region by a blowup.

## Main results

* `LogChart.radical_eq_of_isInteriorElement`: condition 3 of Definition 9.1.1 holds for every interior element.
* `isOpen_logRegularLocus`: the log regular locus is open, given Kato's theorem `KatoOpenness` (Proposition 9.1.2(a)).
* `LogChart.exists_eq_unit_mul_mono`, `LogChart.exists_isInteriorElement_of_eq_span`: Lemma 9.1.8, given Kato's theorem `KatoBoundarySections`.
* `taylorCoeffIdeal_eq_span_generators`: Lemma 9.1.5.
* `taylorGaussSeminorm`, `gaussValue_mul`: the Gauss point `η` is a multiplicative seminorm (Definition 9.2.1, Proposition 9.2.2(1)).
* `gaussIdealValue_eq`, `norm_le_gaussIdealValue`: `|J|_η = |Tc(J)|_w ≥ |J|_w` (Proposition 9.2.2(4)).
* `controls_iff_gaussIdealValue`: control is the equality `|J|_η = |J|_w` (Proposition 9.2.4).
* `controlsAt_trans`: transitivity of control (Proposition 9.3.7), given the remark after it as the named hypothesis `TaylorValueTransfer`.
* `isPrincipal_of_controlsAt`: the step makes a controlled ideal principal (Proposition 9.3.5(3), "only if"), given the property `IsStepAt` of the step.
-/
