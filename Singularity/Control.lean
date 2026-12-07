/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Control.LogRegular
import Singularity.Control.TaylorCoeff

/-!
# Control

Chapter 9 of Volume 10 of the handbook: log regular points, log Taylor maps, Taylor coefficient ideals and control of a region by a blowup.

## Main results

* `LogChart.radical_eq_of_isInteriorElement`: condition 3 of Definition 9.1.1 holds for every interior element.
* `isOpen_logRegularLocus`: the log regular locus is open, given Kato's theorem `KatoOpenness` (Proposition 9.1.2(a)).
* `taylorCoeffIdeal_eq_span_generators`: Lemma 9.1.5.
-/
