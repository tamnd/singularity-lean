/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Algebra.RegularUFD
import Singularity.Monomialization.Chart.Regular

/-!
# The ring of a monomial chart is regular

Lemma 20.1.3(b) of Volume 10: the ring `R` of a monomial chart `C = (R; z; y; w)` of `L` is a regular local ring of dimension `r + c` with regular system of parameters `z_1, ..., z_r, y_1, ..., y_c`. In particular it is factorial, and its units are its elements of absolute value `1`.

The book proves this by citing Lemma 13.1.8(a) and (b), and so does this file: the regular local ring, its dimension and its parameters come from `Monomialization.IsRegularLocalChart.isRegularLocalRing`, `Monomialization.IsRegularLocalChart.ringKrullDim_ring` and `Monomialization.IsRegularLocalChart.isRegularSystemOfParameters`, the units from `Monomialization.isUnit_localRing_iff`, and factoriality from the theorem of Auslander and Buchsbaum, `Algebra.uniqueFactorizationMonoid_of_isRegularLocalRing`.

## Main results

* `Charts.IsMonomialChart.isRegularLocalRing`, `Charts.IsMonomialChart.ringKrullDim_ring`, `Charts.IsMonomialChart.isRegularSystemOfParameters`: `R` is a regular local ring of dimension `r + c` with regular system of parameters `z, y`.
* `Charts.IsMonomialChart.uniqueFactorizationMonoid`: `R` is factorial.
* `Charts.IsMonomialChart.isUnit_iff`: `R^× = {f ∈ R : |f| = 1}`.

Part (c) of Lemma 20.1.3 is in `Singularity/Charts/ChartPBasis.lean`.
-/

universe u

namespace Singularity.Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {L : IntermediateField k (HahnSeries ℝ κ)} {C : Chart k κ}

/-- **Lemma 20.1.3(b), regularity.** The ring `R` of a monomial chart is a regular local ring (Lemma 13.1.8(a)). -/
theorem IsMonomialChart.isRegularLocalRing (hC : IsMonomialChart L C) : IsRegularLocalRing C.ring :=
  Monomialization.IsRegularLocalChart.isRegularLocalRing hC.toIsRegularLocalChart

/-- **Lemma 20.1.3(b), the dimension.** The ring `R` of a monomial chart has dimension `r + c` (Lemma 13.1.8(a)). -/
theorem IsMonomialChart.ringKrullDim_ring (hC : IsMonomialChart L C) :
    ringKrullDim C.ring = (C.r + C.c : ℕ) :=
  Monomialization.IsRegularLocalChart.ringKrullDim_ring hC.toIsRegularLocalChart

/-- **Lemma 20.1.3(b), the parameters.** The coordinates `z_1, ..., z_r, y_1, ..., y_c` of a monomial chart form a regular system of parameters of its ring `R` (Lemma 13.1.8(a)). -/
theorem IsMonomialChart.isRegularSystemOfParameters (hC : IsMonomialChart L C) [IsLocalRing C.ring]
    [DecidableEq C.ring] :
    IsRegularSystemOfParameters
      (Finset.univ.image (Monomialization.IsRegularLocalChart.coords hC.toIsRegularLocalChart)) :=
  Monomialization.IsRegularLocalChart.isRegularSystemOfParameters hC.toIsRegularLocalChart

/-- **Lemma 20.1.3(b), factoriality.** The ring `R` of a monomial chart is factorial, since it is a regular local ring (the theorem of Auslander and Buchsbaum). -/
theorem IsMonomialChart.uniqueFactorizationMonoid (hC : IsMonomialChart L C) :
    UniqueFactorizationMonoid C.ring :=
  have := hC.isRegularLocalRing
  Algebra.uniqueFactorizationMonoid_of_isRegularLocalRing C.ring

/-- **Lemma 20.1.3(b), the units.** An element `f` of the ring `R` of a monomial chart is a unit of `R` if and only if `|f| = 1` (Lemma 13.1.8(b)). -/
theorem IsMonomialChart.isUnit_iff (hC : IsMonomialChart L C) {f : C.ring} :
    IsUnit f ↔ absVal (f : HahnSeries ℝ κ) = 1 :=
  Monomialization.isUnit_localRing_iff hC.model.2.2.2

end Singularity.Charts
