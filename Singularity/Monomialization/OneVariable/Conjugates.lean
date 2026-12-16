/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.OneVariable.Measure
import Singularity.Valuation.T1HenselInvariance

/-!
# Conjugates over the henselization

The fact (H3) of Proposition 13.3.2 of Volume 10 of the handbook, for the henselization `l^h` of a subfield `l` of `Ω` inside `Ω` (`henselizationIn l`): all conjugates of an element separable over `l^h` have the same absolute value. More precisely, if `x'` is a conjugate of `x` over `l^h`, then `|p(x')| = |p(x)|` for every `p ∈ l^h[X]`.

## Main results

* `absVal_aeval_eq_of_isConjRoot_henselizationIn`: Proposition 13.3.2 (H3), for `Ω` algebraically closed.

## The proof

The henselization `l^h` is henselian (`Singularity.henselianLocalRing_henselizationOver`), and over a henselian field conjugate elements have the same values (`Singularity.valuation_aeval_eq_of_isConjRoot`). The book takes `Ω` algebraically closed (Proposition 14.1.1(a)), and so does this file: then the minimal polynomial of `x` splits in `Ω`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open Polynomial NNReal

universe u

namespace Singularity.Monomialization

open Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- **Proposition 13.3.2 (H3)**, for `Ω` algebraically closed: all conjugates of an element separable over the henselization `l^h` of `l` in `Ω` have the same absolute value. If `x` is separable over `l^h` and `x'` is a conjugate of `x` over `l^h`, then `|p(x')| = |p(x)|` for every `p ∈ l^h[X]`. -/
theorem absVal_aeval_eq_of_isConjRoot_henselizationIn [IsAlgClosed (HahnSeries ℝ κ)]
    (l : IntermediateField k (HahnSeries ℝ κ)) {x x' : HahnSeries ℝ κ}
    (hx : IsSeparable (henselizationIn l) x) (h : IsConjRoot (henselizationIn l) x x')
    (p : (henselizationIn l)[X]) : absVal (aeval x' p) = absVal (aeval x p) := by
  have : HenselianLocalRing ((absVal : Valuation (HahnSeries ℝ κ) ℝ≥0).valuationSubring.comap
      (algebraMap (henselizationIn l) (HahnSeries ℝ κ))) :=
    henselianLocalRing_henselizationOver (F := l) _
  exact valuation_aeval_eq_of_isConjRoot absVal hx (IsAlgClosed.splits _) h p

end Singularity.Monomialization
