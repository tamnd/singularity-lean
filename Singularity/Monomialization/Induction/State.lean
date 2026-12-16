/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.Chart.LocalMonomialization
import Singularity.Monomialization.Induction.TerminalPair

/-!
# One variable states and the one variable property

Definitions 14.3.1 and 14.3.2 of Volume 10 of the handbook. A one variable state `(l, U)` is a function field `l` in `Ω` with an element `U` transcendental over `l` that adds neither rational rank nor residue transcendence degree, normalized so that either `|U| < 1`, or `|U| = 1` and no element of `l` is closer to `U` than `1`. Its distance is `δ = dist(U, l)`, `distance l U` of `Basic/Setting.lean`. The one variable property `OV_d` says that under `LM_d(Ω)` every function field with a terminal pair over a base of transcendence degree `d` has LM.

## Main definitions

* `IsState l U`: Definition 14.3.1, `(l, U)` is a one variable state.
* `OneVariableProperty k κ d`: Definition 14.3.2, the one variable property `OV_d`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

universe u

namespace Singularity.Monomialization

open Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- Definition 14.3.1, a one variable state `(l, U)`: `l` is a function field in `Ω`, `U ∈ Ω` is transcendental over `l`, `rr(l(U)) = rr(l)`, `s(l(U)) = s(l)`, and either `|U| < 1`, or `|U| = 1` and `|U - c| ≥ 1` for every `c ∈ l`. -/
structure IsState (l : IntermediateField k (HahnSeries ℝ κ)) (U : HahnSeries ℝ κ) : Prop where
  isFunctionFieldIn : IsFunctionFieldIn l
  transcendental : Transcendental l U
  ratRank_eq : ratRank (adjoinOne l U) = ratRank l
  residueTrdeg_eq : residueTrdeg (adjoinOne l U) = residueTrdeg l
  absVal_lt_or : absVal U < 1 ∨ (absVal U = 1 ∧ ∀ c ∈ l, 1 ≤ absVal (U - c))

variable (k κ) in
/-- Definition 14.3.2, the one variable property `OV_d`: if `LM_d(Ω)` holds, then every function field `K` in `Ω` that has a terminal pair `(l, T)` with `trdeg_k l = d` has LM. -/
def OneVariableProperty (d : ℕ) : Prop :=
  LMInDim k κ d → ∀ K : IntermediateField k (HahnSeries ℝ κ), IsFunctionFieldIn K →
    (∃ (l : IntermediateField k (HahnSeries ℝ κ)) (T : HahnSeries ℝ κ),
      IsTerminalPair K l T ∧ Algebra.trdeg k l = d) → HasLM K

end Singularity.Monomialization
