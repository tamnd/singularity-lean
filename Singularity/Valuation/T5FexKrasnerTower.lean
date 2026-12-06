/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T5RationalKrasnerTower
import Singularity.Valuation.T5FexPropertyM

/-!
# M(`F_ex`) from a rational Krasner tower, for Target T5

This file is a step to Target T5 (milestone S13, issue #678). It applies Theorem 7.1 (Target T*) of the note "tstar" (rational Krasner towers) to the field `F_ex` of Setting 9.71.6 of the handbook. This is Route 2 of the note: Section 8 of the note shows that `t₁` has a rational Krasner tower over `F_ex` for every `m ≥ 2`, with Proposition 8.1, part 2, in the corrected form R3 of the referee report.

The Lean setting `FexSetting` of `T5FexPropertyM` is the case `m = 2`. Theorem 7.1 itself (`T5RationalKrasnerTower.hasPropertyM_of_krasnerChartStates`) holds for every field `F` in `Ω`, so it covers every `m` once the field `F_ex` for that `m` is in Lean.

## Main results

* `FexSetting.hasPropertyM_fex_of_krasner`: **M(`F_ex`) by Route 2.** If `F_ex` has a state, then the isolation criterion (Theorem 9.87.5) and the Krasner chart states of `F_ex` (Step 1 of the proof of Theorem 7.1 of the note, with Section 4 and Section 8 of the note) give M(`F_ex`). This replaces the six named statements of `FexSetting.hasPropertyM_fex` with two named statements and the existence of a state. The existence of a state is the first sentence of Theorem 7.1 of the note, and it is part of `ConditionalPropertyM` in `T5FexPropertyM`.
* `FexSetting.stateDescent_fex_of_krasner`: SD(`Gₙ/F_ex`) for every level `n`, under the same hypotheses.

## References

* The note "tstar" of the Target T5 research (rational Krasner towers): Theorem 7.1 and Section 8, with the repairs R1 to R7 of its referee report.
* The handbook, Volume 9, Setting 9.71.6, Theorem 9.87.5 and Theorem 9.92.5.
-/

namespace Singularity

namespace T5ExchangeFailureHahn

namespace FexSetting

open T5DescentStates T5RationalKrasnerTower

variable {p : ℕ} {k : Type*} [Field k] (S : FexSetting p k)

/-- **M(`F_ex`) by Route 2 of the note "tstar" (Theorem 7.1 with Section 8).** If `F_ex` has a state, then the isolation criterion (Theorem 9.87.5) and the Krasner chart states of `F_ex` give M(`F_ex`). -/
theorem hasPropertyM_fex_of_krasner
    (hstate : ∃ (A : Subalgebra k S.F) (D : Finset A), IsState S.V A D)
    (hiso : IsolationCriterion k S.F S.W) (hK : KrasnerChartStates k S.F S.W) :
    HasPropertyM k S.V := by
  rw [← S.comap_W] at hstate ⊢
  exact hasPropertyM_of_krasnerChartStates hstate hiso hK

/-- **SD(`Gₙ/F_ex`) for every level `n`, by Route 2 of the note "tstar".** Under the hypotheses of `hasPropertyM_fex_of_krasner`, each problem of `F_ex` that is solved by a state of `Gₙ` is solved by a state of `F_ex`. -/
theorem stateDescent_fex_of_krasner [CharP k p]
    (hstate : ∃ (A : Subalgebra k S.F) (D : Finset A), IsState S.V A D)
    (hiso : IsolationCriterion k S.F S.W) (hK : KrasnerChartStates k S.F S.W) (n : ℕ) :
    StateDescent k S.W (S.levelExt n) := by
  rw [← S.comap_W] at hstate
  exact stateDescent_of_krasnerChartStates hstate hiso hK _

end FexSetting

end T5ExchangeFailureHahn

end Singularity
