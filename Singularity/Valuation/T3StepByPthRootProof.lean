/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T3NonFGAssembly
import Singularity.Valuation.T3RankOneDefectless

/-!
# (UP_m) with no named hypothesis

This file is part of the Lean work on Target T3 (milestone S11, issue #673). It joins two results on main.

* `T3NonFGAssembly.stepByPthRootProblem_holds` (box D12, #1025) gives (UP_m), the statement `Singularity.StepByPthRootProblem p m`, for each `p` and `m` from `LimitStepFactsRF m` for each `m`.
* `T3RankOneDefectless.limitStepFactsRF_holds` (box L2b, #1013) proves `LimitStepFactsRF r` for each `r` with no named hypothesis.

Thus (UP_m) holds for each `p` and `m` with no named hypothesis. This is the statement (UP) of Section 6.11 of Volume 9 of the handbook, and the field `stepByPthRoot` of the proof of Target T3.

## Main results

* `T3StepByPthRootProof.stepByPthRootProblem_holds`: (UP_m) for each `p` and `m`.

## References

* The handbook, Volume 9, Section 6.11 (the statement (UP) and Problem 6.11.13), Section 6.12 (Proposition 6.12.1) and Section 7.12 (the route of the note A11).
-/

universe u

namespace Singularity

namespace T3StepByPthRootProof

/-- **(UP_m) for each `m`** (Volume 9, Section 6.11 of the handbook, the statement (UP)). For each `p` and `m`, `StepByPthRootProblem p m` holds. The proof joins `T3NonFGAssembly.stepByPthRootProblem_holds` with `T3RankOneDefectless.limitStepFactsRF_holds`. -/
theorem stepByPthRootProblem_holds (p m : ℕ) : StepByPthRootProblem.{u} p m :=
  T3NonFGAssembly.stepByPthRootProblem_holds (fun _ => T3RankOneDefectless.limitStepFactsRF_holds) p m

end T3StepByPthRootProof

end Singularity
