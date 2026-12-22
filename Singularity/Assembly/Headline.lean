/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.NamedInputs
import Singularity.MainTheorem.ConditionalCodim

/-!
# The main theorem over a perfect field from the open leaves

This file proves Theorem 22.1.3 of Volume 10 over a perfect field `k` of characteristic `p` from
the statements that are still open in this library, and from nothing else. It composes two
results that are proved:

* `Singularity.resolution_of_perfect_of_codimPatching_charP`: the main theorem from Statements
  `F_n(k)` and `C_n(k)` and the restated Statement `P_n(k)`;
* `Singularity.Model.approximateAdditiveFlowOver_of_namedInputs`: Statement `F_n(k)` from the
  named open hypotheses of its proof (`Singularity.Model.NamedInputs`).

## Main results

* `Singularity.resolution_of_perfect_of_openLeaves`: conclusions (1), (2) and (3) of
  Theorem 22.1.1 over a perfect field from the three open leaves listed below.

## The open leaves

The hypotheses of `resolution_of_perfect_of_openLeaves` are the open leaves of the proof of the
main theorem over a perfect field. Each one is a named statement of this library that is not
proved yet. None of them mentions the internals of link frames, so the theorem stays the same
when the proofs below the leaves change.

* `hF : Model.NamedInputs k p` (`Singularity/Flows/Proof/NamedInputs.lean:68`), the named open
  hypotheses of the proof of Statement F:
  * `TaylorDataPreservesState` (`Singularity/Flows/Proof/Level/IsometricDefs.lean:535`);
  * `FlagFrameInputAtLevels` (`Singularity/Flows/Proof/Frame/FrameInputAtLevels.lean:51`);
  * `FlowOfNotWoundNoGood` (`Singularity/Flows/Proof/Wound/GoodCoordinate.lean:77`);
  * `DeckPropertiesAtLevels` (`Singularity/Flows/Proof/Inputs.lean:107`);
  * `FlowOfInfiniteDecks` (`Singularity/Flows/Proof/Inputs.lean:118`);
  * `FiniteZeroPairsOfWound` (`Singularity/Flows/Proof/Inputs.lean:142`);
  * `FlatLevelOfFinitePairs` (`Singularity/Flows/Proof/Inputs.lean:160`);
  * `CurveOfInvisible` (`Singularity/Flows/Proof/Wound/DichotomySplit.lean:321`);
  * `ExistsFibreSystem` (`Singularity/Flows/Proof/Wound/DichotomySplit.lean:276`);
  * `ModelOfVisibleFlow` (`Singularity/Flows/Proof/Wound/DichotomySplit.lean:286`);
  * `FibreCoordinatesOfWound` (`Singularity/Flows/Proof/Wound/DichotomySplit.lean:298`);
  * `NotWoundAtEnd` (`Singularity/Flows/Proof/Inputs.lean:184`).
* `hC : StableChartOver k n` (`Singularity/Statements/StableChart.lean:574`), Statement `C_n(k)`.
* `hP : FramePatchingCodimOver p n k` (`Singularity/Statements/FramePatchingCodim.lean:65`), the
  restated Statement `P_n(k)`.

## Re-cuts

Each leaf is taken at the level that is on the main line today. It moves down when the
connector that produces it is merged.

* `hF`: the connector is a structure of finer named leaves that gives `NamedInputs k p`, with
  Statement F from it (`approximateAdditiveFlowOver_of_namedLeaves`). Then `hF` is replaced by
  those leaves.
* `hC`: only the case `n ≤ 1` of Statement `C_n(k)` is proved on the main line
  (`Singularity.Charts.stableChartOver_of_perfectRing_of_le_one`). The connector is the step
  from Statement C over perfect fields to `StableChartOver k n` in every dimension
  (`stableChartOver_of_perfectInDim`). Then `hC` is replaced by the hypothesis of that step.
* `hP`: the connector is the proof of the restated Statement `P_n(k)` for a class of patching
  frames from its clauses. Then `hP` is replaced by those clauses.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

universe u

namespace Singularity

/-- **Theorem 22.1.3** of Volume 10 over a perfect field from the open leaves. Let `k` be a
perfect field of characteristic `p` and `n ≥ 0`. Assume the named open hypotheses of the proof of
Statement F over `k` (`hF`), Statement `C_n(k)` (`hC`) and the restated Statement `P_n(k)`
(`hP`). Then conclusions (1), (2) and (3) of Theorem 22.1.1 hold over `k`. Statement `F_n(k)`
comes from `hF` by `Model.approximateAdditiveFlowOver_of_namedInputs`. -/
theorem resolution_of_perfect_of_openLeaves {p n : ℕ} [Fact p.Prime] (k : Type u) [Field k]
    [PerfectField k] [CharP k p] (hF : Model.NamedInputs k p) (hC : StableChartOver k n)
    (hP : FramePatchingCodimOver p n k) : ResolutionConclusionsOver n k :=
  resolution_of_perfect_of_codimPatching_charP k
    (Model.approximateAdditiveFlowOver_of_namedInputs hF n) hC hP

end Singularity
