/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Frame.FrameExtending
import Singularity.Flows.Proof.Inputs
import Singularity.Flows.Proof.Level.Isometric.LevelSteps
import Singularity.Flows.Proof.Level.InvQuotient
import Singularity.Flows.Proof.Level.Terminal
import Singularity.Flows.Proof.Model.InitialProved
import Singularity.Flows.Proof.Reduction
import Singularity.Flows.Proof.Wound.GoodFlow
import Singularity.Flows.Proof.Wound.LineFlowExists
import Singularity.Flows.Proof.Wound.StartDataExists

/-!
# Statement F from the named open hypotheses

Item F42 of the plan for Statement F (issue #1434). The inputs of the descent
(`Singularity.Model.DescentInputs`) are either proved or reduced to named statements. This file
collects the named statements that are still open into one structure,
`Singularity.Model.NamedInputs`, and proves Statement F over perfect fields from it.

## Main results

* `Singularity.Model.NamedInputs`: the open hypotheses of the proof of Statement F over `k`.
* `Singularity.Model.NamedInputs.descentInputs`: the open hypotheses give the inputs of the
  descent. The initial model (`Singularity.Model.initialModel`), the top coordinates
  (`Singularity.Model.existsTopCoordinates`), the flows from a good coordinate
  (`Singularity.Model.flowOfGoodCoordinate`), line flows (`Singularity.Model.existsLineFlow`),
  start data (`Singularity.Model.existsStartData`) and the levels of the kind `inv`
  (`Singularity.Model.invLevelOfDeckFinite`) are proved, so they are not hypotheses.
* `Singularity.Model.approximateAdditiveFlowOver_of_namedInputs`: Statement F over a perfect
  field `k` from the open hypotheses over `k`, in the form used by
  `Singularity.resolution_of_perfect_of_codimPatchingFlat_charP`.
* `Singularity.Model.approximateAdditiveFlowPerfectInDim_of_namedInputs`: Statement F over
  every perfect field from the open hypotheses over every perfect field.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

universe u

namespace Singularity

namespace Model

variable (k : Type u) [Field k] (p : ℕ)

/-- **The open hypotheses of the proof of Statement F** over `k`. Each field is a named statement
that is open: it is not proved in this library. Each input except F26 (`TaylorDataPreservesState`)
follows from Statement F itself at `s < n`.

* `TaylorDataPreservesState`: Taylor data preserve the state frame.
* `ExistsOrthonormalFrameExtending`: orthonormal flag frames extending a given family.
* `FlowOfNotWoundNoGood`: frames that are not wound give flows when `(K, v)` has no good
  coordinate.
* `DeckPropertiesAtLevels`: the deck properties at levels of the kind `top`.
* `FlowOfInfiniteDecks`: infinitely many deck transformations give a flow.
* `FiniteZeroPairsOfWound`: finitely many points over the origin at a wound frame.
* `FlatLevelOfFinitePairs`: levels of the kind `flat` from finitely many such points.
* `CurveOfInvisible`, `ExistsFibreSystem`, `ModelOfVisibleFlow` and `FibreCoordinatesOfWound`:
  the parts of the wound dichotomy.
* `NotWoundAtEnd`: no wound frame at the end of the descent. -/
structure NamedInputs : Prop where
  taylorDataPreservesState : TaylorDataPreservesState k p
  existsOrthonormalFrameExtending : Hull.ExistsOrthonormalFrameExtending k p
  flowOfNotWoundNoGood : FlowOfNotWoundNoGood k p
  deckPropertiesAtLevels : DeckPropertiesAtLevels k p
  flowOfInfiniteDecks : FlowOfInfiniteDecks k p
  finiteZeroPairsOfWound : FiniteZeroPairsOfWound k p
  flatLevelOfFinitePairs : FlatLevelOfFinitePairs k p
  curveOfInvisible : ∀ _ : Fact p.Prime, CurveOfInvisible k p
  existsFibreSystem : ExistsFibreSystem k p
  modelOfVisibleFlow : ModelOfVisibleFlow k p
  fibreCoordinatesOfWound : FibreCoordinatesOfWound k p
  notWoundAtEnd : NotWoundAtEnd k p

variable {k p}

/-- **The inputs of the descent from the open hypotheses.** -/
theorem NamedInputs.descentInputs [Fact p.Prime] (h : NamedInputs k p) : DescentInputs k p where
  initialModel := initialModel k p
  existsTopCoordinates := existsTopCoordinates k p
  existsIsometricLevel := existsIsometricLevel_of_steps ⟨h.taylorDataPreservesState⟩
  existsOrthonormalFrame := existsOrthonormalFrame_of_extending h.existsOrthonormalFrameExtending
  flowOfNotWound := flowOfNotWound_of_noGood h.flowOfNotWoundNoGood
  deckPropertiesAtLevels := h.deckPropertiesAtLevels
  flowOfInfiniteDecks := h.flowOfInfiniteDecks
  invLevelOfDeckFinite := invLevelOfDeckFinite
  finiteZeroPairsOfWound := h.finiteZeroPairsOfWound
  flatLevelOfFinitePairs := h.flatLevelOfFinitePairs
  woundDichotomy := woundDichotomy_of_curveOfInvisible (existsLineFlow k p)
    (modelOfVisible_of_split h.modelOfVisibleFlow (existsStartData k p) h.existsFibreSystem
      h.fibreCoordinatesOfWound) h.existsFibreSystem h.curveOfInvisible
  notWoundAtEnd := h.notWoundAtEnd

/-- **Statement F over a perfect field from the open hypotheses.** If the open hypotheses hold
over the perfect field `k` of characteristic `p`, then Statement F holds over `k` in every
dimension `n`. -/
theorem approximateAdditiveFlowOver_of_namedInputs [Fact p.Prime] [PerfectField k] [CharP k p]
    (h : NamedInputs k p) (n : ℕ) : ApproximateAdditiveFlowOver p k n :=
  approximateAdditiveFlowOver_of_separatingFlowOver p <|
    separatingFlowOver_of_descent h.descentInputs.initialModel h.descentInputs.modelStep
      h.descentInputs.noModelAtEnd n

/-- **Statement F over perfect fields from the open hypotheses.** If the open hypotheses hold over
every perfect field of characteristic `p`, then Statement F holds over perfect fields in every
dimension `n`. -/
theorem approximateAdditiveFlowPerfectInDim_of_namedInputs [Fact p.Prime] (n : ℕ)
    (h : ∀ (k : Type u) [Field k] [CharP k p] [PerfectRing k p], NamedInputs k p) :
    ApproximateAdditiveFlowPerfectInDim.{u} p n :=
  approximateAdditiveFlowPerfectInDim_of_inputs n fun k _ _ _ => (h k).descentInputs

end Model

end Singularity
