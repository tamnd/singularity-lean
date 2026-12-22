/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.NamedInputs
import Singularity.Flows.Proof.Wound.ArtinSchreierUniversal
import Singularity.Flows.Proof.Wound.CurveOfInvisibleAct
import Singularity.Flows.Proof.Wound.LeafDescent
import Singularity.Flows.Proof.Wound.LeafFibreLinear
import Singularity.Flows.Proof.Wound.LeafFibreUniversal
import Singularity.Flows.Proof.Wound.LeafRoute

/-!
# Statement F from the named open leaves

Item F42 of the plan for Statement F (issue #1434). The structure
`Singularity.Model.NamedInputs` of `Singularity/Flows/Proof/NamedInputs.lean` has two fields that
are no longer leaves of the proof: `CurveOfInvisible` follows from the action on points of a curve
setting (`Singularity.Model.curveOfInvisible_of_acting`), and `ExistsFibreSystem` follows from arcs
that force overconvergence and the extension of fibres to the field
(`Singularity.Model.existsFibreSystem_of_arc`), since leaf discs, `LeafFibreMovesLastBase` and
`LeafFibreUniversal` are proved. This file states the open hypotheses with these two fields
replaced by their open inputs, as `Singularity.Model.NamedLeaves`, and wires them into
`Singularity.Model.NamedInputs`.

## Main results

* `Singularity.Model.NamedLeaves`: the open hypotheses of the proof of Statement F over `k`, with
  `ActingCurveOfInvisible` in place of `CurveOfInvisible`, and `ArcOverconvergent` and
  `FibreExtendsToField` in place of `ExistsFibreSystem`.
* `Singularity.Model.NamedLeaves.namedInputs`: the open leaves give the open hypotheses of
  `Singularity.Model.NamedInputs`.
* `Singularity.Model.approximateAdditiveFlowOver_of_namedLeaves`: Statement F over a perfect
  field `k` from the open leaves over `k`.
* `Singularity.Model.approximateAdditiveFlowPerfectInDim_of_namedLeaves`: Statement F over every
  perfect field from the open leaves over every perfect field.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

universe u

namespace Singularity

namespace Model

variable (k : Type u) [Field k] (p : ℕ)

/-- **The open leaves of the proof of Statement F** over `k`. These are the fields of
`Singularity.Model.NamedInputs`, except that `CurveOfInvisible` is replaced by
`ActingCurveOfInvisible`, and `ExistsFibreSystem` by `ArcOverconvergent` and
`FibreExtendsToField`. Each field is a named statement that is open: it is not proved in this
library.

* `TaylorDataPreservesState`: Taylor data preserve the state frame.
* `FlagFrameInputAtLevels`: the residue input of flags at every level.
* `FlowOfNotWoundNoGood`: frames that are not wound give flows when `(K, v)` has no good
  coordinate.
* `DeckPropertiesAtLevels`: the deck properties at levels of the kind `top`.
* `FlowOfInfiniteDecks`: infinitely many deck transformations give a flow.
* `FiniteZeroPairsOfWound`: finitely many points over the origin at a wound frame.
* `FlatLevelOfFinitePairs`: levels of the kind `flat` from finitely many such points.
* `ActingCurveOfInvisible`: a curve setting with the action on points from a flow that is not
  visible.
* `ArcOverconvergent`: arcs force overconvergence.
* `FibreExtendsToField`: fibres extend to the field.
* `ModelOfVisibleFlow` and `FibreCoordinatesOfWound`: the other parts of the wound dichotomy.
* `NotWoundAtEnd`: no wound frame at the end of the descent. -/
structure NamedLeaves : Prop where
  taylorDataPreservesState : TaylorDataPreservesState k p
  flagFrameInputAtLevels : FlagFrameInputAtLevels k p
  flowOfNotWoundNoGood : FlowOfNotWoundNoGood k p
  deckPropertiesAtLevels : DeckPropertiesAtLevels k p
  flowOfInfiniteDecks : FlowOfInfiniteDecks k p
  finiteZeroPairsOfWound : FiniteZeroPairsOfWound k p
  flatLevelOfFinitePairs : FlatLevelOfFinitePairs k p
  actingCurveOfInvisible : ∀ _ : Fact p.Prime, ActingCurveOfInvisible k p
  arcOverconvergent : ArcOverconvergent k p
  fibreExtendsToField : FibreExtendsToField k p
  modelOfVisibleFlow : ModelOfVisibleFlow k p
  fibreCoordinatesOfWound : FibreCoordinatesOfWound k p
  notWoundAtEnd : NotWoundAtEnd k p

variable {k p}

/-- **The open hypotheses from the open leaves.** `CurveOfInvisible` comes from
`Singularity.Model.curveOfInvisible_of_acting`, and `ExistsFibreSystem` from
`Singularity.Model.existsFibreSystem_of_arc` with the proved leaf discs
(`Singularity.Model.existsLeafDisc_of_tower`, `Singularity.Model.artinSchreierUniversal`),
`Singularity.Model.leafFibreMovesLastBase` and `Singularity.Model.leafFibreUniversal`. -/
theorem NamedLeaves.namedInputs (h : NamedLeaves k p) : NamedInputs k p where
  taylorDataPreservesState := h.taylorDataPreservesState
  flagFrameInputAtLevels := h.flagFrameInputAtLevels
  flowOfNotWoundNoGood := h.flowOfNotWoundNoGood
  deckPropertiesAtLevels := h.deckPropertiesAtLevels
  flowOfInfiniteDecks := h.flowOfInfiniteDecks
  finiteZeroPairsOfWound := h.finiteZeroPairsOfWound
  flatLevelOfFinitePairs := h.flatLevelOfFinitePairs
  curveOfInvisible := fun hp => curveOfInvisible_of_acting (h.actingCurveOfInvisible hp)
  existsFibreSystem := existsFibreSystem_of_arc k p h.arcOverconvergent
    (existsLeafDisc_of_tower k p (artinSchreierUniversal k p)) h.fibreExtendsToField
    (leafFibreMovesLastBase k p) (leafFibreUniversal k p)
  modelOfVisibleFlow := h.modelOfVisibleFlow
  fibreCoordinatesOfWound := h.fibreCoordinatesOfWound
  notWoundAtEnd := h.notWoundAtEnd

/-- **Statement F over a perfect field from the open leaves.** If the open leaves hold over the
perfect field `k` of characteristic `p`, then Statement F holds over `k` in every dimension `n`. -/
theorem approximateAdditiveFlowOver_of_namedLeaves [Fact p.Prime] [PerfectField k] [CharP k p]
    (h : NamedLeaves k p) (n : ℕ) : ApproximateAdditiveFlowOver p k n :=
  approximateAdditiveFlowOver_of_namedInputs h.namedInputs n

/-- **Statement F over perfect fields from the open leaves.** If the open leaves hold over every
perfect field of characteristic `p`, then Statement F holds over perfect fields in every
dimension `n`. -/
theorem approximateAdditiveFlowPerfectInDim_of_namedLeaves [Fact p.Prime] (n : ℕ)
    (h : ∀ (k : Type u) [Field k] [CharP k p] [PerfectRing k p], NamedLeaves k p) :
    ApproximateAdditiveFlowPerfectInDim.{u} p n :=
  approximateAdditiveFlowPerfectInDim_of_namedInputs n fun k _ _ _ => (h k).namedInputs

end Model

end Singularity
