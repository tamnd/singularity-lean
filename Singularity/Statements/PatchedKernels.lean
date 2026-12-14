/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Statements.LinkInputs
import Singularity.Statements.StrongResolution

/-!
# The five fields of the proof in one dimension

The proof of resolution in dimension `n` over fields of characteristic `p` has five parts that are open in the library. This file states them as the five fields of one structure, so that the assembly in `Singularity.Scheme.PatchedResolution` is a proof from named hypotheses.

## Main definitions

* `PatchedKernelsInDim p n`: Statements M, F and C over F-finite fields, the patching at the link, and the passage from F-finite fields to all fields, in dimension `n`.

## The choices

The first three fields are the local statements of `Singularity.Statements.LinkInputs`. The field `linkPatching` is the step from the local statements to the strong resolution of integral varieties over F-finite fields: it is an implication, and it is the part of the proof that patches the local charts into one blowup. The field `allFields` is the step from F-finite fields to all fields of characteristic `p`. Both are implications between statements of the library, so the structure adds no vocabulary of its own.

The strong form `StrongResolutionInDim p n` gives the last two fields as constant functions (`StrongResolutionInDim.linkPatching` and `StrongResolutionInDim.allFields`). It does not give the three local statements, which stay separate inputs.
-/

universe u

namespace Singularity

/-- The five fields of the proof of resolution in dimension `n` over fields of characteristic `p`: Statements M, F and C over F-finite fields, the patching at the link, which turns the three local statements into strong resolution of integral varieties over F-finite fields, and the passage from resolution over F-finite fields to resolution over all fields. -/
structure PatchedKernelsInDim (p n : ℕ) [Fact p.Prime] : Prop where
  /-- Statement M over F-finite fields. -/
  monomialization : RankOneMonomializationFFiniteInDim.{u} p n
  /-- Statement F over F-finite fields. -/
  flows : ApproximateAdditiveFlowFFiniteInDim.{u} p n
  /-- Statement C over F-finite fields. -/
  charts : StableChartFFiniteInDim.{u} p n
  /-- The patching at the link: the inputs at the link give strong resolution of integral varieties over F-finite fields. -/
  linkPatching : LinkInputsFFinite.{u} p n → IntegralStrongResolutionFFiniteInDim.{u} p n
  /-- The passage to all fields: resolution over F-finite fields gives resolution over every field of characteristic `p`. -/
  allFields : ResolutionFFiniteInDim.{u} p n → ResolutionInDim.{u} p n

end Singularity
