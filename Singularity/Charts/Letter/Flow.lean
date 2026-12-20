/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Letter.Flow.ConjugateCover
import Singularity.Charts.Letter.Flow.Construct
import Singularity.Charts.Letter.Flow.CoverChange
import Singularity.Charts.Letter.Flow.Defs
import Singularity.Charts.Letter.Flow.FiberAut
import Singularity.Charts.Letter.Flow.MoveConjugate
import Singularity.Charts.Letter.Flow.OneParameter
import Singularity.Charts.Letter.Flow.WordFamily

/-!
# One parameter flows of words

Block B3.4a of round R1 of Statement C (issue #1435).

* `Singularity.Charts.Letter.Flow.Defs`: compatible integer constants, flows of words, conjugation
  of a flow along characters by legal moves, and the statement `ExistsOneParameterFlowOfWords`.
* `Singularity.Charts.Letter.Flow.FiberAut`: the automorphisms of `κ` over the defining field act
  on the finite rank support group, with bounded supports, and the action pulled back to larger
  fields.
* `Singularity.Charts.Letter.Flow.WordFamily`: an equivariant extension of a good shape is a word
  family over the defining field at each class.
* `Singularity.Charts.Letter.Flow.CoverChange`: additive covers move along an automorphism of `κ`
  and up to an intermediate field of finite rank over the defining field.
* `Singularity.Charts.Letter.Flow.ConjugateCover`: an additive cover conjugated by a group
  isomorphism that matches values at partner tuples is again an additive cover.
* `Singularity.Charts.Letter.Flow.MoveConjugate`: conjugation by a legal move between finite rank
  support groups, its equivariance, and the conjugated additive cover.
* `Singularity.Charts.Letter.Flow.Construct`: the flow of the value words at the constants of the
  compatible constants, and the proof that it is a flow of words.
* `Singularity.Charts.Letter.Flow.OneParameter`: legal moves conjugate the flow along characters,
  and the proof of `ExistsOneParameterFlowOfWords`.
-/
