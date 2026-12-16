/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.ValuedField

/-!
# Carried and visible translations at a chart

Statement P (issue #1432), items PC.7f and PC.7g: the shapes of clauses (3b) and (3c) for one rescaled translation `β : L → L⟦X⟧` at a chart of a field with an absolute value. The hand-off `Singularity.LinkFrame.CubeFrame.DirectionData.PushVisibleAt` and the transfer of these clauses between fields read them. The file imports only the charts of a valued field, so that it can be read without the frame stack.

## Main definitions

* `Singularity.Charts.ValuedField.IsPushCarried v C β`: clause (3b), `β` keeps the ring of `C`, and `β(z_i) / z_i` has its coefficients in it.
* `Singularity.Charts.ValuedField.IsPushVisible v C β`: clause (3c), some coefficient `e ≥ 1` of `β` sends an element of the ring of `C`, or a coordinate `z_i` divided by itself, to an element of absolute value `1`.

## An example

For the constant translation `β f = f`, (3b) holds, since the coefficient `0` of `β f` is `f`, that of `β(z_i) / z_i` is `1` or `0`, and the others are `0`; (3c) fails, since every coefficient `e ≥ 1` is `0`. A translation is visible only if it moves something at order at least `1`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

namespace Singularity.Charts.ValuedField

variable {k L : Type*} [Field k] [Field L] [Algebra k L] (v : AbsValue k L)

/-- Clause (3b) for the rescaled translation `β` at the chart `C`: every coefficient of `β f`, `f` in the ring of `C`, lies in that ring, and so does every coefficient of `β(z_i) / z_i`. -/
def IsPushCarried (C : Chart k L) (β : L →+* PowerSeries L) : Prop :=
  (∀ f ∈ chartRing v C, ∀ e, PowerSeries.coeff e (β f) ∈ chartRing v C) ∧
    ∀ i e, PowerSeries.coeff e (β (C.z i)) / C.z i ∈ chartRing v C

/-- Clause (3c) for the rescaled translation `β` at the chart `C`: some coefficient `e ≥ 1` of `β` sends an element of the ring of `C`, or a coordinate `z_i` divided by `z_i`, to an element of absolute value `1`. -/
def IsPushVisible (C : Chart k L) (β : L →+* PowerSeries L) : Prop :=
  ∃ e, 1 ≤ e ∧ ((∃ f ∈ chartRing v C, v.val (PowerSeries.coeff e (β f)) = 1) ∨
    ∃ i, v.val (PowerSeries.coeff e (β (C.z i)) / C.z i) = 1)

end Singularity.Charts.ValuedField
