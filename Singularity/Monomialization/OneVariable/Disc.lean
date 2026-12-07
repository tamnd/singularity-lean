/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.Basic.Setting

/-!
# The disc of a state

Definition 15.1.1 of Volume 10 of the handbook. The disc `B_l(U)` of a state `(l, U)` is the set of points of `Ω` closer to `U` than every element of `l`. The book uses the same formula for every subfield `F ⊆ Ω` and every `U ∈ Ω`, and so does this file.

## Main definitions

* `disc F U`: Definition 15.1.1, `B_F(U) = {z ∈ Ω : |U - z| < |U - c| for every c ∈ F}`.
-/

universe u

namespace Singularity.Monomialization

open Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- Definition 15.1.1, the disc `B_F(U) = {z ∈ Ω : |U - z| < |U - c| for every c ∈ F}` of `U` over the subfield `F`; for a state `(l, U)` it is the disc of the state. -/
def disc (F : IntermediateField k (HahnSeries ℝ κ)) (U : HahnSeries ℝ κ) : Set (HahnSeries ℝ κ) :=
  {z | ∀ c ∈ F, absVal (U - z) < absVal (U - c)}

end Singularity.Monomialization
