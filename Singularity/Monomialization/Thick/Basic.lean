/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Thick
import Singularity.Monomialization.Basic.Setting

/-!
# Bounded derivations

Definition 17.1.1 of Volume 10 of the handbook. A function field `L` in `Ω` has bounded derivations if every `k`-derivation `D` of `L` is bounded, `|D g| ≤ B |g|` for a constant `B` and all `g ∈ L`. For an abstract valued field this is `Singularity.IsThick` of `Singularity/Flows/Thick.lean`; here it is applied to `L` with the restriction of the absolute value of `Ω`.

## Main definitions

* `HasBoundedDerivations L`: Definition 17.1.1, the subfield `L` of `Ω` has bounded derivations.
-/

universe u

namespace Singularity.Monomialization

open Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- Definition 17.1.1, the subfield `L` of `Ω` has bounded derivations: for every `D ∈ Der_k(L)` there is `B ≥ 0` with `|D g| ≤ B |g|` for all `g ∈ L`, for the absolute value of `Ω` restricted to `L`. -/
def HasBoundedDerivations (L : IntermediateField k (HahnSeries ℝ κ)) : Prop :=
  IsThick k (absVal.comap (algebraMap L (HahnSeries ℝ κ)))

end Singularity.Monomialization
