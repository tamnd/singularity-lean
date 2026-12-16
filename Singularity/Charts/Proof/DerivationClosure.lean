/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Henselization

/-!
# Density of a subfield in its closure

The elements of a subfield `L` of `Ω = HahnSeries ℝ κ` approximate each point of the closure `L̄`
(`Charts.limitClosure`), in the form that
`Monomialization.exists_derivation_extension_of_approx` asks for. With it, a derivation `D` of
`L` into `Ω` with `|D g| ≤ B |g|` extends to `L̄` with the same bound.

## Main results

* `Charts.limitClosure_dense`: each point of `L̄` is a limit of elements of `L`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

universe u

namespace Singularity.Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- Each point of the closure `L̄` is a limit of elements of `L`. -/
theorem limitClosure_dense (L : IntermediateField k (HahnSeries ℝ κ)) :
    ∀ e ∈ limitClosure L, ∀ ε : ℝ≥0, 0 < ε → ∃ f : L, absVal (e - (f : HahnSeries ℝ κ)) < ε :=
  fun _ he ε hε => let ⟨c, hc, h⟩ := he ε hε; ⟨⟨c, hc⟩, h⟩

end Singularity.Charts
