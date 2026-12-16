/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Bridge.Defs
import Singularity.Charts.ModelLarge

/-!
# The model is large under the standing hypotheses with the cardinality bound

Under the standing hypotheses with the cardinality bound (`Bridge.StandingHypotheses₁`: `trdeg_k κ` exceeds both `ℵ₀` and `#k`), the Hahn field `Ω = HahnSeries ℝ κ` is large (`Charts.IsLarge`). Isometric embeddings of subfields of countable transcendence degree extend to isometric automorphisms of `Ω`, and Gauss tuples of any positive radii exist over such subfields. This is `Charts.isLarge_model` in the form that the statements of the proof take as a hypothesis.

## Main definitions

* `Bridge.LargeModel`: the statement that `Ω` is large under `Bridge.StandingHypotheses₁`.

## Main statements

* `Bridge.largeModel`: the model is large.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

universe u

namespace Singularity

namespace Charts

namespace Bridge

/-- The model is large: under the standing hypotheses with the cardinality bound, `HahnSeries ℝ κ` is large over `k`. -/
def LargeModel : Prop :=
  StandingHypotheses₁.{u} fun k κ _ => IsLarge k κ

/-- **The model is large.** Under the standing hypotheses with the cardinality bound, `HahnSeries ℝ κ` is large over `k`: this is `Charts.isLarge_model`. -/
theorem largeModel : LargeModel.{u} :=
  fun _ _ _ _ _ _ _ _ _ _ h₀ h₁ => isLarge_model h₀ h₁

end Bridge

end Charts

end Singularity
