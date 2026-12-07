/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Statements.Flow
import Singularity.Statements.Monomialization
import Singularity.Statements.StableChart

/-!
# The inputs at the link

The proof of resolution at the points of the link uses three local statements: Statement M (rank one local monomialization), Statement F (approximate additive flows) and Statement C (stable charts). This file collects them, in dimension `n`, into one statement for F-finite ground fields and one for perfect ground fields.

## Main definitions

* `LinkInputsFFinite p n`: Statements M, F and C over every F-finite field of characteristic `p`, in transcendence degree at most `n`.
* `LinkInputsPerfect p n`: the same over every perfect field of characteristic `p`.

## Main results

* `LinkInputsFFinite.perfect`: the F-finite inputs give the perfect inputs. Each of the three statements does, because a perfect field is F-finite.

## The choices

The two statements are structures with one field for each input, so that a proof can name the input it uses. Both are conjunctions of the statements in `Singularity.Statements.Monomialization`, `Singularity.Statements.Flow` and `Singularity.Statements.StableChart`, and add no condition of their own.
-/

universe u

namespace Singularity

/-- The inputs at the link over F-finite fields, in dimension `n`: Statements M, F and C over every F-finite field of characteristic `p`, for function fields or subfields of transcendence degree at most `n`. -/
structure LinkInputsFFinite (p n : ℕ) [Fact p.Prime] : Prop where
  /-- Statement M over F-finite fields. -/
  monomialization : RankOneMonomializationFFiniteInDim.{u} p n
  /-- Statement F over F-finite fields. -/
  flows : ApproximateAdditiveFlowFFiniteInDim.{u} p n
  /-- Statement C over F-finite fields. -/
  charts : StableChartFFiniteInDim.{u} p n

/-- The inputs at the link over perfect fields, in dimension `n`: Statements M, F and C over every perfect field of characteristic `p`, for function fields or subfields of transcendence degree at most `n`. -/
structure LinkInputsPerfect (p n : ℕ) [Fact p.Prime] : Prop where
  /-- Statement M over perfect fields. -/
  monomialization : RankOneMonomializationPerfectInDim.{u} p n
  /-- Statement F over perfect fields. -/
  flows : ApproximateAdditiveFlowPerfectInDim.{u} p n
  /-- Statement C over perfect fields. -/
  charts : StableChartPerfectInDim.{u} p n

/-- The inputs at the link over F-finite fields give the inputs over perfect fields. -/
theorem LinkInputsFFinite.perfect {p n : ℕ} [Fact p.Prime] (h : LinkInputsFFinite.{u} p n) :
    LinkInputsPerfect.{u} p n :=
  ⟨h.monomialization.perfect, h.flows.perfect, h.charts.perfect⟩

end Singularity
