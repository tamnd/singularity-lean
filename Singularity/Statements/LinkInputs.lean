/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Statements.Flow
import Singularity.Statements.Monomialization
import Singularity.Statements.StableChart

/-!
# The inputs at the link

The proof of resolution at the points of the link uses three local statements: Statement M (rank one local monomialization), Statement F (approximate additive flows) and Statement C (stable charts). This file collects them, in dimension `n`, into one statement for one ground field, one for F-finite ground fields and one for perfect ground fields.

## Main definitions

* `LinkInputsOver p k n`: Statements `M_n(k)`, `F_n(k)` and `C_n(k)` over one field `k`.
* `LinkInputsFFinite p n`: Statements M, F and C over every F-finite field of characteristic `p`, in transcendence degree at most `n`.
* `LinkInputsPerfect p n`: the same over every perfect field of characteristic `p`.

## Main results

* `LinkInputsFFinite.over`: the F-finite inputs give the inputs over each F-finite field.
* `LinkInputsFFinite.perfect`: the F-finite inputs give the perfect inputs. Each of the three statements does, because a perfect field is F-finite.

## The choices

The three statements are structures with one field for each input, so that a proof can name the input it uses. Both are conjunctions of the statements in `Singularity.Statements.Monomialization`, `Singularity.Statements.Flow` and `Singularity.Statements.StableChart`, and add no condition of their own.
-/

universe u

namespace Singularity

/-- The inputs at the link over the field `k`, in dimension `n`: Statements `M_n(k)`, `F_n(k)` and `C_n(k)`, for function fields or subfields of transcendence degree at most `n` over `k`. These are the hypotheses of Question 8.4.3 for `k` and `n`. -/
structure LinkInputsOver (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] (n : ℕ) : Prop where
  /-- Statement `M_n(k)`. -/
  monomialization : RankOneMonomializationOver k n
  /-- Statement `F_n(k)`. -/
  flows : ApproximateAdditiveFlowOver p k n
  /-- Statement `C_n(k)`. -/
  charts : StableChartOver k n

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

/-- The inputs at the link over F-finite fields give the inputs over each F-finite field. -/
theorem LinkInputsFFinite.over {p n : ℕ} [Fact p.Prime] (h : LinkInputsFFinite.{u} p n)
    (k : Type u) [Field k] [CharP k p] (hk : IsFFiniteField k p) : LinkInputsOver p k n :=
  ⟨h.monomialization k hk, h.flows k hk, h.charts k hk⟩

/-- The inputs at the link over F-finite fields give the inputs over perfect fields. -/
theorem LinkInputsFFinite.perfect {p n : ℕ} [Fact p.Prime] (h : LinkInputsFFinite.{u} p n) :
    LinkInputsPerfect.{u} p n :=
  ⟨h.monomialization.perfect, h.flows.perfect, h.charts.perfect⟩

end Singularity
