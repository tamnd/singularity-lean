/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.Basic.Setting

/-!
# Local monomialization in a given transcendence degree

Definition 13.1.7 of Volume 10 of the handbook. A valued function field has local monomialization, LM, if for every affine model `A` and every finite set `Ψ` of non-zero elements there is a monomial chart with monomial denominators over `A` in which every element of `Ψ` is an adapted monomial. For a subfield of `Ω` this is `Singularity.Charts.HasLM` of `Singularity/Statements/StableChart.lean`, whose Definitions 20.1.1 to 20.1.5 are Definitions 13.1.3 to 13.1.7: affine models `IsAffineModelIn`, charts `Chart`, monomial charts `IsMonomialChart`, monomials and adapted monomials `IsMonomial` and `IsAdapted`, and monomial denominators `HasMonomialDenominators`. This file adds the condition `LM_d(Ω)` on all function fields in `Ω` of a given transcendence degree.

## Main definitions

* `LMInDim k κ d`: Definition 13.1.7, `LM_d(Ω)`, every function field in `Ω` of transcendence degree `d` has LM.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

universe u

namespace Singularity.Monomialization

open Charts

variable (k : Type u) [Field k] (κ : Type u) [Field κ] [Algebra k κ]

/-- Definition 13.1.7, `LM_d(Ω)`: every function field in `Ω = κ((t^ℝ))` of transcendence degree `d` over `k` has local monomialization. -/
def LMInDim (d : ℕ) : Prop :=
  ∀ L : IntermediateField k (HahnSeries ℝ κ), IsFunctionFieldIn L → Algebra.trdeg k L = d →
    HasLM L

end Singularity.Monomialization
