/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.FieldTheory.SeparablyGenerated
import Singularity.Monomialization.Thick.Basic

/-!
# Separating transcendence bases and coordinate distances

Section 17.1 of Volume 10 of the handbook, in one big field `Ω = κ((t^ℝ))`: the separating transcendence bases of Lemma 17.1.2 and the coordinate distances of Definition 17.1.3. Over a perfect field `k`, a function field `L` in `Ω` has a separating transcendence basis `t_1, ..., t_n` (this is `exists_isTranscendenceBasis_and_isSeparable_of_perfectField` of Mathlib). Theorem 17.1.6, which uses these, is in `Main/PositiveDistance.lean`, and Proposition 17.2.2 and Theorem 17.2.3 are in `Main/ZeroDistance.lean`.

## Main definitions

* `IsSeparatingBasisIn L s`: `s` is a separating transcendence basis of `L` over `k`.
* `coordinateDistance s x`: Definition 17.1.3, the coordinate distance `ϱ_i = dist(t_i, C_i)`.

## Main results

* `exists_isSeparatingBasisIn`: a function field in `Ω` over a perfect field has a separating transcendence basis.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

universe u

namespace Singularity.Monomialization

open Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- A separating transcendence basis of the subfield `L` of `Ω`, as in Lemma 17.1.2: a finite transcendence basis `s` of `L` over `k` such that `L` is separable over `k(s)`. -/
def IsSeparatingBasisIn (L : IntermediateField k (HahnSeries ℝ κ)) (s : Finset L) : Prop :=
  IsTranscendenceBasis k ((↑) : s → L) ∧
    Algebra.IsSeparable (IntermediateField.adjoin k (s : Set L)) L

/-- Definition 17.1.3, the coordinate distance: for a finite subset `s` of `L` and `x ∈ s`, let `M = k(s ∖ {x})` and let `C` be the algebraic closure of `M` in `Ω`. The coordinate distance of `x` is `ϱ = dist(x, C)`. -/
noncomputable def coordinateDistance {L : IntermediateField k (HahnSeries ℝ κ)} (s : Finset L)
    (x : L) : ℝ≥0 :=
  distance ((algebraicClosure (IntermediateField.adjoin k
    (((↑) : L → HahnSeries ℝ κ) '' ((s : Set L) \ {x}))) (HahnSeries ℝ κ)).restrictScalars k) x

/-- A function field in `Ω` over a perfect field has a separating transcendence basis. -/
theorem exists_isSeparatingBasisIn [PerfectField k] {L : IntermediateField k (HahnSeries ℝ κ)}
    (hL : IsFunctionFieldIn L) : ∃ s : Finset L, IsSeparatingBasisIn L s := by
  have : Algebra.EssFiniteType k L := IntermediateField.essFiniteType_iff.2 hL.1
  exact exists_isTranscendenceBasis_and_isSeparable_of_perfectField k L

end Singularity.Monomialization
