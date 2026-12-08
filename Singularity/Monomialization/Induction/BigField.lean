/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.OneVariable.AdjoinAlgebraic

/-!
# Function fields in the big field

Section 14.1 of Volume 10 of the handbook, the part that does not need Proposition 14.1.1: Lemma 14.1.2(b), a function field in `Ω = κ((t^ℝ))` is never algebraic over `k`.

## Main results

* `Singularity.Monomialization.IsFunctionFieldIn.trdeg_ne_zero`: Lemma 14.1.2(b), a function field in `Ω` has transcendence degree at least `1` over `k`.

## The proof

An element `f ≠ 0` of `Ω` algebraic over `k` has its order in the `ℚ`-span of the orders of the nonzero elements of `k`, by `order_mem_span_of_isAlgebraic`. These orders are `0`, so `f` has order `0` and `|f| = 1`. This is Lemma 14.1.2(a) for `F = k`, in additive form. So the absolute value is trivial on a field algebraic over `k`.

## What is not proved

Proposition 14.1.1(b) is the named input `HasIsometricEmbeddings` here. It is proved in `Singularity/Charts/IsometricEmbedding.lean` (`IsBigFieldConstants.hasIsometricEmbeddings`) for `k` of characteristic `p`, from the uniqueness of maximal immediate extensions of Kaplansky [Kap42, Theorem 5] and Krull's bound, the named inputs `KaplanskyUniqueness` and `KrullBound`. Lemma 14.1.2(a) for a general base field is not proved here, and Lemma 14.1.3 is `exists_isAlgebraic_absVal_sub_lt` of `OneVariable/Approximant.lean`.
-/

universe u

namespace Singularity.Monomialization

open Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- The nonzero elements of `k` have order `0` in `Ω`: the `ℚ`-span of their orders is `0`. -/
theorem span_order_bot :
    Submodule.span ℚ (valueGroup (⊥ : IntermediateField k (HahnSeries ℝ κ)) : Set ℝ) = ⊥ := by
  refine Submodule.span_eq_bot.2 ?_
  rintro x ⟨f, hf, -, rfl⟩
  obtain ⟨c, rfl⟩ := IntermediateField.mem_bot.1 hf
  rw [HahnSeries.algebraMap_apply, HahnSeries.order_C]

/-- Lemma 14.1.2(a) for the base field `k`: a nonzero element of `Ω` algebraic over `k` has absolute value `1`. -/
theorem absVal_eq_one_of_isAlgebraic {f : HahnSeries ℝ κ} (hf : f ≠ 0) (ha : IsAlgebraic k f) :
    absVal f = 1 := by
  have h := order_mem_span_of_isAlgebraic hf
    (ha.tower_top (⊥ : IntermediateField k (HahnSeries ℝ κ)))
  rw [span_order_bot, Submodule.mem_bot] at h
  rw [absVal_of_ne_zero hf, h]
  simp

/-- Lemma 14.1.2(b): a function field in `Ω` has transcendence degree at least `1` over `k`. -/
theorem IsFunctionFieldIn.trdeg_ne_zero {L : IntermediateField k (HahnSeries ℝ κ)}
    (hL : IsFunctionFieldIn L) : Algebra.trdeg k L ≠ 0 := by
  intro h
  have halg : Algebra.IsAlgebraic k L := trdeg_eq_zero_iff.1 h
  obtain ⟨f, hf, h0, h1⟩ := hL.2
  have hf0 : f ≠ 0 := by
    rintro rfl
    exact h0 (map_zero _)
  exact h1 (absVal_eq_one_of_isAlgebraic hf0
    (IntermediateField.isAlgebraic_iff.1 (halg.isAlgebraic ⟨f, hf⟩)))

end Singularity.Monomialization
