/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.Valuation.Integral
import Singularity.Monomialization.OneVariable.AdjoinAlgebraic

/-!
# Function fields in the big field

Section 14.1 of Volume 10 of the handbook, the part that does not need Proposition 14.1.1: Lemma 14.1.2. Over a trivially valued subfield, a nonzero algebraic element has absolute value `1`, and a function field in `Ω = κ((t^ℝ))` is never algebraic over `k`.

## Main results

* `Singularity.Monomialization.valuation_eq_one_of_isAlgebraic`: Lemma 14.1.2(a), for a field `E` with a valuation trivial on a subfield `F`, a nonzero element of `E` algebraic over `F` has value `1`.
* `Singularity.Monomialization.IsFunctionFieldIn.trdeg_ne_zero`: Lemma 14.1.2(b), a function field in `Ω` has transcendence degree at least `1` over `k`.

## The proof

For (a), the elements of `F` lie in the valuation ring of `E`, so an element `b` algebraic over `F` is integral over the valuation ring, which is integrally closed: `|b| ≤ 1` (`Valuation.Integers.mem_of_integral`). The same holds for `b⁻¹`, so `|b| = 1`. This is the book's argument with the minimal equation of `b`, packaged by Mathlib.

For (b) in `Ω`, an element `f ≠ 0` of `Ω` algebraic over `k` has its order in the `ℚ`-span of the orders of the nonzero elements of `k`, by `order_mem_span_of_isAlgebraic`. These orders are `0`, so `f` has order `0` and `|f| = 1`. This is Lemma 14.1.2(a) for `F = k`, in additive form. So the absolute value is trivial on a field algebraic over `k`.

## Deviations from the book

The book states (a) for a real absolute value. Here it is a valuation with values in any linearly ordered commutative group with zero, which contains the case `ℝ≥0` of the real absolute values of `Charts.ValuedField.AbsValue`.

## What is not proved

Proposition 14.1.1(b) is the named input `HasIsometricEmbeddings` here. It is proved in `Singularity/Charts/IsometricEmbedding.lean` (`IsBigFieldConstants.hasIsometricEmbeddings`) for `k` of characteristic `p`, from the uniqueness of maximal immediate extensions of Kaplansky [Kap42, Theorem 5] the named input `KaplanskyUniqueness`, and Krull's bound, which is proved (`exists_forall_isImmediate_mk_le`). Lemma 14.1.3 is `exists_isAlgebraic_absVal_sub_lt` of `OneVariable/Approximant.lean`.
-/

universe u

namespace Singularity.Monomialization

open Charts

/-- **Lemma 14.1.2(a)**: let `E` be a field with an absolute value `|·|` trivial on a subfield `F`. Then `|b| = 1` for every nonzero `b ∈ E` algebraic over `F`. The absolute value is a valuation with values in any linearly ordered commutative group with zero, for example `ℝ≥0`. -/
theorem valuation_eq_one_of_isAlgebraic {F E Γ₀ : Type*} [Field F] [Field E] [Algebra F E]
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation E Γ₀)
    (hv : ∀ c : F, c ≠ 0 → v (algebraMap F E c) = 1) {b : E} (hb : b ≠ 0)
    (ha : IsAlgebraic F b) : v b = 1 := by
  have hle {x : E} (hx : IsAlgebraic F x) : v x ≤ 1 := by
    have hF (c : F) : algebraMap F E c ∈ v.integer := by
      rw [Valuation.mem_integer_iff]
      by_cases hc : c = 0
      · rw [hc, _root_.map_zero, _root_.map_zero]
        exact zero_le_one
      · exact (hv c hc).le
    let φ : F →+* v.integer := (algebraMap F E).codRestrict v.integer hF
    have hint : IsIntegral v.integer x :=
      IsIntegral.map_of_comp_eq φ (RingHom.id E) (RingHom.ext fun _ => rfl) hx.isIntegral
    exact (Valuation.integer.integers v).mem_of_integral hint
  refine le_antisymm (hle ha) ?_
  have h1 : v b⁻¹ ≤ 1 := hle (IsAlgebraic.inv_iff.2 ha)
  calc (1 : Γ₀) = v (b * b⁻¹) := by rw [mul_inv_cancel₀ hb, _root_.map_one]
    _ = v b * v b⁻¹ := _root_.map_mul v b b⁻¹
    _ ≤ v b := mul_le_of_le_one_right' h1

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
