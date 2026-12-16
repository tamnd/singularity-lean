/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.CorankZeroTight

/-!
# The radius of a push

The push of a configuration along a tower record (move 2 of the corank step of Statement C) adds a
new variable `u` of radius `r`, Gauss over the field `K` of the configuration. The radius must
satisfy `1 / ρ < r < 1`, where `ρ > 1` is the radius of the letter parameters of the tower record,
and no positive power of `r` may be a value of `K`. The second condition makes the leading term of
the push at `u` independent of the values of `K`, which is where the corank drops.

## Main results

* `Charts.exists_pushRadius`: over a finitely generated `K` and for `ρ > 1`, such a radius exists.

## The proof

The `ℚ`-span of the values of a finitely generated `K` is countable (`Charts.countable_span_orders`),
so some `r` in `(1 / ρ, 1)` has `-log r` outside it (`Charts.exists_lt_lt_neg_log_not_mem`). If
`r ^ m = |h|` with `m > 0` and `h ∈ K`, then `h ≠ 0` and `-log r = ord h / m` lies in the span.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

universe u

namespace Singularity.Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- **A push radius.** Over a finitely generated `K` and for `ρ > 1` there is a radius `r` with
`0 < r < 1 < ρ r` such that no positive power of `r` is the absolute value of an element of `K`. -/
theorem exists_pushRadius {K : IntermediateField k (HahnSeries ℝ κ)} (hK : K.FG) {ρ : ℝ≥0}
    (hρ : 1 < ρ) :
    ∃ r : ℝ≥0, 0 < r ∧ r < 1 ∧ 1 < ρ * r ∧
      ∀ m : ℕ, 0 < m → ∀ h ∈ K, r ^ m ≠ absVal h := by
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  obtain ⟨r, hρr, hr1, hlog⟩ :=
    exists_lt_lt_neg_log_not_mem (countable_span_orders hK) (inv_lt_one_of_one_lt₀ hρ)
  have hr0 : 0 < r := zero_le.trans_lt hρr
  refine ⟨r, hr0, hr1, ?_, fun m hm h hh heq => hlog ?_⟩
  · calc (1 : ℝ≥0) = ρ * ρ⁻¹ := (mul_inv_cancel₀ hρ0.ne').symm
      _ < ρ * r := mul_lt_mul_of_pos_left hρr hρ0
  · have hh0 : h ≠ 0 := by
      rintro rfl
      rw [map_zero] at heq
      exact (pow_pos hr0 m).ne' heq
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
    have hr : (r : ℝ) ^ m = Real.exp (-h.order) := by
      rw [← NNReal.coe_pow, heq, absVal_of_ne_zero hh0,
        Real.coe_toNNReal _ (Real.exp_pos _).le]
    have hlogr : (m : ℝ) * Real.log r = -h.order := by
      rw [← Real.log_pow, hr, Real.log_exp]
    have hx : -Real.log r = ((m : ℚ)⁻¹ : ℚ) • h.order := by
      rw [Rat.smul_def, Rat.cast_inv, Rat.cast_natCast, eq_inv_mul_iff_mul_eq₀ hm0, mul_neg,
        hlogr, neg_neg]
    rw [hx]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨h, hh, hh0, rfl⟩)

end Singularity.Charts
