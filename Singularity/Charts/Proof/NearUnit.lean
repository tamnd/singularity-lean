/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Statements.StableChart

/-!
# Elements near one and elements near a subring

Two pieces of vocabulary for the push of row 4 of route R1 for Statement C. An element `z` of
`Ω = HahnSeries ℝ κ` is near one when `|z - 1| < 1`. An element `t` is near a subring `S` of `Ω`
when `|t| ≤ 1` and `|t - s| < 1` for some `s ∈ S`, that is, when `t` lies in the closed unit ball
and its residue is the residue of an element of `S`.

## Main definitions and results

* `Charts.IsNearOne z`: `|z - 1| < 1`.
* `Charts.IsNearOne.absVal_eq_one`, `Charts.IsNearOne.mul`: such an element has absolute value `1`,
  and the product of two of them is near one.
* `Charts.IsNearSubring S t`: `|t| ≤ 1` and `|t - s| < 1` for some `s ∈ S`.
* `Charts.IsNearSubring.div`: if `S` contains the inverses of its elements of absolute value `1`
  (for instance when `S` is Hensel closed, `Charts.IsHenselClosed`), and `x, y` are near `S` with
  `|y| = 1`, then `x / y` is near `S`.

## Proof outline

Everything is the ultrametric inequality. For the quotient, with `|x - s| < 1` and `|y - t| < 1`,
the element `t` has `|t| = |y| = 1`, so `t⁻¹ ∈ S`, and
`x / y - s / t = (x - s) / y + s (t - y) / (y t)`, where both terms have absolute value less
than `1` because `|s| ≤ 1`.

This is part of the row 4 port of route R1 for Statement C (issue #1435).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

universe u

namespace Singularity.Charts

variable {κ : Type u} [Field κ]

/-- The element `z` of `Ω` is near one: `|z - 1| < 1`. -/
def IsNearOne (z : HahnSeries ℝ κ) : Prop :=
  absVal (z - 1) < 1

namespace IsNearOne

variable {z w : HahnSeries ℝ κ}

/-- An element near one has absolute value `1`. -/
theorem absVal_eq_one (h : IsNearOne z) : absVal z = 1 :=
  (Valuation.map_eq_of_sub_lt absVal (h.trans_eq (map_one absVal).symm)).trans (map_one absVal)

/-- The product of two elements near one is near one. -/
theorem mul (hz : IsNearOne z) (hw : IsNearOne w) : IsNearOne (z * w) := by
  unfold IsNearOne
  rw [show z * w - 1 = z * (w - 1) + (z - 1) by ring]
  refine Valuation.map_add_lt absVal ?_ hz
  rw [map_mul, hz.absVal_eq_one, one_mul]
  exact hw

end IsNearOne

/-- The element `t` of `Ω` is near the subring `S`: `|t| ≤ 1`, and `|t - s| < 1` for some
`s ∈ S`. -/
def IsNearSubring (S : Subring (HahnSeries ℝ κ)) (t : HahnSeries ℝ κ) : Prop :=
  absVal t ≤ 1 ∧ ∃ s ∈ S, absVal (t - s) < 1

/-- **Quotients of elements near a subring.** Let the subring `S` contain the inverses of its
elements of absolute value `1`. If `x` and `y` are near `S` and `|y| = 1`, then `x / y` is near
`S`. -/
theorem IsNearSubring.div {S : Subring (HahnSeries ℝ κ)}
    (hS : ∀ s ∈ S, absVal s = 1 → s⁻¹ ∈ S) {x y : HahnSeries ℝ κ}
    (hx : IsNearSubring S x) (hy : IsNearSubring S y) (hy1 : absVal y = 1) :
    IsNearSubring S (x / y) := by
  obtain ⟨hx1, s, hs, hxs⟩ := hx
  obtain ⟨-, t, ht, hyt⟩ := hy
  have ht1 : absVal t = 1 :=
    (Valuation.map_eq_of_sub_lt absVal (by rw [Valuation.map_sub_swap, hy1]; exact hyt)).trans hy1
  have hy0 : y ≠ 0 := fun h => by simp [h] at hy1
  have ht0 : t ≠ 0 := fun h => by simp [h] at ht1
  have hs1 : absVal s ≤ 1 := by
    rw [show s = x - (x - s) by ring]
    exact Valuation.map_sub_le absVal hx1 hxs.le
  refine ⟨by rw [map_div₀, hy1, div_one]; exact hx1, s * t⁻¹, S.mul_mem hs (hS t ht ht1), ?_⟩
  rw [show x / y - s * t⁻¹ = (x - s) / y + s * ((t - y) / (y * t)) by field_simp; ring]
  refine Valuation.map_add_lt absVal ?_ ?_
  · rw [map_div₀, hy1, div_one]
    exact hxs
  · rw [map_mul, map_div₀, map_mul, hy1, ht1, one_mul, div_one, Valuation.map_sub_swap]
    exact (mul_le_of_le_one_left zero_le hs1).trans_lt hyt

end Singularity.Charts
