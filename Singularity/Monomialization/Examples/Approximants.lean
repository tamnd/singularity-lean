/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Examples.AbhyankarPoint
import Singularity.Charts.Examples.CorankOne
import Singularity.Monomialization.OneVariable.AdjoinAlgebraic

/-!
# Examples of approximants

Example 14.1.9 of Volume 10 of the handbook: the hypothesis `rr(F') = rr(F)` of Lemma 14.1.3 cannot be dropped. Let `x = t` and `y = t^{√2}` in `Ω`, the point of Example 21.1.9 (`Singularity.Charts.AbhyankarPoint.x` and `y`), and let `F = k(x)` and `F' = k(x, y)`. Then `rr(F) = 1` (`ratRank_adjoin_x`) and `rr(F') ≥ 2` (`two_le_ratRank_adjoin_x_y`).

The proof follows the book. If `c ≠ 0` is algebraic over `k(x)`, some positive multiple `m ord(c)` lies in the value group of `k(x)`, which is a group of rational numbers since `k(x)` consists of quotients of series with rational exponents, so `ord(c)` is rational (`order_mem_range_of_isAlgebraic_adjoin_x`). An element `c` with `|y - c| < |y|` has `|c| = |y|`, so `ord(c) = √2`, which is irrational. Hence no `c` algebraic over `k(x)` has `|y - c| < |y|` (`not_exists_isAlgebraic_absVal_sub_lt_y`), and the conclusion of Lemma 14.1.3 fails for `z = y`.
-/

open HahnSeries

universe u

namespace Singularity.Monomialization

open Charts Charts.CorankOnePoint

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/- The `k`-algebra structure on `Ω` coming from `k → κ`, the one of `Chart`, rather than the one through power series. -/
attribute [local instance 2000] HahnSeries.instAlgebra

/-- Example 14.1.9: `rr(k(x)) = 1` for `x = t`. -/
theorem ratRank_adjoin_x :
    ratRank (IntermediateField.adjoin k {AbhyankarPoint.x κ}) = 1 := by
  refine le_antisymm (ratRank_le_one_of_le_adjoin
    (Set.singleton_subset_iff.2 (x_mem_ratSeries (k := k) (κ := κ))) le_rfl) ?_
  refine one_le_ratRank (IntermediateField.subset_adjoin k _ rfl) AbhyankarPoint.x_ne_zero ?_
  rw [AbhyankarPoint.order_x]
  exact one_ne_zero

/-- Example 14.1.9: `rr(k(x, y)) ≥ 2` for `x = t` and `y = t^{√2}`, since `1` and `√2` are linearly independent over `ℤ`. -/
theorem two_le_ratRank_adjoin_x_y :
    2 ≤ ratRank (IntermediateField.adjoin k {AbhyankarPoint.x κ, AbhyankarPoint.y κ}) := by
  have h := AbhyankarPoint.le_ratRank
    (L := IntermediateField.adjoin k {AbhyankarPoint.x κ, AbhyankarPoint.y κ})
    (Fin.forall_fin_two.2 ⟨IntermediateField.subset_adjoin k _ (Set.mem_insert _ _),
      IntermediateField.subset_adjoin k _ (Set.mem_insert_of_mem _ rfl)⟩)
    AbhyankarPoint.xy_ne_zero AbhyankarPoint.linearIndependent_order_xy
  exact_mod_cast h

/-- Example 14.1.9: a non-zero element `c` algebraic over `k(x)`, for `x = t`, has rational order, since a positive multiple of `ord(c)` is the order of a quotient of series with rational exponents. -/
theorem order_mem_range_of_isAlgebraic_adjoin_x {c : HahnSeries ℝ κ} (hc0 : c ≠ 0)
    (hc : IsAlgebraic (IntermediateField.adjoin k {AbhyankarPoint.x κ}) c) :
    c.order ∈ Set.range ((↑) : ℚ → ℝ) := by
  obtain ⟨p, hp, hpc⟩ := hc
  obtain ⟨m, hm, -, hmem⟩ := exists_nsmul_order_mem_valueGroup hc0 hp hpc
  obtain ⟨f, hf, hf0, hfm⟩ := mem_valueGroup.1 hmem
  obtain ⟨a, ha, b, hb, rfl⟩ := exists_eq_div_of_mem_adjoin (T := {AbhyankarPoint.x κ})
    (Set.singleton_subset_iff.2 x_mem_ratSeries) hf
  obtain ⟨q, hq⟩ := order_div_mem_range ha hb hf0
  refine ⟨q / m, ?_⟩
  rw [Rat.cast_div, Rat.cast_natCast, hq, hfm, nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 hm.ne')

/-- Example 14.1.9: for `x = t` and `y = t^{√2}`, no `c ∈ Ω` algebraic over `k(x)` has `|y - c| < |y|`, since such a `c` would have order `√2`. So the conclusion of Lemma 14.1.3 fails for `F = k(x)`, `F' = k(x, y)` and `z = y`, where `rr(F) = 1 < 2 ≤ rr(F')`. -/
theorem not_exists_isAlgebraic_absVal_sub_lt_y :
    ¬ ∃ c : HahnSeries ℝ κ, IsAlgebraic (IntermediateField.adjoin k {AbhyankarPoint.x κ}) c ∧
      absVal (AbhyankarPoint.y κ - c) < absVal (AbhyankarPoint.y κ) := by
  rintro ⟨c, hc, hlt⟩
  have h := absVal.map_sub_eq_of_lt_left hlt
  rw [sub_sub_cancel] at h
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [map_zero, eq_comm, Valuation.zero_iff] at h
    exact AbhyankarPoint.y_ne_zero h
  obtain ⟨q, hq⟩ := order_mem_range_of_isAlgebraic_adjoin_x hc0 hc
  rw [order_eq_of_absVal_eq hc0 AbhyankarPoint.y_ne_zero h, AbhyankarPoint.order_y] at hq
  exact irrational_sqrt_two ⟨q, hq⟩

end Singularity.Monomialization
