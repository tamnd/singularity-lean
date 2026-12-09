/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Examples.AbhyankarPoint
import Singularity.Charts.Examples.CorankOne
import Singularity.Monomialization.Examples.ArcValuation
import Singularity.Monomialization.OneVariable.AdjoinAlgebraic

/-!
# Examples of approximants

Example 14.1.8 of Volume 10 of the handbook: an approximant may need an algebraic extension of the base. Let `x = t`, let `φ ∈ k((x))` have `ord(φ) = 1`, and let `y = x^{1/2} φ`, so `|y| = |x|^{3/2}` (`order_halfMul`). Over `k(x)` the element `y` has no approximant: an element `c ∈ k(x)^×` has `|c| ∈ |x|^ℤ`, which is not `|y|`, so `|y - c| ≥ |y|` (`absVal_le_absVal_halfMul_sub`) and `dist(y, k(x)) = |y|` (`distance_halfMul`). Over the algebraic closure of `k(x)` in `Ω` the distance is `0`: if `w ∈ k(x)` is close to `φ`, as `φ` lies in the completion `k((x))`, then `x^{1/2} w` is algebraic over `k(x)` and close to `y` (`forall_exists_isAlgebraic_absVal_sub_lt_halfMul`). The book takes `φ ∈ x k[[x]]` transcendental over `k(x)`, so that `y` is not algebraic over `k(x)`; the statements here hold for any `φ ∈ k((x))` of order `1`.

Example 14.1.9 of Volume 10 of the handbook: the hypothesis `rr(F') = rr(F)` of Lemma 14.1.3 cannot be dropped. Let `x = t` and `y = t^{√2}` in `Ω`, the point of Example 21.1.9 (`Singularity.Charts.AbhyankarPoint.x` and `y`), and let `F = k(x)` and `F' = k(x, y)`. Then `rr(F) = 1` (`ratRank_adjoin_x`) and `rr(F') ≥ 2` (`two_le_ratRank_adjoin_x_y`).

The proof follows the book. If `c ≠ 0` is algebraic over `k(x)`, some positive multiple `m ord(c)` lies in the value group of `k(x)`, which is a group of rational numbers since `k(x)` consists of quotients of series with rational exponents, so `ord(c)` is rational (`order_mem_range_of_isAlgebraic_adjoin_x`). An element `c` with `|y - c| < |y|` has `|c| = |y|`, so `ord(c) = √2`, which is irrational. Hence no `c` algebraic over `k(x)` has `|y - c| < |y|` (`not_exists_isAlgebraic_absVal_sub_lt_y`), and the conclusion of Lemma 14.1.3 fails for `z = y`.
-/

open HahnSeries

universe u

namespace Singularity.Monomialization

open Charts Charts.CorankOnePoint

open scoped NNReal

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

section HalfMul

variable {φ : HahnSeries ℝ κ}

/-- Example 14.1.8: `y = x^{1/2} φ` has order `3/2` when `ord(φ) = 1`. -/
theorem order_halfMul (hφo : φ.order = 1) : (single (1 / 2 : ℝ) (1 : κ) * φ).order = 3 / 2 := by
  have hφ0 : φ ≠ 0 := by
    rintro rfl
    rw [order_zero] at hφo
    exact zero_ne_one hφo
  rw [order_mul (single_ne_zero one_ne_zero) hφ0, order_single one_ne_zero, hφo]
  norm_num

/-- Example 14.1.8: for `x = t`, `φ ∈ k((x))` with `ord(φ) = 1` and `y = x^{1/2} φ`, every `c ∈ k(x)` has `|y - c| ≥ |y|`, since a non-zero `c ∈ k(x)` has integer order while `y` has order `3/2`. -/
theorem absVal_le_absVal_halfMul_sub (hφo : φ.order = 1) {c : HahnSeries ℝ κ}
    (hc : c ∈ IntermediateField.adjoin k {single (1 : ℝ) (1 : κ)}) :
    absVal (single (1 / 2 : ℝ) (1 : κ) * φ) ≤ absVal (single (1 / 2 : ℝ) (1 : κ) * φ - c) := by
  have hy0 : single (1 / 2 : ℝ) (1 : κ) * φ ≠ 0 := fun h => by
    have := order_halfMul hφo
    rw [h, order_zero] at this
    norm_num at this
  refine not_lt.1 fun hlt => ?_
  have h := absVal.map_sub_eq_of_lt_left hlt
  rw [sub_sub_cancel] at h
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [map_zero, eq_comm, Valuation.zero_iff] at h
    exact hy0 h
  have hl : IntermediateField.adjoin k {single (1 : ℝ) (1 : κ)} ≤ laurentField k κ :=
    IntermediateField.adjoin_le_iff.2 (Set.singleton_subset_iff.2 single_mem_laurentField)
  obtain ⟨⟨n, hn⟩, -⟩ := coeff_of_mem_laurentField (hl hc) fun h => hc0 (coeff_order_eq_zero.1 h)
  rw [order_eq_of_absVal_eq hc0 hy0 h, order_halfMul hφo] at hn
  have h2 : ((2 * n : ℤ) : ℝ) = 3 := by push_cast; linarith
  have h3 : 2 * n = 3 := by exact_mod_cast h2
  omega

/-- Example 14.1.8: `dist(y, k(x)) = |y|` for `y = x^{1/2} φ`, with `φ ∈ k((x))` of order `1`. -/
theorem distance_halfMul (hφo : φ.order = 1) :
    distance (IntermediateField.adjoin k {single (1 : ℝ) (1 : κ)}) (single (1 / 2 : ℝ) (1 : κ) * φ) =
      absVal (single (1 / 2 : ℝ) (1 : κ) * φ) := by
  refine le_antisymm ?_ (le_ciInf fun c => absVal_le_absVal_halfMul_sub hφo c.2)
  refine (ciInf_le (OrderBot.bddBelow _) 0).trans ?_
  rw [IntermediateField.coe_zero, sub_zero]

/-- Example 14.1.8: `dist(y, k(x)^alg) = 0` for `y = x^{1/2} φ` with `φ ∈ k((x))`: for every `ε > 0` some `c` algebraic over `k(x)` has `|y - c| < ε`, namely `c = x^{1/2} w` for `w ∈ k(x)` close to `φ`. -/
theorem forall_exists_isAlgebraic_absVal_sub_lt_halfMul (hφ : φ ∈ laurentField k κ) {ε : ℝ≥0}
    (hε : 0 < ε) : ∃ c : HahnSeries ℝ κ,
      IsAlgebraic (IntermediateField.adjoin k {single (1 : ℝ) (1 : κ)}) c ∧
        absVal (single (1 / 2 : ℝ) (1 : κ) * φ - c) < ε := by
  set F := IntermediateField.adjoin k {single (1 : ℝ) (1 : κ)}
  have hx : single (1 : ℝ) (1 : κ) ∈ F := IntermediateField.subset_adjoin k _ rfl
  have hl : F ≤ laurentField k κ :=
    IntermediateField.adjoin_le_iff.2 (Set.singleton_subset_iff.2 single_mem_laurentField)
  have hs := absVal_single_pos (κ := κ) (1 / 2)
  obtain ⟨w, hw⟩ := (forall_exists_absVal_sub_lt_iff (x := ⟨_, hx⟩) rfl
    (fun w _ hγ => coeff_of_mem_laurentField (hl w.2) hγ) φ).2
    (fun _ hγ => coeff_of_mem_laurentField hφ hγ) _ (div_pos hε hs)
  -- `x^{1/2}` is a root of `X^2 - x` over `k(x)`.
  have hsa : IsAlgebraic F (single (1 / 2 : ℝ) (1 : κ)) := by
    refine ⟨Polynomial.X ^ 2 - Polynomial.C ⟨_, hx⟩, Polynomial.X_pow_sub_C_ne_zero two_pos _, ?_⟩
    rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
      IntermediateField.algebraMap_apply, single_pow, one_pow, sub_eq_zero]
    norm_num
  refine ⟨single (1 / 2 : ℝ) (1 : κ) * w, hsa.mul (isAlgebraic_algebraMap w), ?_⟩
  rw [← mul_sub, map_mul]
  rwa [lt_div_iff₀' hs] at hw

end HalfMul

end Singularity.Monomialization
