/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.MonomialChart
import Singularity.Charts.Proof.BallPointPrescribed
import Singularity.Charts.Proof.NearLift
import Singularity.Charts.Tower.LogJacInf
import Singularity.Charts.Tower.ValueBetween
import Singularity.Monomialization.Chart.StandardEtale

/-!
# Positive corank gives a non-cyclic value group

Let `K` be a subfield of `Ω = HahnSeries ℝ κ` that is full, has local monomialization and has
positive corank. This file shows that the orders of the non-zero elements of `K` do not form a
cyclic group, so the values of `K` are dense (`Charts.Tower.dense_orderGroup_of_not_isAddCyclic`).
This is the dense value leaf S4a.0 of the chart tower.

## Main results

* `Charts.IsRegularLocalChart.exists_near_map_y_eq_zero`: a regular local chart has a point that
  sends one non-monomial coordinate `y_j` to `0`, fixes the other coordinates, and moves each
  coordinate `ξ_l` by at most `|y_j| |n_l|`.
* `Charts.Tower.exists_lt_one_forall_absVal_le_of_isAddCyclic`: if the orders of `L` form a
  cyclic group and `L` has an element `f` with `0 < |f| < 1`, the values of `L` below `1` stay
  below some `γ < 1`.
* `Charts.not_isAddCyclic_orderGroup_of_corank_pos`: **S4a.0**, a full field with local
  monomialization and positive corank has a non-cyclic order group.

## The proof

Suppose the order group is cyclic. A monomial chart has `c = cork(K) > 0` non-monomial
coordinates, and they are non-zero with absolute value below `1`, so the values of `K` below `1`
stay below some `γ < 1`. Fullness and local monomialization give a monomial chart `C` with
chart constant `ε = logJacInf K C > √γ`. Let `y = y_j` be a non-monomial coordinate of `C`, so
`|y| ≤ γ < ε^2`. The ring of `C` has a point `Q` with `Q y = 0` that fixes the other coordinates.
It is near the inclusion at radius `δ = |y|`, so the bound on the ring of a chart
(`Charts.IsRegularLocalChart.absVal_map_sub_mul_le`) gives `|Q y - y| ε ≤ |y|^2`, that is
`ε ≤ |y|`. Then `|y| < ε^2 ≤ ε ≤ |y|`, a contradiction.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

universe u

namespace Singularity.Charts

open Monomialization

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

local notation "Ω" => HahnSeries ℝ κ

namespace IsRegularLocalChart

variable {L : IntermediateField k (HahnSeries ℝ κ)} {C : Chart k κ}

/-- **A point that kills one non-monomial coordinate.** Let `C` be a regular local chart with
ring `R` and `j` a non-monomial index. There is a `k`-algebra hom `Q : R → Ω` with
`|Q f - f| < 1` on `R` and `Q y_j = 0` that moves each coordinate `ξ_l` by at most `|y_j| |n_l|`:
it fixes every coordinate other than `y_j`. -/
theorem exists_near_map_y_eq_zero (hC : IsRegularLocalChart L C) (j : Fin C.c) :
    ∃ Q : C.ring →ₐ[k] Ω, (∀ f : C.ring, absVal (Q f - (f : Ω)) < 1) ∧
      Q ⟨C.y j, hC.y_mem j⟩ = 0 ∧ ∀ l (h : C.coord l ∈ C.ring),
        absVal (Q ⟨C.coord l, h⟩ - C.coord l) ≤ absVal (C.y j) * absVal (C.normalizer l) := by
  classical
  obtain ⟨Q, hQ, hQz, hQy, hQw⟩ := hC.exists_ballPoint_map_y (Function.update C.y j 0)
    fun j' => by
      rcases eq_or_ne j' j with rfl | hj
      · rw [Function.update_self, map_zero]
        exact zero_lt_one
      · rw [Function.update_of_ne hj]
        exact hC.absVal_y_lt_one j'
  refine ⟨Q, fun f => hQ.near f, by rw [hQy, Function.update_self], fun l h => ?_⟩
  rcases l with i | j' | l
  · change absVal (Q ⟨C.z i, h⟩ - C.z i) ≤ absVal (C.y j) * absVal (C.z i)
    rw [show Q ⟨C.z i, h⟩ = C.z i from hQz i, sub_self, map_zero]
    exact zero_le
  · change absVal (Q ⟨C.y j', h⟩ - C.y j') ≤ absVal (C.y j) * absVal (1 : Ω)
    rw [show Q ⟨C.y j', h⟩ = Function.update C.y j 0 j' from hQy j', map_one, mul_one]
    rcases eq_or_ne j' j with rfl | hj
    · rw [Function.update_self, zero_sub, Valuation.map_neg]
    · rw [Function.update_of_ne hj, sub_self, map_zero]
      exact zero_le
  · change absVal (Q ⟨C.w l, h⟩ - C.w l) ≤ absVal (C.y j) * absVal (1 : Ω)
    rw [show Q ⟨C.w l, h⟩ = C.w l from hQw l, sub_self, map_zero]
    exact zero_le

end IsRegularLocalChart

namespace Tower

/-- **A gap below `1` for a cyclic order group.** If the orders of `L` form a cyclic group and
some `f ∈ L` has `0 < |f| < 1`, there is `γ < 1` with `|r| ≤ γ` for every `r ∈ L` with
`|r| < 1`. With `g` a generator, a non-zero `r ∈ L` has order `n g` for some `n ∈ ℤ`, and
`|r| < 1` means `n g > 0`, so `g ≠ 0` and `ord r = |n| |g| ≥ |g|`. Take `γ = exp(-|g|)`. -/
theorem exists_lt_one_forall_absVal_le_of_isAddCyclic {L : IntermediateField k Ω}
    (hL : IsAddCyclic (orderGroup L)) {f : Ω} (hf : f ∈ L) (hf0 : f ≠ 0) (hf1 : absVal f < 1) :
    ∃ γ : ℝ≥0, γ < 1 ∧ ∀ r ∈ L, absVal r < 1 → absVal r ≤ γ := by
  obtain ⟨g, hg⟩ := hL.exists_generator
  have hord : ∀ r ∈ L, r ≠ 0 → absVal r < 1 → 0 < |(g : ℝ)| ∧ |(g : ℝ)| ≤ r.order := by
    intro r hr hr0 hr1
    rw [absVal_of_ne_zero hr0, Real.toNNReal_lt_one, Real.exp_lt_one_iff, neg_lt_zero] at hr1
    have hmem : r.order ∈ orderGroup L := ⟨r, hr, hr0, rfl⟩
    obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp (hg ⟨r.order, hmem⟩)
    have hn' : n • (g : ℝ) = r.order := by simpa using congrArg Subtype.val hn
    rw [zsmul_eq_mul] at hn'
    have hg0 : (g : ℝ) ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hn'
      linarith
    have hn0 : n ≠ 0 := by
      rintro rfl
      rw [Int.cast_zero, zero_mul] at hn'
      linarith
    refine ⟨abs_pos.2 hg0, ?_⟩
    calc |(g : ℝ)| = 1 * |(g : ℝ)| := (one_mul _).symm
      _ ≤ |(n : ℝ)| * |(g : ℝ)| :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Int.one_le_abs hn0) (abs_nonneg _)
      _ = r.order := by rw [← abs_mul, hn', abs_of_pos hr1]
  refine ⟨(Real.exp (-|(g : ℝ)|)).toNNReal, ?_, fun r hr hr1 => ?_⟩
  · rw [Real.toNNReal_lt_one, Real.exp_lt_one_iff, neg_lt_zero]
    exact (hord f hf hf0 hf1).1
  · by_cases hr0 : r = 0
    · rw [hr0, map_zero]
      exact zero_le
    rw [absVal_of_ne_zero hr0]
    exact Real.toNNReal_le_toNNReal (Real.exp_le_exp.2 (neg_le_neg (hord r hr hr0 hr1).2))

end Tower

/-- **S4a.0, positive corank gives a non-cyclic order group.** Let `K` be full, with local
monomialization and positive corank. Then the orders of the non-zero elements of `K` do not
form a cyclic group, so the values of `K` are dense. -/
theorem not_isAddCyclic_orderGroup_of_corank_pos {K : IntermediateField k Ω} (hLM : HasLM K)
    (hfull : IsFull K) (hc : 0 < Monomialization.corank K) :
    ¬ IsAddCyclic (Tower.orderGroup K) := by
  intro hcyc
  have hy : ∀ {C : Chart k κ}, IsMonomialChart K C → ∀ j : Fin C.c,
      C.y j ∈ K ∧ C.y j ≠ 0 ∧ absVal (C.y j) < 1 := fun hC j =>
    ⟨hC.model.localRing_subset (hC.y_mem j),
      (Monomialization.IsRegularLocalChart.algebraicIndependent_coord
        hC.toIsRegularLocalChart).ne_zero (Sum.inr (Sum.inl j)),
      hC.absVal_y_lt_one j⟩
  obtain ⟨C₀, hC₀, -⟩ := id hfull
  obtain ⟨hy₀K, hy₀0, hy₀1⟩ := hy hC₀ ⟨0, by rw [hC₀.card_y_eq_cork]; exact hc⟩
  obtain ⟨γ, hγ1, hγ⟩ :=
    Tower.exists_lt_one_forall_absVal_le_of_isAddCyclic hcyc hy₀K hy₀0 hy₀1
  have hθ : NNReal.sqrt γ < 1 := by simpa using NNReal.sqrt_lt_sqrt.2 hγ1
  obtain ⟨C, hC, -, hθC⟩ := Bridge.exists_dominates_lt_logJacInf hLM hfull hC₀ hθ
  set j : Fin C.c := ⟨0, by rw [hC.card_y_eq_cork]; exact hc⟩
  obtain ⟨hyK, hy0, hy1⟩ := hy hC j
  have hε1 : Bridge.logJacInf K C ≤ 1 :=
    csInf_le (OrderBot.bddBelow _) (Bridge.one_mem_logJacInf_set hC)
  have hδ : absVal (C.y j) < Bridge.logJacInf K C ^ 2 :=
    calc absVal (C.y j) ≤ γ := hγ _ hyK hy1
      _ = NNReal.sqrt γ ^ 2 := (NNReal.sq_sqrt γ).symm
      _ < Bridge.logJacInf K C ^ 2 := pow_lt_pow_left₀ hθC zero_le two_ne_zero
  obtain ⟨Q, hQ, hQy, hQξ⟩ := hC.toIsRegularLocalChart.exists_near_map_y_eq_zero j
  have key := hC.toIsRegularLocalChart.absVal_map_sub_mul_le (fun Φ hΦ => by
      obtain ⟨C', hC', hd, -, had⟩ :=
        hLM.exists_dominates_dominates hC.toIsRegularLocalChart hC.toIsRegularLocalChart Φ hΦ
      exact ⟨C', hC', hd, had, fun _ _ hM => Bridge.logJacInf_le_absVal_det hC' hd hM⟩)
    hδ Q hQ hQξ ⟨C.y j, hC.y_mem j⟩
  change absVal (Q ⟨C.y j, hC.y_mem j⟩ - C.y j) * Bridge.logJacInf K C ≤
    absVal (C.y j) * absVal (C.y j) at key
  rw [hQy, zero_sub, Valuation.map_neg] at key
  have hyε : Bridge.logJacInf K C ≤ absVal (C.y j) :=
    le_of_mul_le_mul_left key (pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 hy0))
  exact absurd (hδ.trans_le ((pow_le_of_le_one zero_le hε1 two_ne_zero).trans hyε))
    (lt_irrefl _)

end Singularity.Charts
