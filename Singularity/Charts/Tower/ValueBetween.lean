/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Algebra.Order.ArchimedeanDiscrete
import Singularity.Charts.Bridge.Defs
import Singularity.Charts.RadiusPos
import Singularity.Monomialization.Basic.Setting

/-!
# Values between two radii

A subfield `L` of `Ω = HahnSeries ℝ κ` of rational rank at least `2` has elements of every size:
between any two radii `x < y` there is the absolute value of an element of `L`. The orders of the
non-zero elements of `L` form a subgroup of `ℝ`. Rational rank at least `2` means that this
subgroup is not cyclic, so it is dense in `ℝ`, and `|f| = exp (-ord f)` turns an order in a short
interval into an absolute value between `x` and `y`.

## Main definitions and results

* `Charts.Tower.orderGroup L`: the orders of the non-zero elements of `L`, an additive subgroup of
  `ℝ`.
* `Charts.Tower.dense_orderGroup_of_not_isAddCyclic`: if this subgroup is not cyclic, it is
  dense in `ℝ`; `Charts.Tower.dense_orderGroup`: it is so for `2 ≤ ratRank L`.
* `Charts.Tower.exists_mem_absVal_between_of_not_isAddCyclic`: if this subgroup is not cyclic and
  `x < y`, there is `r ∈ L` with `x < |r| < y`; `Charts.Tower.exists_mem_absVal_between`: the same
  for `2 ≤ ratRank L`.
* `Charts.Tower.ExistsValueBetween`: the statement used by the tower over monomial charts, under
  the standing hypotheses, and its proof `Charts.Tower.existsValueBetween`.

## The choices

The bound `2 ≤ ratRank L` cannot be replaced by a positive corank: the field
`k(T, ∑ T^{n!})` inside `k((T))` has corank `1` and rational rank `1`, and its values are
`e^{-ℤ}`, with none strictly between `e^{-1}` and `1`. `ExistsValueBetween` takes the weaker
hypothesis that the order group is not cyclic, which rational rank at least `2` implies. The
hypotheses that `L` is a function field and that `y ≤ 1` are kept in `ExistsValueBetween`, the
form used by its consumers, but the proof does not need them.
-/

open NNReal

universe u

namespace Singularity.Charts.Tower

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- The orders of the non-zero elements of `L`, an additive subgroup of `ℝ`: the value group of
`L` in additive form. -/
def orderGroup (L : IntermediateField k (HahnSeries ℝ κ)) : AddSubgroup ℝ where
  carrier := {x | ∃ f ∈ L, f ≠ 0 ∧ f.order = x}
  zero_mem' := ⟨1, L.one_mem, one_ne_zero, HahnSeries.order_one⟩
  add_mem' := by
    rintro _ _ ⟨f, hf, hf0, rfl⟩ ⟨g, hg, hg0, rfl⟩
    exact ⟨f * g, L.mul_mem hf hg, mul_ne_zero hf0 hg0, HahnSeries.order_mul hf0 hg0⟩
  neg_mem' := by
    rintro _ ⟨f, hf, hf0, rfl⟩
    refine ⟨f⁻¹, L.inv_mem hf, inv_ne_zero hf0, ?_⟩
    have h := HahnSeries.order_mul hf0 (inv_ne_zero hf0)
    rw [mul_inv_cancel₀ hf0, HahnSeries.order_one] at h
    linarith

/-- If the orders of `L` form a cyclic group, then `L` has rational rank at most `1`. -/
theorem ratRank_le_one_of_isAddCyclic {L : IntermediateField k (HahnSeries ℝ κ)}
    (h : IsAddCyclic (orderGroup L)) : ratRank L ≤ 1 := by
  obtain ⟨g, hg⟩ := h.exists_generator
  have hsub : {x : ℝ | ∃ f ∈ L, f ≠ 0 ∧ f.order = x} ⊆ Submodule.span ℚ {(g : ℝ)} := by
    intro x hx
    obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp (hg ⟨x, hx⟩)
    have hx' : n • (g : ℝ) = x := by simpa using congrArg Subtype.val hn
    rw [← hx', ← Int.cast_smul_eq_zsmul ℚ]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  unfold ratRank
  calc Module.rank ℚ (Submodule.span ℚ {x : ℝ | ∃ f ∈ L, f ≠ 0 ∧ f.order = x})
      ≤ Module.rank ℚ (Submodule.span ℚ ({(g : ℝ)} : Set ℝ)) :=
        Submodule.rank_mono (Submodule.span_le.mpr hsub)
    _ ≤ 1 := (rank_span_le (R := ℚ) ({(g : ℝ)} : Set ℝ)).trans (by simp)

/-- For `2 ≤ ratRank L` the orders of `L` do not form a cyclic group. -/
theorem not_isAddCyclic_of_two_le_ratRank {L : IntermediateField k (HahnSeries ℝ κ)}
    (hL : 2 ≤ ratRank L) : ¬ IsAddCyclic (orderGroup L) := fun h =>
  absurd (hL.trans (ratRank_le_one_of_isAddCyclic h)) (by norm_num)

/-- If the orders of the non-zero elements of `L` do not form a cyclic group, they are dense in
`ℝ`: a subgroup of `ℝ` is dense or cyclic. -/
theorem dense_orderGroup_of_not_isAddCyclic {L : IntermediateField k (HahnSeries ℝ κ)}
    (hL : ¬ IsAddCyclic (orderGroup L)) : Dense (orderGroup L : Set ℝ) :=
  (orderGroup L).dense_or_isCyclic.resolve_right hL

/-- For `2 ≤ ratRank L` the orders of the non-zero elements of `L` are dense in `ℝ`: a cyclic
subgroup has rational rank at most `1`. -/
theorem dense_orderGroup {L : IntermediateField k (HahnSeries ℝ κ)} (hL : 2 ≤ ratRank L) :
    Dense (orderGroup L : Set ℝ) :=
  dense_orderGroup_of_not_isAddCyclic (not_isAddCyclic_of_two_le_ratRank hL)

/-- **Values between two radii.** If the orders of `L` do not form a cyclic group and `x < y`,
there is `r ∈ L` with `x < |r| < y`. Take `x < u < y`; an order `o` of `L` with
`-log y < o < -log u` gives `u < exp (-o) < y`. -/
theorem exists_mem_absVal_between_of_not_isAddCyclic {L : IntermediateField k (HahnSeries ℝ κ)}
    (hL : ¬ IsAddCyclic (orderGroup L)) {x y : ℝ≥0} (hxy : x < y) :
    ∃ r ∈ L, x < absVal r ∧ absVal r < y := by
  obtain ⟨u, hxu, huy⟩ := exists_between hxy
  have hxu' : (x : ℝ) < u := NNReal.coe_lt_coe.mpr hxu
  have huy' : (u : ℝ) < y := NNReal.coe_lt_coe.mpr huy
  have hu : (0 : ℝ) < u := lt_of_le_of_lt x.2 hxu'
  have hy : (0 : ℝ) < y := hu.trans huy'
  have hlog : -Real.log y < -Real.log u := neg_lt_neg (Real.log_lt_log hu huy')
  obtain ⟨o, ⟨f, hf, hf0, rfl⟩, ho1, ho2⟩ :=
    (dense_orderGroup_of_not_isAddCyclic hL).exists_between hlog
  refine ⟨f, hf, ?_, ?_⟩ <;> rw [absVal_of_ne_zero hf0]
  · rw [Real.lt_toNNReal_iff_coe_lt]
    calc (x : ℝ) < u := hxu'
      _ = Real.exp (Real.log u) := (Real.exp_log hu).symm
      _ < Real.exp (-f.order) := Real.exp_lt_exp.mpr (by linarith)
  · rw [Real.toNNReal_lt_iff_lt_coe (Real.exp_pos _).le]
    calc Real.exp (-f.order) < Real.exp (Real.log y) := Real.exp_lt_exp.mpr (by linarith)
      _ = y := Real.exp_log hy

/-- **Values between two radii.** For `2 ≤ ratRank L` and `x < y` there is `r ∈ L` with
`x < |r| < y`. -/
theorem exists_mem_absVal_between {L : IntermediateField k (HahnSeries ℝ κ)}
    (hL : 2 ≤ ratRank L) {x y : ℝ≥0} (hxy : x < y) : ∃ r ∈ L, x < absVal r ∧ absVal r < y :=
  exists_mem_absVal_between_of_not_isAddCyclic (not_isAddCyclic_of_two_le_ratRank hL) hxy

/-- **Dense values** (route R1, block B4.2). Under the standing hypotheses, a subfield `K` of
`Ω` that is a function field over `k` and whose order group is not cyclic has, between any two
radii `x < y ≤ 1`, the absolute value of an element of `K`. -/
def ExistsValueBetween : Prop := Bridge.StandingHypotheses.{u} fun k κ _ =>
  ∀ K : IntermediateField k (HahnSeries ℝ κ), Monomialization.IsFunctionFieldIn K →
    ¬ IsAddCyclic (orderGroup K) →
    ∀ x y : ℝ≥0, x < y → y ≤ 1 → ∃ r ∈ K, x < absVal r ∧ absVal r < y

/-- Dense values hold: `exists_mem_absVal_between_of_not_isAddCyclic`. -/
theorem existsValueBetween : ExistsValueBetween.{u} :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ hK _ _ hxy _ => exists_mem_absVal_between_of_not_isAddCyclic hK hxy

end Singularity.Charts.Tower
