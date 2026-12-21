/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Tower.ChartTowerTop
import Singularity.Charts.Tower.ChartTowerUp
import Singularity.Charts.Tower.ExistsActionLift
import Singularity.Charts.Tower.OverChartLifts
import Singularity.Charts.Tower.Overconvergent
import Singularity.Charts.Tower.TowerLevels

/-!
# The chart tower over a chart

This file derives the chart tower over a monomial chart with its eventual clauses
(`Tower.ExistsChartTower`) from the chart tower with a lift of the extra letters to its second
chart (`Tower.ExistsTowerLevels`).

## Main results

* `Tower.existsChartTower_of`: item B4.7 of route R1, from item B4.5c.

## The proof

The radii `ρ₀`, `ϑ` and the chart tower `X` come from `ExistsTowerLevels`. The pushed letters
`P.Θ`, `P.Θi` and the extra letters keep the graded data, so each has a lift threshold below `1`
at `C₁` (`Tower.existsActionLift_of`, with the overconvergent evaluation). Let `ϱ₂` and `ϱA` be the
largest of these thresholds for the two kinds of letters, and pick `r₂, rA > 1` with `ϱ₂ r₂ < 1`
and `ϱA rA < 1`. The radius after the chart is lowered to at most `rA`, so that `ρA ≤ rA`, and the
radius of `X` is lowered to `min ρ r₂` (`Tower.ChartTowerA.shrink`).

For `ν` above the threshold, the lifts of all the letters exist on every chart far enough above
`C₁` (`Tower.eventuallyDom_actionLift`), so also far enough above the second chart `C₂`
(`Tower.EventuallyDom.over`). On such a chart the lifts match the moves of `X`: for the pushed
letters by `Tower.ChartTower.liftEqθ_of_dominates`, and for the extra letters by
`Tower.ChartTowerA.liftEqA_of_dominates` from the lift to `C₂`. The clauses that name the second
chart hold on every chart above `C₂` (`Tower.ChartTower.topClauses_of`).

This is item B4.7 of route R1 for Statement C (issue #1435).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

universe u

namespace Singularity.Charts.Tower

open Letter

/-- **Item B4.7.** The chart tower over a monomial chart with its eventual clauses, from the
chart tower with a lift of the extra letters to its second chart. -/
theorem existsChartTower_of (h5 : ExistsTowerLevels.{u}) : ExistsChartTower.{u} := by
  have h4 : ExistsActionLift.{u} :=
    existsActionLift_of fun κ _ => HenselFun.overconvergentEvaluation κ
  have key : ∀ ϱ : ℝ≥0, ϱ < 1 → ∃ r : ℝ≥0, 1 < r ∧ ϱ * r < 1 := by
    intro ϱ h
    rcases eq_or_ne ϱ 0 with rfl | h0
    · exact ⟨2, one_lt_two, by simp⟩
    · obtain ⟨r, h1, h2⟩ := exists_between ((one_lt_inv₀ (pos_iff_ne_zero.2 h0)).2 h)
      exact ⟨r, h1, (mul_lt_mul_of_pos_left h2 (pos_iff_ne_zero.2 h0)).trans_eq
        (mul_inv_cancel₀ h0)⟩
  intro k κ p _ _ _ _ _ _ _ h₀ h₁ K hK hLM hF hc hcyc N a ha n FF P nA ℓA hℓA
  obtain ⟨ρ₀, hρ₀, ϑ, hϑ, H⟩ := h5 k κ p h₀ h₁ K hK hLM hF hc hcyc N a ha n FF P nA ℓA hℓA
  refine ⟨ρ₀, hρ₀, ϑ, hϑ, fun C₁ hC₁ θ₀ hθ₀ => ?_⟩
  obtain ⟨ρ₁, hρ₁, H⟩ := H C₁ hC₁ θ₀ hθ₀
  -- The lift thresholds of the pushed letters and of the extra letters at `C₁`.
  have hθ : ∀ b : Bool, ∃ ϱ : ℝ≥0, ϱ < 1 ∧ ∀ ν : K, ϱ < absVal (ν : HahnSeries ℝ κ) →
      absVal (ν : HahnSeries ℝ κ) < 1 → EventuallyDom K C₁ fun C' =>
        IsAdapted C' (ν : HahnSeries ℝ κ) → ∀ hν : ν ∈ chartSub K C',
          ∃ T, IsActionLift K (if b then P.Θ else P.Θi) C₁ C' ⟨ν, hν⟩ T := by
    intro b
    cases b
    · exact h4 k κ p h₀ h₁ K hK hLM hF C₁ hC₁ P.e P.Θi P.gr.2
    · exact h4 k κ p h₀ h₁ K hK hLM hF C₁ hC₁ P.e P.Θ P.gr.1
  have hθA : ∀ i, ∃ ϱ : ℝ≥0, ϱ < 1 ∧ ∀ ν : K, ϱ < absVal (ν : HahnSeries ℝ κ) →
      absVal (ν : HahnSeries ℝ κ) < 1 → EventuallyDom K C₁ fun C' =>
        IsAdapted C' (ν : HahnSeries ℝ κ) → ∀ hν : ν ∈ chartSub K C',
          ∃ T, IsActionLift K (ℓA i) C₁ C' ⟨ν, hν⟩ T := by
    intro i
    obtain ⟨t, j, h⟩ := hℓA i
    exact h4 k κ p h₀ h₁ K hK hLM hF C₁ hC₁ 1 (ℓA i) h.2.1
  choose ϱθ hϱθ1 hϱθ using hθ
  choose ϱi hϱi1 hϱi using hθA
  obtain ⟨ϱ₂, hϱ₂, hϱ₂le⟩ : ∃ ϱ₂ : ℝ≥0, ϱ₂ < 1 ∧ ∀ b, ϱθ b ≤ ϱ₂ :=
    ⟨Finset.univ.sup ϱθ, (Finset.sup_lt_iff (by simp)).2 fun b _ => hϱθ1 b,
      fun b => Finset.le_sup (Finset.mem_univ b)⟩
  obtain ⟨ϱA, hϱA, hϱAle⟩ : ∃ ϱA : ℝ≥0, ϱA < 1 ∧ ∀ i, ϱi i ≤ ϱA :=
    ⟨Finset.univ.sup ϱi, (Finset.sup_lt_iff (by simp)).2 fun i _ => hϱi1 i,
      fun i => Finset.le_sup (Finset.mem_univ i)⟩
  obtain ⟨r₂, hr₂1, hr₂⟩ := key ϱ₂ hϱ₂
  obtain ⟨rA, hrA1, hrA⟩ := key ϱA hϱA
  -- The radius after the chart is at most `rA`, and the radius of `X` is lowered to `min ρ r₂`.
  refine ⟨min ρ₁ rA, lt_min hρ₁ hrA1, fun ρA hρA hle => ?_⟩
  obtain ⟨X, hXρ, hXA, hθ₁, hθ₂, νA, TA, hνA, hLA⟩ :=
    H ρA hρA (hle.trans (min_le_min_left ρ₀ (min_le_left ρ₁ rA)))
  have hArA : X.ρA ≤ rA :=
    hXA.le.trans (hle.trans ((min_le_right _ _).trans (min_le_right _ _)))
  refine ⟨X.shrink (min X.ρ r₂) (lt_min X.one_lt_ρ hr₂1) (min_le_left _ _),
    (min_le_left _ _).trans hXρ, hXA, hθ₁, hθ₂, ?_, ?_, ?_⟩
  · -- The pushed letters.
    refine ⟨ϱ₂, hϱ₂, (mul_le_mul_of_nonneg_left (min_le_right X.ρ r₂) zero_le).trans_lt hr₂,
      fun ν hlo hhi hν => ?_⟩
    obtain ⟨C₀, hC₀, hd₀, hP⟩ := (eventuallyDom_actionLift hLM hC₁
      (fun b => if b then P.Θ else P.Θi) ν hhi.le fun b =>
        hϱθ b ν ((hϱ₂le b).trans_lt hlo) hhi).over (HasLM.directed hLM) X.mono.2
    refine ⟨C₀, hC₀, hd₀, fun C' hC'm hd' hC' had => ?_⟩
    obtain ⟨hνC, hT⟩ := hP C' hC'm hd' had
    choose T hT using hT
    exact ⟨hνC, T, ChartTower.liftEqθ_of_dominates h₀ h₁ hK
      (X.shrink (min X.ρ r₂) (lt_min X.one_lt_ρ hr₂1) (min_le_left _ _)).toChartTower hC'
      (hd'.trans_of_isMonomialChart hC'm hd₀) hT hν⟩
  · -- The extra letters.
    refine ⟨ϱA, hϱA, (mul_le_mul_of_nonneg_left hArA zero_le).trans_lt hrA, fun ν hlo hhi hν => ?_⟩
    obtain ⟨C₀, hC₀, hd₀, hP⟩ := (eventuallyDom_actionLift hLM hC₁ ℓA ν hhi.le fun i =>
      hϱi i ν ((hϱAle i).trans_lt hlo) hhi).over (HasLM.directed hLM) X.mono.2
    refine ⟨C₀, hC₀, hd₀, fun C' hC'm hd' hC' had => ?_⟩
    obtain ⟨hνC, hT⟩ := hP C' hC'm hd' had
    choose T hT using hT
    exact ⟨hνC, T, (X.liftEqA_shrink _ _ _ hC' _ T).2 (X.liftEqA_of_dominates h₀ h₁ hK hLA hνA
      hC' (hd'.trans_of_isMonomialChart hC'm hd₀) hT hν)⟩
  · -- The clauses that name the second chart.
    exact ⟨X.C₂, X.mono.2, X.C₂.dominates_self, fun C' _ hd hC' hle' =>
      ChartTower.topClauses_of _ ha hC' hd hle'⟩

end Singularity.Charts.Tower
