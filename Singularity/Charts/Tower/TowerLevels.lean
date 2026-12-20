/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Letter.ActionData
import Singularity.Charts.Tower.ChartTowerA
import Singularity.Charts.Tower.ValueBetween

/-!
# The tower levels and the chart tower: statements

Items B4.5c and B4.7 of block B4 of route R1 of Statement C (#1435). For a Gauss tuple `a` of
radius `1` over `K`, isometric families `FF`, pushed-action data `P` and extra letters `ℓA` of the
families, there are radii `ρ₀ > 1` and a floor `ϑ < 1`, chosen before the chart, such that over
every monomial chart `C₁` and floor `θ₀` with `max θ₀ ϑ < logJacInf K C₁ ^ 4` some radius
`ρ₁ > 1` bounds the radii `ρA` of the extra letters for which a chart tower with extra letters
exists, with `ρ ≤ ρ₀`, the given `ρA`, `θ₀ < θ < logJacInf K C₁ ^ 4`, and a lift of the extra
letters to its second chart that its moves match. The chart tower has the eventual clauses over
its second chart in place of that lift.

## Main definitions

* `Tower.ExistsTowerLevels`: the tower levels over a chart (item B4.5c).
* `Tower.ExistsChartTower`: the chart tower over a chart, with its eventual clauses (item B4.7).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

universe u

namespace Singularity.Charts

namespace Tower

open Letter

/-- **Item B4.5c.** The tower levels over a chart: under the standing hypotheses with the
cardinality bound, for `K` a function field of positive corank with `HasLM`, full, whose order
group is not cyclic, a Gauss tuple `a` of radius `1`, families `FF`, pushed-action data `P` and
extra letters `ℓA` of the families, there are `ρ₀ > 1` and `ϑ < 1` such that over every monomial
chart `C₁` and floor `θ₀` with `max θ₀ ϑ < logJacInf K C₁ ^ 4` there is `ρ₁ > 1` such that every
`ρA ∈ (1, min ρ₀ ρ₁]` is the radius of a chart tower with extra letters over `C₁` with `ρ ≤ ρ₀`
and `θ₀ < θ < logJacInf K C₁ ^ 4`, together with an element `νA` of its second chart `C₂` with
`ρA |νA| ≤ 1` and lifts `TA` of the extra letters to `C₂` along `νA` that its moves match
(`ChartTowerA.LiftEqA`). -/
def ExistsTowerLevels : Prop := Bridge.StandingHypotheses₁.{u} fun k κ p =>
  ∀ K : IntermediateField k (HahnSeries ℝ κ), Monomialization.IsFunctionFieldIn K → HasLM K →
    IsFull K → 0 < Monomialization.corank K → ¬ IsAddCyclic (orderGroup K) →
  ∀ (N : ℕ) (a : Fin N → HahnSeries ℝ κ), IsGaussTuple K a 1 →
  ∀ (n : ℕ) (FF : Fin n → Bridge.IsometricFamily K a) (P : PushAxioms p K a FF),
  ∀ (nA : ℕ) (ℓA : Fin nA → HenselianPointAction K 1),
    (∀ i, ∃ t j, IsLetterOfFamily (FF t) j (ℓA i)) →
  ∃ ρ₀ : ℝ≥0, 1 < ρ₀ ∧ ∃ ϑ : ℝ≥0, ϑ < 1 ∧
  ∀ C₁ : Chart k κ, IsMonomialChart K C₁ →
  ∀ θ₀ : ℝ≥0, max θ₀ ϑ < Bridge.logJacInf K C₁ ^ 4 →
  ∃ ρ₁ : ℝ≥0, 1 < ρ₁ ∧ ∀ ρA : ℝ≥0, 1 < ρA → ρA ≤ min ρ₀ ρ₁ →
    ∃ X : ChartTowerA p K a FF P C₁ ℓA, X.ρ ≤ ρ₀ ∧ X.ρA = ρA ∧ θ₀ < X.θ ∧
      X.θ < Bridge.logJacInf K C₁ ^ 4 ∧
      ∃ (νA : chartSub K X.C₂) (TA : Fin nA →
          (MvPolynomial (Fin 1) (chartSub K X.C₂) →+* HahnSeries ℝ κ) →
            chartSub K C₁ →+* HahnSeries ℝ κ),
        X.ρA * absVal ((νA : K) : HahnSeries ℝ κ) ≤ 1 ∧ X.LiftEqA X.mono.2 νA TA

/-- **Item B4.7.** The chart tower over a chart: the statement of `ExistsTowerLevels`, with the
eventual clauses of the chart tower (`ChartTowerA.EqEventually`) in place of the lift of the extra
letters to the second chart. -/
def ExistsChartTower : Prop := Bridge.StandingHypotheses₁.{u} fun k κ p =>
  ∀ K : IntermediateField k (HahnSeries ℝ κ), Monomialization.IsFunctionFieldIn K → HasLM K →
    IsFull K → 0 < Monomialization.corank K → ¬ IsAddCyclic (orderGroup K) →
  ∀ (N : ℕ) (a : Fin N → HahnSeries ℝ κ), IsGaussTuple K a 1 →
  ∀ (n : ℕ) (FF : Fin n → Bridge.IsometricFamily K a) (P : PushAxioms p K a FF),
  ∀ (nA : ℕ) (ℓA : Fin nA → HenselianPointAction K 1),
    (∀ i, ∃ t j, IsLetterOfFamily (FF t) j (ℓA i)) →
  ∃ ρ₀ : ℝ≥0, 1 < ρ₀ ∧ ∃ ϑ : ℝ≥0, ϑ < 1 ∧
  ∀ C₁ : Chart k κ, IsMonomialChart K C₁ →
  ∀ θ₀ : ℝ≥0, max θ₀ ϑ < Bridge.logJacInf K C₁ ^ 4 →
  ∃ ρ₁ : ℝ≥0, 1 < ρ₁ ∧ ∀ ρA : ℝ≥0, 1 < ρA → ρA ≤ min ρ₀ ρ₁ →
    ∃ X : ChartTowerA p K a FF P C₁ ℓA, X.ρ ≤ ρ₀ ∧ X.ρA = ρA ∧ θ₀ < X.θ ∧
      X.θ < Bridge.logJacInf K C₁ ^ 4 ∧ X.EqEventually

end Tower

end Singularity.Charts
