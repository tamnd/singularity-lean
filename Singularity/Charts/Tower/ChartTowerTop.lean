/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Letter.Equivariant.Family
import Singularity.Charts.Tower.CentredExtend
import Singularity.Charts.Tower.ChartTowerEq
import Singularity.Charts.Tower.LiftMoveEq

/-!
# The clauses of a chart tower on a higher chart

Let `X` be a chart tower over `C₁` with second chart `C₂`, and `C'` a monomial chart that
dominates `C₂`. This file proves the clauses of `X` that name the second chart at `C'`, and the
matching of the moves of `X` with lifts into `C'`, from the clauses that `X` has at `C₂`.

## Main results

* `Tower.apply_extendPt_restrictChartPt_eq`: a lift into `C₂` at the restriction of a centred
  point of `C'` agrees with a lift into `C'` at that point.
* `Tower.ChartTower.liftEqθ_of_dominates`: lifts of the pushed letters into `C'` match the moves.
* `Tower.ChartTowerA.liftEqA_of_dominates`: lifts of the extra letters into `C'` match the moves,
  when lifts into `C₂` do.
* `Tower.ChartTower.topClauses_of`: the clauses that name the second chart hold at `C'`.

## The proofs

A point `π` of the product chart of `C'` centred at the coordinates of `C'` restricts to a point
`π₂` of the product chart of `C₂` centred at the coordinates of `C₂`, so every clause of `X` at
`C₂` applies to `π₂`. A lift into `C₂`, read on `C'`, is a lift into `C'`, and two lifts into `C'`
agree at a centred base (`Tower.IsActionLift.apply_extendPt_eq_of_isCentredPt`). The extension of
`π₂` to `H(C₂, a)` is the extension of `π` on `H(C₂, a) ⊆ H(C', a)`.

This is part of item B4.7 of route R1 for Statement C (issue #1435).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal Cardinal

universe u

namespace Singularity.Charts.Tower

open Letter Monomialization

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {K : IntermediateField k (HahnSeries ℝ κ)} {e : ℕ} {N : ℕ} {a : Fin N → HahnSeries ℝ κ}

/-- **A lift into a dominated chart.** Let `K` be a function field, `C'` dominate `C₂`, both
monomial charts, `T₂` lift `ℓ` from `C` to `C₂` along `ν₂` and `T` lift `ℓ` from `C` to `C'` along
`ν`. At a point `π` of the product chart of `C'` centred at the coordinates of `C'`, `T₂` at the
restriction of `π` and `T` at `π` agree, with the parameters `π ν₂ · s` and `π ν · s`, whenever
`|s_i| |ν₂| ≤ 1` and `|s_i| |ν| ≤ 1`. -/
theorem apply_extendPt_restrictChartPt_eq (h0 : ℵ₀ < Algebra.trdeg k κ)
    (h1 : #k < Algebra.trdeg k κ) (hK : IsFunctionFieldIn K) {C C₂ C' : Chart k κ}
    (hC₂ : IsMonomialChart K C₂) (hC' : IsMonomialChart K C') (hd : C'.Dominates C₂)
    {ℓ : HenselianPointAction K e} {ν₂ : chartSub K C₂}
    {T₂ : (MvPolynomial (Fin e) (chartSub K C₂) →+* HahnSeries ℝ κ) →
      chartSub K C →+* HahnSeries ℝ κ}
    (h₂ : IsActionLift K ℓ C C₂ ν₂ T₂) {ν : chartSub K C'}
    {T : (MvPolynomial (Fin e) (chartSub K C') →+* HahnSeries ℝ κ) →
      chartSub K C →+* HahnSeries ℝ κ}
    (hT : IsActionLift K ℓ C C' ν T) {π : ChartPt C' a}
    (hπ : IsCentredPt (ptTuple hC'.toIsRegularLocalChart a) π) {s : Fin e → HahnSeries ℝ κ}
    (hs₂ : ∀ i, absVal (s i) * absVal ((ν₂ : K) : HahnSeries ℝ κ) ≤ 1)
    (hs : ∀ i, absVal (s i) * absVal ((ν : K) : HahnSeries ℝ κ) ≤ 1) (f : chartSub K C) :
    T₂ (extendPt ((restrictChartPt π hd.ring_le : _ →+* HahnSeries ℝ κ).comp
        (chartPtIncl K C₂ a)) fun i =>
          restrictChartPt π hd.ring_le (chartPtIncl K C₂ a ν₂) * s i) f =
      T (extendPt ((π : _ →+* HahnSeries ℝ κ).comp (chartPtIncl K C' a))
        fun i => π (chartPtIncl K C' a ν) * s i) f := by
  have h := IsActionLift.apply_extendPt_eq_of_isCentredPt h0 h1 hK hC'.toIsRegularLocalChart
    (h₂.liftUp hC₂ hC' hd) hT hπ hs₂ hs f f rfl
  rw [liftUp_extendPt] at h
  exact h

variable {p : ℕ} {n : ℕ} {FF : Fin n → Bridge.IsometricFamily K a} {P : PushAxioms p K a FF}
  {C₁ : Chart k κ}

/-- **The pushed letters on a higher chart.** Lifts of `P.Θ` and `P.Θi` from `C₁` to a monomial
chart `C'` that dominates the second chart, along `ν` with `ρ |ν| ≤ 1`, match the moves of the
chart tower `X`. -/
theorem ChartTower.liftEqθ_of_dominates (h0 : ℵ₀ < Algebra.trdeg k κ)
    (h1 : #k < Algebra.trdeg k κ) (hK : IsFunctionFieldIn K) (X : ChartTower p K a FF P C₁)
    {C' : Chart k κ} (hC' : IsMonomialChart K C') (hd : C'.Dominates X.C₂) {ν : chartSub K C'}
    {T : Bool → (MvPolynomial (Fin P.e) (chartSub K C') →+* HahnSeries ℝ κ) →
      chartSub K C₁ →+* HahnSeries ℝ κ}
    (hT : ∀ b, IsActionLift K (if b then P.Θ else P.Θi) C₁ C' ν (T b))
    (hν : X.ρ * absVal ((ν : K) : HahnSeries ℝ κ) ≤ 1) : X.LiftEqθ hC' ν T := by
  refine ⟨hT, fun π hπ b s hs f => ?_⟩
  have hπ₂ := isCentredPt_restrictChartPt X.mono.2.toIsRegularLocalChart
    hC'.toIsRegularLocalChart hd hπ
  rw [← restrictChartPt_restrictChartPt π hd.ring_le (X.h₂ b).dom.ring_le, X.mΘ_eq _ hπ₂ b s hs f]
  exact apply_extendPt_restrictChartPt_eq h0 h1 hK X.mono.2 hC' hd (X.h₂ b) (hT b) hπ
    (fun i => (mul_le_mul_left (hs i) _).trans X.ν_le)
    (fun i => (mul_le_mul_left (hs i) _).trans hν) f

/-- **The extra letters on a higher chart.** If lifts `TA` of the extra letters into the second
chart along `νA`, with `ρA |νA| ≤ 1`, match the moves of `X`, then so do lifts of them from `C₁`
to a monomial chart `C'` that dominates the second chart, along `ν` with `ρA |ν| ≤ 1`. -/
theorem ChartTowerA.liftEqA_of_dominates (h0 : ℵ₀ < Algebra.trdeg k κ)
    (h1 : #k < Algebra.trdeg k κ) (hK : IsFunctionFieldIn K) {nA : ℕ}
    {ℓA : Fin nA → HenselianPointAction K 1} (X : ChartTowerA p K a FF P C₁ ℓA)
    {νA : chartSub K X.C₂} {TA : Fin nA →
      (MvPolynomial (Fin 1) (chartSub K X.C₂) →+* HahnSeries ℝ κ) →
        chartSub K C₁ →+* HahnSeries ℝ κ}
    (hA : X.LiftEqA X.mono.2 νA TA) (hνA : X.ρA * absVal ((νA : K) : HahnSeries ℝ κ) ≤ 1)
    {C' : Chart k κ} (hC' : IsMonomialChart K C') (hd : C'.Dominates X.C₂) {ν : chartSub K C'}
    {T : Fin nA → (MvPolynomial (Fin 1) (chartSub K C') →+* HahnSeries ℝ κ) →
      chartSub K C₁ →+* HahnSeries ℝ κ}
    (hT : ∀ i, IsActionLift K (ℓA i) C₁ C' ν (T i))
    (hν : X.ρA * absVal ((ν : K) : HahnSeries ℝ κ) ≤ 1) : X.LiftEqA hC' ν T := by
  obtain ⟨hA₁, hA₂⟩ := hA
  refine ⟨hT, fun π hπ i c hc f => ?_⟩
  have hπ₂ := isCentredPt_restrictChartPt X.mono.2.toIsRegularLocalChart
    hC'.toIsRegularLocalChart hd hπ
  rw [← restrictChartPt_restrictChartPt π hd.ring_le (hA₁ i).dom.ring_le, hA₂ _ hπ₂ i c hc f]
  exact apply_extendPt_restrictChartPt_eq h0 h1 hK X.mono.2 hC' hd (hA₁ i) (hT i) hπ
    (fun _ => (mul_le_mul_left hc _).trans hνA)
    (fun _ => (mul_le_mul_left hc _).trans hν) f

/-- **The clauses that name the second chart, on a higher chart.** For a Gauss tuple `a` of radius
`1`, the clauses of the chart tower `X` that name the second chart hold at every monomial chart
`C'` that dominates the second chart of `X`. -/
theorem ChartTower.topClauses_of (X : ChartTower p K a FF P C₁) (ha : IsGaussTuple K a 1)
    {C' : Chart k κ} (hC' : IsMonomialChart K C') (hd : C'.Dominates X.C₂)
    (hle : C₁.ring ≤ C'.ring) : X.TopClauses hC' hle := by
  have hH := chartHenselSubring_mono (fun _ hx => hd.ring_le hx) a
  refine ⟨fun t b f hf => hH (X.g_mem t b f hf), fun t i j d =>
    ⟨productChart_ring_le hd.ring_le a (X.c_chart t i j d).1, hH (X.c_chart t i j d).2⟩,
    fun π hπ => ?_⟩
  have hπ₂ := isCentredPt_restrictChartPt X.mono.2.toIsRegularLocalChart
    hC'.toIsRegularLocalChart hd hπ
  have hex := (hπ.existsUnique_extend_chartHensel hC'.toIsRegularLocalChart ha
    ha.absVal_le_one).exists
  rw [← restrictChartPt_restrictChartPt π hd.ring_le (X.h₂ true).dom.ring_le hle]
  refine ⟨X.lev_six _ hπ₂, fun t b f f' hf' => ?_, fun φ hφ t s s' =>
    X.psi_def _ hπ₂ φ (fun g => ?_) t s s'⟩
  · exact (X.mφ_pull _ hπ₂ t b f ⟨_, flow_mem_chartHenselSubring (FF t) b (X.g_mem t b) f.2⟩
      rfl).trans ((extendToHensel_restrictChartPt hd.ring_le hex _).trans
        (congrArg _ (Subtype.ext hf'.symm)))
  · exact (hφ ⟨g, hH g.2⟩).trans (extendToHensel_restrictChartPt hd.ring_le hex g).symm

end Singularity.Charts.Tower
