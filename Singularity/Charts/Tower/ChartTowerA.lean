/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Tower.ChartTower

/-!
# The chart tower with extra letters

The chart tower over a monomial chart `C₁` fixes a second chart `C₂`. The tower record also needs
the lifts of extra one-parameter letters `ℓA`, and it picks its second chart later, above the one
of the chart tower. This file adds the moves of the extra letters to the chart tower, and states
the clauses that name the second chart for every monomial chart far enough up.

## Main definitions

* `Tower.ChartTowerA p K a FF P C₁ ℓA`: the chart tower over `C₁` with the radius `ρA` and the
  level moves `mA` of the extra letters `ℓA`.
* `Tower.ChartTower.TopClauses`: the clauses of the chart tower that name the second chart, at a
  monomial chart `C'` whose ring contains the ring of `C₁`.
* `Tower.ChartTower.LiftEqθ`, `Tower.ChartTowerA.LiftEqA`: the lifts of the pushed letters and
  of the extra letters to `C'`, with the moves on levels equal to the lifts.
* `Tower.ChartTowerA.EqEventually`: these clauses hold far enough up over the second chart.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

universe u

namespace Singularity.Charts

namespace Tower

open Letter

noncomputable section

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {p : ℕ} {K : IntermediateField k (HahnSeries ℝ κ)} {N : ℕ} {a : Fin N → HahnSeries ℝ κ}
  {n : ℕ} {FF : Fin n → Bridge.IsometricFamily K a} {P : PushAxioms p K a FF} {C₁ : Chart k κ}

/-- The chart tower over `C₁` with the extra letters `ℓA`: a radius `ρA > 1` and the level moves
`mA i c` of the letter `ℓA i` at the parameter `c`, which map level `m + 1` into level `m` and
keep the values at `a` for `|c| ≤ ρA`, and commute with the moves of `P.Θ` up to closeness. -/
structure ChartTowerA (p : ℕ) (K : IntermediateField k (HahnSeries ℝ κ)) {N : ℕ}
    (a : Fin N → HahnSeries ℝ κ) {n : ℕ} (FF : Fin n → Bridge.IsometricFamily K a)
    (P : PushAxioms p K a FF) (C₁ : Chart k κ) {nA : ℕ}
    (ℓA : Fin nA → HenselianPointAction K 1) extends ChartTower p K a FF P C₁ where
  /-- The radius of the parameters of the extra letters. -/
  ρA : ℝ≥0
  one_lt_ρA : 1 < ρA
  /-- The level moves of the extra letters, with parameter `c`. -/
  mA : Fin nA → HahnSeries ℝ κ → ChartPt C₁ a → ChartPt C₁ a
  mA_lev : ∀ m, m < 6 → ∀ π ∈ Lev (m + 1), ∀ i c, absVal c ≤ ρA → mA i c π ∈ Lev m
  mA_coord : ∀ π ∈ Lev 1, ∀ j : Fin N, ∀ i c, absVal c ≤ ρA →
    mA i c π (aPt C₁ a j) = π (aPt C₁ a j)
  close_A : ∀ π ∈ Lev 3, ∀ s i c, (∀ j, absVal (s j) ≤ ρ) → absVal c ≤ ρA →
    Close (mΘ true s (mA i c π)) (mA i c (mΘ true s π))

namespace ChartTower

variable (X : ChartTower p K a FF P C₁) {C' : Chart k κ} (hC' : IsMonomialChart K C')

/-- The clauses of the chart tower `X` that name the second chart, at a monomial chart `C'` whose
ring contains the ring of `C₁`: the families map the ring of `C₁` into `H(C', a)`, the twist
coefficients lie in the product chart of `C'` and their pullbacks in `H(C', a)`, restrictions of
centred points of `C'` lie on level `6`, the family moves at them are pullbacks, and the twist
relations at them give the pushed twist relation. -/
def TopClauses (hle : C₁.ring ≤ C'.ring) : Prop :=
  (∀ t b, ∀ f ∈ C₁.ring, (FF t).flow b f ∈ chartHensel C' a) ∧
  (∀ t i j d, X.c t i j d ∈ (Monomialization.productChart C' a).ring ∧
    (FF t).flow false (X.c t i j d) ∈ chartHensel C' a) ∧
  ∀ π : ChartPt C' a, IsCentredPt (ptTuple hC'.toIsRegularLocalChart a) π →
    restrictChartPt π hle ∈ X.Lev 6 ∧
    (∀ t b (f : (Monomialization.productChart C₁ a).ring) (f' : chartHenselSubring C' a),
      (f' : HahnSeries ℝ κ) = (FF t).flow b f →
        X.mφ t b (restrictChartPt π hle) f = extendToHensel π f') ∧
    ∀ φ : HahnSeries ℝ κ → HahnSeries ℝ κ, (∀ f : chartHenselSubring C' a,
      φ f = extendToHensel π f) → ∀ t s s',
      ((∀ i, MvPolynomial.eval (Sum.elim s s')
          (twistPoly p (fun i j d => φ (X.c t i j d)) i) = 0) →
        X.Psi t (restrictChartPt π hle) s s') ∧
      ((∀ i, MvPolynomial.eval (Sum.elim s s')
          (twistPoly p (fun i j d => φ ((FF t).flow false (X.c t i j d))) i) = 0) →
        X.Psi t (X.mφ t false (restrictChartPt π hle)) s s')

/-- The maps `T₂ b` lift `P.Θ` (for `b`) and `P.Θi` (otherwise) from `C₁` to `C'` along `ν`, and
at the restriction of a centred point `π` of `C'` the move of the letter with parameter
`|s| ≤ ρ` is `T₂ b` at `(π, π ν · s)`. -/
def LiftEqθ (ν : chartSub K C')
    (T₂ : Bool → (MvPolynomial (Fin P.e) (chartSub K C') →+* HahnSeries ℝ κ) →
      chartSub K C₁ →+* HahnSeries ℝ κ) : Prop :=
  ∃ h : ∀ b, IsActionLift K (if b then P.Θ else P.Θi) C₁ C' ν (T₂ b),
    ∀ π : ChartPt C' a, IsCentredPt (ptTuple hC'.toIsRegularLocalChart a) π →
      ∀ b s, (∀ i, absVal (s i) ≤ X.ρ) → ∀ f : chartSub K C₁,
        X.mΘ b s (restrictChartPt π (h b).dom.ring_le) (chartPtIncl K C₁ a f) =
          T₂ b (extendPt ((π : _ →+* HahnSeries ℝ κ).comp (chartPtIncl K C' a))
            fun i => π (chartPtIncl K C' a ν) * s i) f

end ChartTower

namespace ChartTowerA

variable {nA : ℕ} {ℓA : Fin nA → HenselianPointAction K 1} (X : ChartTowerA p K a FF P C₁ ℓA)
  {C' : Chart k κ} (hC' : IsMonomialChart K C')

/-- The maps `TA i` lift the extra letters `ℓA i` from `C₁` to `C'` along `ν`, and at the
restriction of a centred point `π` of `C'` the move of `ℓA i` with parameter `|c| ≤ ρA` is
`TA i` at `(π, π ν · c)`. -/
def LiftEqA (ν : chartSub K C')
    (TA : Fin nA → (MvPolynomial (Fin 1) (chartSub K C') →+* HahnSeries ℝ κ) →
      chartSub K C₁ →+* HahnSeries ℝ κ) : Prop :=
  ∃ h : ∀ i, IsActionLift K (ℓA i) C₁ C' ν (TA i),
    ∀ π : ChartPt C' a, IsCentredPt (ptTuple hC'.toIsRegularLocalChart a) π →
      ∀ i c, absVal c ≤ X.ρA → ∀ f : chartSub K C₁,
        X.mA i c (restrictChartPt π (h i).dom.ring_le) (chartPtIncl K C₁ a f) =
          TA i (extendPt ((π : _ →+* HahnSeries ℝ κ).comp (chartPtIncl K C' a))
            fun _ => π (chartPtIncl K C' a ν) * c) f

/-- The eventual clauses of the chart tower `X` with extra letters, over its second chart `C₂`:
* there is a threshold `ϱ₂ < 1` with `ϱ₂ ρ < 1` such that every `ν₂ ∈ K` with
  `ϱ₂ < |ν₂| < 1` and `ρ |ν₂| ≤ 1` gives, on every monomial chart far enough up in which it is
  adapted, lifts of `P.Θ`, `P.Θi` along `ν₂` that the moves match;
* the same for the extra letters, with a threshold `ϱA`, `ϱA ρA < 1`, and the radius `ρA`;
* the clauses that name the second chart hold far enough up. -/
def EqEventually : Prop :=
  (∃ ϱ₂ : ℝ≥0, ϱ₂ < 1 ∧ ϱ₂ * X.ρ < 1 ∧ ∀ ν₂ : K, ϱ₂ < absVal (ν₂ : HahnSeries ℝ κ) →
    absVal (ν₂ : HahnSeries ℝ κ) < 1 → X.ρ * absVal (ν₂ : HahnSeries ℝ κ) ≤ 1 →
      EventuallyDom K X.C₂ fun C' => ∀ hC' : IsMonomialChart K C',
        IsAdapted C' (ν₂ : HahnSeries ℝ κ) →
          ∃ (hν : ν₂ ∈ chartSub K C') (T₂ : Bool →
            (MvPolynomial (Fin P.e) (chartSub K C') →+* HahnSeries ℝ κ) →
              chartSub K C₁ →+* HahnSeries ℝ κ),
            X.toChartTower.LiftEqθ hC' ⟨ν₂, hν⟩ T₂) ∧
  (∃ ϱA : ℝ≥0, ϱA < 1 ∧ ϱA * X.ρA < 1 ∧ ∀ νA : K, ϱA < absVal (νA : HahnSeries ℝ κ) →
    absVal (νA : HahnSeries ℝ κ) < 1 → X.ρA * absVal (νA : HahnSeries ℝ κ) ≤ 1 →
      EventuallyDom K X.C₂ fun C' => ∀ hC' : IsMonomialChart K C',
        IsAdapted C' (νA : HahnSeries ℝ κ) →
          ∃ (hν : νA ∈ chartSub K C') (TA : Fin nA →
            (MvPolynomial (Fin 1) (chartSub K C') →+* HahnSeries ℝ κ) →
              chartSub K C₁ →+* HahnSeries ℝ κ),
            X.LiftEqA hC' ⟨νA, hν⟩ TA) ∧
  EventuallyDom K X.C₂ fun C' => ∀ (hC' : IsMonomialChart K C') (hle : C₁.ring ≤ C'.ring),
    X.toChartTower.TopClauses hC' hle

end ChartTowerA

end

end Tower

end Singularity.Charts
