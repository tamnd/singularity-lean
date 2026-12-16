/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Tower.TowerData

/-!
# The chart tower over a chart

Before the charts `C₃`, `C₄` and the extra letters of the tower record are chosen, the tower over
a monomial chart `C₁` consists of a second monomial chart `C₂`, the lifts of the letters of the
pushed-action data from `C₁` to `C₂`, the levels of centred points of the product chart of `C₁`
with the moves of the letters and of the families, the twist coefficients, and the closeness
relation. Its fields carry the names and types of the matching fields of `Tower.TowerData`, with
the letters, their number of parameters and their inverse read from the pushed-action data.

## Main definitions

* `Tower.ChartTower p K a FF P C₁`: the chart tower over `C₁` for the pushed-action data `P`.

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

/-- The chart tower over the chart `C₁` for the pushed-action data `P` of the families `FF`:
* a chart `C₂`, with `C₁` and `C₂` monomial, a radius `ρ > 1`, and a monomial `ν₂` of `C₂` with
  `ρ |ν₂| ≤ 1`;
* the lifts `T₂ b` from `C₁` to `C₂` along `ν₂`, of `P.Θ` for `b` and of `P.Θi` otherwise;
* the letters at `0` are near the identity, `P.Θ` moves the inclusion of `K` by no ratio less
  than `1` for some parameter, and the families map the ring of `C₁` into `H(C₂, a)`;
* `θ < logJacInf K C₁ ^ 4`, antitone levels `Lev m` of centred points of the product chart of
  `C₁`, and the level moves `mΘ`, `mφ` with their level, coordinate, inverse and equality
  clauses;
* the twist coefficients `c` with top normalization, the pushed twist relation `Psi`, and the
  closeness relation `Close` with its clauses. -/
structure ChartTower (p : ℕ) (K : IntermediateField k (HahnSeries ℝ κ)) {N : ℕ}
    (a : Fin N → HahnSeries ℝ κ) {n : ℕ} (FF : Fin n → Bridge.IsometricFamily K a)
    (P : PushAxioms p K a FF) (C₁ : Chart k κ) where
  /-- The second chart. -/
  C₂ : Chart k κ
  mono : IsMonomialChart K C₁ ∧ IsMonomialChart K C₂
  /-- The radius of the letter parameters. -/
  ρ : ℝ≥0
  one_lt_ρ : 1 < ρ
  /-- The monomial of the lifts to `C₂`. -/
  ν₂ : chartSub K C₂
  ν_le : ρ * absVal ((ν₂ : K) : HahnSeries ℝ κ) ≤ 1
  /-- The lifts from `C₁` to `C₂`. -/
  T₂ : Bool → (MvPolynomial (Fin P.e) (chartSub K C₂) →+* HahnSeries ℝ κ) →
    chartSub K C₁ →+* HahnSeries ℝ κ
  h₂ : ∀ b, IsActionLift K (if b then P.Θ else P.Θi) C₁ C₂ ν₂ (T₂ b)
  zero : ∀ Q : K →ₐ[k] HahnSeries ℝ κ, IsPt Q →
    Charts.IsNear K (Q : K →+* HahnSeries ℝ κ) (P.Θ.act Q 0) ∧
      Charts.IsNear K (Q : K →+* HahnSeries ℝ κ) (P.Θi.act Q 0)
  notNull : ∃ s : Fin P.e → HahnSeries ℝ κ, (∀ i, absVal (s i) ≤ 1) ∧
    ∀ ϑ : ℝ≥0, ϑ < 1 →
      ¬ PointNear K ϑ (K.val : K →+* HahnSeries ℝ κ) (P.Θ.act K.val s : K →+* HahnSeries ℝ κ)
  g_mem : ∀ t b, ∀ f ∈ C₁.ring, (FF t).flow b f ∈ chartHensel C₂ a
  /-- The closeness ratio. -/
  θ : ℝ≥0
  θ_lt : θ < Bridge.logJacInf K C₁ ^ 4
  /-- The levels. -/
  Lev : ℕ → Set (ChartPt C₁ a)
  lev_anti : Antitone Lev
  lev_pt : ∀ m, ∀ π ∈ Lev m, IsCentredPt (ptTuple mono.1.toIsRegularLocalChart a) π
  /-- The level moves of the letters, in the direction `b` and with parameter `s`. -/
  mΘ : Bool → (Fin P.e → HahnSeries ℝ κ) → ChartPt C₁ a → ChartPt C₁ a
  /-- The level moves of the families, in the direction `b`, keeping `a`. -/
  mφ : Fin n → Bool → ChartPt C₁ a → ChartPt C₁ a
  m_lev : ∀ m, m < 6 → ∀ π ∈ Lev (m + 1),
    (∀ b s, (∀ i, absVal (s i) ≤ ρ) → mΘ b s π ∈ Lev m) ∧ ∀ t b, mφ t b π ∈ Lev m
  coord_eq : ∀ π ∈ Lev 1, ∀ j : Fin N,
    (∀ b s, (∀ i, absVal (s i) ≤ ρ) → mΘ b s π (aPt C₁ a j) = π (aPt C₁ a j)) ∧
      ∀ t b, mφ t b π (aPt C₁ a j) = π (aPt C₁ a j)
  m_inv : ∀ π ∈ Lev 2, ∀ b,
    (∀ s, (∀ i, absVal (s i) ≤ ρ) → mΘ (!b) s (mΘ b s π) = π) ∧ ∀ t, mφ t (!b) (mφ t b π) = π
  lev_six : ∀ π : ChartPt C₂ a, IsCentredPt (ptTuple mono.2.toIsRegularLocalChart a) π →
    restrictChartPt π (h₂ true).dom.ring_le ∈ Lev 6
  mφ_pull : ∀ π : ChartPt C₂ a, IsCentredPt (ptTuple mono.2.toIsRegularLocalChart a) π →
    ∀ t b (f : (Monomialization.productChart C₁ a).ring) (f' : chartHenselSubring C₂ a),
      (f' : HahnSeries ℝ κ) = (FF t).flow b f →
        mφ t b (restrictChartPt π (h₂ true).dom.ring_le) f = extendToHensel π f'
  mΘ_eq : ∀ π : ChartPt C₂ a, IsCentredPt (ptTuple mono.2.toIsRegularLocalChart a) π →
    ∀ b s, (∀ i, absVal (s i) ≤ ρ) → ∀ f : chartSub K C₁,
      mΘ b s (restrictChartPt π (h₂ b).dom.ring_le) (chartPtIncl K C₁ a f) =
        T₂ b (extendPt ((π : _ →+* HahnSeries ℝ κ).comp (chartPtIncl K C₂ a))
          fun i => π (chartPtIncl K C₂ a ν₂) * s i) f
  /-- The top `p`-degree of the twist systems. -/
  D : ℕ
  /-- The twist coefficients: `c t i j d` multiplies `X_j ^ (p ^ d)` in the `i`-th twist
  polynomial of the family `t`. -/
  c : Fin n → Fin P.e → Fin P.e ⊕ Fin P.e → Fin (D + 1) → HahnSeries ℝ κ
  c_adj : ∀ t i j d, c t i j d ∈ adjoinTuple K a ∧ absVal (c t i j d) ≤ 1
  c_chart : ∀ t i j d, c t i j d ∈ (Monomialization.productChart C₂ a).ring ∧
    (FF t).flow false (c t i j d) ∈ chartHensel C₂ a
  c_top : ∀ t, (∀ i j, c t i (Sum.inr j) (Fin.last D) = if i = j then 1 else 0) ∧
    absVal (Matrix.det (Matrix.of fun i j => c t i (Sum.inl j) (Fin.last D))) = 1
  /-- The pushed twist relation of the family `t` at a point of the product chart of `C₁`. -/
  Psi : Fin n → ChartPt C₁ a → (Fin P.e → HahnSeries ℝ κ) → (Fin P.e → HahnSeries ℝ κ) → Prop
  psi_def : ∀ π : ChartPt C₂ a, IsCentredPt (ptTuple mono.2.toIsRegularLocalChart a) π →
    ∀ φ : HahnSeries ℝ κ → HahnSeries ℝ κ, (∀ f : chartHenselSubring C₂ a,
      φ f = extendToHensel π f) → ∀ t s s',
      ((∀ i, MvPolynomial.eval (Sum.elim s s') (twistPoly p (fun i j d => φ (c t i j d)) i) = 0) →
        Psi t (restrictChartPt π (h₂ true).dom.ring_le) s s') ∧
      ((∀ i, MvPolynomial.eval (Sum.elim s s')
          (twistPoly p (fun i j d => φ ((FF t).flow false (c t i j d))) i) = 0) →
        Psi t (mφ t false (restrictChartPt π (h₂ true).dom.ring_le)) s s')
  /-- The closeness relation on points of the product chart of `C₁`. -/
  Close : ChartPt C₁ a → ChartPt C₁ a → Prop
  close_def : ∀ π π', Close π π' ↔ (∀ f, absVal (π f - π' f) < 1) ∧
    (∀ l, absVal (π (coordPt mono.1.toIsRegularLocalChart a l) -
        π' (coordPt mono.1.toIsRegularLocalChart a l)) ≤ θ * absVal (C₁.normalizer l)) ∧
    ∀ j, π (aPt C₁ a j) = π' (aPt C₁ a j)
  close_add : ∀ π ∈ Lev 3, ∀ s s', (∀ i, absVal (s i) ≤ ρ) → (∀ i, absVal (s' i) ≤ ρ) →
    Close (mΘ true s' (mΘ true s π)) (mΘ true (s + s') π)
  close_k : ∀ π ∈ Lev 5, ∀ t s s', (∀ i, absVal (s i) ≤ ρ) → (∀ i, absVal (s' i) ≤ ρ) →
    Psi t π s s' → Close π (mΘ false s' (mφ t false (mΘ true s (mφ t true π))))

end

end Tower

end Singularity.Charts
