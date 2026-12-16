/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.DeltaHensel
import Singularity.Charts.Proof.ThetaInterface
import Singularity.Charts.Tower.ActionLift
import Singularity.Charts.Tower.PushAxioms

/-!
# The tower record

The tower over a monomial chart `C₁` of `K` is a list of charts `C₁ ≤ C₂ ≤ C₃ ≤ C₄`, lifts of a
pushed action `Θ`, of its inverse `Θi` and of extra one-parameter letters `ℓA` along monomials
of the upper charts, levels of centred points of the product chart of `C₁` with moves between
them, the twist systems of the isometric families pushed to the product chart of `C₂`, and a
closeness relation on points that the moves respect. This file states the record and the
extension of a point of a product chart to `H(C, a)` that the record reads.

## Main definitions

* `Tower.extendToHensel π`: a local-contraction extension of the point `π` of the product chart
  of `C` and `a` to `H(C, a)`, chosen when one exists.
* `Tower.TowerData p K a FF ℓA`: the tower record.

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

/-- The extension of a point `π` of the product chart of `C` and `a` to `H(C, a)`: a ring hom
`chartHenselSubring C a →+* Ω` that is a local contraction and agrees with `π` on the ring of the
product chart, chosen when one exists. Otherwise (the junk branch) it is the inclusion of
`H(C, a)`; this branch never fires at a centred point, where such an extension exists. -/
def extendToHensel {C : Chart k κ} {N : ℕ} {a : Fin N → HahnSeries ℝ κ} (π : ChartPt C a) :
    chartHenselSubring C a →+* HahnSeries ℝ κ := by
  classical
  exact if h : ∃ π' : chartHenselSubring C a →+* HahnSeries ℝ κ, IsLocalContraction π' ∧
      ∀ f, π' (inclHens C a f) = π f then h.choose else (chartHenselSubring C a).subtype

/-- The tower record over the families `FF` and the extra letters `ℓA`:
* the letters `Θ`, `Θi` with `e` parameters, the monomial charts `C₁`, …, `C₄`, the radii
  `ρ > 1` and `ρA`, and monomials `ν₂`, `ν₃`, `ν₄`, `νA` with `ρ |ν| ≤ 1` and `ρA |νA| ≤ 1`;
* the lifts `T₂ b` (of `Θ` for `b`, of `Θi` otherwise) from `C₁` to `C₂` along `ν₂`, `T₃ b`
  from `C₂` to `C₃` along `ν₃`, `T₄` from `C₃` to `C₄` along `ν₄`, and `TA i` (of `ℓA i`) from
  `C₁` to `C₂` along `νA`;
* the letters at `0` are near the identity, `Θ` moves the inclusion of `K` by no ratio less than
  `1` for some parameter, and the families map the ring of `C₁` into `H(C₂, a)`;
* `θ < logJacInf K C₁ ^ 4`, antitone levels `Lev m` of centred points of the product chart of
  `C₁`, and the level moves `mΘ`, `mφ`, `mA` with their level, coordinate, inverse and
  equality clauses;
* the twist coefficients `c` with top normalization, the pushed twist relation `Psi`, and the
  closeness relation `Close` with its clauses. -/
structure TowerData (p : ℕ) (K : IntermediateField k (HahnSeries ℝ κ)) {N : ℕ}
    (a : Fin N → HahnSeries ℝ κ) {n : ℕ} (FF : Fin n → Bridge.IsometricFamily K a) {nA : ℕ}
    (ℓA : Fin nA → HenselianPointAction K 1) where
  /-- The number of parameters of the letters. -/
  e : ℕ
  /-- The pushed action. -/
  Θ : HenselianPointAction K e
  /-- Its inverse. -/
  Θi : HenselianPointAction K e
  /-- The bottom chart. -/
  C₁ : Chart k κ
  /-- The second chart. -/
  C₂ : Chart k κ
  /-- The third chart. -/
  C₃ : Chart k κ
  /-- The top chart. -/
  C₄ : Chart k κ
  mono : IsMonomialChart K C₁ ∧ IsMonomialChart K C₂ ∧ IsMonomialChart K C₃ ∧
    IsMonomialChart K C₄
  /-- The radius of the letter parameters. -/
  ρ : ℝ≥0
  one_lt_ρ : 1 < ρ
  /-- The radius of the extra letter parameters. -/
  ρA : ℝ≥0
  /-- The monomial of the extra letter lifts. -/
  νA : chartSub K C₂
  νA_mono : IsMonomial C₂ ((νA : K) : HahnSeries ℝ κ)
  νA_le : ρA * absVal ((νA : K) : HahnSeries ℝ κ) ≤ 1
  /-- The monomial of the lifts to `C₂`. -/
  ν₂ : chartSub K C₂
  /-- The monomial of the lifts to `C₃`. -/
  ν₃ : chartSub K C₃
  /-- The monomial of the lift to `C₄`. -/
  ν₄ : chartSub K C₄
  ν_le : ρ * absVal ((ν₂ : K) : HahnSeries ℝ κ) ≤ 1 ∧
    ρ * absVal ((ν₃ : K) : HahnSeries ℝ κ) ≤ 1 ∧ ρ * absVal ((ν₄ : K) : HahnSeries ℝ κ) ≤ 1
  ratio : ((ν₂ : K) : HahnSeries ℝ κ) / ((ν₃ : K) : HahnSeries ℝ κ) ∈ C₃.ring ∧
    ((ν₃ : K) : HahnSeries ℝ κ) / ((ν₄ : K) : HahnSeries ℝ κ) ∈ C₄.ring
  /-- The lifts from `C₁` to `C₂`. -/
  T₂ : Bool → (MvPolynomial (Fin e) (chartSub K C₂) →+* HahnSeries ℝ κ) →
    chartSub K C₁ →+* HahnSeries ℝ κ
  h₂ : ∀ b, IsActionLift K (if b then Θ else Θi) C₁ C₂ ν₂ (T₂ b)
  /-- The lifts from `C₂` to `C₃`. -/
  T₃ : Bool → (MvPolynomial (Fin e) (chartSub K C₃) →+* HahnSeries ℝ κ) →
    chartSub K C₂ →+* HahnSeries ℝ κ
  h₃ : ∀ b, IsActionLift K (if b then Θ else Θi) C₂ C₃ ν₃ (T₃ b)
  /-- The lift from `C₃` to `C₄`. -/
  T₄ : (MvPolynomial (Fin e) (chartSub K C₄) →+* HahnSeries ℝ κ) →
    chartSub K C₃ →+* HahnSeries ℝ κ
  h₄ : IsActionLift K Θ C₃ C₄ ν₄ T₄
  /-- The lifts of the extra letters from `C₁` to `C₂`. -/
  TA : Fin nA → (MvPolynomial (Fin 1) (chartSub K C₂) →+* HahnSeries ℝ κ) →
    chartSub K C₁ →+* HahnSeries ℝ κ
  hA : ∀ i, IsActionLift K (ℓA i) C₁ C₂ νA (TA i)
  zero : ∀ P : K →ₐ[k] HahnSeries ℝ κ, IsPt P →
    Charts.IsNear K (P : K →+* HahnSeries ℝ κ) (Θ.act P 0) ∧
      Charts.IsNear K (P : K →+* HahnSeries ℝ κ) (Θi.act P 0)
  notNull : ∃ s : Fin e → HahnSeries ℝ κ, (∀ i, absVal (s i) ≤ 1) ∧
    ∀ ϑ : ℝ≥0, ϑ < 1 →
      ¬ PointNear K ϑ (K.val : K →+* HahnSeries ℝ κ) (Θ.act K.val s : K →+* HahnSeries ℝ κ)
  g_mem : ∀ t b, ∀ f ∈ C₁.ring, (FF t).flow b f ∈ chartHensel C₂ a
  /-- The closeness ratio. -/
  θ : ℝ≥0
  θ_lt : θ < Bridge.logJacInf K C₁ ^ 4
  /-- The levels. -/
  Lev : ℕ → Set (ChartPt C₁ a)
  lev_anti : Antitone Lev
  lev_pt : ∀ m, ∀ π ∈ Lev m, IsCentredPt (ptTuple mono.1.toIsRegularLocalChart a) π
  /-- The level moves of the letters, in the direction `b` and with parameter `s`. -/
  mΘ : Bool → (Fin e → HahnSeries ℝ κ) → ChartPt C₁ a → ChartPt C₁ a
  /-- The level moves of the families, in the direction `b`, keeping `a`. -/
  mφ : Fin n → Bool → ChartPt C₁ a → ChartPt C₁ a
  /-- The level moves of the extra letters. -/
  mA : Fin nA → HahnSeries ℝ κ → ChartPt C₁ a → ChartPt C₁ a
  m_lev : ∀ m, m < 6 → ∀ π ∈ Lev (m + 1),
    (∀ b s, (∀ i, absVal (s i) ≤ ρ) → mΘ b s π ∈ Lev m) ∧ (∀ t b, mφ t b π ∈ Lev m) ∧
      ∀ i s, absVal s ≤ ρA → mA i s π ∈ Lev m
  coord_eq : ∀ π ∈ Lev 1, ∀ j : Fin N,
    (∀ b s, (∀ i, absVal (s i) ≤ ρ) → mΘ b s π (aPt C₁ a j) = π (aPt C₁ a j)) ∧
      (∀ i s, absVal s ≤ ρA → mA i s π (aPt C₁ a j) = π (aPt C₁ a j)) ∧
      ∀ t b, mφ t b π (aPt C₁ a j) = π (aPt C₁ a j)
  m_inv : ∀ π ∈ Lev 2, ∀ b,
    (∀ s, (∀ i, absVal (s i) ≤ ρ) → mΘ (!b) s (mΘ b s π) = π) ∧ ∀ t, mφ t (!b) (mφ t b π) = π
  lev_six : ∀ π : ChartPt C₂ a, IsCentredPt (ptTuple mono.2.1.toIsRegularLocalChart a) π →
    restrictChartPt π (h₂ true).dom.ring_le ∈ Lev 6
  mφ_pull : ∀ π : ChartPt C₂ a, IsCentredPt (ptTuple mono.2.1.toIsRegularLocalChart a) π →
    ∀ t b (f : (Monomialization.productChart C₁ a).ring) (f' : chartHenselSubring C₂ a),
      (f' : HahnSeries ℝ κ) = (FF t).flow b f →
        mφ t b (restrictChartPt π (h₂ true).dom.ring_le) f = extendToHensel π f'
  mΘ_eq : ∀ π : ChartPt C₂ a, IsCentredPt (ptTuple mono.2.1.toIsRegularLocalChart a) π →
    ∀ b s, (∀ i, absVal (s i) ≤ ρ) → ∀ f : chartSub K C₁,
      mΘ b s (restrictChartPt π (h₂ b).dom.ring_le) (chartPtIncl K C₁ a f) =
        T₂ b (extendPt ((π : _ →+* HahnSeries ℝ κ).comp (chartPtIncl K C₂ a))
          fun i => π (chartPtIncl K C₂ a ν₂) * s i) f
  mA_eq : ∀ π : ChartPt C₂ a, IsCentredPt (ptTuple mono.2.1.toIsRegularLocalChart a) π →
    ∀ i c, absVal c ≤ ρA → ∀ f : chartSub K C₁,
      mA i c (restrictChartPt π (hA i).dom.ring_le) (chartPtIncl K C₁ a f) =
        TA i (extendPt ((π : _ →+* HahnSeries ℝ κ).comp (chartPtIncl K C₂ a))
          fun _ => π (chartPtIncl K C₂ a νA) * c) f
  /-- The top `p`-degree of the twist systems. -/
  D : ℕ
  /-- The twist coefficients: `c t i j d` multiplies `X_j ^ (p ^ d)` in the `i`-th twist
  polynomial of the family `t`. -/
  c : Fin n → Fin e → Fin e ⊕ Fin e → Fin (D + 1) → HahnSeries ℝ κ
  c_adj : ∀ t i j d, c t i j d ∈ adjoinTuple K a ∧ absVal (c t i j d) ≤ 1
  c_chart : ∀ t i j d, c t i j d ∈ (Monomialization.productChart C₂ a).ring ∧
    (FF t).flow false (c t i j d) ∈ chartHensel C₂ a
  c_top : ∀ t, (∀ i j, c t i (Sum.inr j) (Fin.last D) = if i = j then 1 else 0) ∧
    absVal (Matrix.det (Matrix.of fun i j => c t i (Sum.inl j) (Fin.last D))) = 1
  /-- The pushed twist relation of the family `t` at a point of the product chart of `C₁`. -/
  Psi : Fin n → ChartPt C₁ a → (Fin e → HahnSeries ℝ κ) → (Fin e → HahnSeries ℝ κ) → Prop
  psi_def : ∀ π : ChartPt C₂ a, IsCentredPt (ptTuple mono.2.1.toIsRegularLocalChart a) π →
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
  close_A : ∀ π ∈ Lev 3, ∀ s i c, (∀ j, absVal (s j) ≤ ρ) → absVal c ≤ ρA →
    Close (mΘ true s (mA i c π)) (mA i c (mΘ true s π))

end

end Tower

end Singularity.Charts
