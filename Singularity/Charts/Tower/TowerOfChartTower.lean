/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Tower.ChartTowerA
import Singularity.Charts.Tower.TowerData

/-!
# The tower record of a chart tower

A chart tower over `C₁` with extra letters fixes the levels, the level moves, the twist data and
the closeness relation. Its eventual clauses give, on a monomial chart `C₂` far enough up, the
clauses that name the second chart and lifts of the letters that the moves match. Together with
the two upper charts this is a tower record.

## Main definitions

* `Tower.TowerData.ofChartTowerA`: the tower record of a chart tower, a second chart with its
  clauses and lifts, and the upper charts, at a radius at most that of the chart tower.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by
Bhargav Bhatt and János Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See
`NOTICE.md`.
-/

open NNReal

universe u

namespace Singularity.Charts.Tower

open Letter

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {p : ℕ} {K : IntermediateField k (HahnSeries ℝ κ)} {N : ℕ} {a : Fin N → HahnSeries ℝ κ}
  {n : ℕ} {FF : Fin n → Bridge.IsometricFamily K a} {P : PushAxioms p K a FF} {C₁ : Chart k κ}
  {nA : ℕ} {ℓA : Fin nA → HenselianPointAction K 1}

/-- **The tower record of a chart tower.** Let `X` be a chart tower over `C₁` with extra letters,
`C₂` a monomial chart whose ring contains that of `C₁` and at which the clauses of `X` that name
the second chart hold, `T₂` lifts of `P.Θ`, `P.Θi` along `ν₂` and `TA` lifts of the extra letters
along a monomial `νA` with `ρA |νA| ≤ 1` that the moves of `X` match, and `C₃`, `C₄`, `ν₃`, `ν₄`,
`T₃`, `T₄` upper charts with their lifts at a radius `1 < ρ ≤ ρ_X`. These form a tower record with
the letters of `P`. Its levels, moves, twist data and closeness are those of `X`; a clause with
the radius `ρ` holds since it holds at `ρ_X`. -/
noncomputable def TowerData.ofChartTowerA (X : ChartTowerA p K a FF P C₁ ℓA) {C₂ : Chart k κ}
    (hC₂ : IsMonomialChart K C₂) (hle : C₁.ring ≤ C₂.ring)
    (htop : X.toChartTower.TopClauses hC₂ hle) (ν₂ : chartSub K C₂)
    (T₂ : Bool → (MvPolynomial (Fin P.e) (chartSub K C₂) →+* HahnSeries ℝ κ) →
      chartSub K C₁ →+* HahnSeries ℝ κ)
    (hT₂ : X.toChartTower.LiftEqθ hC₂ ν₂ T₂) (νA : chartSub K C₂)
    (hνA : IsMonomial C₂ ((νA : K) : HahnSeries ℝ κ))
    (hνA_le : X.ρA * absVal ((νA : K) : HahnSeries ℝ κ) ≤ 1)
    (TA : Fin nA → (MvPolynomial (Fin 1) (chartSub K C₂) →+* HahnSeries ℝ κ) →
      chartSub K C₁ →+* HahnSeries ℝ κ)
    (hTA : X.LiftEqA hC₂ νA TA) {C₃ C₄ : Chart k κ} (hC₃ : IsMonomialChart K C₃)
    (hC₄ : IsMonomialChart K C₄) (ν₃ : chartSub K C₃) (ν₄ : chartSub K C₄) {ρ : ℝ≥0}
    (hρ : 1 < ρ) (hρX : ρ ≤ X.ρ)
    (hν : ρ * absVal ((ν₂ : K) : HahnSeries ℝ κ) ≤ 1 ∧
      ρ * absVal ((ν₃ : K) : HahnSeries ℝ κ) ≤ 1 ∧ ρ * absVal ((ν₄ : K) : HahnSeries ℝ κ) ≤ 1)
    (hratio : ((ν₂ : K) : HahnSeries ℝ κ) / ((ν₃ : K) : HahnSeries ℝ κ) ∈ C₃.ring ∧
      ((ν₃ : K) : HahnSeries ℝ κ) / ((ν₄ : K) : HahnSeries ℝ κ) ∈ C₄.ring)
    (T₃ : Bool → (MvPolynomial (Fin P.e) (chartSub K C₃) →+* HahnSeries ℝ κ) →
      chartSub K C₂ →+* HahnSeries ℝ κ)
    (h₃ : ∀ b, IsActionLift K (if b then P.Θ else P.Θi) C₂ C₃ ν₃ (T₃ b))
    (T₄ : (MvPolynomial (Fin P.e) (chartSub K C₄) →+* HahnSeries ℝ κ) →
      chartSub K C₃ →+* HahnSeries ℝ κ)
    (h₄ : IsActionLift K P.Θ C₃ C₄ ν₄ T₄) : TowerData p K a FF ℓA where
  e := P.e
  Θ := P.Θ
  Θi := P.Θi
  C₁ := C₁
  C₂ := C₂
  C₃ := C₃
  C₄ := C₄
  mono := ⟨X.mono.1, hC₂, hC₃, hC₄⟩
  ρ := ρ
  one_lt_ρ := hρ
  ρA := X.ρA
  νA := νA
  νA_mono := hνA
  νA_le := hνA_le
  ν₂ := ν₂
  ν₃ := ν₃
  ν₄ := ν₄
  ν_le := hν
  ratio := hratio
  T₂ := T₂
  h₂ := hT₂.choose
  T₃ := T₃
  h₃ := h₃
  T₄ := T₄
  h₄ := h₄
  TA := TA
  hA := hTA.choose
  zero := X.zero
  notNull := X.notNull
  g_mem := htop.1
  θ := X.θ
  θ_lt := X.θ_lt
  Lev := X.Lev
  lev_anti := X.lev_anti
  lev_pt := X.lev_pt
  mΘ := X.mΘ
  mφ := X.mφ
  mA := X.mA
  m_lev m hm π hπ :=
    ⟨fun b s hs => (X.m_lev m hm π hπ).1 b s fun i => (hs i).trans hρX,
      (X.m_lev m hm π hπ).2, fun i c hc => X.mA_lev m hm π hπ i c hc⟩
  coord_eq π hπ j :=
    ⟨fun b s hs => (X.coord_eq π hπ j).1 b s fun i => (hs i).trans hρX,
      fun i c hc => X.mA_coord π hπ j i c hc, (X.coord_eq π hπ j).2⟩
  m_inv π hπ b := ⟨fun s hs => (X.m_inv π hπ b).1 s fun i => (hs i).trans hρX, (X.m_inv π hπ b).2⟩
  lev_six π hπ := (htop.2.2 π hπ).1
  mφ_pull π hπ := (htop.2.2 π hπ).2.1
  mΘ_eq π hπ b s hs := hT₂.choose_spec π hπ b s fun i => (hs i).trans hρX
  mA_eq := hTA.choose_spec
  D := X.D
  c := X.c
  c_adj := X.c_adj
  c_chart := htop.2.1
  c_top := X.c_top
  Psi := X.Psi
  psi_def π hπ := (htop.2.2 π hπ).2.2
  Close := X.Close
  close_def := X.close_def
  close_add π hπ s s' hs hs' :=
    X.close_add π hπ s s' (fun i => (hs i).trans hρX) fun i => (hs' i).trans hρX
  close_k π hπ t s s' hs hs' :=
    X.close_k π hπ t s s' (fun i => (hs i).trans hρX) fun i => (hs' i).trans hρX
  close_A π hπ s i c hs hc := X.close_A π hπ s i c (fun j => (hs j).trans hρX) hc

end Singularity.Charts.Tower
