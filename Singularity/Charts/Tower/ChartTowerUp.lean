/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Tower.ChartTowerA
import Singularity.Charts.Tower.OverChartBase
import Singularity.Charts.Proof.HenselFunFinite
import Singularity.Charts.Tower.MonicRelation

/-!
# Lifts read on a higher chart, and the chart tower at a smaller radius

Item B4.7 of block B4 of route R1 of Statement C (#1435) compares the lifts of a chart tower to
its second chart `C₂` with lifts to the monomial charts `C'` above `C₂`. A lift `T` to `C₂` is read
on `C'` by restricting the points of the polynomial ring over `chartSub K C'` along the inclusion
of the coefficients, and it stays a lift. The radius of a chart tower may also be lowered, since
every clause that mentions it is antitone in it.

## Main definitions and results

* `Tower.EventuallyDom.over`: a property far enough up over a chart holds far enough up over any
  monomial chart, when monomial charts have common dominating charts.
* `Tower.liftUp h T`: the map `T` on points over `chartSub K C₂`, read on points over
  `chartSub K C'`.
* `Tower.IsActionLift.liftUp`: a lift from `C` to `C₂` along `ν` read on a monomial chart `C'` that
  dominates `C₂` is a lift from `C` to `C'` along `ν`.
* `Tower.liftUp_extendPt`: at the point of a point `π` of the product chart of `C'`, the map read on
  `C'` is `T` at the point of the restriction of `π`.
* `Tower.ChartTower.shrink`, `Tower.ChartTowerA.shrink`: the chart tower with its radius lowered to
  `ρ' ∈ (1, ρ]`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

universe u

namespace Singularity.Charts.Tower

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- A property far enough up over `C` holds far enough up over every monomial chart `C₂` of `L`,
when any two monomial charts of `L` have a common dominating monomial chart. -/
theorem EventuallyDom.over {L : IntermediateField k (HahnSeries ℝ κ)} {C C₂ : Chart k κ}
    {P : Chart k κ → Prop}
    (hdir : ∀ C₁ C₂ : Chart k κ, IsMonomialChart L C₁ → IsMonomialChart L C₂ →
      ∃ C', IsMonomialChart L C' ∧ C'.Dominates C₁ ∧ C'.Dominates C₂)
    (h : EventuallyDom L C P) (hC₂ : IsMonomialChart L C₂) : EventuallyDom L C₂ P := by
  obtain ⟨C₀, h₀, -, hP⟩ := h
  obtain ⟨C', hC', hd₀, hd₂⟩ := hdir C₀ C₂ h₀ hC₂
  exact ⟨C', hC', hd₂, fun C'' hC'' hd => hP C'' hC'' (hd.trans_of_isMonomialChart hC'' hd₀)⟩

/-- The restriction of a point of the product chart in two steps is the restriction in one step.
The inclusion `h'` is a free argument, to be read off the goal when rewriting: the form with
`h.trans h₂`, proved by `rfl`, timed out in the kernel, and so does a proof by `simp`. -/
theorem restrictChartPt_restrictChartPt {C C₂ C' : Chart k κ} {N : ℕ}
    {a : Fin N → HahnSeries ℝ κ} (π : ChartPt C' a) (h₂ : C₂.ring ≤ C'.ring)
    (h : C.ring ≤ C₂.ring) (h' : C.ring ≤ C'.ring) :
    restrictChartPt (restrictChartPt π h₂) h = restrictChartPt π h' :=
  AlgHom.ext fun f => (restrictChartPt_apply _ h f).trans
    ((restrictChartPt_apply π h₂ _).trans (restrictChartPt_apply π h' f).symm)

section LiftUp

variable {K : IntermediateField k (HahnSeries ℝ κ)} {e : ℕ} {C C₂ C' : Chart k κ}

/-- An admissible point over `chartSub K C'`, restricted along the inclusion of the coefficients, is
an admissible point over `chartSub K C₂`. -/
theorem isAdmissiblePoint_comp_map (h : C₂.ring ≤ C'.ring)
    {π : MvPolynomial (Fin e) (chartSub K C') →+* HahnSeries ℝ κ}
    (hπ : IsAdmissiblePoint (HenselFun.ballCIdeal (chartSub K C') e) π) :
    IsAdmissiblePoint (HenselFun.ballCIdeal (chartSub K C₂) e)
      (π.comp (MvPolynomial.map (chartSubIncl K h))) :=
  ⟨fun _ => hπ.1 _, fun _ hb => hπ.2 _ (HenselFun.ballCIdeal_le_comap_map (R := chartSub K C₂)
    (R' := chartSub K C') (e := e) (fun _ hf => mem_chartSub.mpr (h (mem_chartSub.mp hf))) hb)⟩

/-- The map `T` on the points of the polynomial ring over `chartSub K C₂`, read on the points of the
polynomial ring over `chartSub K C'` for a chart `C'` whose ring contains the ring of `C₂`: a point
is first restricted along the inclusion of the coefficients. -/
noncomputable def liftUp (h : C₂.ring ≤ C'.ring)
    (T : (MvPolynomial (Fin e) (chartSub K C₂) →+* HahnSeries ℝ κ) →
      chartSub K C →+* HahnSeries ℝ κ)
    (π : MvPolynomial (Fin e) (chartSub K C') →+* HahnSeries ℝ κ) :
    chartSub K C →+* HahnSeries ℝ κ :=
  T (π.comp (MvPolynomial.map (chartSubIncl K h)))

theorem liftUp_apply (h : C₂.ring ≤ C'.ring)
    (T : (MvPolynomial (Fin e) (chartSub K C₂) →+* HahnSeries ℝ κ) →
      chartSub K C →+* HahnSeries ℝ κ)
    (π : MvPolynomial (Fin e) (chartSub K C') →+* HahnSeries ℝ κ) :
    liftUp h T π = T (π.comp (MvPolynomial.map (chartSubIncl K h))) :=
  rfl

/-- **A lift read on a higher chart.** A lift `T` of `ℓ` from `C` to the monomial chart `C₂` along
`ν`, read on a monomial chart `C'` that dominates `C₂`, is a lift of `ℓ` from `C` to `C'` along
`ν`. -/
theorem IsActionLift.liftUp {ℓ : Letter.HenselianPointAction K e} {ν : chartSub K C₂}
    {T : (MvPolynomial (Fin e) (chartSub K C₂) →+* HahnSeries ℝ κ) →
      chartSub K C →+* HahnSeries ℝ κ}
    (hT : IsActionLift K ℓ C C₂ ν T) (hC₂ : IsMonomialChart K C₂) (hC' : IsMonomialChart K C')
    (hd : C'.Dominates C₂) :
    IsActionLift K ℓ C C' (chartSubIncl K hd.ring_le ν) (Tower.liftUp hd.ring_le T) where
  dom := hd.trans_of_isMonomialChart hC' hT.dom
  mono := hd.isMonomial hC₂.toIsRegularLocalChart hC'.toIsRegularLocalChart hT.mono
  hens f := by
    have := HenselFun.IsHenselFun.comp_ringHom (MvPolynomial.map (chartSubIncl K hd.ring_le))
      (HenselFun.ballCIdeal_le_comap_map (R := chartSub K C₂) (R' := chartSub K C') (e := e)
        fun _ hf => mem_chartSub.mpr (hd.ring_le (mem_chartSub.mp hf))) (hT.hens f)
    rw [MvPolynomial.map_C] at this
    exact this
  const c π hπ := by
    rw [liftUp_apply, hT.const c _ (isAdmissiblePoint_comp_map hd.ring_le hπ),
      RingHom.comp_apply, MvPolynomial.map_C, chartSubIncl_chartSubOfK]
  unit m hm := by
    obtain ⟨y, hy, hTy⟩ := hT.unit m hm
    refine ⟨fun π => y (π.comp (MvPolynomial.map (chartSubIncl K hd.ring_le))), ?_,
      fun π hπ => ?_⟩
    · have := HenselFun.IsHenselFun.comp_ringHom (MvPolynomial.map (chartSubIncl K hd.ring_le))
        (HenselFun.ballCIdeal_le_comap_map (R := chartSub K C₂) (R' := chartSub K C') (e := e)
          fun _ hf => mem_chartSub.mpr (hd.ring_le (mem_chartSub.mp hf))) hy
      rw [map_one] at this
      exact this
    · rw [liftUp_apply, hTy _ (isAdmissiblePoint_comp_map hd.ring_le hπ), RingHom.comp_apply,
        MvPolynomial.map_C]
      rfl
  act P s hP hs f := by
    rw [liftUp_apply]
    exact (congrArg (fun π => T π f) (HenselFun.evalPt_comp_map (chartSubIncl K hd.ring_le)
      (restrictPt P C') fun i => P (ν : K) * s i)).trans (hT.act P s hP hs f)

/-- At the point over `chartSub K C'` of a point `π` of the product chart of `C'`, the map read on
`C'` is `T` at the point over `chartSub K C₂` of the restriction of `π`. -/
theorem liftUp_extendPt {N : ℕ} {a : Fin N → HahnSeries ℝ κ} (h : C₂.ring ≤ C'.ring)
    (T : (MvPolynomial (Fin e) (chartSub K C₂) →+* HahnSeries ℝ κ) →
      chartSub K C →+* HahnSeries ℝ κ)
    (π : ChartPt C' a) (s : Fin e → HahnSeries ℝ κ) :
    liftUp h T (extendPt ((π : _ →+* HahnSeries ℝ κ).comp (chartPtIncl K C' a)) s) =
      T (extendPt ((restrictChartPt π h : _ →+* HahnSeries ℝ κ).comp (chartPtIncl K C₂ a)) s) := by
  rw [liftUp_apply]
  refine congrArg T (RingHom.ext fun q => ?_)
  rw [RingHom.comp_apply]
  exact MvPolynomial.eval₂Hom_map_hom _ _ _ q

end LiftUp

noncomputable section Shrink

variable {p : ℕ} {K : IntermediateField k (HahnSeries ℝ κ)} {N : ℕ}
  {a : Fin N → HahnSeries ℝ κ} {n : ℕ} {FF : Fin n → Bridge.IsometricFamily K a}
  {P : PushAxioms p K a FF} {C₁ : Chart k κ}

/-- The chart tower `X` with its radius lowered to `ρ' ∈ (1, ρ]`. Every clause that mentions the
radius bounds the parameters by it, or bounds the radius times `|ν₂|`, so every clause stays. -/
def ChartTower.shrink (X : ChartTower p K a FF P C₁) (ρ' : ℝ≥0) (h1 : 1 < ρ') (hle : ρ' ≤ X.ρ) :
    ChartTower p K a FF P C₁ :=
  { X with
    ρ := ρ'
    one_lt_ρ := h1
    ν_le := (mul_le_mul_of_nonneg_right hle zero_le).trans X.ν_le
    m_lev := fun m hm π hπ => ⟨fun b s hs => (X.m_lev m hm π hπ).1 b s fun i => (hs i).trans hle,
      (X.m_lev m hm π hπ).2⟩
    coord_eq := fun π hπ j => ⟨fun b s hs => (X.coord_eq π hπ j).1 b s fun i => (hs i).trans hle,
      (X.coord_eq π hπ j).2⟩
    m_inv := fun π hπ b => ⟨fun s hs => (X.m_inv π hπ b).1 s fun i => (hs i).trans hle,
      (X.m_inv π hπ b).2⟩
    mΘ_eq := fun π hπ b s hs => X.mΘ_eq π hπ b s fun i => (hs i).trans hle
    close_add := fun π hπ s s' hs hs' =>
      X.close_add π hπ s s' (fun i => (hs i).trans hle) fun i => (hs' i).trans hle
    close_k := fun π hπ t s s' hs hs' =>
      X.close_k π hπ t s s' (fun i => (hs i).trans hle) fun i => (hs' i).trans hle }

@[simp]
theorem ChartTower.shrink_ρ (X : ChartTower p K a FF P C₁) (ρ' : ℝ≥0) (h1 : 1 < ρ')
    (hle : ρ' ≤ X.ρ) : (X.shrink ρ' h1 hle).ρ = ρ' :=
  rfl

variable {nA : ℕ} {ℓA : Fin nA → Letter.HenselianPointAction K 1}

/-- The chart tower `X` with extra letters, with its radius lowered to `ρ' ∈ (1, ρ]`. The radius
`ρA` of the extra letters and their moves are kept. -/
def ChartTowerA.shrink (X : ChartTowerA p K a FF P C₁ ℓA) (ρ' : ℝ≥0) (h1 : 1 < ρ')
    (hle : ρ' ≤ X.ρ) : ChartTowerA p K a FF P C₁ ℓA :=
  { X.toChartTower.shrink ρ' h1 hle with
    ρA := X.ρA
    one_lt_ρA := X.one_lt_ρA
    mA := X.mA
    mA_lev := X.mA_lev
    mA_coord := X.mA_coord
    close_A := fun π hπ s i c hs hc => X.close_A π hπ s i c (fun j => (hs j).trans hle) hc }

@[simp]
theorem ChartTowerA.shrink_toChartTower (X : ChartTowerA p K a FF P C₁ ℓA) (ρ' : ℝ≥0)
    (h1 : 1 < ρ') (hle : ρ' ≤ X.ρ) :
    (X.shrink ρ' h1 hle).toChartTower = X.toChartTower.shrink ρ' h1 hle :=
  rfl

/-- The lifts of the extra letters that the moves of `X` match are the ones that the moves of the
chart tower at a smaller radius match. -/
theorem ChartTowerA.liftEqA_shrink (X : ChartTowerA p K a FF P C₁ ℓA) (ρ' : ℝ≥0) (h1 : 1 < ρ')
    (hle : ρ' ≤ X.ρ) {C' : Chart k κ} (hC' : IsMonomialChart K C') (ν : chartSub K C')
    (TA : Fin nA → (MvPolynomial (Fin 1) (chartSub K C') →+* HahnSeries ℝ κ) →
      chartSub K C₁ →+* HahnSeries ℝ κ) :
    (X.shrink ρ' h1 hle).LiftEqA hC' ν TA ↔ X.LiftEqA hC' ν TA :=
  Iff.rfl

end Shrink

end Singularity.Charts.Tower
