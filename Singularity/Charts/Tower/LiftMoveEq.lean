/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Tower.LiftMoveCore

/-!
# On a level, the moves are the lifts

Let `ℓ` be a Henselian point action of a function field `K` and `π` a point of the product chart
of a regular local chart `C'`, centred at the coordinates of `C'`. Every lift `T` of `ℓ` into `C'`
along `ν` gives the move of `ℓ` at `π` and `s`, whenever `|s_i| |ν| ≤ 1`. This proves the statement
`Tower.LevelMovesMatchLifts`. A move at a centred point also equals the move at its restriction to a
dominated chart, when lifts into both charts exist with a ratio in the larger chart.

## Main results

* `Tower.liftMove_eq`: the move is the value of any lift.
* `Tower.levelMovesMatchLifts`: the statement `Tower.LevelMovesMatchLifts`.
* `Tower.liftMove_restrict`: the move at a centred point is the move at its restriction.

## The proofs

The move is the value of a chosen lift `T''`, and the two lifts agree at a centred base
(`Tower.IsActionLift.apply_extendPt_eq_of_isCentredPt`). For the restriction, both moves are values
of lifts. The lift into the smaller chart, read through `chartScale` by the ratio `r`, is the lift
into the larger chart at every admissible point (`Tower.IsActionLift.apply_chartScale`), and the
test point of the larger chart read through `chartScale` is the test point of the smaller one.

This is part of item B4.6 of route R1 for Statement C (issue #1435).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPolynomial NNReal Cardinal

universe u

namespace Singularity.Charts.Tower

open HenselFun Monomialization
open Letter (HenselianPointAction)

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {K : IntermediateField k (HahnSeries ℝ κ)} {e : ℕ} {ℓ : HenselianPointAction K e}

/-- **The move is the value of any lift.** Let `K` be a function field, `T` a lift of `ℓ` from `C`
to a regular local chart `C'` along `ν`, and `π` a point of the product chart of `C'` centred at the
coordinates of `C'` and `a`. If `|s_i| |ν| ≤ 1`, the move of `ℓ` at `π` and `s` is `T` at the base
`π ∘ chartPtIncl` and `X_i ↦ π ν · s_i`. -/
theorem liftMove_eq (h0 : ℵ₀ < Algebra.trdeg k κ) (h1 : #k < Algebra.trdeg k κ)
    (hK : IsFunctionFieldIn K) {C C' : Chart k κ} (hC' : IsRegularLocalChart K C')
    {ν : chartSub K C'}
    {T : (MvPolynomial (Fin e) (chartSub K C') →+* HahnSeries ℝ κ) →
      chartSub K C →+* HahnSeries ℝ κ}
    (h : IsActionLift K ℓ C C' ν T) {N : ℕ} {a : Fin N → HahnSeries ℝ κ} {π : ChartPt C' a}
    (hπ : IsCentredPt (ptTuple hC' a) π) {s : Fin e → HahnSeries ℝ κ}
    (hs : ∀ i, absVal (s i) * absVal ((ν : K) : HahnSeries ℝ κ) ≤ 1) (f : chartSub K C) :
    liftMove ℓ π s (f : K) =
      T (extendPt ((π : _ →+* HahnSeries ℝ κ).comp (chartPtIncl K C' a))
        fun i => π (chartPtIncl K C' a ν) * s i) f := by
  have hex : ∃ (C₀ : Chart k κ) (ν₀ : chartSub K C')
      (T₀ : (MvPolynomial (Fin e) (chartSub K C') →+* HahnSeries ℝ κ) →
        chartSub K C₀ →+* HahnSeries ℝ κ),
      (f : K) ∈ chartSub K C₀ ∧ IsActionLift K ℓ C₀ C' ν₀ T₀ ∧
        ∀ i, absVal (s i) * absVal ((ν₀ : K) : HahnSeries ℝ κ) ≤ 1 :=
    ⟨C, ν, T, f.2, h, hs⟩
  rw [liftMove, dite_eq_left hex]
  obtain ⟨-, h'', hs''⟩ := hex.choose_spec.choose_spec.choose_spec
  exact (IsActionLift.apply_extendPt_eq_of_isCentredPt h0 h1 hK hC' h h'' hπ hs hs'' f _
    rfl).symm

/-- **On a level, the moves are the lifts** (route R1, item B4.6). -/
theorem levelMovesMatchLifts : LevelMovesMatchLifts.{u} := by
  intro k κ p _ _ _ _ _ _ _ h0 h1 K hK C C' _ hC' e ℓ ν T h N a _ π hπ s hs f
  exact liftMove_eq h0 h1 hK hC'.toIsRegularLocalChart h hπ hs f

/-- **The move at a centred point is the move at its restriction.** Let `K` be a function field,
`D₂` dominate `D₁`, both regular local charts, `T₁` lift `ℓ` from `C` to `D₁` along `ν₁` and `T₂`
lift `ℓ` from `C` to `D₂` along `ν₂`, with `ν₁ = r ν₂` for `r` in `chartSub K D₂`. For a point `π`
of the product chart of `D₂` centred at the coordinates of `D₂` and `a`, and `|s_i| |ν₂| ≤ 1`, the
move of `ℓ` at `π` and `s` is the move at the restriction of `π` to `D₁`. -/
theorem liftMove_restrict (h0 : ℵ₀ < Algebra.trdeg k κ) (h1 : #k < Algebra.trdeg k κ)
    (hK : IsFunctionFieldIn K) {C D₁ D₂ : Chart k κ} (hD₁ : IsRegularLocalChart K D₁)
    (hD₂ : IsRegularLocalChart K D₂) (hd : D₂.Dominates D₁) {ν₁ : chartSub K D₁}
    {ν₂ : chartSub K D₂}
    {T₁ : (MvPolynomial (Fin e) (chartSub K D₁) →+* HahnSeries ℝ κ) →
      chartSub K C →+* HahnSeries ℝ κ}
    {T₂ : (MvPolynomial (Fin e) (chartSub K D₂) →+* HahnSeries ℝ κ) →
      chartSub K C →+* HahnSeries ℝ κ}
    (h₁ : IsActionLift K ℓ C D₁ ν₁ T₁) (h₂ : IsActionLift K ℓ C D₂ ν₂ T₂) {r : chartSub K D₂}
    (hr : (ν₁ : K) = (r : K) * (ν₂ : K)) {N : ℕ} {a : Fin N → HahnSeries ℝ κ} {π : ChartPt D₂ a}
    (hπ : IsCentredPt (ptTuple hD₂ a) π) {s : Fin e → HahnSeries ℝ κ}
    (hs : ∀ i, absVal (s i) * absVal ((ν₂ : K) : HahnSeries ℝ κ) ≤ 1) (f : chartSub K C) :
    liftMove ℓ π s (f : K) = liftMove ℓ (restrictChartPt π hd.ring_le) s (f : K) := by
  have hs₁ : ∀ i, absVal (s i) * absVal ((ν₁ : K) : HahnSeries ℝ κ) ≤ 1 := fun i => by
    rw [hr, IntermediateField.coe_mul, Valuation.map_mul, mul_left_comm]
    exact mul_le_one' (absVal_le_one_of_mem_chartSub hD₂ r) (hs i)
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : Fin e → HahnSeries ℝ κ, IsGaussTuple K s₀ 1 := by
    obtain ⟨ω, hω⟩ := exists_isGaussTuple h0 h1 (trdeg_lt_aleph0_of_fg hK.1).le
      (fun _ : Fin e => (1 : ℝ≥0)) fun _ => one_pos
    exact ⟨_, hω⟩
  have hQ : IsAdmissiblePoint (ballCIdeal (chartSub K D₂) e)
      (extendPt ((π : _ →+* HahnSeries ℝ κ).comp (chartPtIncl K D₂ a))
        fun i => π (chartPtIncl K D₂ a ν₂) * s i) := by
    rw [ballCIdeal_eq_map]
    have habs : absVal (π (chartPtIncl K D₂ a ν₂)) = absVal ((ν₂ : K) : HahnSeries ℝ κ) :=
      IsCentredPt.absVal_map_of_isMonomial hD₂ hπ (mem_chartSub.mp ν₂.2) h₂.mono
    refine (hπ.isAdmissiblePoint_chartPtIncl hD₂).eval₂Hom fun i => ?_
    show absVal (π (chartPtIncl K D₂ a ν₂) * s i) ≤ 1
    rw [Valuation.map_mul, habs, mul_comm]
    exact hs i
  rw [liftMove_eq h0 h1 hK hD₂ h₂ hπ hs f, liftMove_eq h0 h1 hK hD₁ h₁
    (isCentredPt_restrictChartPt hD₁ hD₂ hd hπ) hs₁ f,
    ← IsActionLift.apply_chartScale hD₂ hs₀ h₁ h₂ hd.ring_le hr f hQ]
  refine congrArg (fun Q => T₁ Q f) (MvPolynomial.ringHom_ext (fun c => ?_) fun i => ?_)
  · simp only [RingHom.comp_apply, chartScale, extendPt, eval₂Hom_C, restrictChartPt_apply]
    rfl
  · simp only [RingHom.comp_apply, chartScale, extendPt, eval₂Hom_X', eval₂Hom_C, map_mul,
      restrictChartPt_apply]
    rw [← mul_assoc, show (π : _ →+* HahnSeries ℝ κ) (chartPtIncl K D₂ a r) =
      π (chartPtIncl K D₂ a r) from rfl, ← map_mul]
    exact congrArg (· * s i) (congrArg π (Subtype.ext (by simp [hr])))

end Singularity.Charts.Tower
