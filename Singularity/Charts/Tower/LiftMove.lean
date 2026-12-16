/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Tower.HenselMapTest
import Singularity.Charts.Tower.PointContraction
import Singularity.Charts.Proof.HenselFunSeriesAdm
import Singularity.Charts.Bridge.Defs

/-!
# The move of a Henselian point action at a point of a product chart

Let `ℓ` be a Henselian point action of `K` in `e` variables, `C'` a chart and `π` a point of the
product chart of `C'` and a tuple `a`. The move of `ℓ` at `π` reads a lift `T` of `ℓ` into `C'`
(from some chart `C` whose ring holds `f`, along some `ν` with `|s_i| |ν| ≤ 1`) at the base
`π ∘ chartPtIncl` and the tuple `π ν · s`. The statement `LevelMovesMatchLifts` says that at a
centred point every such lift gives the move, so the move does not depend on the chosen lift.

## Main definitions

* `Tower.liftMove`: the move of `ℓ` at `π`, read on `K`, with the value `0` when no lift covers
  `f`.
* `Tower.LevelMovesMatchLifts`: at a centred point of the product chart of a monomial chart, every
  lift gives the move, under the standing hypotheses with the cardinality bound.

## Main results

* `Tower.IsCentredPt.isAdmissiblePoint_chartPtIncl`: a centred point read on `chartSub K C'` is
  admissible for the ideal of its small elements.
* `Tower.isCentredPt_restrictChartPt`: the restriction of a point centred at the coordinates of `D₂`
  to a chart `D₁` dominated by `D₂` is centred at the coordinates of `D₁`.

## The proofs

A centred point keeps the closed unit ball and the open unit ball, so it sends the generators of the
ideal of small elements into the open unit ball, and the ideal follows by span induction. For the
restriction, the coordinates of `D₁` are monomials of `D₂` in the ring of `D₂`, whose absolute
values a point centred at the coordinates of `D₂` keeps
(`Tower.IsCentredPt.absVal_map_of_isMonomial`). The entries of `a` do not move.

This is part of item B4.6 of route R1 for Statement C (issue #1435).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPolynomial NNReal

universe u

namespace Singularity.Charts.Tower

open HenselFun Monomialization
open Bridge (StandingHypotheses₁)
open Letter (HenselianPointAction)

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {K : IntermediateField k (HahnSeries ℝ κ)} {e : ℕ}

open Classical in
/-- B4.0. The move of `ℓ` at a point `π` of the product chart of `C'`, read on `K`: the value of a
chosen lift `T` of `ℓ` into `C'`, from a chart `C` whose ring holds `f` and along `ν` with
`|s_i| |ν| ≤ 1`, at the base `π ∘ chartPtIncl` and `X_i ↦ π ν · s_i`. It is `0` when no such lift
exists. -/
noncomputable def liftMove (ℓ : HenselianPointAction K e) {C' : Chart k κ} {N : ℕ}
    {a : Fin N → HahnSeries ℝ κ} (π : ChartPt C' a) (s : Fin e → HahnSeries ℝ κ) (f : K) :
    HahnSeries ℝ κ :=
  if h : ∃ (C : Chart k κ) (ν : chartSub K C')
      (T : (MvPolynomial (Fin e) (chartSub K C') →+* HahnSeries ℝ κ) →
        chartSub K C →+* HahnSeries ℝ κ),
      f ∈ chartSub K C ∧ IsActionLift K ℓ C C' ν T ∧
        ∀ i, absVal (s i) * absVal ((ν : K) : HahnSeries ℝ κ) ≤ 1
  then h.choose_spec.choose_spec.choose
      (extendPt ((π : _ →+* HahnSeries ℝ κ).comp (chartPtIncl K C' a))
        fun i => π (chartPtIncl K C' a h.choose_spec.choose) * s i)
      ⟨f, h.choose_spec.choose_spec.choose_spec.1⟩
  else 0

/-- B4.6. On a level, the moves are the lifts: for a lift `T` of `ℓ` from `C` to `C'` along `ν`
and a point `π` of the product chart of `C'` centred at the coordinates of `C'` and `a`, the move of
`ℓ` at `π` and `s` is `T` at the base `π ∘ chartPtIncl` and `X_i ↦ π ν · s_i`, whenever
`|s_i| |ν| ≤ 1`. -/
def LevelMovesMatchLifts : Prop := StandingHypotheses₁.{u} fun k κ _ =>
  ∀ (K : IntermediateField k (HahnSeries ℝ κ)), Monomialization.IsFunctionFieldIn K →
  ∀ (C C' : Chart k κ), IsMonomialChart K C → ∀ hC' : IsMonomialChart K C',
  ∀ (e : ℕ) (ℓ : HenselianPointAction K e) (ν : chartSub K C') (T), IsActionLift K ℓ C C' ν T →
  ∀ (N : ℕ) (a : Fin N → HahnSeries ℝ κ), IsGaussTuple K a 1 →
  ∀ π : ChartPt C' a, IsCentredPt (ptTuple hC'.toIsRegularLocalChart a) π →
  ∀ s, (∀ i, absVal (s i) * absVal ((ν : K) : HahnSeries ℝ κ) ≤ 1) →
    ∀ f : chartSub K C, liftMove ℓ π s (f : K) =
      T (extendPt ((π : _ →+* HahnSeries ℝ κ).comp (chartPtIncl K C' a))
        (fun i => π (chartPtIncl K C' a ν) * s i)) f

/-- **The centred base is admissible.** A centred point of the product chart of a regular local
chart `C'`, read on `chartSub K C'`, is admissible for the ideal of small elements. -/
theorem IsCentredPt.isAdmissiblePoint_chartPtIncl {C' : Chart k κ}
    (hC' : IsRegularLocalChart K C') {N : ℕ} {a : Fin N → HahnSeries ℝ κ} {ι : Type*}
    {x : ι → (productChart C' a).ring} {π : ChartPt C' a} (hπ : IsCentredPt x π) :
    IsAdmissiblePoint (smallIdeal (chartSub K C'))
      ((π : _ →+* HahnSeries ℝ κ).comp (chartPtIncl K C' a)) := by
  have hP1 : ∀ r : chartSub K C',
      absVal (((π : _ →+* HahnSeries ℝ κ).comp (chartPtIncl K C' a)) r) ≤ 1 := fun r =>
    hπ.1 (chartPtIncl K C' a r) (absVal_le_one_of_mem_chartSub hC' r)
  refine ⟨hP1, fun b hb => ?_⟩
  induction hb using Submodule.span_induction with
  | mem y hy => exact hπ.2.1 (chartPtIncl K C' a y) hy
  | zero => rw [map_zero, Valuation.map_zero]; exact zero_lt_one
  | add y z _ _ hy hz =>
    rw [RingHom.map_add]
    exact (Valuation.map_add _ _ _).trans_lt (max_lt hy hz)
  | smul c y _ hy =>
    rw [smul_eq_mul, map_mul, Valuation.map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' (hP1 c)) hy

/-- **Restriction keeps centred points.** If `D₂` dominates `D₁`, both regular local charts, the
restriction of a point centred at the coordinates of `D₂` and `a` is centred at the coordinates of
`D₁` and `a`. -/
theorem isCentredPt_restrictChartPt {L : IntermediateField k (HahnSeries ℝ κ)} {D₁ D₂ : Chart k κ}
    (hD₁ : IsRegularLocalChart L D₁) (hD₂ : IsRegularLocalChart L D₂) (hd : D₂.Dominates D₁)
    {N : ℕ} {a : Fin N → HahnSeries ℝ κ} {π : ChartPt D₂ a}
    (hπ : IsCentredPt (ptTuple hD₂ a) π) :
    IsCentredPt (ptTuple hD₁ a) (restrictChartPt π hd.ring_le) := by
  refine ⟨fun f hf => ?_, fun f hf => ?_, ?_⟩
  · rw [restrictChartPt_apply]
    exact hπ.1 _ hf
  · rw [restrictChartPt_apply]
    exact hπ.2.1 _ hf
  rintro (i | j)
  · rw [restrictChartPt_apply]
    convert IsCentredPt.absVal_map_of_isMonomial hD₂ hπ (hd.ring_le (hD₁.z_mem i)) (hd.2 i)
      using 4 <;> rfl
  · have e : restrictChartPt π hd.ring_le (ptTuple hD₁ a (Sum.inr j)) =
        π (ptTuple hD₂ a (Sum.inr j)) := by
      rw [restrictChartPt_apply]
      exact congrArg π (Subtype.ext rfl)
    rw [e, hπ.2.2 (Sum.inr j), coe_ptTuple_inr, coe_ptTuple_inr]

end Singularity.Charts.Tower
