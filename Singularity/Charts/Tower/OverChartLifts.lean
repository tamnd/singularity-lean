/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.NearLift
import Singularity.Charts.Tower.ActionLift
import Singularity.Charts.Tower.Coeffs
import Singularity.Charts.Tower.OverChartBase

/-!
# Lifts of point actions on the charts of the tower over a chart

The tower over a monomial chart needs, above a given chart, a chart on which finitely many
Henselian point actions lift along a chosen element `ν` of `K`. A lift is asked of every monomial
chart far enough up on which `ν` is an adapted monomial. The far-enough-up clauses are combined
first, and a chart on which the given elements are adapted is found above them at the end, by one
more step of local monomialization.

## Main results

* `Tower.HasLM.directed`: two monomial charts of a field with local monomialization have a common
  dominating monomial chart.
* `Tower.EventuallyDom.exists_adapted`: a property that holds far enough up holds on a monomial
  chart in which finitely many given elements are adapted monomials.
* `Tower.eventuallyDom_actionLift`: finitely many lifts along one element, each far enough up,
  hold together far enough up.
* `Tower.exists_nextChart`: above a monomial chart, an element `ν` of `K` of absolute value
  between the lift thresholds and `1`, and above a given element `μ`, together with a chart on
  which `ν` and `μ / ν` lie in the ring and the actions lift along `ν`.
* `Tower.exists_upperCharts`: the two upper charts of the tower, from the next chart twice.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

universe u

namespace Singularity.Charts.Tower

open Monomialization

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {K : IntermediateField k (HahnSeries ℝ κ)} {C : Chart k κ}

/-- Two monomial charts of a field with local monomialization have a common dominating monomial
chart. -/
theorem HasLM.directed (hLM : HasLM K) (C₁ C₂ : Chart k κ) (h₁ : IsMonomialChart K C₁)
    (h₂ : IsMonomialChart K C₂) :
    ∃ C', IsMonomialChart K C' ∧ C'.Dominates C₁ ∧ C'.Dominates C₂ := by
  obtain ⟨C', hC', hd₁, hd₂, -⟩ := Charts.HasLM.exists_dominates_dominates hLM
    h₁.toIsRegularLocalChart h₂.toIsRegularLocalChart ∅ (by simp)
  exact ⟨C', hC', hd₁, hd₂⟩

/-- A property that holds far enough up over `C` holds on a monomial chart that dominates `C` and
in which every element of a finite set `Φ` of non-zero elements of `K` is an adapted monomial. -/
theorem EventuallyDom.exists_adapted (hLM : HasLM K) {P : Chart k κ → Prop}
    (h : EventuallyDom K C P) (Φ : Finset (HahnSeries ℝ κ)) (hΦ : ∀ φ ∈ Φ, φ ∈ K ∧ φ ≠ 0) :
    ∃ C', IsMonomialChart K C' ∧ C'.Dominates C ∧ (∀ φ ∈ Φ, IsAdapted C' φ) ∧ P C' := by
  obtain ⟨C₀, h₀, hd₀, hP⟩ := h
  obtain ⟨C', hC', hd, had⟩ := h₀.exists_dominates_of_hasLM hLM Φ hΦ
  exact ⟨C', hC', hd.trans_of_isMonomialChart hC' hd₀, had, hP C' hC' hd⟩

/-- **Lifts along one element.** If each of finitely many point actions `ℓ i` lifts from `C`
along `ν` to every monomial chart far enough up on which `ν` is adapted, then far enough up `ν`
lies in the ring of every chart on which it is adapted, and all the actions lift there. -/
theorem eventuallyDom_actionLift (hLM : HasLM K) (hC : IsMonomialChart K C) {ι : Type*}
    [Fintype ι] {e : ℕ} (ℓ : ι → Letter.HenselianPointAction K e) (ν : K)
    (hν1 : absVal (ν : HahnSeries ℝ κ) ≤ 1)
    (h : ∀ i, EventuallyDom K C fun C' => IsAdapted C' (ν : HahnSeries ℝ κ) →
      ∀ hν : ν ∈ chartSub K C', ∃ T, IsActionLift K (ℓ i) C C' ⟨ν, hν⟩ T) :
    EventuallyDom K C fun C' => IsAdapted C' (ν : HahnSeries ℝ κ) →
      ∃ hν : ν ∈ chartSub K C', ∀ i, ∃ T, IsActionLift K (ℓ i) C C' ⟨ν, hν⟩ T :=
  (EventuallyDom.forall_fintype (HasLM.directed hLM) hC h).mono fun _ _ hP had =>
    ⟨had.2.1 hν1, fun i => hP i had _⟩

/-- **The next chart.** Let `ℓ` be finitely many point actions with lift thresholds below `1` at
the monomial chart `C`, `μ ≠ 0` an element of `K` with `|μ| < 1`, and suppose `K` has elements of
every absolute value in `(0, 1)` up to a small error. Then there are `ν ∈ K` with `|μ| < |ν| < 1`
and a monomial chart `C'` on which `ν` and `μ / ν` lie in the ring and every `ℓ i` lifts from `C`
along `ν`. -/
theorem exists_nextChart (hLM : HasLM K)
    (hval : ∀ x y : ℝ≥0, x < y → y ≤ 1 → ∃ r ∈ K, x < absVal r ∧ absVal r < y)
    (hC : IsMonomialChart K C) {ι : Type*} [Fintype ι] {e : ℕ}
    (ℓ : ι → Letter.HenselianPointAction K e)
    (h4 : ∀ i, ∃ ρ : ℝ≥0, ρ < 1 ∧ ∀ ν : K, ρ < absVal (ν : HahnSeries ℝ κ) →
      absVal (ν : HahnSeries ℝ κ) < 1 → EventuallyDom K C fun C' =>
        IsAdapted C' (ν : HahnSeries ℝ κ) → ∀ hν : ν ∈ chartSub K C',
          ∃ T, IsActionLift K (ℓ i) C C' ⟨ν, hν⟩ T)
    (μ : K) (hμ0 : μ ≠ 0) (hμ1 : absVal (μ : HahnSeries ℝ κ) < 1) :
    ∃ (C' : Chart k κ) (ν : K) (hν : ν ∈ chartSub K C') (T : ι → _), IsMonomialChart K C' ∧
      absVal (μ : HahnSeries ℝ κ) < absVal (ν : HahnSeries ℝ κ) ∧
      absVal (ν : HahnSeries ℝ κ) < 1 ∧ (μ : HahnSeries ℝ κ) / (ν : HahnSeries ℝ κ) ∈ C'.ring ∧
      ∀ i, IsActionLift K (ℓ i) C C' ⟨ν, hν⟩ (T i) := by
  classical
  choose ρ hρ1 hρ using h4
  set x : ℝ≥0 := max (Finset.univ.sup ρ) (absVal (μ : HahnSeries ℝ κ)) with hx
  have hx1 : x < 1 := max_lt ((Finset.sup_lt_iff zero_lt_one).2 fun i _ => hρ1 i) hμ1
  obtain ⟨r, hrK, hxr, hr1⟩ := hval x 1 hx1 le_rfl
  set ν : K := ⟨r, hrK⟩
  have hρν : ∀ i, ρ i < absVal (ν : HahnSeries ℝ κ) := fun i =>
    lt_of_le_of_lt ((Finset.le_sup (Finset.mem_univ i)).trans (le_max_left _ _)) hxr
  have hμν : absVal (μ : HahnSeries ℝ κ) < absVal (ν : HahnSeries ℝ κ) :=
    lt_of_le_of_lt (le_max_right _ _) hxr
  have hν0 : (ν : HahnSeries ℝ κ) ≠ 0 := (Valuation.ne_zero_iff _).1 (zero_le.trans_lt hμν).ne'
  have hμ0' : (μ : HahnSeries ℝ κ) ≠ 0 := by exact_mod_cast hμ0
  obtain ⟨C', hC', -, had, hP⟩ := (eventuallyDom_actionLift hLM hC ℓ ν hr1.le
    fun i => hρ i ν (hρν i) hr1).exists_adapted hLM {(ν : HahnSeries ℝ κ), (μ : HahnSeries ℝ κ) / ν} (by
      intro φ hφ
      rcases Finset.mem_insert.1 hφ with rfl | hφ
      · exact ⟨ν.2, hν0⟩
      · rw [Finset.mem_singleton.1 hφ]
        exact ⟨K.div_mem μ.2 ν.2, div_ne_zero hμ0' hν0⟩)
  obtain ⟨hν, hT⟩ := hP (had _ (Finset.mem_insert_self _ _))
  choose T hT using hT
  refine ⟨C', ν, hν, T, hC', hμν, hr1, ?_, hT⟩
  refine (had _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).2.1 ?_
  rw [map_div₀]
  exact div_le_one_of_le₀ hμν.le zero_le

/-- **The upper charts.** Let `Θ`, `Θi` be point actions with lift thresholds below `1` at every
monomial chart, `C₂` a monomial chart, `ν₂ ≠ 0` an element of `K` with `|ν₂| < 1` and `ρX > 1`.
Then there are monomial charts `C₃`, `C₄`, elements `ν₃`, `ν₄` of their rings and `1 < ρ ≤ ρX`
with `ρ |ν_j| ≤ 1`, `ν₂ / ν₃` in the ring of `C₃`, `ν₃ / ν₄` in the ring of `C₄`, lifts of `Θ` and
`Θi` from `C₂` to `C₃` along `ν₃`, and a lift of `Θ` from `C₃` to `C₄` along `ν₄`. -/
theorem exists_upperCharts (hLM : HasLM K)
    (hval : ∀ x y : ℝ≥0, x < y → y ≤ 1 → ∃ r ∈ K, x < absVal r ∧ absVal r < y) {e : ℕ}
    (Θ Θi : Letter.HenselianPointAction K e)
    (h4 : ∀ C : Chart k κ, IsMonomialChart K C → ∀ b : Bool, ∃ ρ : ℝ≥0, ρ < 1 ∧ ∀ ν : K,
      ρ < absVal (ν : HahnSeries ℝ κ) → absVal (ν : HahnSeries ℝ κ) < 1 →
        EventuallyDom K C fun C' => IsAdapted C' (ν : HahnSeries ℝ κ) →
          ∀ hν : ν ∈ chartSub K C', ∃ T, IsActionLift K (if b then Θ else Θi) C C' ⟨ν, hν⟩ T)
    {C₂ : Chart k κ} (hC₂ : IsMonomialChart K C₂) (ν₂ : K) (hν₂0 : ν₂ ≠ 0)
    (hν₂1 : absVal (ν₂ : HahnSeries ℝ κ) < 1) {ρX : ℝ≥0} (hρX : 1 < ρX) :
    ∃ (C₃ C₄ : Chart k κ) (ν₃ ν₄ : K) (h₃ : ν₃ ∈ chartSub K C₃) (h₄ : ν₄ ∈ chartSub K C₄)
      (ρ : ℝ≥0) (T₃ : Bool → _) (T₄ : _), 1 < ρ ∧ ρ ≤ ρX ∧ IsMonomialChart K C₃ ∧
      IsMonomialChart K C₄ ∧ ρ * absVal (ν₂ : HahnSeries ℝ κ) ≤ 1 ∧
      ρ * absVal (ν₃ : HahnSeries ℝ κ) ≤ 1 ∧ ρ * absVal (ν₄ : HahnSeries ℝ κ) ≤ 1 ∧
      (ν₂ : HahnSeries ℝ κ) / (ν₃ : HahnSeries ℝ κ) ∈ C₃.ring ∧
      (ν₃ : HahnSeries ℝ κ) / (ν₄ : HahnSeries ℝ κ) ∈ C₄.ring ∧
      (∀ b : Bool, IsActionLift K (if b then Θ else Θi) C₂ C₃ ⟨ν₃, h₃⟩ (T₃ b)) ∧
      IsActionLift K Θ C₃ C₄ ⟨ν₄, h₄⟩ T₄ := by
  obtain ⟨C₃, ν₃, h₃, T₃, hC₃, h23, h31, hd₃, hT₃⟩ :=
    exists_nextChart hLM hval hC₂ (fun b : Bool => if b then Θ else Θi) (h4 C₂ hC₂) ν₂ hν₂0 hν₂1
  have hν₃0 : ν₃ ≠ 0 := by
    rintro rfl
    simp at h23
  obtain ⟨C₄, ν₄, h₄, T₄, hC₄, h34, h41, hd₄, hT₄⟩ :=
    exists_nextChart hLM hval hC₃ (fun _ : Unit => Θ) (fun _ => h4 C₃ hC₃ true) ν₃ hν₃0 h31
  have hν₄ : 0 < absVal (ν₄ : HahnSeries ℝ κ) := zero_le.trans_lt h34
  set ρ : ℝ≥0 := min ρX (absVal (ν₄ : HahnSeries ℝ κ))⁻¹
  have h4' : ρ * absVal (ν₄ : HahnSeries ℝ κ) ≤ 1 :=
    (mul_le_mul_of_nonneg_right (min_le_right _ _) zero_le).trans (inv_mul_cancel₀ hν₄.ne').le
  have h3' : ρ * absVal (ν₃ : HahnSeries ℝ κ) ≤ 1 := (mul_le_mul_of_nonneg_left h34.le zero_le).trans h4'
  exact ⟨C₃, C₄, ν₃, ν₄, h₃, h₄, ρ, T₃, T₄ (), lt_min hρX ((one_lt_inv₀ hν₄).2 h41),
    min_le_left _ _, hC₃, hC₄, (mul_le_mul_of_nonneg_left h23.le zero_le).trans h3', h3', h4', hd₃, hd₄, hT₃,
    hT₄ ()⟩

end Singularity.Charts.Tower
