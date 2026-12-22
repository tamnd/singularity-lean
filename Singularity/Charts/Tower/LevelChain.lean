/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Tower.ChartTowerUp
import Singularity.Charts.Tower.LiftMove
import Singularity.Charts.Tower.OverChartLifts
import Singularity.Charts.Tower.RestrictPt

/-!
# Level chains of charts

The levels of a chart tower over a monomial chart `C₁` are read off a chain of monomial charts
`D 0, D 1, …` of `K`, where `D 0` dominates `C₁` and each chart dominates the one before. Level `m`
is the set of restrictions to the product chart of `C₁` of the points of the product chart of `D m`
centred at the coordinates of `D m` and `a`. Restriction along the chain keeps centred points, so
the levels decrease. A point on level `m` comes from exactly one centred point of `D m`, because
`D m` has monomial denominators over the ring of `C₁`.

## Main definitions

* `Tower.LevelChain K C₁`: a chain of monomial charts of `K` over `C₁`.
* `Tower.LevelChain.Lev`: the levels of a chain.
* `Tower.LevelChain.lift`: the centred point of `D m` over a point of level `m`.
* `Tower.LevelChain.topLev`: the highest level up to a bound that holds a point.

## Main results

* `Tower.LevelChain.lev_anti`, `Tower.LevelChain.lev_pt`: the levels decrease, and they hold
  centred points of the product chart of `C₁`.
* `Tower.LevelChain.lift_unique`, `Tower.LevelChain.restrict_lift_of_lt`: the centred point over a
  point of a level is unique, and the one on a higher level restricts to the one on a lower level.
* `Tower.exists_levelStep`: the next chart of a chain, with lifts of finitely many point actions
  along an adapted element, given adapted elements and a property of the element and the chart
  that holds far enough up.
* `Tower.exists_levelChain`: a chain whose steps satisfy a relation that continues every monomial
  chart.
-/

open NNReal

universe u

namespace Singularity.Charts.Tower

open Monomialization

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {K : IntermediateField k (HahnSeries ℝ κ)}

/-- A chain of monomial charts of `K` over the chart `C₁`: `D 0` dominates `C₁`, and each
`D (m + 1)` dominates `D m`. -/
structure LevelChain (K : IntermediateField k (HahnSeries ℝ κ)) (C₁ : Chart k κ) where
  /-- The charts of the chain. -/
  D : ℕ → Chart k κ
  mono : ∀ m, IsMonomialChart K (D m)
  dom_zero : (D 0).Dominates C₁
  dom_succ : ∀ m, (D (m + 1)).Dominates (D m)

namespace LevelChain

variable {C₁ : Chart k κ} (X : LevelChain K C₁)

/-- Every chart of the chain dominates `C₁`. -/
theorem dom (m : ℕ) : (X.D m).Dominates C₁ := by
  induction m with
  | zero => exact X.dom_zero
  | succ m ih => exact (X.dom_succ m).trans_of_isMonomialChart (X.mono (m + 1)) ih

theorem dom_add (i d : ℕ) : (X.D (i + d + 1)).Dominates (X.D i) := by
  induction d with
  | zero => exact X.dom_succ i
  | succ d ih => exact (X.dom_succ (i + d + 1)).trans_of_isMonomialChart (X.mono _) ih

/-- A chart of the chain dominates every earlier chart. -/
theorem dom_lt {i j : ℕ} (h : i < j) : (X.D j).Dominates (X.D i) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h
  exact X.dom_add i d

variable {N : ℕ} (a : Fin N → HahnSeries ℝ κ)

/-- Level `m` of the chain: the restrictions to the product chart of `C₁` of the points of the
product chart of `D m` centred at the coordinates of `D m` and `a`. -/
def Lev (m : ℕ) : Set (ChartPt C₁ a) :=
  {π | ∃ π' : ChartPt (X.D m) a, IsCentredPt (ptTuple (X.mono m).toIsRegularLocalChart a) π' ∧
    restrictChartPt π' (X.dom m).ring_le = π}

theorem lev_succ_subset (m : ℕ) : X.Lev a (m + 1) ⊆ X.Lev a m := by
  rintro _ ⟨π', hπ', rfl⟩
  exact ⟨restrictChartPt π' (X.dom_succ m).ring_le,
    isCentredPt_restrictChartPt (X.mono m).toIsRegularLocalChart
      (X.mono (m + 1)).toIsRegularLocalChart (X.dom_succ m) hπ',
    restrictChartPt_restrictChartPt π' _ _ _⟩

/-- The levels decrease. -/
theorem lev_anti : Antitone (X.Lev a) :=
  antitone_nat_of_succ_le fun m => X.lev_succ_subset a m

/-- The points of every level are centred at the coordinates of `C₁` and `a`. -/
theorem lev_pt (hC₁ : IsMonomialChart K C₁) (m : ℕ) :
    ∀ π ∈ X.Lev a m, IsCentredPt (ptTuple hC₁.toIsRegularLocalChart a) π := by
  rintro _ ⟨π', hπ', rfl⟩
  exact isCentredPt_restrictChartPt hC₁.toIsRegularLocalChart (X.mono m).toIsRegularLocalChart
    (X.dom m) hπ'

/-- Two points of the product chart of `D m`, the first centred, with the same restriction to the
product chart of `C₁`, are equal. -/
theorem lift_unique {m : ℕ} {π₁ π₂ : ChartPt (X.D m) a}
    (h₁ : IsCentredPt (ptTuple (X.mono m).toIsRegularLocalChart a) π₁)
    (he : restrictChartPt π₁ (X.dom m).ring_le = restrictChartPt π₂ (X.dom m).ring_le) :
    π₁ = π₂ :=
  restrictChartPt_injective_of_hasMonomialDenominators (X.mono m).toIsRegularLocalChart
    (X.dom m).ring_le (X.dom m).1 a h₁ he

/-- The centred point of the product chart of `D m` over a point of level `m`. -/
noncomputable def lift {m : ℕ} {π : ChartPt C₁ a} (h : π ∈ X.Lev a m) : ChartPt (X.D m) a :=
  h.choose

theorem isCentredPt_lift {m : ℕ} {π : ChartPt C₁ a} (h : π ∈ X.Lev a m) :
    IsCentredPt (ptTuple (X.mono m).toIsRegularLocalChart a) (X.lift a h) :=
  h.choose_spec.1

theorem restrict_lift {m : ℕ} {π : ChartPt C₁ a} (h : π ∈ X.Lev a m) :
    restrictChartPt (X.lift a h) (X.dom m).ring_le = π :=
  h.choose_spec.2

/-- The lift of the restriction of a point of `D m` on level `m` is that point. -/
theorem lift_restrict {m : ℕ} {π' : ChartPt (X.D m) a}
    (h : restrictChartPt π' (X.dom m).ring_le ∈ X.Lev a m) : X.lift a h = π' :=
  X.lift_unique a (X.isCentredPt_lift a h) (X.restrict_lift a h)

/-- The lift on a higher level restricts to the lift on a lower level. -/
theorem restrict_lift_of_lt {i j : ℕ} (hij : i < j) {π : ChartPt C₁ a} (hj : π ∈ X.Lev a j)
    (hi : π ∈ X.Lev a i) :
    restrictChartPt (X.lift a hj) (X.dom_lt hij).ring_le = X.lift a hi :=
  X.lift_unique a (isCentredPt_restrictChartPt (X.mono i).toIsRegularLocalChart
    (X.mono j).toIsRegularLocalChart (X.dom_lt hij) (X.isCentredPt_lift a hj))
    ((restrictChartPt_restrictChartPt _ _ _ (X.dom j).ring_le).trans
      ((X.restrict_lift a hj).trans (X.restrict_lift a hi).symm))

open Classical in
/-- The highest level at most `M` that holds the point `π`, and `0` if there is none. -/
noncomputable def topLev (M : ℕ) (π : ChartPt C₁ a) : ℕ :=
  Nat.findGreatest (fun m => π ∈ X.Lev a m) M

open Classical in
theorem topLev_le (M : ℕ) (π : ChartPt C₁ a) : X.topLev a M π ≤ M :=
  Nat.findGreatest_le M

open Classical in
theorem le_topLev {M j : ℕ} (hj : j ≤ M) {π : ChartPt C₁ a} (h : π ∈ X.Lev a j) :
    j ≤ X.topLev a M π :=
  Nat.le_findGreatest hj h

open Classical in
/-- A point on some level at most `M` lies on its highest such level. -/
theorem mem_lev_topLev {M j : ℕ} (hj : j ≤ M) {π : ChartPt C₁ a} (h : π ∈ X.Lev a j) :
    π ∈ X.Lev a (X.topLev a M π) :=
  Nat.findGreatest_spec (P := fun m => π ∈ X.Lev a m) hj h

end LevelChain

/-- **The next chart of a chain.** Let `ℓ` be finitely many point actions with lift thresholds
below `1` at the monomial chart `C`, `Φ` a finite set of non-zero elements of `K`, `Q` a property
of an element `ν` and a chart that holds far enough up over `C` whenever `x < |ν| < 1`, and
`x < 1`. If `K` has elements of every absolute value in `(0, 1)` up to a small error, there are
`ν ∈ K` with `x < |ν| < 1` and a monomial chart `C'` that dominates `C`, has `ν` and every element
of `Φ` as adapted monomials, satisfies `Q ν`, and carries lifts of every `ℓ i` from `C` along
`ν`. -/
theorem exists_levelStep (hLM : HasLM K)
    (hval : ∀ x y : ℝ≥0, x < y → y ≤ 1 → ∃ r ∈ K, x < absVal r ∧ absVal r < y)
    {C : Chart k κ} (hC : IsMonomialChart K C) {ι : Type*} [Fintype ι] {e : ℕ}
    (ℓ : ι → Letter.HenselianPointAction K e)
    (h4 : ∀ i, ∃ ρ : ℝ≥0, ρ < 1 ∧ ∀ ν : K, ρ < absVal (ν : HahnSeries ℝ κ) →
      absVal (ν : HahnSeries ℝ κ) < 1 → EventuallyDom K C fun C' =>
        IsAdapted C' (ν : HahnSeries ℝ κ) → ∀ hν : ν ∈ chartSub K C',
          ∃ T, IsActionLift K (ℓ i) C C' ⟨ν, hν⟩ T)
    (Φ : Finset (HahnSeries ℝ κ)) (hΦ : ∀ φ ∈ Φ, φ ∈ K ∧ φ ≠ 0) (x : ℝ≥0) (hx : x < 1)
    {Q : K → Chart k κ → Prop}
    (hQ : ∀ ν : K, x < absVal (ν : HahnSeries ℝ κ) → absVal (ν : HahnSeries ℝ κ) < 1 →
      EventuallyDom K C (Q ν)) :
    ∃ (C' : Chart k κ) (ν : K) (hν : ν ∈ chartSub K C') (T : ι → _), IsMonomialChart K C' ∧
      C'.Dominates C ∧ x < absVal (ν : HahnSeries ℝ κ) ∧ absVal (ν : HahnSeries ℝ κ) < 1 ∧
      IsAdapted C' (ν : HahnSeries ℝ κ) ∧ (∀ φ ∈ Φ, IsAdapted C' φ) ∧
      (∀ i, IsActionLift K (ℓ i) C C' ⟨ν, hν⟩ (T i)) ∧ Q ν C' := by
  classical
  choose ρ hρ1 hρ using h4
  set y : ℝ≥0 := max (Finset.univ.sup ρ) x with hy
  have hy1 : y < 1 := max_lt ((Finset.sup_lt_iff zero_lt_one).2 fun i _ => hρ1 i) hx
  obtain ⟨r, hrK, hyr, hr1⟩ := hval y 1 hy1 le_rfl
  set ν : K := ⟨r, hrK⟩
  have hρν : ∀ i, ρ i < absVal (ν : HahnSeries ℝ κ) := fun i =>
    lt_of_le_of_lt ((Finset.le_sup (Finset.mem_univ i)).trans (le_max_left _ _)) hyr
  have hxν : x < absVal (ν : HahnSeries ℝ κ) := lt_of_le_of_lt (le_max_right _ _) hyr
  have hν0 : (ν : HahnSeries ℝ κ) ≠ 0 := (Valuation.ne_zero_iff _).1 (zero_le.trans_lt hxν).ne'
  obtain ⟨C', hC', hd, had, hP, hQ'⟩ := (EventuallyDom.and (HasLM.directed hLM)
    (eventuallyDom_actionLift hLM hC ℓ ν hr1.le fun i => hρ i ν (hρν i) hr1)
      (hQ ν hxν hr1)).exists_adapted hLM (insert (ν : HahnSeries ℝ κ) Φ) (by
        intro φ hφ
        rcases Finset.mem_insert.1 hφ with rfl | hφ
        · exact ⟨ν.2, hν0⟩
        · exact hΦ φ hφ)
  have hadν := had _ (Finset.mem_insert_self _ _)
  obtain ⟨hν, hT⟩ := hP hadν
  choose T hT using hT
  exact ⟨C', ν, hν, T, hC', hd, hxν, hr1, hadν, fun φ hφ => had φ (Finset.mem_insert_of_mem hφ),
    hT, hQ'⟩

/-- **A chain of charts.** If every monomial chart `D` of `K` is dominated by a monomial chart `D'`
with `R D D'`, then over a monomial chart `C₁` there is a chain of monomial charts with
`R C₁ (D 0)` and `R (D m) (D (m + 1))` for every `m`. -/
theorem exists_levelChain {C₁ : Chart k κ} (hC₁ : IsMonomialChart K C₁)
    {R : Chart k κ → Chart k κ → Prop}
    (hR : ∀ D, IsMonomialChart K D → ∃ D', IsMonomialChart K D' ∧ D'.Dominates D ∧ R D D') :
    ∃ X : LevelChain K C₁, R C₁ (X.D 0) ∧ ∀ m, R (X.D m) (X.D (m + 1)) := by
  choose next hnext hdom hRn using hR
  let s : ℕ → {D : Chart k κ // IsMonomialChart K D} := fun m =>
    Nat.rec (motive := fun _ => {D : Chart k κ // IsMonomialChart K D})
      ⟨next C₁ hC₁, hnext C₁ hC₁⟩ (fun _ D => ⟨next D.1 D.2, hnext D.1 D.2⟩) m
  exact ⟨⟨fun m => (s m).1, fun m => (s m).2, hdom C₁ hC₁, fun m => hdom (s m).1 (s m).2⟩,
    hRn C₁ hC₁, fun m => hRn (s m).1 (s m).2⟩

end Singularity.Charts.Tower
