/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.LevelShift

/-!
# The level chart tower

Item LC3b of the proof of Statement C. A level chart of `L(x)` over a first level `C₁` is reached from `C₁` by level steps at the level coordinate, toric refinements and admissible shifts of the level coordinate. Every level chart is a monomial chart of `L(x)` whose ring contains that of `C₁`, keeps the monomials and adapted monomials of `C₁`, and has monomial denominators over `A[x]` when the base chart `C` has them over `A`. An automorphism stable at `C₁` stays stable along the tower, as long as each level step moves the level coordinate by a factor in `H`.

## Main results

* `Charts.IsLevelChart`: the level charts over a first level.
* `Charts.IsLevelChart.isMonomialChart`, `Charts.IsLevelChart.ring_le`, `Charts.IsLevelChart.isMonomial` and `Charts.IsLevelChart.isAdapted`: what the tower keeps.
* `Charts.IsLevelChart.hasMonomialDenominators`: monomial denominators over `A[x]` along the tower.
* `Charts.IsLevelChart.isStableAt`: stability along the tower.
-/

universe u

namespace Singularity.Charts

open Monomialization

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {L : IntermediateField k (HahnSeries ℝ κ)}

/-- `C'` is a level chart of `L(x)` over the first level `C₁`, with level coordinate `y_j`. The constructors are the first level itself, a level step at the level coordinate, a toric refinement over `L(x)`, and an admissible shift of the level coordinate. -/
inductive IsLevelChart (L : IntermediateField k (HahnSeries ℝ κ)) (x : HahnSeries ℝ κ)
    (C₁ : Chart k κ) (j₁ : Fin C₁.c) : (C' : Chart k κ) → Fin C'.c → Prop
  | base : IsLevelChart L x C₁ j₁ C₁ j₁
  | step {C' : Chart k κ} {j : Fin C'.c} {N : ℕ} {ν : Fin C'.r → ℤ}
      {h : Polynomial (HahnSeries ℝ κ)} {ζ : Fin C'.r → HahnSeries ℝ κ}
      {w' : Fin C'.s → HahnSeries ℝ κ} (hC' : IsLevelChart L x C₁ j₁ C' j)
      (hX : IsLevelStepData C' j N ν h ζ w') :
      IsLevelChart L x C₁ j₁ (levelChartStep C' j N ν h ζ w') j
  | refine {C' : Chart k κ} {j : Fin C'.c} {z' : Fin C'.r → HahnSeries ℝ κ}
      {w' : Fin C'.s → HahnSeries ℝ κ} {M : Matrix (Fin C'.r) (Fin C'.r) ℕ}
      (hC' : IsLevelChart L x C₁ j₁ C' j)
      (hT : IsToricRefinement (adjoinTuple L ![x]) C' z' w' M) :
      IsLevelChart L x C₁ j₁ (C'.refine z' w') j
  | shift {C' : Chart k κ} {j : Fin C'.c} {ρ : HahnSeries ℝ κ}
      (hC' : IsLevelChart L x C₁ j₁ C' j) (hρ : IsShiftAdmissible C' j ρ) :
      IsLevelChart L x C₁ j₁ (C'.shiftY j ρ) j

namespace IsLevelChart

variable {C : Chart k κ} {x : HahnSeries ℝ κ} {C₁ C' : Chart k κ} {j₁ : Fin C₁.c} {j : Fin C'.c}

/-- Every level chart is a monomial chart of `L(x)`. -/
theorem isMonomialChart (hF : IsFirstLevel L C x C₁ j₁) (hL : IsLevelChart L x C₁ j₁ C' j) :
    IsMonomialChart (adjoinTuple L ![x]) C' := by
  induction hL with
  | base => exact hF.isMonomialChart
  | step _ hX ih => exact hX.isMonomialChart ih
  | refine _ hT ih => exact hT.isMonomialChart ih
  | shift _ hρ ih => exact isMonomialChart_shiftY ih hρ

/-- Rings only grow along the tower. -/
theorem ring_le (hL : IsLevelChart L x C₁ j₁ C' j) : C₁.ring ≤ C'.ring := by
  induction hL with
  | base => exact le_rfl
  | step _ _ ih => exact ih.trans (by rw [ring_levelChartStep]; exact ring_le_exchangeChart)
  | refine _ _ ih => exact ih.trans (Chart.ring_subset_refine _ _ _)
  | shift _ _ ih => exact ih

/-- Monomials of the first level stay monomials along the tower. -/
theorem isMonomial (hF : IsFirstLevel L C x C₁ j₁) (hL : IsLevelChart L x C₁ j₁ C' j)
    {ψ : HahnSeries ℝ κ} (hψ : IsMonomial C₁ ψ) : IsMonomial C' ψ := by
  induction hL with
  | base => exact hψ
  | step _ hX ih => exact hX.isMonomial_of_isMonomial ih
  | refine hC' hT ih => exact hT.isMonomial (isMonomialChart hF hC') ih
  | shift _ _ ih => exact ih

/-- Adapted monomials of the first level stay adapted along the tower. -/
theorem isAdapted (hF : IsFirstLevel L C x C₁ j₁) (hL : IsLevelChart L x C₁ j₁ C' j)
    {ψ : HahnSeries ℝ κ} (hψ : IsAdapted C₁ ψ) : IsAdapted C' ψ := by
  induction hL with
  | base => exact hψ
  | step hC' hX ih => exact hX.isAdapted (isMonomialChart hF hC') ih
  | refine hC' hT ih => exact hT.isAdapted (isMonomialChart hF hC') ih
  | shift _ _ ih => exact ih

/-- **Monomial denominators over `A[x]` along the tower.** If `C` has monomial denominators over `A`, every level chart has monomial denominators over `B = A[x]`. A level step gives them over `B[y_j]`, and `y_j` has a monomial multiplier in `B`, since `y_j` lies in the ring of the chart before the step. -/
theorem hasMonomialDenominators (hF : IsFirstLevel L C x C₁ j₁)
    (hL : IsLevelChart L x C₁ j₁ C' j) {A : Subalgebra k (HahnSeries ℝ κ)}
    (hA : HasMonomialDenominators C (A : Set (HahnSeries ℝ κ))) :
    HasMonomialDenominators C' (Algebra.adjoin k ((A : Set (HahnSeries ℝ κ)) ∪ {x})) := by
  induction hL with
  | base => exact hF.hasMonomialDenominators A hA
  | step hC' hX ih =>
    have hS := (isMonomialChart hF hC')
    exact hasMonomialDenominators_of_adjoin_singleton (hX.isMonomialChart hS).z_ne_zero ih
      (hS.y_mem _) (fun _ => hX.isMonomial_of_isMonomial)
      (ih.1.trans (by rw [ring_levelChartStep]; exact ring_le_exchangeChart))
      (hX.hasMonomialDenominators hS ih)
  | refine hC' hT ih =>
    exact hT.hasMonomialDenominators_of (A := (Algebra.adjoin k
      ((A : Set (HahnSeries ℝ κ)) ∪ {x})).toSubring) (isMonomialChart hF hC') ih
  | shift _ _ ih => exact ih

variable {n : ℕ} {a : Fin n → HahnSeries ℝ κ} {g : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ}

/-- **Stability along the tower.** Suppose `g` is stable at the first level `C₁`, and at each level chart where `g` is stable it moves the level coordinate by a factor in that chart's `H`. Then `g` is stable at every level chart. -/
theorem isStableAt (hF : IsFirstLevel L C x C₁ j₁) (hL : IsLevelChart L x C₁ j₁ C' j)
    (hg : IsIsometric g) (hst : IsStableAt C₁ a g)
    (hstep : ∀ (C'' : Chart k κ) (j'' : Fin C''.c), IsLevelChart L x C₁ j₁ C'' j'' →
      IsStableAt C'' a g → g (C''.y j'') / C''.y j'' ∈ chartHensel C'' a) :
    IsStableAt C' a g := by
  induction hL with
  | base => exact hst
  | step hC' hX ih => exact hX.isStableAt (isMonomialChart hF hC') hg ih (hstep _ _ hC' ih)
  | refine hC' hT ih => exact ih.toricRefinement hT (isMonomialChart hF hC').z_ne_zero hg
  | shift _ _ ih => exact isStableAt_shiftY ih

end IsLevelChart

end Singularity.Charts
