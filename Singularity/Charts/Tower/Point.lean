/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Tower.Defs
import Singularity.Monomialization.Chart.ProductChart

/-!
# Points of product charts

The level sets of the tower live in the points of a product chart: for a chart `C` and a tuple `a` of `Ω`, the `k`-algebra maps from the ring of `productChart C a` to `Ω`. A point is centred at the coordinates of `C` followed by `a`.

## Main definitions

* `Tower.ChartPt C a`: the points of the product chart of `C` and `a`.
* `Tower.ptTuple hC a`: the coordinates of a regular local chart `C` followed by `a`, as elements of the ring of the product chart.
-/

open NNReal

universe u

namespace Singularity.Charts.Tower

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- The points of the product chart of `C` and `a`: the `k`-algebra maps from its ring to `Ω`. -/
abbrev ChartPt (C : Chart k κ) {N : ℕ} (a : Fin N → HahnSeries ℝ κ) : Type u :=
  (Monomialization.productChart C a).ring →ₐ[k] HahnSeries ℝ κ

/-- A coordinate of a regular local chart `C` lies in its ring. -/
theorem coord_mem_ring {L : IntermediateField k (HahnSeries ℝ κ)} {C : Chart k κ}
    (hC : IsRegularLocalChart L C) (i : C.Idx) : C.coord i ∈ C.ring := by
  rcases i with i | i | i
  · exact hC.z_mem i
  · exact hC.y_mem i
  · exact hC.w_mem i

/-- The centring tuple of the product chart of a regular local chart `C` and a tuple `a`: the coordinates of `C` followed by `a`, as elements of the ring of the product chart. -/
noncomputable def ptTuple {L : IntermediateField k (HahnSeries ℝ κ)} {C : Chart k κ}
    (hC : IsRegularLocalChart L C) {N : ℕ} (a : Fin N → HahnSeries ℝ κ) :
    C.Idx ⊕ Fin N → (Monomialization.productChart C a).ring :=
  Sum.elim (fun i => ⟨C.coord i, Monomialization.ring_le_productChart (coord_mem_ring hC i)⟩)
    fun j =>
      ⟨a j, Monomialization.mem_localRing_of_mem (Monomialization.mem_productChart_model j)⟩

@[simp]
theorem coe_ptTuple_inl {L : IntermediateField k (HahnSeries ℝ κ)} {C : Chart k κ}
    (hC : IsRegularLocalChart L C) {N : ℕ} (a : Fin N → HahnSeries ℝ κ) (i : C.Idx) :
    (ptTuple hC a (Sum.inl i) : HahnSeries ℝ κ) = C.coord i :=
  rfl

@[simp]
theorem coe_ptTuple_inr {L : IntermediateField k (HahnSeries ℝ κ)} {C : Chart k κ}
    (hC : IsRegularLocalChart L C) {N : ℕ} (a : Fin N → HahnSeries ℝ κ) (j : Fin N) :
    (ptTuple hC a (Sum.inr j) : HahnSeries ℝ κ) = a j :=
  rfl

/-- The inclusion of the ring of the product chart is centred at the coordinates of `C` followed by `a`. -/
example {L : IntermediateField k (HahnSeries ℝ κ)} {C : Chart k κ}
    (hC : IsRegularLocalChart L C) {N : ℕ} (a : Fin N → HahnSeries ℝ κ) :
    IsCentredPt (ptTuple hC a) (Monomialization.productChart C a).ring.val :=
  isCentredPt_val _ _

end Singularity.Charts.Tower
