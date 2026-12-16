/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Tower.Point

/-!
# Maps between chart rings and points

The tower moves points between three kinds of rings: the chart subrings `chartSub K C` of a field
`K`, the rings of product charts, and their Henselian hulls. This file has the inclusions between
them and the restriction of a point of `K` to a chart subring.

## Main definitions

* `Chart.Dominates.ring_le`: the ring of a chart lies in the ring of a chart that dominates it.
* `Tower.chartSubIncl K h`: the inclusion of chart subrings of `K` when one chart ring lies in
  the other.
* `Tower.restrictPt P C`: a point of `K` restricted to the chart subring `chartSub K C`.
* `Tower.chartSubOfK K C`: the ground field `k` inside `chartSub K C`.
* `Tower.chartPtIncl K C a`: the inclusion of `chartSub K C` into the ring of the product chart
  of `C` and `a`.
* `Tower.aPt C a j` and `Tower.coordPt hC a l`: the entries of `a` and the coordinates of a
  regular local chart `C`, as elements of the ring of the product chart.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

universe u

namespace Singularity.Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- The ring of a chart lies in the ring of every chart that dominates it. -/
theorem Chart.Dominates.ring_le {C C' : Chart k κ} (h : C'.Dominates C) : C.ring ≤ C'.ring :=
  fun _ hx => h.1.1 hx

namespace Tower

/-- The inclusion `chartSub K C → chartSub K C'` when the ring of `C` lies in the ring of `C'`. -/
noncomputable def chartSubIncl (K : IntermediateField k (HahnSeries ℝ κ)) {C C' : Chart k κ}
    (h : C.ring ≤ C'.ring) : chartSub K C →+* chartSub K C' :=
  Subring.inclusion fun _ hf => mem_chartSub.mpr (h (mem_chartSub.mp hf))

@[simp]
theorem coe_chartSubIncl (K : IntermediateField k (HahnSeries ℝ κ)) {C C' : Chart k κ}
    (h : C.ring ≤ C'.ring) (f : chartSub K C) : (chartSubIncl K h f : K) = f :=
  rfl

/-- A point of `K` restricted to the chart subring `chartSub K C`. -/
noncomputable def restrictPt {K : IntermediateField k (HahnSeries ℝ κ)}
    (P : K →ₐ[k] HahnSeries ℝ κ) (C : Chart k κ) : chartSub K C →+* HahnSeries ℝ κ :=
  (P : K →+* HahnSeries ℝ κ).comp (chartSub K C).subtype

@[simp]
theorem restrictPt_apply {K : IntermediateField k (HahnSeries ℝ κ)}
    (P : K →ₐ[k] HahnSeries ℝ κ) (C : Chart k κ) (f : chartSub K C) :
    restrictPt P C f = P f :=
  rfl

/-- Restriction to a chart subring commutes with the inclusion of chart subrings. -/
theorem restrictPt_comp_chartSubIncl {K : IntermediateField k (HahnSeries ℝ κ)}
    (P : K →ₐ[k] HahnSeries ℝ κ) {C C' : Chart k κ} (h : C.ring ≤ C'.ring) :
    (restrictPt P C').comp (chartSubIncl K h) = restrictPt P C :=
  rfl

/-- The ground field `k` in the chart subring `chartSub K C`: the ring of a chart is a
`k`-subalgebra of `Ω`, so it holds the image of `k`. -/
noncomputable def chartSubOfK (K : IntermediateField k (HahnSeries ℝ κ)) (C : Chart k κ) :
    k →+* chartSub K C :=
  (algebraMap k K).codRestrict (chartSub K C) fun c => mem_chartSub.mpr (C.ring.algebraMap_mem c)

@[simp]
theorem coe_chartSubOfK (K : IntermediateField k (HahnSeries ℝ κ)) (C : Chart k κ) (c : k) :
    ((chartSubOfK K C c : K) : HahnSeries ℝ κ) = algebraMap k (HahnSeries ℝ κ) c :=
  rfl

theorem chartSubIncl_chartSubOfK (K : IntermediateField k (HahnSeries ℝ κ)) {C C' : Chart k κ}
    (h : C.ring ≤ C'.ring) (c : k) : chartSubIncl K h (chartSubOfK K C c) = chartSubOfK K C' c :=
  rfl

/-- The inclusion of the chart subring `chartSub K C` into the ring of the product chart of `C`
and `a`. -/
noncomputable def chartPtIncl (K : IntermediateField k (HahnSeries ℝ κ)) (C : Chart k κ) {N : ℕ}
    (a : Fin N → HahnSeries ℝ κ) : chartSub K C →+* (Monomialization.productChart C a).ring where
  toFun f := ⟨(f : K), Monomialization.ring_le_productChart (mem_chartSub.mp f.2)⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp]
theorem coe_chartPtIncl (K : IntermediateField k (HahnSeries ℝ κ)) (C : Chart k κ) {N : ℕ}
    (a : Fin N → HahnSeries ℝ κ) (f : chartSub K C) :
    (chartPtIncl K C a f : HahnSeries ℝ κ) = ((f : K) : HahnSeries ℝ κ) :=
  rfl

/-- The entry `a j` as an element of the ring of the product chart of `C` and `a`. -/
noncomputable def aPt (C : Chart k κ) {N : ℕ} (a : Fin N → HahnSeries ℝ κ) (j : Fin N) :
    (Monomialization.productChart C a).ring :=
  ⟨a j, Monomialization.mem_localRing_of_mem (Monomialization.mem_productChart_model j)⟩

@[simp]
theorem coe_aPt (C : Chart k κ) {N : ℕ} (a : Fin N → HahnSeries ℝ κ) (j : Fin N) :
    (aPt C a j : HahnSeries ℝ κ) = a j :=
  rfl

theorem ptTuple_inr {L : IntermediateField k (HahnSeries ℝ κ)} {C : Chart k κ}
    (hC : IsRegularLocalChart L C) {N : ℕ} (a : Fin N → HahnSeries ℝ κ) (j : Fin N) :
    ptTuple hC a (Sum.inr j) = aPt C a j :=
  rfl

/-- The coordinates `(z, y, w)` of a regular local chart `C` as elements of the ring of the
product chart of `C` and `a`. -/
noncomputable def coordPt {L : IntermediateField k (HahnSeries ℝ κ)} {C : Chart k κ}
    (hC : IsRegularLocalChart L C) {N : ℕ} (a : Fin N → HahnSeries ℝ κ) :
    C.Idx → (Monomialization.productChart C a).ring :=
  fun l => ⟨C.coord l, Monomialization.ring_le_productChart (by
    rcases l with i | j | l
    exacts [hC.z_mem i, hC.y_mem j, hC.w_mem l])⟩

@[simp]
theorem coe_coordPt {L : IntermediateField k (HahnSeries ℝ κ)} {C : Chart k κ}
    (hC : IsRegularLocalChart L C) {N : ℕ} (a : Fin N → HahnSeries ℝ κ) (l : C.Idx) :
    (coordPt hC a l : HahnSeries ℝ κ) = C.coord l :=
  rfl

theorem ptTuple_inl {L : IntermediateField k (HahnSeries ℝ κ)} {C : Chart k κ}
    (hC : IsRegularLocalChart L C) {N : ℕ} (a : Fin N → HahnSeries ℝ κ) (i : Fin C.r) :
    ptTuple hC a (Sum.inl i) = coordPt hC a (Sum.inl i) :=
  rfl

end Tower

end Singularity.Charts
