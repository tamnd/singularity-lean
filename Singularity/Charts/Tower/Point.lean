/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Tower.Defs
import Singularity.Charts.Proof.BallPointExtend
import Singularity.Monomialization.Chart.ProductChart

/-!
# Points of product charts

The level sets of the tower live in the points of a product chart: for a chart `C` and a tuple `a` of `Ω`, the `k`-algebra maps from the ring of `productChart C a` to `Ω`. A point is centred at the monomial coordinates of `C` followed by `a`.

## Main definitions

* `Tower.ChartPt C a`: the points of the product chart of `C` and `a`.
* `Tower.ptTuple hC a`: the monomial coordinates `z` of a regular local chart `C` followed by `a`, as elements of the ring of the product chart.
* `Tower.restrictChartPt π h`: a point of the product chart of `C'` restricted to the product chart of a chart `C` whose ring lies in the ring of `C'` (for instance when `C'` dominates `C`).
* `Tower.inclHens C a`: the inclusion of the ring of the product chart into `H(C, a)`.

## The choices

The centring tuple holds `z` and `a` only. The coordinates `w` and `a` have absolute value `1`, and a centred point of a dominating chart need not keep `|y_j|`, since `y_j` is in general not a monomial there.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

universe u

namespace Singularity.Charts.Tower

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- The points of the product chart of `C` and `a`: the `k`-algebra maps from its ring to `Ω`. -/
abbrev ChartPt (C : Chart k κ) {N : ℕ} (a : Fin N → HahnSeries ℝ κ) : Type u :=
  (Monomialization.productChart C a).ring →ₐ[k] HahnSeries ℝ κ

/-- The centring tuple of the product chart of a regular local chart `C` and a tuple `a`: the monomial coordinates of `C` followed by `a`, as elements of the ring of the product chart. -/
noncomputable def ptTuple {L : IntermediateField k (HahnSeries ℝ κ)} {C : Chart k κ}
    (hC : IsRegularLocalChart L C) {N : ℕ} (a : Fin N → HahnSeries ℝ κ) :
    Fin C.r ⊕ Fin N → (Monomialization.productChart C a).ring :=
  Sum.elim (fun i => ⟨C.z i, Monomialization.ring_le_productChart (hC.z_mem i)⟩)
    fun j =>
      ⟨a j, Monomialization.mem_localRing_of_mem (Monomialization.mem_productChart_model j)⟩

@[simp]
theorem coe_ptTuple_inl {L : IntermediateField k (HahnSeries ℝ κ)} {C : Chart k κ}
    (hC : IsRegularLocalChart L C) {N : ℕ} (a : Fin N → HahnSeries ℝ κ) (i : Fin C.r) :
    (ptTuple hC a (Sum.inl i) : HahnSeries ℝ κ) = C.z i :=
  rfl

@[simp]
theorem coe_ptTuple_inr {L : IntermediateField k (HahnSeries ℝ κ)} {C : Chart k κ}
    (hC : IsRegularLocalChart L C) {N : ℕ} (a : Fin N → HahnSeries ℝ κ) (j : Fin N) :
    (ptTuple hC a (Sum.inr j) : HahnSeries ℝ κ) = a j :=
  rfl

/-- The inclusion of the ring of the product chart is centred at the monomial coordinates of `C` followed by `a`. -/
example {L : IntermediateField k (HahnSeries ℝ κ)} {C : Chart k κ}
    (hC : IsRegularLocalChart L C) {N : ℕ} (a : Fin N → HahnSeries ℝ κ) :
    IsCentredPt (ptTuple hC a) (Monomialization.productChart C a).ring.val :=
  isCentredPt_val _ _

/-- If the ring of `C` lies in the ring of `C'`, the ring of the product chart of `C` and `a` lies in that of `C'` and `a`. The model of `C` lies in the ring of `C'`, hence in the local ring of the model of `C'` with `a` adjoined. -/
theorem productChart_ring_le {C C' : Chart k κ} (h : C.ring ≤ C'.ring) {N : ℕ}
    (a : Fin N → HahnSeries ℝ κ) :
    (Monomialization.productChart C a).ring ≤ (Monomialization.productChart C' a).ring := by
  refine Monomialization.localRing_le_localRing (Algebra.adjoin_le ?_)
  rintro x (hx | ⟨j, rfl⟩)
  · exact Monomialization.localRing_le_localRing
      (fun y hy => Monomialization.mem_localRing_of_mem
        (Monomialization.model_le_productChart (C := C') (a := a) hy))
      (h (Monomialization.mem_localRing_of_mem hx))
  · exact Monomialization.mem_localRing_of_mem (Monomialization.mem_productChart_model j)

/-- The restriction of a point of the product chart of `C'` to the product chart of a chart `C` whose ring lies in the ring of `C'`. When `C'` dominates `C`, the inclusion is `fun _ hx => h.1.1 hx`. -/
noncomputable def restrictChartPt {C C' : Chart k κ} {N : ℕ} {a : Fin N → HahnSeries ℝ κ}
    (π : ChartPt C' a) (h : C.ring ≤ C'.ring) : ChartPt C a :=
  π.comp (Subalgebra.inclusion (productChart_ring_le h a))

@[simp]
theorem restrictChartPt_apply {C C' : Chart k κ} {N : ℕ} {a : Fin N → HahnSeries ℝ κ}
    (π : ChartPt C' a) (h : C.ring ≤ C'.ring) (f : (Monomialization.productChart C a).ring) :
    restrictChartPt π h f = π ⟨f, productChart_ring_le h a f.2⟩ :=
  rfl

noncomputable example {C C' : Chart k κ} {N : ℕ} {a : Fin N → HahnSeries ℝ κ} (π : ChartPt C' a)
    (h : C'.Dominates C) : ChartPt C a :=
  restrictChartPt π fun _ hx => h.1.1 hx

/-- The inclusion of the ring of the product chart of `C` and `a` into `H(C, a)`. -/
noncomputable def inclHens (C : Chart k κ) {N : ℕ} (a : Fin N → HahnSeries ℝ κ) :
    (Monomialization.productChart C a).ring →+* chartHenselSubring C a :=
  ((Monomialization.productChart C a).ring.val : _ →+* HahnSeries ℝ κ).codRestrict
    (chartHenselSubring C a) fun f => chartBaseRing_le_chartHenselSubring f.2

@[simp]
theorem coe_inclHens (C : Chart k κ) {N : ℕ} (a : Fin N → HahnSeries ℝ κ)
    (f : (Monomialization.productChart C a).ring) :
    (inclHens C a f : HahnSeries ℝ κ) = f :=
  rfl

end Singularity.Charts.Tower
