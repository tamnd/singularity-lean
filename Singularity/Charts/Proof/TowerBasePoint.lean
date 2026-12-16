/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.Chart.ProductChartExt
import Singularity.Charts.Tower.ChartTowerEq
import Singularity.Charts.Tower.TowerData

/-!
# The inclusion point of a tower

For a tower record `R`, the base point is the inclusion of the ring of the product chart of `C₂`
and `a`, restricted to the product chart of `C₁`. It lies in the sixth level, the family moves
send it to the flows, and a zero of a twist system gives the pushed twist relation at it.
Along the way, this file gives the extension of points to `H(C, a)` at the inclusion and after
an isometry, and the equality of points of a product chart from their values on the chart ring.

## Main statements

* `Tower.chartPt_ext`: points of the product chart of a regular local chart `C` of `L` that agree
  on the ring of `C` in `L` and at `a` are equal.
* `Tower.extendToHensel_val`: the extension of the inclusion is the inclusion of `H(C, a)`.
* `Tower.extendToHensel_comp`: the extension commutes with an isometry of `Ω`.
* `Tower.IsCentredPt.comp_isometry`: an isometry of `Ω` keeps a point centred.
* `Tower.TowerData.basePt`, `Tower.TowerData.basePt_mem_lev`, `Tower.TowerData.mφ_basePt`,
  `Tower.TowerData.psi_basePt`: the base point, its level, its family moves and its twist
  relation.

## The proofs

The extension is unique among local contractions (`Tower.extendToHensel_eq`). If the inclusion
has an extension at all, then `|a_i| ≤ 1`, so the inclusion of `H(C, a)` is a local contraction
and is that extension; otherwise the chosen extension is the inclusion by definition. The rest
reads the clauses `lev_six`, `mφ_pull` and `psi_def` of the record at the inclusion.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

universe u

namespace Singularity.Charts.Tower

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ] {N : ℕ}
  {a : Fin N → HahnSeries ℝ κ}

section Points

variable {L : IntermediateField k (HahnSeries ℝ κ)} {C : Chart k κ}

/-- Two points of the product chart of a regular local chart `C` of `L` and `a` that agree on the
ring of `C` in `L` and at each `a_j` are equal. -/
theorem chartPt_ext (hC : IsRegularLocalChart L C) {π π' : ChartPt C a}
    (hL : ∀ f : chartSub L C, π (chartPtIncl L C a f) = π' (chartPtIncl L C a f))
    (ha : ∀ j, π (aPt C a j) = π' (aPt C a j)) : π = π' := by
  refine Monomialization.productChart_algHom_ext (fun x hx => ?_) fun j x hx => ?_
  · have hxR : (x : HahnSeries ℝ κ) ∈ C.ring := Monomialization.mem_localRing_of_mem hx
    exact hL ⟨⟨x, hC.model.2.1 hx⟩, hxR⟩
  · rw [show x = aPt C a j from Subtype.ext hx]
    exact ha j

/-- The extension of the inclusion of the product chart of a regular local chart `C` to `H(C, a)`
is the inclusion of `H(C, a)`. -/
theorem extendToHensel_val (hC : IsRegularLocalChart L C) :
    extendToHensel (Monomialization.productChart C a).ring.val =
      (chartHenselSubring C a).subtype := by
  classical
  by_cases hex : ∃ π' : chartHenselSubring C a →+* HahnSeries ℝ κ, IsLocalContraction π' ∧
      ∀ f, π' (inclHens C a f) = (Monomialization.productChart C a).ring.val f
  · have ha : ∀ i, absVal (a i) ≤ 1 := fun i => by
      obtain ⟨σ, hσ, hσπ⟩ := hex
      have h := hσ.1 (inclHens C a (aPt C a i))
      rw [hσπ] at h
      exact h
    exact extendToHensel_eq _ _ (hC.isLocalContraction_subtype ha) fun _ => rfl
  · rw [extendToHensel, dite_eq_right hex]

end Points

/-- If the point `π` of the product chart has an extension to `H(C, a)` that is a local
contraction, then for an isometry `j` of `Ω` the extension of `j ∘ π` is `j` after the extension
of `π`. -/
theorem extendToHensel_comp {C : Chart k κ} {π : ChartPt C a}
    (hπ : ∃ π' : chartHenselSubring C a →+* HahnSeries ℝ κ, IsLocalContraction π' ∧
      ∀ f, π' (inclHens C a f) = π f)
    (j : HahnSeries ℝ κ →ₐ[k] HahnSeries ℝ κ) (hj : ∀ z, absVal (j z) = absVal z) :
    extendToHensel (j.comp π) =
      (j : HahnSeries ℝ κ →+* HahnSeries ℝ κ).comp (extendToHensel π) := by
  obtain ⟨h1, h2⟩ := extendToHensel_spec hπ
  refine extendToHensel_eq _ _ ⟨fun x => ?_, fun x hx => ?_⟩ fun f => ?_
  · exact (hj _).trans_le (h1.1 x)
  · exact (hj _).trans_lt (h1.2 x hx)
  · exact congrArg j (h2 f)

/-- An isometry `j` of `Ω` keeps a point centred: if `π` is centred for `x`, so is `j ∘ π`. -/
theorem IsCentredPt.comp_isometry {B : Subalgebra k (HahnSeries ℝ κ)} {ι : Type*} {x : ι → B}
    {π : B →ₐ[k] HahnSeries ℝ κ} (hπ : IsCentredPt x π) (j : HahnSeries ℝ κ →ₐ[k] HahnSeries ℝ κ)
    (hj : ∀ z, absVal (j z) = absVal z) : IsCentredPt x (j.comp π) :=
  ⟨fun f h => (hj _).trans_le (hπ.1 f h), fun f h => (hj _).trans_lt (hπ.2.1 f h),
    fun i => (hj _).trans (hπ.2.2 i)⟩

namespace TowerData

open Letter

variable {p : ℕ} {K : IntermediateField k (HahnSeries ℝ κ)} {n : ℕ}
  {FF : Fin n → Bridge.IsometricFamily K a} {nA : ℕ} {ℓA : Fin nA → HenselianPointAction K 1}
  (R : TowerData p K a FF ℓA)

/-- The base point of a tower record: the inclusion of the ring of the product chart of `C₂`,
restricted to the product chart of `C₁`. -/
noncomputable def basePt : ChartPt R.C₁ a :=
  restrictChartPt (Monomialization.productChart R.C₂ a).ring.val (R.h₂ true).dom.ring_le

@[simp]
theorem basePt_apply (f : (Monomialization.productChart R.C₁ a).ring) :
    R.basePt f = (f : HahnSeries ℝ κ) :=
  (restrictChartPt_apply (Monomialization.productChart R.C₂ a).ring.val _ f).trans
    ((Subalgebra.val_apply _ _).trans (Subtype.coe_mk _ _))

/-- The base point lies in the sixth level. -/
theorem basePt_mem_lev : R.basePt ∈ R.Lev 6 :=
  R.lev_six (Monomialization.productChart R.C₂ a).ring.val (isCentredPt_val _ _)

/-- The family move of the base point is the flow: `mφ t b` at the base point sends `f` to the
flow of the family `t` in the direction `b`. -/
theorem mφ_basePt (t : Fin n) (b : Bool) (f : (Monomialization.productChart R.C₁ a).ring) :
    R.mφ t b R.basePt f = (FF t).flow b f :=
  (R.mφ_pull (Monomialization.productChart R.C₂ a).ring.val (isCentredPt_val _ _) t b f
    ⟨_, flow_mem_chartHenselSubring (FF t) b (R.g_mem t b) f.2⟩ rfl).trans
    (RingHom.congr_fun (extendToHensel_val R.mono.2.1.toIsRegularLocalChart) _)

/-- A zero `(s, s′)` of the twist system of the family `t` gives the pushed twist relation at the
base point. -/
theorem psi_basePt (t : Fin n) {s s' : Fin R.e → HahnSeries ℝ κ}
    (h : ∀ i, MvPolynomial.eval (Sum.elim s s') (twistPoly p (R.c t) i) = 0) :
    R.Psi t R.basePt s s' :=
  (R.psi_def (Monomialization.productChart R.C₂ a).ring.val (isCentredPt_val _ _) id
    (fun f => (RingHom.congr_fun (extendToHensel_val R.mono.2.1.toIsRegularLocalChart) f).symm)
    t s s').1 h

end TowerData

end Singularity.Charts.Tower
