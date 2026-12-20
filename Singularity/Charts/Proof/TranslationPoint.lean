/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.CorankDrop
import Singularity.Charts.Proof.DatumPolynomialModel
import Singularity.Charts.Proof.RescaledIntegral
import Singularity.Monomialization.Chart.LocalStructure
import Singularity.Monomialization.Chart.LogDual
import Singularity.Monomialization.Wild.TaylorMap

/-!
# The point of a coordinate translation

Steps 1 and 2 of the proof that the translations of a datum of Statement C have positive radius (Volume 10, Section 21.3, Question 21.3.1; part 2 of plan item SC-pos of #1435). Let `α` be a coordinate translation along the coordinate `ξ_l` of a regular local chart `σ` of `L`, with ring `R`.

**Step 1.** The coefficients of `α` preserve `R`: `coeff_e α(f) ∈ R` for `f ∈ R`. On the coordinates this is the definition of a coordinate translation, `α(ξ_l) = ξ_l + n_l X` and `α(ξ_m) = ξ_m`. The ring `R` is the local ring of `k[ξ, θ]` for a root `θ` of a polynomial over `k[ξ]` whose derivative at `θ` is a unit of `R`, and Hensel lifting (`Charts.rescaled_mem_ring_of_adjoin_roots`) carries the property from the generators to `R`.

**Step 2.** Every `b ∈ Ω` with `|b| < 1` gives the `k`-algebra map `Q_b : R → Ω`, `Q_b(f) = Σ_e coeff_e α(f) b^e`, the sum at `b` of the power series `α(f) ∈ R⟦X⟧` (`Monomialization.seriesEvalHom`). It moves each `f ∈ R` by at most `|b|`, it sends `ξ_l` to `ξ_l + n_l b` and fixes the other coordinates, and when `b` is a Gauss element of radius `s` over `L` it bounds each term: `|coeff_e α(f)| s^e ≤ |Q_b(f)|`. These are the inputs of the lifting of near points through a regular local chart (plan item SC-lift, part (c)).

## Main results

* `Charts.IsCoordinateTranslation.seriesCoeff_mem_ring`: Step 1.
* `Charts.IsCoordinateTranslation.point`: the map `Q_b : R → Ω`.
* `Charts.IsCoordinateTranslation.absVal_point_sub_le`: `|Q_b(f) - f| ≤ |b|`.
* `Charts.IsCoordinateTranslation.absVal_point_coord_sub_le`: `|Q_b(ξ_m) - ξ_m| ≤ δ |n_m|` for `|b| ≤ δ`.
* `Charts.IsCoordinateTranslation.absVal_seriesCoeff_mul_le_point`: the Gauss bound `|coeff_e α(f)| s^e ≤ |Q_b(f)|`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

universe u

namespace Singularity.Charts

open Monomialization

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {L : IntermediateField k (HahnSeries ℝ κ)}

section Restrict

variable {R : Subalgebra k (HahnSeries ℝ κ)}

/-- A `k`-algebra map `ψ : R → L⟦X⟧` whose coefficients lie in `R`, read as a map `R → R⟦X⟧`. -/
noncomputable def restrictCoeffs (ψ : R →ₐ[k] PowerSeries L)
    (hψ : ∀ f e, ((PowerSeries.coeff e (ψ f) : L) : HahnSeries ℝ κ) ∈ R) (f : R) :
    PowerSeries R :=
  PowerSeries.mk fun e => ⟨_, hψ f e⟩

theorem coe_coeff_restrictCoeffs (ψ : R →ₐ[k] PowerSeries L)
    (hψ : ∀ f e, ((PowerSeries.coeff e (ψ f) : L) : HahnSeries ℝ κ) ∈ R) (f : R) (e : ℕ) :
    ((PowerSeries.coeff e (restrictCoeffs ψ hψ f) : R) : HahnSeries ℝ κ) =
      ((PowerSeries.coeff e (ψ f) : L) : HahnSeries ℝ κ) := by
  rw [restrictCoeffs, PowerSeries.coeff_mk]

variable (ψ : R →ₐ[k] PowerSeries L)
  (hψ : ∀ f e, ((PowerSeries.coeff e (ψ f) : L) : HahnSeries ℝ κ) ∈ R)

private theorem restrictCoeffs_one : restrictCoeffs ψ hψ 1 = 1 :=
  PowerSeries.ext fun e => Subtype.ext <| by
    rw [coe_coeff_restrictCoeffs, map_one, PowerSeries.coeff_one, PowerSeries.coeff_one]
    split_ifs <;> rfl

private theorem restrictCoeffs_mul (f g : R) :
    restrictCoeffs ψ hψ (f * g) = restrictCoeffs ψ hψ f * restrictCoeffs ψ hψ g :=
  PowerSeries.ext fun e => Subtype.ext <| by
    rw [coe_coeff_restrictCoeffs, map_mul, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    simp only [AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul, coe_coeff_restrictCoeffs]

private theorem restrictCoeffs_zero : restrictCoeffs ψ hψ 0 = 0 :=
  PowerSeries.ext fun e => Subtype.ext <| by
    rw [coe_coeff_restrictCoeffs, map_zero, map_zero, map_zero, ZeroMemClass.coe_zero,
      ZeroMemClass.coe_zero]

private theorem restrictCoeffs_add (f g : R) :
    restrictCoeffs ψ hψ (f + g) = restrictCoeffs ψ hψ f + restrictCoeffs ψ hψ g :=
  PowerSeries.ext fun e => Subtype.ext <| by
    rw [coe_coeff_restrictCoeffs, map_add, map_add, map_add, AddMemClass.coe_add,
      AddMemClass.coe_add, coe_coeff_restrictCoeffs, coe_coeff_restrictCoeffs]

private theorem restrictCoeffs_algebraMap (c : k) :
    restrictCoeffs ψ hψ (algebraMap k R c) = algebraMap k (PowerSeries R) c :=
  PowerSeries.ext fun e => Subtype.ext <| by
    rw [coe_coeff_restrictCoeffs, AlgHom.commutes, PowerSeries.algebraMap_apply,
      PowerSeries.algebraMap_apply, PowerSeries.coeff_C, PowerSeries.coeff_C]
    split_ifs <;> rfl

/-- `restrictCoeffs` as a `k`-algebra map `R → R⟦X⟧`. -/
noncomputable def restrictCoeffsHom : R →ₐ[k] PowerSeries R where
  toFun := restrictCoeffs ψ hψ
  map_one' := restrictCoeffs_one ψ hψ
  map_mul' := restrictCoeffs_mul ψ hψ
  map_zero' := restrictCoeffs_zero ψ hψ
  map_add' := restrictCoeffs_add ψ hψ
  commutes' := restrictCoeffs_algebraMap ψ hψ

theorem restrictCoeffsHom_apply (f : R) : restrictCoeffsHom ψ hψ f = restrictCoeffs ψ hψ f :=
  rfl

end Restrict

/-- The inclusion `R ⊆ L` of a subalgebra of `Ω` contained in `L`, as a `k`-algebra map. -/
def subalgebraIncl {R : Subalgebra k (HahnSeries ℝ κ)} (hRL : (R : Set (HahnSeries ℝ κ)) ⊆ L) :
    R →ₐ[k] L where
  toFun f := ⟨f, hRL f.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

/-- A power series over a subalgebra `S` of `Ω` whose coefficients vanish from `N` on is summed at `x` by its partial sum below `N`. -/
theorem seriesEval_eq_truncEval {S : Subalgebra k (HahnSeries ℝ κ)}
    (hS : ∀ s ∈ S, absVal s ≤ 1) {x : HahnSeries ℝ κ} (hx : absVal x < 1) {g : PowerSeries S}
    {N : ℕ} (hg : ∀ e, N ≤ e → PowerSeries.coeff e g = 0) :
    seriesEval x g = truncEval x g N := by
  have hgN : g = (PowerSeries.trunc N g : PowerSeries S) := by
    refine PowerSeries.ext fun e => ?_
    rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc]
    split_ifs with he
    · rfl
    · exact hg e (not_lt.1 he)
  rw [truncEval, ← seriesEval_coe hS hx, ← hgN]

variable {C : Chart k κ} {l : C.Idx} {α : L →ₐ[k] PowerSeries L}

namespace IsCoordinateTranslation

section Coeffs

variable (hC : IsRegularLocalChart L C) (h : IsCoordinateTranslation L C l α)
include hC h

omit h in
/-- **Step 1 for a series with constant coefficient the identity.** If `v^e coeff_e α(ξ_m) ∈ R` for
every coordinate `ξ_m` of a regular local chart with ring `R`, then `v^e coeff_e α(f) ∈ R` for every
`f ∈ R`, by Hensel lifting. -/
theorem _root_.Singularity.Charts.IsRegularLocalChart.rescaled_mem_ring_of_coord
    (hα0 : ∀ f, PowerSeries.constantCoeff (α f) = f) (v : L)
    (hv : ∀ (m : C.Idx) (e : ℕ),
      (v : HahnSeries ℝ κ) ^ e * seriesCoeff L α e (C.coord m) ∈ C.ring)
    {f : HahnSeries ℝ κ} (hf : f ∈ C.ring) (e : ℕ) :
    (v : HahnSeries ℝ κ) ^ e * seriesCoeff L α e f ∈ C.ring := by
  obtain ⟨θ, -, hcoeff, hder, hReq⟩ := Monomialization.IsRegularLocalChart.exists_minpoly_root hC
  set F := IntermediateField.adjoin k (Set.range C.coord)
  set A := Algebra.adjoin k (insert θ (Set.range C.coord)) with hA
  let C₀ : Chart k κ := ⟨A, 0, 0, 0, Fin.elim0, Fin.elim0, Fin.elim0⟩
  have hR : C₀.ring = C.ring := hReq.symm
  have hRL : (C.ring : Set (HahnSeries ℝ κ)) ⊆ L := hC.model.localRing_subset
  have hAL : (C₀.model : Set (HahnSeries ℝ κ)) ⊆ L := fun x hx =>
    hRL (by rw [hReq]; exact mem_localRing_of_mem hx)
  have hsub : Algebra.adjoin k (Set.range C.coord) ≤ A :=
    Algebra.adjoin_mono (Set.subset_insert _ _)
  have hθA : θ ∈ A := Algebra.subset_adjoin (Set.mem_insert _ _)
  have key := rescaled_mem_ring_of_adjoin_roots (α := α.toRingHom) (v := v) (C := C₀)
    (fun f => hα0 f) (fun c => by
      rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes, PowerSeries.algebraMap_apply])
    hAL (S := Set.range C.coord) (Θ := {θ}) (by rw [Set.union_singleton]) ?_ ?_
    (by rw [hR]; exact hf) e
  · rw [hR] at key
    exact key
  · rintro _ ⟨m, rfl⟩ e
    rw [hR]
    exact hv m e
  · intro x hx
    rw [Set.mem_singleton_iff.1 hx]
    set P := (minpoly F θ).map (algebraMap F (HahnSeries ℝ κ)) with hP
    have hd : P.derivative.eval θ = Polynomial.aeval θ (Polynomial.derivative (minpoly F θ)) := by
      rw [hP, Polynomial.derivative_map, Polynomial.eval_map, ← Polynomial.aeval_def]
    have h1 : absVal (P.derivative.eval θ) = 1 := by rw [hd]; exact hder
    have hPc : ∀ i, P.coeff i ∈ Algebra.adjoin k (Set.range C.coord) := fun i => by
      rw [hP, Polynomial.coeff_map]
      exact hcoeff i
    have hmem : P.derivative.eval θ ∈ C₀.ring := by
      refine mem_localRing_of_mem ?_
      rw [Polynomial.eval_eq_sum_range]
      refine Subalgebra.sum_mem _ fun i _ => Subalgebra.mul_mem _ ?_ (Subalgebra.pow_mem _ hθA _)
      rw [Polynomial.coeff_derivative]
      exact Subalgebra.mul_mem _ (hsub (hPc _))
        (Subalgebra.add_mem _ (Subalgebra.natCast_mem _ _) (Subalgebra.one_mem _))
    refine ⟨P, hPc, ?_, hmem, fun h0 => ?_, inv_mem_localRing hmem h1⟩
    · rw [hP, Polynomial.eval_map, ← Polynomial.aeval_def, minpoly.aeval]
    · rw [h0, map_zero] at h1
      exact zero_ne_one h1

/-- **Step 1: the coefficients of a coordinate translation preserve the ring of the chart.** If `α`
is a coordinate translation along a coordinate of a regular local chart with ring `R`, then
`coeff_e α(f) ∈ R` for every `f ∈ R` and `e`. The ring `R` is the local ring of `k[ξ, θ]` for a root
`θ` of the minimal polynomial over `k(ξ)`, whose coefficients lie in `k[ξ]` and whose derivative at
`θ` has absolute value `1`; Hensel lifting carries the property from the coordinates to `R`. -/
theorem seriesCoeff_mem_ring {f : HahnSeries ℝ κ} (hf : f ∈ C.ring) (e : ℕ) :
    seriesCoeff L α e f ∈ C.ring := by
  simpa using hC.rescaled_mem_ring_of_coord h.constantCoeff_eq 1
    (fun m e => by simpa using (h.seriesCoeff_coord_mem hC m).1 e) hf e

omit h in
/-- The power series `α(f)` of `f ∈ R`, read in `R⟦X⟧`, when the coefficients of `α` keep the ring
`R` of the chart. -/
noncomputable def _root_.Singularity.Charts.IsRegularLocalChart.chartSeries
    (hR : ∀ f ∈ C.ring, ∀ e : ℕ, seriesCoeff L α e f ∈ C.ring) :
    C.ring →ₐ[k] PowerSeries C.ring :=
  restrictCoeffsHom (α.comp (subalgebraIncl hC.model.localRing_subset)) fun f e => by
    have := hR f f.2 e
    rwa [seriesCoeff, ofAmbient_of_mem (hC.model.localRing_subset f.2)] at this

/-- The power series `α(f)` of `f ∈ R`, read in `R⟦X⟧` (Step 1). -/
noncomputable def ringSeries : C.ring →ₐ[k] PowerSeries C.ring :=
  restrictCoeffsHom (α.comp (subalgebraIncl hC.model.localRing_subset)) fun f e => by
    have := seriesCoeff_mem_ring hC h f.2 e
    rwa [seriesCoeff, ofAmbient_of_mem (hC.model.localRing_subset f.2)] at this

omit h in
/-- The coefficients of `chartSeries` at `f` are those of `α(f)`. -/
theorem _root_.Singularity.Charts.IsRegularLocalChart.coe_coeff_chartSeries
    (hR : ∀ f ∈ C.ring, ∀ e : ℕ, seriesCoeff L α e f ∈ C.ring) (f : C.ring) (e : ℕ) :
    ((PowerSeries.coeff e (hC.chartSeries hR f) : C.ring) : HahnSeries ℝ κ) =
      seriesCoeff L α e f := by
  rw [seriesCoeff, ofAmbient_of_mem (hC.model.localRing_subset f.2)]
  exact coe_coeff_restrictCoeffs _ _ f e

theorem coe_coeff_ringSeries (f : C.ring) (e : ℕ) :
    ((PowerSeries.coeff e (ringSeries hC h f) : C.ring) : HahnSeries ℝ κ) =
      seriesCoeff L α e f := by
  exact hC.coe_coeff_chartSeries (fun _ => seriesCoeff_mem_ring hC h) f e

theorem coe_constantCoeff_ringSeries (f : C.ring) :
    ((PowerSeries.constantCoeff (ringSeries hC h f) : C.ring) : HahnSeries ℝ κ) = f := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coe_coeff_ringSeries, seriesCoeff,
    ofAmbient_of_mem (hC.model.localRing_subset f.2), PowerSeries.coeff_zero_eq_constantCoeff_apply,
    h.constantCoeff_eq]

end Coeffs

private theorem absVal_le_one_of_mem_ring (hC : IsRegularLocalChart L C) :
    ∀ s ∈ C.ring, absVal s ≤ 1 :=
  fun _ hs => hC.model.absVal_le_one hs

section Point

variable (hC : IsRegularLocalChart L C) (h : IsCoordinateTranslation L C l α)
  {b : HahnSeries ℝ κ} (hb : absVal b < 1)

/-- The point `Q_b(f) = Σ_e coeff_e α(f) b^e` on the ring `R` of the chart, for `|b| < 1`, when the
coefficients of `α` keep `R`. -/
noncomputable def _root_.Singularity.Charts.IsRegularLocalChart.chartPoint
    (hR : ∀ f ∈ C.ring, ∀ e : ℕ, seriesCoeff L α e f ∈ C.ring) :
    C.ring →ₐ[k] HahnSeries ℝ κ :=
  (seriesEvalHom (IsCoordinateTranslation.absVal_le_one_of_mem_ring hC) hb).comp (hC.chartSeries hR)

/-- **Step 2: the point `Q_b` of a coordinate translation.** For `|b| < 1`, the `k`-algebra map `Q_b : R → Ω`, `Q_b(f) = Σ_e coeff_e α(f) b^e`, on the ring `R` of the chart. -/
noncomputable def point : C.ring →ₐ[k] HahnSeries ℝ κ :=
  (seriesEvalHom (absVal_le_one_of_mem_ring hC) hb).comp (ringSeries hC h)

theorem point_apply (f : C.ring) : point hC h hb f = seriesEval b (ringSeries hC h f) :=
  rfl

/-- `chartPoint` moves each element of `R` by at most `|b|`, when `α(f)` has constant coefficient
`f`. -/
theorem _root_.Singularity.Charts.IsRegularLocalChart.absVal_chartPoint_sub_le
    (hα0 : ∀ f, PowerSeries.constantCoeff (α f) = f)
    (hR : ∀ f ∈ C.ring, ∀ e : ℕ, seriesCoeff L α e f ∈ C.ring) (f : C.ring) :
    absVal (hC.chartPoint hb hR f - (f : HahnSeries ℝ κ)) ≤ absVal b := by
  have := absVal_seriesEval_sub_constantCoeff_le
    (IsCoordinateTranslation.absVal_le_one_of_mem_ring hC) hb (hC.chartSeries hR f)
  rwa [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hC.coe_coeff_chartSeries, seriesCoeff,
    ofAmbient_of_mem (hC.model.localRing_subset f.2), PowerSeries.coeff_zero_eq_constantCoeff_apply,
    hα0] at this

/-- `Q_b` moves each element of `R` by at most `|b|`. -/
theorem absVal_point_sub_le (f : C.ring) : absVal (point hC h hb f - (f : HahnSeries ℝ κ)) ≤ absVal b := by
  exact hC.absVal_chartPoint_sub_le hb h.constantCoeff_eq (fun _ => seriesCoeff_mem_ring hC h) f

/-- `Q_b` moves each element of `R` by less than `1`. -/
theorem absVal_point_sub_lt_one (f : C.ring) : absVal (point hC h hb f - (f : HahnSeries ℝ κ)) < 1 :=
  (absVal_point_sub_le hC h hb f).trans_lt hb

/-- If the coefficients of `α(x)` vanish from degree `2` on, then `Q_b(x) = x + coeff_1 α(x) b`. -/
private theorem point_mk_eq (x : HahnSeries ℝ κ) (hx : x ∈ C.ring)
    (h2 : ∀ e, 2 ≤ e → seriesCoeff L α e x = 0) :
    point hC h hb ⟨x, hx⟩ = x + seriesCoeff L α 1 x * b := by
  have hc : ∀ e, ((PowerSeries.coeff e (ringSeries hC h ⟨x, hx⟩) : C.ring) :
      HahnSeries ℝ κ) = seriesCoeff L α e x :=
    coe_coeff_ringSeries hC h ⟨x, hx⟩
  have h0 : ((PowerSeries.coeff 0 (ringSeries hC h ⟨x, hx⟩) : C.ring) : HahnSeries ℝ κ) = x := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact coe_constantCoeff_ringSeries hC h ⟨x, hx⟩
  rw [point_apply, seriesEval_eq_truncEval (absVal_le_one_of_mem_ring hC) hb (N := 2)
    fun e he => Subtype.ext (by rw [hc]; exact h2 e he), truncEval_eq_sum]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, mul_one, pow_one]
  rw [h0, hc]

/-- `Q_b(ξ_l) = ξ_l + n_l b`. -/
theorem point_coord_self (hm : C.coord l ∈ C.ring) :
    point hC h hb ⟨C.coord l, hm⟩ = C.coord l + C.normalizer l * b := by
  rw [point_mk_eq hC h hb _ hm fun e he => by
      rw [h.seriesCoeff_coord hC]
      split_ifs <;> first | rfl | omega,
    h.seriesCoeff_coord hC]
  simp

/-- `Q_b(ξ_m) = ξ_m` for `m ≠ l`. -/
theorem point_coord_of_ne {m : C.Idx} (hml : m ≠ l) (hm : C.coord m ∈ C.ring) :
    point hC h hb ⟨C.coord m, hm⟩ = C.coord m := by
  rw [point_mk_eq hC h hb _ hm fun e he => by
      rw [h.seriesCoeff_coord hC]
      split_ifs <;> first | rfl | omega,
    h.seriesCoeff_coord hC]
  simp [hml]

/-- `Q_b` moves each coordinate `ξ_m` by at most `δ |n_m|` when `|b| ≤ δ`. -/
theorem absVal_point_coord_sub_le {δ : ℝ≥0} (hbδ : absVal b ≤ δ) (m : C.Idx)
    (hm : C.coord m ∈ C.ring) :
    absVal (point hC h hb ⟨C.coord m, hm⟩ - C.coord m) ≤ δ * absVal (C.normalizer m) := by
  rcases eq_or_ne m l with rfl | hml
  · rw [point_coord_self hC h hb hm, add_sub_cancel_left, map_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right hbδ zero_le
  · rw [point_coord_of_ne hC h hb hml hm, sub_self, map_zero]
    exact zero_le

/-- **The Gauss bound for `chartPoint`.** If `b` is a Gauss element of radius `s` over `L`, then
`|coeff_e α(f)| s^e ≤ |Q_b(f)|` for `f ∈ R`. -/
theorem _root_.Singularity.Charts.IsRegularLocalChart.absVal_seriesCoeff_mul_le_chartPoint
    (hR : ∀ f ∈ C.ring, ∀ e : ℕ, seriesCoeff L α e f ∈ C.ring) {s : ℝ≥0}
    (hu : IsGaussTuple L (fun _ : Fin 1 => b) fun _ => s) (f : C.ring) (e : ℕ) :
    absVal (seriesCoeff L α e f) * s ^ e ≤ absVal (hC.chartPoint hb hR f) := by
  have hbs : absVal b = s := hu.absVal_eq 0
  have hs : s < 1 := hbs ▸ hb
  have hRL : (C.ring : Set (HahnSeries ℝ κ)) ⊆ L := hC.model.localRing_subset
  set a : ℕ → L := fun d => PowerSeries.coeff d (α ⟨f, hRL f.2⟩) with ha
  have hac : ∀ d, seriesCoeff L α d f = (a d : HahnSeries ℝ κ) := fun d => by
    rw [seriesCoeff, ofAmbient_of_mem (hRL f.2)]
  rw [hac]
  rcases eq_or_ne (absVal (a e : HahnSeries ℝ κ) * s ^ e) 0 with h0 | h0
  · rw [h0]
    exact zero_le
  obtain ⟨n, hn⟩ := NNReal.exists_pow_lt_of_lt_one (pos_iff_ne_zero.2 h0) hs
  have heN : e < max n (e + 1) := lt_of_lt_of_le (Nat.lt_succ_self e) (le_max_right _ _)
  have hT := hu.le_absVal_sum a heN
  have htrunc : truncEval b (hC.chartSeries hR f) (max n (e + 1)) =
      ∑ d ∈ Finset.range (max n (e + 1)), (a d : HahnSeries ℝ κ) * b ^ d := by
    rw [truncEval_eq_sum]
    exact Finset.sum_congr rfl fun d _ => by rw [hC.coe_coeff_chartSeries, hac]
  have htail := absVal_truncEval_sub_seriesEval_le
    (IsCoordinateTranslation.absVal_le_one_of_mem_ring hC) hb (hC.chartSeries hR f) (max n (e + 1))
  have hpt : seriesEval b (hC.chartSeries hR f) = hC.chartPoint hb hR f := rfl
  rw [htrunc, hpt, hbs] at htail
  have hlt : absVal (∑ d ∈ Finset.range (max n (e + 1)), (a d : HahnSeries ℝ κ) * b ^ d -
      hC.chartPoint hb hR f) < absVal (a e : HahnSeries ℝ κ) * s ^ e :=
    htail.trans_lt ((pow_le_pow_of_le_one zero_le hs.le (le_max_left _ _)).trans_lt hn)
  refine hT.trans ?_
  have hmax := Valuation.map_add absVal
    (∑ d ∈ Finset.range (max n (e + 1)), (a d : HahnSeries ℝ κ) * b ^ d - hC.chartPoint hb hR f)
    (hC.chartPoint hb hR f)
  rw [sub_add_cancel] at hmax
  rcases le_max_iff.1 hmax with h1 | h1
  · exact absurd (hT.trans h1) (not_le.2 hlt)
  · exact h1

/-- **The Gauss bound.** If `b` is a Gauss element of radius `s` over `L`, each term of `Q_b(f)` is
bounded by `Q_b(f)`: `|coeff_e α(f)| s^e ≤ |Q_b(f)|` for `f ∈ R`. -/
theorem absVal_seriesCoeff_mul_le_point {s : ℝ≥0}
    (hu : IsGaussTuple L (fun _ : Fin 1 => b) fun _ => s) (f : C.ring) (e : ℕ) :
    absVal (seriesCoeff L α e f) * s ^ e ≤ absVal (point hC h hb f) := by
  exact hC.absVal_seriesCoeff_mul_le_chartPoint hb (fun _ => seriesCoeff_mem_ring hC h) hu f e

end Point

end IsCoordinateTranslation

end Singularity.Charts
