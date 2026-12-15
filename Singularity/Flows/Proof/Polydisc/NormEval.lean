/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Level.CompMul
import Singularity.Flows.Proof.PBasis.NormForm

/-!
# Valued sums and evaluation over an ultrametric normed field

The level files of the proof of Statement F (issue #1434) sum families and compose power series
for a real valuation `w` of a field: a family has the sum `y` (`Singularity.Polydisc.HasValuedSum`)
when its finite partial sums tend to `y`, and the composition `f ∘ δ`
(`Singularity.Polydisc.comp`) is taken coefficientwise with such sums, so the `δ_m` may have
nonzero constant terms. This file treats the norm valuation `NormedField.valuation` of an
ultrametric normed field `K`, whose value at `x` is `‖x‖₊`. There a valued sum is a sum in the
topology of the norm, so the value of a series at a point is `Singularity.Polydisc.eval` and the
coefficients of `f ∘ δ` are the sums `∑' v, a_v (δ^v)_u`. The second part evaluates bounded series
on the open unit polydisc of finitely many variables.

## Main results

* `Singularity.Polydisc.hasValuedSum_valuation_iff`, `Singularity.Polydisc.valuedSum_valuation`:
  valued sums for the norm valuation are sums, and `valuedSum` is `tsum`.
* `Singularity.Polydisc.valueAt_valuation`, `Singularity.Polydisc.coeff_comp_valuation`: values at
  points and coefficients of compositions as `tsum`s.
* `Singularity.Polydisc.summable_coeff_comp`: over a complete field these families are summable when
  the `δ_m` are integral with constant terms in the open unit disc and `f` is bounded.
* `Singularity.Polydisc.eval_add_of_isBoundedSeries`,
  `Singularity.Polydisc.eval_mul_of_isBoundedSeries` and their companions: evaluation of bounded
  series on the open unit polydisc is a ring map.
* `Singularity.Polydisc.norm_eval_le_supNorm`: `‖f(x)‖ ≤ |f|` on the closed unit polydisc.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries Filter Topology NNReal

noncomputable section

namespace Singularity.Polydisc

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

section Sum

variable {ι : Type*} {g : ι → K} {y : K}

/-- For the norm valuation, a valued sum is a sum in the topology of the norm. -/
theorem hasValuedSum_valuation_iff :
    HasValuedSum (NormedField.valuation (K := K)) g y ↔ HasSum g y := by
  classical
  rw [HasSum, SummationFilter.unconditional_filter, Metric.tendsto_atTop]
  refine ⟨fun h ε hε => ?_, fun h ε hε => ?_⟩
  · obtain ⟨S, hS⟩ := h ε.toNNReal (Real.toNNReal_pos.2 hε)
    refine ⟨S, fun T hT => ?_⟩
    rw [dist_eq_norm']
    exact (NNReal.coe_lt_coe.2 (hS T hT)).trans_eq (Real.coe_toNNReal _ hε.le)
  · obtain ⟨S, hS⟩ := h ε (NNReal.coe_pos.2 hε)
    refine ⟨S, fun T hT => NNReal.coe_lt_coe.1 ?_⟩
    have hT' := hS T hT
    rw [dist_eq_norm'] at hT'
    exact hT'

/-- For the norm valuation, `valuedSum` is the sum `∑'`: both are `0` for a family without a sum. -/
theorem valuedSum_valuation (g : ι → K) :
    valuedSum (NormedField.valuation (K := K)) g = ∑' i, g i := by
  by_cases hg : Summable g
  · exact (hasValuedSum_valuation_iff.2 hg.hasSum).valuedSum_eq
  · rw [tsum_eq_zero_of_not_summable hg, valuedSum]
    split_ifs with hex
    · exact absurd ⟨_, hasValuedSum_valuation_iff.1 hex.choose_spec⟩ hg
    · rfl

/-- For the norm valuation, a family tends to `0` exactly when it tends to `0` along the cofinite
filter. -/
theorem tendsToZero_valuation_iff :
    TendsToZero (NormedField.valuation (K := K)) g ↔ Tendsto g cofinite (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  refine ⟨fun h ε hε => ?_, fun h ε hε => ?_⟩
  · refine eventually_cofinite.2 ((h _ (Real.toNNReal_pos.2 hε)).subset fun i hi => ?_)
    rw [Set.mem_ofPred_eq, dist_zero_right, not_lt] at hi
    exact Real.toNNReal_le_iff_le_coe.2 hi
  · refine (eventually_cofinite.1 (h ε (NNReal.coe_pos.2 hε))).subset fun i hi => ?_
    rw [Set.mem_ofPred_eq, dist_zero_right, not_lt]
    exact NNReal.coe_le_coe.2 hi

/-- For the norm valuation, integral coefficients are coefficients of norm at most `1`. -/
theorem hasIntegralCoeffs_valuation_iff {σ : Type*} {f : MvPowerSeries σ K} :
    HasIntegralCoeffs (NormedField.valuation (K := K)) f ↔ ∀ u, ‖coeff u f‖ ≤ 1 := by
  simp [HasIntegralCoeffs, NormedField.valuation_apply, ← NNReal.coe_le_coe]

/-- For the norm valuation, the open unit polydisc is given by `‖z_i‖ < 1`. -/
theorem inOpenUnitPolydisc_valuation_iff {σ : Type*} {z : σ → K} :
    InOpenUnitPolydisc (NormedField.valuation (K := K)) z ↔ ∀ i, ‖z i‖ < 1 := by
  simp [InOpenUnitPolydisc, NormedField.valuation_apply, ← NNReal.coe_lt_coe]

/-- For the norm valuation, the value of a series at a point is `Singularity.Polydisc.eval`. -/
theorem valueAt_valuation {σ : Type*} (z : σ → K) (f : MvPowerSeries σ K) :
    valueAt (NormedField.valuation (K := K)) z f = eval z f := by
  by_cases h : Summable (evalTerm f z)
  · exact HasValueAt.valueAt_eq (hasValuedSum_valuation_iff.2 h.hasSum)
  · rw [eval, tsum_eq_zero_of_not_summable h, valueAt]
    split_ifs with hex
    · exact absurd ⟨_, hasValuedSum_valuation_iff.1 hex.choose_spec⟩ h
    · rfl

end Sum

section Comp

variable {j : ℕ}

/-- For the norm valuation, the coefficient of `f ∘ δ` at `u` is the sum `∑' v, a_v (δ^v)_u`. -/
theorem coeff_comp_valuation (δ : Fin j → MvPowerSeries (Fin j) K) (f : MvPowerSeries (Fin j) K)
    (u : Fin j →₀ ℕ) :
    coeff u (comp NormedField.valuation δ f) =
      ∑' v : Fin j →₀ ℕ, coeff v f * coeff u (v.prod fun i e => δ i ^ e) :=
  valuedSum_valuation _

/-- Over a complete field, the terms `a_v (δ^v)_u` of a coefficient of `f ∘ δ` are summable when the
`δ_m` are integral with constant terms in the open unit disc and `f` is bounded. -/
theorem summable_coeff_comp [CompleteSpace K] {δ : Fin j → MvPowerSeries (Fin j) K}
    (hδ : ∀ m, HasIntegralCoeffs NormedField.valuation (δ m))
    (hδ0 : ∀ m, ‖constantCoeff (δ m)‖ < 1) {f : MvPowerSeries (Fin j) K} (hf : IsBoundedSeries f)
    (u : Fin j →₀ ℕ) :
    Summable fun v : Fin j →₀ ℕ => coeff v f * coeff u (v.prod fun i e => δ i ^ e) :=
  NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero <| tendsToZero_valuation_iff.1 <|
    tendsToZero_coeff_comp hδ (inOpenUnitPolydisc_valuation_iff.2 fun m => hδ0 m)
      (isUnitBounded_valuation_iff.2 hf) u

end Comp

section Eval

variable {σ : Type*} {f g : MvPowerSeries σ K} {x : σ → K}

/-- On the closed unit polydisc the value of a bounded series has norm at most its sup norm. -/
theorem norm_eval_le_supNorm (hx : ∀ i, ‖x i‖ ≤ 1) (hf : IsBoundedSeries f) :
    ‖eval x f‖ ≤ supNorm f :=
  IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (supNorm_nonneg f) fun t => by
    have hm : ‖monomialValue x t‖ ≤ 1 := (norm_monomialValue_le (r := 1) hx t).trans_eq (by
      simp [Finsupp.prod])
    rw [evalTerm, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hm).trans (norm_coeff_le_supNorm hf t)

variable [Finite σ]

/-- A point of the open unit polydisc in finitely many variables lies on a polydisc of constant
radius `s < 1`, and every bounded series is restricted on it. -/
theorem exists_radius_of_norm_lt_one (hx : ∀ i, ‖x i‖ < 1) :
    ∃ s : ℝ, 0 < s ∧ x ∈ polydisc (fun _ => s) ∧
      ∀ f : MvPowerSeries σ K, IsBoundedSeries f →
        IsGaussRestricted (normSeminorm K) (fun _ => s) f := by
  have := Fintype.ofFinite σ
  obtain ⟨r, hr1, hr⟩ := (inOpenUnitPolydisc_valuation_iff.2 hx).exists_le
  have hs1 : max (r : ℝ) (1 / 2) < 1 := max_lt (NNReal.coe_lt_one.2 hr1) (by norm_num)
  refine ⟨max r (1 / 2), by positivity, fun i => ?_, fun f hf => ?_⟩
  · have := hr i
    rw [NormedField.valuation_apply, ← NNReal.coe_le_coe, coe_nnnorm] at this
    exact this.trans (le_max_left _ _)
  · simpa using hf.isGaussRestricted_mul_radius (by positivity) hs1

variable [CompleteSpace K]

/-- Over a complete field the terms of a bounded series at a point of the open unit polydisc are
summable. -/
theorem summable_evalTerm_of_isBoundedSeries (hx : ∀ i, ‖x i‖ < 1) (hf : IsBoundedSeries f) :
    Summable (evalTerm f x) := by
  obtain ⟨s, hs, hxs, h⟩ := exists_radius_of_norm_lt_one hx
  exact summable_evalTerm (fun _ => hs) (h f hf) hxs

/-- On the open unit polydisc evaluation of bounded series commutes with sums. -/
theorem eval_add_of_isBoundedSeries (hx : ∀ i, ‖x i‖ < 1) (hf : IsBoundedSeries f)
    (hg : IsBoundedSeries g) : eval x (f + g) = eval x f + eval x g := by
  obtain ⟨s, hs, hxs, h⟩ := exists_radius_of_norm_lt_one hx
  exact eval_add (fun _ => hs) (h f hf) (h g hg) hxs

/-- On the open unit polydisc evaluation of bounded series commutes with differences. -/
theorem eval_sub_of_isBoundedSeries (hx : ∀ i, ‖x i‖ < 1) (hf : IsBoundedSeries f)
    (hg : IsBoundedSeries g) : eval x (f - g) = eval x f - eval x g := by
  obtain ⟨s, hs, hxs, h⟩ := exists_radius_of_norm_lt_one hx
  exact eval_sub (fun _ => hs) (h f hf) (h g hg) hxs

/-- On the open unit polydisc evaluation of bounded series commutes with products. -/
theorem eval_mul_of_isBoundedSeries (hx : ∀ i, ‖x i‖ < 1) (hf : IsBoundedSeries f)
    (hg : IsBoundedSeries g) : eval x (f * g) = eval x f * eval x g := by
  obtain ⟨s, hs, hxs, h⟩ := exists_radius_of_norm_lt_one hx
  exact eval_mul (fun _ => hs) (h f hf) (h g hg) hxs

/-- On the open unit polydisc evaluation of bounded series commutes with powers. -/
theorem eval_pow_of_isBoundedSeries (hx : ∀ i, ‖x i‖ < 1) (hf : IsBoundedSeries f) (n : ℕ) :
    eval x (f ^ n) = eval x f ^ n := by
  obtain ⟨s, hs, hxs, h⟩ := exists_radius_of_norm_lt_one hx
  exact eval_pow (fun _ => hs) (h f hf) hxs n

end Eval

end Singularity.Polydisc
