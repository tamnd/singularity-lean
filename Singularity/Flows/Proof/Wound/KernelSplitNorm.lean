/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Wound.KernelChartDefs
import Singularity.Flows.Proof.Wound.KernelSplit

/-!
# The split substitution of a kernel chart keeps the sup norm

Let `c` be `j` integral series in the `j` base variables, with constant terms `0`, whose
substitution keeps the sup norm of bounded series, as for a kernel chart. Then the split
substitution `kernelSplitSubst hj c q`, `q ≠ 0`, keeps the sup norm of bounded series in all `n`
variables. The bound `|g(C_q)| ≤ |g|` holds because each entry of `C_q` is integral with constant
term `0`. For the converse, the sup norm of `g` is the sup over `I` of the sup norms of its frame
coefficients `g_I`. The frame coefficient of `g(C_q)` at `q • I` is `g_I(c)`, which has the sup
norm of `g_I`, and every frame coefficient is at most the whole sup norm.

In particular the split substitution is injective on bounded series: the difference of two series
with the same image has sup norm `0`. This is item F36 (Vis) of the plan for Statement F (issue
#1434), step 2 of the model from a kernel chart.

## Main results

* `Singularity.Model.unitNorm_subst_kernelSplitSubst`: the split substitution keeps the sup norm.
* `Singularity.Model.IsKernelChart.unitNorm_subst_kernelSplitSubst`: the same for the series of a
  kernel chart.
* `Singularity.Model.subst_kernelSplitSubst_injective`: injectivity on bounded series.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav
Bhatt and János Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See
`NOTICE.md`.
-/

open MvPowerSeries NNReal

noncomputable section

namespace Singularity

namespace Model

open Polydisc Hull

section Norm

variable {P : Type*} [Field P] {w : Valuation P ℝ≥0} {n j : ℕ} (hj : j ≤ n)
  {c : Fin j → MvPowerSeries (Fin j) P} {q : ℕ}

/-- **The split substitution keeps the sup norm** of bounded series, when `c` is integral with
constant terms `0` and its substitution keeps the sup norm. -/
theorem unitNorm_subst_kernelSplitSubst (hc0 : ∀ m, constantCoeff (c m) = 0)
    (hc1 : ∀ m u, w (coeff u (c m)) ≤ 1)
    (hcn : ∀ g : MvPowerSeries (Fin j) P, IsUnitBounded w g → unitNorm w (subst c g) = unitNorm w g)
    (hq : q ≠ 0) {g : MvPowerSeries (Fin n) P} (hg : IsUnitBounded w g) :
    IsUnitBounded w (subst (kernelSplitSubst hj c q) g) ∧
      unitNorm w (subst (kernelSplitSubst hj c q) g) = unitNorm w g := by
  obtain ⟨hb, hle⟩ := unitNorm_subst_le (W := kernelSplitSubst hj c q)
    (fun l => ⟨fun u => valuation_coeff_kernelSplitSubst_le hj hc1 l u,
      constantCoeff_kernelSplitSubst hj hc0 hq l⟩) hg
  refine ⟨hb, le_antisymm hle ?_⟩
  rw [unitNorm_eq_iSup_frameCoeff hj hg]
  refine Real.iSup_le (fun I => ?_) (unitNorm_nonneg _)
  rw [← hcn _ (isUnitBounded_frameCoeff hj hg I).1,
    ← frameCoeff_subst_kernelSplitSubst_nsmul hj hc0 hq]
  exact (isUnitBounded_frameCoeff hj hb (q • I)).2

/-- A difference of bounded series is bounded. -/
private theorem isUnitBounded_sub' {σ : Type*} {f g : MvPowerSeries σ P}
    (hf : IsUnitBounded w f) (hg : IsUnitBounded w g) : IsUnitBounded w (f - g) :=
  isUnitBounded_of_forall (M := max (unitNorm w f) (unitNorm w g)) fun t => by
    rw [map_sub]
    refine (NNReal.coe_le_coe.2 (w.map_sub _ _)).trans ?_
    rw [NNReal.coe_max]
    exact max_le_max (hf.coeff_le t) (hg.coeff_le t)

/-- **The split substitution is injective on bounded series.** -/
theorem subst_kernelSplitSubst_injective (hc0 : ∀ m, constantCoeff (c m) = 0)
    (hc1 : ∀ m u, w (coeff u (c m)) ≤ 1)
    (hcn : ∀ g : MvPowerSeries (Fin j) P, IsUnitBounded w g → unitNorm w (subst c g) = unitNorm w g)
    (hq : q ≠ 0) {f g : MvPowerSeries (Fin n) P} (hf : IsUnitBounded w f)
    (hg : IsUnitBounded w g)
    (h : subst (kernelSplitSubst hj c q) f = subst (kernelSplitSubst hj c q) g) : f = g := by
  have hd := isUnitBounded_sub' hf hg
  have e : subst (kernelSplitSubst hj c q) (f - g) = 0 := by
    rw [subst_sub (hasSubst_kernelSplitSubst hj hc0 hq), h, sub_self]
  have hn := (unitNorm_subst_kernelSplitSubst hj hc0 hc1 hcn hq hd).2
  rw [e] at hn
  refine sub_eq_zero.1 (hd.eq_zero_of_unitNorm_eq_zero (le_antisymm ?_ (unitNorm_nonneg _)))
  rw [← hn]
  exact unitNorm_le_of_forall le_rfl fun t => by simp

end Norm

section Chart

variable {P : Type*} [Field P] {w : Valuation P ℝ≥0} {p : ℕ} {n j : ℕ} (hj : j ≤ n)
  {β : Fin j → MvPowerSeries (Fin j) P}
  {T : MvPowerSeries (Fin j) P →ₐ[P] MvPowerSeries (Fin j) (MvPowerSeries (Fin j) P)}
  {i : Fin j} {N : ℕ} {c : Fin j → MvPowerSeries (Fin j) P}

/-- The split substitution of a kernel chart keeps the sup norm of bounded series. -/
theorem IsKernelChart.unitNorm_subst_kernelSplitSubst (hK : IsKernelChart w p β T i N c)
    {q : ℕ} (hq : q ≠ 0) {g : MvPowerSeries (Fin n) P} (hg : IsUnitBounded w g) :
    IsUnitBounded w (subst (kernelSplitSubst hj c q) g) ∧
      unitNorm w (subst (kernelSplitSubst hj c q) g) = unitNorm w g :=
  Model.unitNorm_subst_kernelSplitSubst hj hK.constantCoeff_eq hK.valuation_coeff_le
    hK.unitNorm_subst hq hg

/-- The split substitution of a kernel chart is injective on bounded series. -/
theorem IsKernelChart.subst_kernelSplitSubst_injective (hK : IsKernelChart w p β T i N c)
    {q : ℕ} (hq : q ≠ 0) {f g : MvPowerSeries (Fin n) P} (hf : IsUnitBounded w f)
    (hg : IsUnitBounded w g)
    (h : subst (kernelSplitSubst hj c q) f = subst (kernelSplitSubst hj c q) g) : f = g :=
  Model.subst_kernelSplitSubst_injective hj hK.constantCoeff_eq hK.valuation_coeff_le
    hK.unitNorm_subst hq hf hg h

end Chart

end Model

end Singularity
