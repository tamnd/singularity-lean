/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Analysis.Normed.Ring.Ultra
import Mathlib.RingTheory.MvPowerSeries.Derivative
import Singularity.Flows.Proof.Polydisc.CoeffBound
import Singularity.Flows.Proof.Polydisc.NormSeries

/-!
# Norm bounds for formal partial derivatives

For the proof of Statement F (issue #1434), let `K` be an ultrametric normed field. The coefficient
of `∂f/∂X_i` at `t` is `(t_i + 1)` times the coefficient of `f` at `t + e_i`, and integers have norm
at most `1` in `K`. So differentiation does not raise the norms of coefficients, and it keeps the
bounded and the restricted series and the bounds `‖a_u‖ ≤ C ρ^(n - |u|)` with `n` lowered by one.

## Main results

* `Singularity.Polydisc.norm_coeff_pderiv_le`: `‖(∂f/∂X_i)_t‖ ≤ ‖f_(t + e_i)‖`.
* `Singularity.Polydisc.supNorm_pderiv_le`: the sup norm of `∂f/∂X_i` is at most that of `f`.
* `Singularity.Polydisc.isRestrictedSeries_pderiv`: derivatives of restricted series are restricted.
* `Singularity.Polydisc.isCoeffBoundedPow_pderiv`: the coefficient bound of exponent `n + 1` gives
  the bound of exponent `n` for the derivative.

## Proof

Mathlib's `MvPowerSeries.coeff_pderiv` gives the coefficients and
`IsUltrametricDist.norm_natCast_le_one` bounds the integer factor. The coefficients of the
derivative with norm at least `ε` sit at the preimage of a finite set under the injective shift
`t ↦ t + e_i`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries

namespace Singularity.Polydisc

variable {K σ : Type*} [NormedField K] [IsUltrametricDist K] {f : MvPowerSeries σ K}

/-- A coefficient of `∂f/∂X_i` has norm at most the coefficient of `f` one step up in `X_i`. -/
theorem norm_coeff_pderiv_le (i : σ) (f : MvPowerSeries σ K) (t : σ →₀ ℕ) :
    ‖coeff t (pderiv i f)‖ ≤ ‖coeff (t + Finsupp.single i 1) f‖ := by
  rw [coeff_pderiv, norm_mul, ← Nat.cast_succ]
  exact mul_le_of_le_one_right (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one K _)

/-- The derivative of a bounded series is bounded. -/
theorem isBoundedSeries_pderiv (hf : IsBoundedSeries f) (i : σ) :
    IsBoundedSeries (pderiv i f) :=
  isBoundedSeries_iff.2 ⟨supNorm f, fun t =>
    (norm_coeff_pderiv_le i f t).trans (norm_coeff_le_supNorm hf _)⟩

/-- Differentiation does not raise the sup norm. -/
theorem supNorm_pderiv_le (hf : IsBoundedSeries f) (i : σ) : supNorm (pderiv i f) ≤ supNorm f :=
  supNorm_le (supNorm_nonneg f) fun t =>
    (norm_coeff_pderiv_le i f t).trans (norm_coeff_le_supNorm hf _)

/-- The derivative of a restricted series is restricted. -/
theorem isRestrictedSeries_pderiv (hf : IsRestrictedSeries f) (i : σ) :
    IsRestrictedSeries (pderiv i f) := by
  refine isRestrictedSeries_iff.2 fun ε hε => ?_
  have hS := (isRestrictedSeries_iff.1 hf ε hε).preimage
    (add_left_injective (Finsupp.single i 1)).injOn
  exact hS.subset fun t (ht : ε ≤ ‖coeff t (pderiv i f)‖) => ht.trans (norm_coeff_pderiv_le i f t)

/-- **Coefficient bounds.** If `‖g_u‖ ≤ C ρ^(n + 1 - |u|)` for every `u`, then the derivative
`∂g/∂X_i` satisfies `‖(∂g/∂X_i)_u‖ ≤ C ρ^(n - |u|)`. -/
theorem isCoeffBoundedPow_pderiv {ρ C : ℝ} {n : ℕ} {g : MvPowerSeries σ K}
    (hg : IsCoeffBoundedPow ρ C (n + 1) g) (i : σ) : IsCoeffBoundedPow ρ C n (pderiv i g) :=
  fun u => by
    have h := hg (u + Finsupp.single i 1)
    rw [map_add, Finsupp.degree_single, Nat.add_sub_add_right] at h
    exact (norm_coeff_pderiv_le i g u).trans h

end Singularity.Polydisc
