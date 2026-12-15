/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.RingTheory.MvPowerSeries.Order
import Mathlib.RingTheory.MvPowerSeries.Trunc

/-!
# Coefficient bounds with a power of a small radius

For the proof of Statement F (issue #1434) the composition of power series over an ultrametric
field is controlled by bounds of the shape `‖a_u‖ ≤ C ρ^(n - |u|)` with `0 ≤ ρ < 1`, where `|u|` is
the total degree of the exponent `u` and the subtraction is truncated at `0`. Such a bound says that
`f` is bounded by `C` and that its coefficients of total degree below `n` are smaller by the factor
`ρ^(n - |u|)`. This file records the predicate `Singularity.Polydisc.IsCoeffBoundedPow` and its
algebra: the bounds add up under sums and multiply under products, the exponent can be lowered, and
a series with such a bound for every `n` is `0`.

## Main results

* `Singularity.Polydisc.IsCoeffBoundedPow`: the bound `‖a_u‖ ≤ C ρ^(n - |u|)` for every `u`.
* `Singularity.Polydisc.IsCoeffBoundedPow.add`, `Singularity.Polydisc.IsCoeffBoundedPow.sum`: the
  ultrametric inequality keeps the bound for sums.
* `Singularity.Polydisc.IsCoeffBoundedPow.mul`, `Singularity.Polydisc.IsCoeffBoundedPow.pow`: the
  constants multiply and the exponents add.
* `Singularity.Polydisc.isCoeffBoundedPow_of_le_order`: a bounded series of order at least `n`.
* `Singularity.Polydisc.IsCoeffBoundedPow.eq_zero_of_forall`: for `ρ < 1`, a series with the bound
  for every `n` is `0`.
* `Singularity.Polydisc.isCoeffBoundedPow_sub_truncTotal`: a bounded series minus its truncation
  below total degree `N` has the bound with exponent `N`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries Filter Topology

namespace Singularity.Polydisc

variable {K : Type*} [NormedField K] {σ : Type*}

/-- The series `f` satisfies `‖a_u‖ ≤ C ρ^(n - |u|)` for every exponent `u`, with truncated
subtraction, so the coefficients of total degree below `n` carry an extra factor of `ρ`. -/
def IsCoeffBoundedPow (ρ C : ℝ) (n : ℕ) (f : MvPowerSeries σ K) : Prop :=
  ∀ u, ‖coeff u f‖ ≤ C * ρ ^ (n - u.degree)

variable {ρ C C' : ℝ} {n n' : ℕ} {f g : MvPowerSeries σ K}

/-- With exponent `0` the bound is the plain bound `‖a_u‖ ≤ C`. -/
theorem isCoeffBoundedPow_zero_iff : IsCoeffBoundedPow ρ C 0 f ↔ ∀ u, ‖coeff u f‖ ≤ C := by
  simp [IsCoeffBoundedPow]

/-- A series whose coefficients vanish below total degree `n` and are bounded by `C` satisfies the
bound with exponent `n`. -/
theorem isCoeffBoundedPow_of_le_order (hC : 0 ≤ C) (hρ : 0 ≤ ρ) (hn : (n : ℕ∞) ≤ f.order)
    (hf : ∀ u, ‖coeff u f‖ ≤ C) : IsCoeffBoundedPow ρ C n f := fun u => by
  rcases lt_or_ge u.degree n with h | h
  · rw [coeff_of_lt_order ((ENat.natCast_lt_natCast.2 h).trans_le hn), norm_zero]
    positivity
  · rw [Nat.sub_eq_zero_of_le h, pow_zero, mul_one]
    exact hf u

/-- The zero series satisfies every bound with nonnegative constant and radius. -/
theorem isCoeffBoundedPow_zero (hC : 0 ≤ C) (hρ : 0 ≤ ρ) (n : ℕ) :
    IsCoeffBoundedPow ρ C n (0 : MvPowerSeries σ K) := fun u => by
  rw [map_zero, norm_zero]
  positivity

/-- The constant `1` satisfies the bound with constant `1` and exponent `0`. -/
theorem isCoeffBoundedPow_one [DecidableEq σ] :
    IsCoeffBoundedPow ρ 1 0 (1 : MvPowerSeries σ K) :=
  isCoeffBoundedPow_zero_iff.2 fun u => by
    rw [coeff_one]
    split_ifs <;> simp

namespace IsCoeffBoundedPow

/-- The exponent of a bound can be lowered when `0 ≤ ρ ≤ 1`. -/
theorem mono_exponent (hC : 0 ≤ C) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hnn : n' ≤ n)
    (hf : IsCoeffBoundedPow ρ C n f) : IsCoeffBoundedPow ρ C n' f := fun u =>
  (hf u).trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hρ0 hρ1 (by omega)) hC)

/-- The constant of a bound can be raised. -/
theorem mono_const (hρ : 0 ≤ ρ) (hCC : C ≤ C') (hf : IsCoeffBoundedPow ρ C n f) :
    IsCoeffBoundedPow ρ C' n f := fun u =>
  (hf u).trans (mul_le_mul_of_nonneg_right hCC (pow_nonneg hρ _))

/-- Negation keeps the bound. -/
theorem neg (hf : IsCoeffBoundedPow ρ C n f) : IsCoeffBoundedPow ρ C n (-f) := fun u => by
  simpa using hf u

variable [IsUltrametricDist K]

/-- By the ultrametric inequality a sum of two series with the same bound keeps the bound. -/
theorem add (hf : IsCoeffBoundedPow ρ C n f) (hg : IsCoeffBoundedPow ρ C n g) :
    IsCoeffBoundedPow ρ C n (f + g) := fun u => by
  rw [map_add]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hf u) (hg u))

/-- A difference of two series with the same bound keeps the bound. -/
theorem sub (hf : IsCoeffBoundedPow ρ C n f) (hg : IsCoeffBoundedPow ρ C n g) :
    IsCoeffBoundedPow ρ C n (f - g) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

/-- A finite sum of series with the same nonnegative bound keeps the bound. -/
theorem sum {ι : Type*} {s : Finset ι} {F : ι → MvPowerSeries σ K} (hC : 0 ≤ C) (hρ : 0 ≤ ρ)
    (hF : ∀ i ∈ s, IsCoeffBoundedPow ρ C n (F i)) : IsCoeffBoundedPow ρ C n (∑ i ∈ s, F i) :=
  fun u => by
    rw [map_sum]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i hi => hF i hi u

/-- In a product the constants multiply and the exponents add: a coefficient of `f g` is a sum of
products `a_v b_w` with `v + w = u`, and `(n - |v|) + (n' - |w|) ≥ n + n' - |u|`. -/
theorem mul (hC : 0 ≤ C) (hC' : 0 ≤ C') (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hf : IsCoeffBoundedPow ρ C n f) (hg : IsCoeffBoundedPow ρ C' n' g) :
    IsCoeffBoundedPow ρ (C * C') (n + n') (f * g) := fun u => by
  classical
  rw [coeff_mul]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun p hp => ?_
  have hdeg : u.degree = p.1.degree + p.2.degree := by
    rw [← map_add, Finset.mem_antidiagonal.1 hp]
  have hterm :
      ‖coeff p.1 f * coeff p.2 g‖ ≤ C * ρ ^ (n - p.1.degree) * (C' * ρ ^ (n' - p.2.degree)) := by
    rw [norm_mul]
    exact mul_le_mul (hf _) (hg _) (norm_nonneg _) ((norm_nonneg _).trans (hf _))
  have hpow : ρ ^ (n - p.1.degree) * ρ ^ (n' - p.2.degree) ≤ ρ ^ (n + n' - u.degree) := by
    rw [← pow_add]
    exact pow_le_pow_of_le_one hρ0 hρ1 (by omega)
  calc ‖coeff p.1 f * coeff p.2 g‖
      ≤ C * ρ ^ (n - p.1.degree) * (C' * ρ ^ (n' - p.2.degree)) := hterm
    _ = C * C' * (ρ ^ (n - p.1.degree) * ρ ^ (n' - p.2.degree)) := by ring
    _ ≤ C * C' * ρ ^ (n + n' - u.degree) := mul_le_mul_of_nonneg_left hpow (by positivity)

/-- In a power `f^k` the constant is raised to the `k`-th power and the exponent is multiplied by
`k`. -/
theorem pow (hC : 0 ≤ C) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hf : IsCoeffBoundedPow ρ C n f) (k : ℕ) :
    IsCoeffBoundedPow ρ (C ^ k) (k * n) (f ^ k) := by
  classical
  induction k with
  | zero => simpa using (isCoeffBoundedPow_one : IsCoeffBoundedPow ρ 1 0 (1 : MvPowerSeries σ K))
  | succ k ih =>
    rw [pow_succ, pow_succ, Nat.succ_mul]
    exact ih.mul (pow_nonneg hC k) hC hρ0 hρ1 hf

end IsCoeffBoundedPow

/-- For `0 ≤ ρ < 1`, a series with the bound for every exponent `n` is `0`: at the exponent
`|u| + k` the coefficient `a_u` has norm at most `C ρ^k`, which tends to `0`. -/
theorem IsCoeffBoundedPow.eq_zero_of_forall (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hf : ∀ n, IsCoeffBoundedPow ρ C n f) : f = 0 := by
  ext u
  have hlim : Tendsto (fun k : ℕ => C * ρ ^ k) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).const_mul C
  have hle : ∀ k : ℕ, ‖coeff u f‖ ≤ C * ρ ^ k := fun k => by
    simpa using hf (u.degree + k) u
  rw [map_zero, ← norm_le_zero_iff]
  exact ge_of_tendsto' hlim hle

/-- A series bounded by `C` minus its truncation below total degree `N` satisfies the bound with
exponent `N`, since its coefficients of total degree below `N` vanish. -/
theorem isCoeffBoundedPow_sub_truncTotal [Finite σ] (hC : 0 ≤ C) (hρ : 0 ≤ ρ)
    (hf : ∀ u, ‖coeff u f‖ ≤ C) (N : ℕ) :
    IsCoeffBoundedPow ρ C N (f - (truncTotal N f : MvPowerSeries σ K)) := fun u => by
  rw [map_sub, MvPolynomial.coeff_coe, coeff_truncTotal_eq_ite]
  split_ifs with h
  · rw [sub_self, norm_zero]
    positivity
  · rw [sub_zero, Nat.sub_eq_zero_of_le (not_lt.1 h), pow_zero, mul_one]
    exact hf u

/-- The truncation below total degree `N` of a series bounded by `C` is bounded by `C`. -/
theorem norm_coeff_truncTotal_le [Finite σ] (hC : 0 ≤ C) (hf : ∀ u, ‖coeff u f‖ ≤ C) (N : ℕ)
    (u : σ →₀ ℕ) : ‖coeff u (truncTotal N f : MvPowerSeries σ K)‖ ≤ C := by
  rw [MvPolynomial.coeff_coe, coeff_truncTotal_eq_ite]
  split_ifs
  · exact hf u
  · rwa [norm_zero]

end Singularity.Polydisc
