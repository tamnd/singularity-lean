/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.ThetaExpansion
import Singularity.Charts.Henselization

/-!
# Sums of power series in several variables

A power series `Σ_n c_n σ^n`, `n ∈ ℕ^e`, with coefficients and variables in `HahnSeries ℝ κ` has
the sum `v` when the finite sums `Σ_{n ∈ M} c_n σ^n` tend to `v` along the finite sets `M` of
exponents. This is the convergence used by `ChartTowerθ.HasExpansion`; no topology is put on
`HahnSeries ℝ κ`.

## Main definitions

* `Charts.IsSeriesSum`: `v` is the sum of the series `Σ_n c_n σ^n`.
* `Charts.IsNullFamily`: a family tends to `0` along the cofinite filter.

## Main statements

* `Charts.IsSeriesSum.unique`, `Charts.IsSeriesSum.sub`: the sum is unique and subtracts termwise.
* `Charts.IsSeriesSum.coeff_zero_eq`: at `σ = 0` the sum is the constant term.
* `Charts.IsSeriesSum.mem_limitClosure`: a series with coefficients and variables in the closure of
  `F` sums into the closure of `F`.
* `Charts.isSeriesSum_mul_iff`: scaling the variables by `ν` multiplies `c_n` by `ν^|n|`.
* `Charts.ChartTowerθ.hasExpansion_iff`: `HasExpansion` in these terms.
-/

open NNReal

universe u

namespace Singularity.Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- `v` is the sum of the series `Σ_n c_n σ^n`: for every `ε > 0` some finite set `M` of exponents
has `|v - Σ_{n ∈ M'} c_n σ^n| < ε` for every finite `M' ⊇ M`. -/
def IsSeriesSum {e : ℕ} (c : (Fin e → ℕ) → HahnSeries ℝ κ) (σ : Fin e → HahnSeries ℝ κ)
    (v : HahnSeries ℝ κ) : Prop :=
  ∀ ε : ℝ≥0, 0 < ε → ∃ M : Finset (Fin e → ℕ), ∀ M' : Finset (Fin e → ℕ), M ⊆ M' →
    absVal (v - ∑ n ∈ M', c n * ∏ i, σ i ^ n i) < ε

/-- The family `c` tends to `0` along the cofinite filter: for every `ε > 0` only finitely many
`c_n` have `|c_n| ≥ ε`. -/
def IsNullFamily {ι : Type*} (c : ι → HahnSeries ℝ κ) : Prop :=
  ∀ ε : ℝ≥0, 0 < ε → {n | ε ≤ absVal (c n)}.Finite

/-- An element of absolute value below every `ε > 0` is `0`. -/
private theorem eq_zero_of_absVal_lt {x : HahnSeries ℝ κ} (h : ∀ ε : ℝ≥0, 0 < ε → absVal x < ε) :
    x = 0 := by
  by_contra hx
  have hpos : 0 < absVal x := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 hx)
  exact lt_irrefl _ (h _ hpos)

/-- The sum of a series is unique. -/
theorem IsSeriesSum.unique {e : ℕ} {c : (Fin e → ℕ) → HahnSeries ℝ κ} {σ : Fin e → HahnSeries ℝ κ}
    {v w : HahnSeries ℝ κ} (hv : IsSeriesSum c σ v) (hw : IsSeriesSum c σ w) : v = w := by
  classical
  refine sub_eq_zero.1 (eq_zero_of_absVal_lt fun ε hε => ?_)
  obtain ⟨M, hM⟩ := hv ε hε
  obtain ⟨M', hM'⟩ := hw ε hε
  set S := ∑ n ∈ M ∪ M', c n * ∏ i, σ i ^ n i
  have h1 : absVal (v - S) < ε := hM _ Finset.subset_union_left
  have h2 : absVal (w - S) < ε := hM' _ Finset.subset_union_right
  rw [← sub_sub_sub_cancel_right v w S]
  exact (Valuation.map_sub _ _ _).trans_lt (max_lt h1 h2)

/-- Sums of series subtract termwise. -/
theorem IsSeriesSum.sub {e : ℕ} {c c' : (Fin e → ℕ) → HahnSeries ℝ κ} {σ : Fin e → HahnSeries ℝ κ}
    {v v' : HahnSeries ℝ κ} (hv : IsSeriesSum c σ v) (hv' : IsSeriesSum c' σ v') :
    IsSeriesSum (c - c') σ (v - v') := by
  classical
  intro ε hε
  obtain ⟨M, hM⟩ := hv ε hε
  obtain ⟨M', hM'⟩ := hv' ε hε
  refine ⟨M ∪ M', fun N hN => ?_⟩
  have h1 := hM N ((Finset.union_subset_iff.1 hN).1)
  have h2 := hM' N ((Finset.union_subset_iff.1 hN).2)
  have heq : v - v' - ∑ n ∈ N, (c - c') n * ∏ i, σ i ^ n i =
      (v - ∑ n ∈ N, c n * ∏ i, σ i ^ n i) - (v' - ∑ n ∈ N, c' n * ∏ i, σ i ^ n i) := by
    simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
    ring
  rw [heq]
  exact (Valuation.map_sub _ _ _).trans_lt (max_lt h1 h2)

/-- At `σ = 0` only the constant term is left. -/
theorem IsSeriesSum.coeff_zero_eq {e : ℕ} {c : (Fin e → ℕ) → HahnSeries ℝ κ} {v : HahnSeries ℝ κ}
    (h : IsSeriesSum c 0 v) : c 0 = v := by
  classical
  have hterm : ∀ n : Fin e → ℕ,
      c n * ∏ i, (0 : Fin e → HahnSeries ℝ κ) i ^ n i = if n = 0 then c n else 0 := by
    intro n
    split_ifs with hn
    · subst hn
      simp
    · obtain ⟨i, hi⟩ := Function.ne_iff.1 hn
      have hi' : n i ≠ 0 := hi
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [zero_pow hi']), mul_zero]
  have h0 : IsSeriesSum c 0 (c 0) := by
    intro ε hε
    refine ⟨{0}, fun M hM => ?_⟩
    rw [Finset.sum_congr rfl fun n _ => hterm n]
    simp only [Finset.sum_ite_eq', hM (Finset.mem_singleton_self 0), ite_true,
      sub_self, map_zero]
    exact hε
  exact h0.unique h

/-- A series with coefficients and variables in the closure of `F` sums into the closure of `F`:
each finite sum lies in the field `limitClosure F`, and the sum is a limit of them. -/
theorem IsSeriesSum.mem_limitClosure {F : IntermediateField k (HahnSeries ℝ κ)} {e : ℕ}
    {c : (Fin e → ℕ) → HahnSeries ℝ κ} {σ : Fin e → HahnSeries ℝ κ} {v : HahnSeries ℝ κ}
    (h : IsSeriesSum c σ v) (hc : ∀ n, c n ∈ limitClosure F) (hσ : ∀ i, σ i ∈ limitClosure F) :
    v ∈ limitClosure F := by
  refine limitClosure_le le_rfl (Singularity.Charts.mem_limitClosure.2 fun ε hε => ?_)
  obtain ⟨M, hM⟩ := h ε hε
  exact ⟨_, sum_mem fun n _ => mul_mem (hc n) (prod_mem fun i _ => pow_mem (hσ i) _),
    hM M subset_rfl⟩

/-- Scaling every variable by `ν` multiplies the coefficient of `n` by `ν^|n|`. -/
theorem isSeriesSum_mul_iff {e : ℕ} {c : (Fin e → ℕ) → HahnSeries ℝ κ} (ν : HahnSeries ℝ κ)
    (s : Fin e → HahnSeries ℝ κ) (v : HahnSeries ℝ κ) :
    IsSeriesSum c (fun i => ν * s i) v ↔ IsSeriesSum (fun n => c n * ν ^ (∑ i, n i)) s v := by
  have h : ∀ n : Fin e → ℕ,
      c n * ∏ i, (ν * s i) ^ n i = c n * ν ^ (∑ i, n i) * ∏ i, s i ^ n i := by
    intro n
    rw [mul_assoc, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    simp only [mul_pow]
  simp only [IsSeriesSum, h]

/-- `HasExpansion` in the terms of this file. -/
theorem ChartTowerθ.hasExpansion_iff {L : IntermediateField k (HahnSeries ℝ κ)} {N : ℕ}
    {a : Fin N → HahnSeries ℝ κ} {e : ℕ} {ϑ : ℝ≥0}
    {Θ : (L →+* HahnSeries ℝ κ) → (Fin e → HahnSeries ℝ κ) → (L →+* HahnSeries ℝ κ)}
    (T : ChartTowerθ L a ϑ Θ) :
    T.HasExpansion ↔ ∀ f : chartHenselSubring T.H.C a, ∃ b : (Fin e → ℕ) → HahnSeries ℝ κ,
      (∃ θ : ℝ≥0, θ < 1 ∧ absVal (b 0 - (f : HahnSeries ℝ κ)) ≤ θ * absVal (f : HahnSeries ℝ κ)) ∧
      (∀ n, b n ∈ limitClosure (adjoinTuple L a)) ∧
      ∀ s : Fin e → HahnSeries ℝ κ, (∀ i, absVal (s i) ≤ T.ρ) →
        IsSeriesSum b s (T.eval (chartHenselSubring T.H.C' a).subtype s f) :=
  Iff.rfl

end Singularity.Charts
