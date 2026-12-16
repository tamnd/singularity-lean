/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.SeriesSum
import Singularity.Charts.GaussTuple

/-!
# The identity principle for power series at a Gauss tuple

At a Gauss tuple `s₀` of radius `1` over `F`, a convergent sum `Σ_n b_n s₀^n` with coefficients in
the closure of `F` has every term at most its absolute value (`IsGaussTuple.absVal_of_tendsto_sum`).
So two such series with the same sum at `s₀` have the same coefficients. Two scaled series
`Σ c₂ (ν₂ s)^n` and `Σ c₄ (ν₄ s)^n` with the same sums on the closed unit polydisc then have
`c₂ n ν₂^|n| = c₄ n ν₄^|n|`.

## Main statements

* `Charts.IsGaussTuple.eq_of_isSeriesSum`: the identity principle at a Gauss tuple of radius `1`.
* `Charts.coeff_mul_pow_eq_of_eqOn_polydisc`: the polydisc identity for scaled series.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

universe u

namespace Singularity.Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- **Identity principle at a Gauss tuple.** Two series with coefficients in the closure of `F`
that have the same sum at a Gauss tuple of radius `1` over `F` have the same coefficients. -/
theorem IsGaussTuple.eq_of_isSeriesSum {F : IntermediateField k (HahnSeries ℝ κ)} {e : ℕ}
    {s₀ : Fin e → HahnSeries ℝ κ} (hs₀ : IsGaussTuple F s₀ fun _ => 1)
    {c c' : (Fin e → ℕ) → HahnSeries ℝ κ} (hc : ∀ n, c n ∈ limitClosure F)
    (hc' : ∀ n, c' n ∈ limitClosure F) {v : HahnSeries ℝ κ} (h : IsSeriesSum c s₀ v)
    (h' : IsSeriesSum c' s₀ v) : c = c' := by
  have hs : IsSeriesSum (c - c') s₀ 0 := by
    simpa only [sub_self] using h.sub h'
  have hb : ∀ n, ∀ ε : ℝ≥0, 0 < ε → ∃ y ∈ F, absVal ((c - c') n - y) < ε :=
    fun n => mem_limitClosure.1 (sub_mem (hc n) (hc' n))
  funext n
  have h1 := (hs₀.absVal_of_tendsto_sum hb hs).1 n
  rw [one_pow, mul_one, map_zero, le_zero_iff, Valuation.zero_iff] at h1
  exact sub_eq_zero.1 h1

/-- **The polydisc identity.** If `Σ c₂ (ν₂ s)^n` and `Σ c₄ (ν₄ s)^n` have the same sum at every `s`
of the closed unit polydisc, with `ν₂, ν₄ ∈ F` and coefficients in the closure of `F`, and `F` has a
Gauss tuple of radius `1`, then `c₂ n ν₂^|n| = c₄ n ν₄^|n|` for every `n`. -/
theorem coeff_mul_pow_eq_of_eqOn_polydisc {F : IntermediateField k (HahnSeries ℝ κ)} {e : ℕ}
    (hF : ∃ s₀ : Fin e → HahnSeries ℝ κ, IsGaussTuple F s₀ fun _ => 1)
    {c₂ c₄ : (Fin e → ℕ) → HahnSeries ℝ κ} (hc₂ : ∀ n, c₂ n ∈ limitClosure F)
    (hc₄ : ∀ n, c₄ n ∈ limitClosure F) {ν₂ ν₄ : HahnSeries ℝ κ} (hν₂ : ν₂ ∈ F) (hν₄ : ν₄ ∈ F)
    {F₂ F₄ : (Fin e → HahnSeries ℝ κ) → HahnSeries ℝ κ}
    (hs₂ : ∀ s, (∀ i, absVal (s i) ≤ 1) → IsSeriesSum c₂ (fun i => ν₂ * s i) (F₂ s))
    (hs₄ : ∀ s, (∀ i, absVal (s i) ≤ 1) → IsSeriesSum c₄ (fun i => ν₄ * s i) (F₄ s))
    (hag : ∀ s, (∀ i, absVal (s i) ≤ 1) → F₂ s = F₄ s) (n : Fin e → ℕ) :
    c₂ n * ν₂ ^ (∑ i, n i) = c₄ n * ν₄ ^ (∑ i, n i) := by
  obtain ⟨s₀, hs₀⟩ := hF
  have h1 : ∀ i, absVal (s₀ i) ≤ 1 := fun i => (hs₀.absVal_eq i).le
  have h₂ := (isSeriesSum_mul_iff ν₂ s₀ (F₂ s₀)).1 (hs₂ s₀ h1)
  have h₄ := (isSeriesSum_mul_iff ν₄ s₀ (F₄ s₀)).1 (hs₄ s₀ h1)
  rw [← hag s₀ h1] at h₄
  have hmem : ∀ {c : (Fin e → ℕ) → HahnSeries ℝ κ} {ν : HahnSeries ℝ κ},
      (∀ n, c n ∈ limitClosure F) → ν ∈ F → ∀ n, c n * ν ^ (∑ i, n i) ∈ limitClosure F :=
    fun hc hν n => mul_mem (hc n) (pow_mem (le_limitClosure F hν) _)
  exact congrFun (hs₀.eq_of_isSeriesSum (hmem hc₂ hν₂) (hmem hc₄ hν₄) h₂ h₄) n

end Singularity.Charts
