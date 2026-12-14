/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.RingTheory.Valuation.Basic

/-!
# Leading terms in an immediate extension

This file proves the abstract part of Volume 5, Lemma 4.5.7, of the handbook. Let `F` be a field with a valuation `v`, and let `K` be a subfield of `F`. Assume that the extension `F/K` is immediate: each value of `F` is a value of `K`, and each element of value `1` in `F` has the residue of an element of `K`. Then each nonzero `φ ∈ F` has an element `t ∈ K` with `ν(φ - t) > ν(φ)`. This is the leading term of `φ`. It is unique up to an error of value `> ν(φ)`. For `y ∈ F` not in `K`, the set of the values `ν(y - c)` with `c ∈ K` has no maximum, and each value of `K` below a value `ν(y - c')` is a value `ν(y - c)`.

The valuations are multiplicative, as in the other files of the repository. A larger additive value is a smaller multiplicative value. So the condition `ν(φ - t) > ν(φ)` of the handbook is `v (φ - t) < v φ` here.

## Main results

* `Singularity.exists_sub_lt_of_immediate`: each nonzero `φ ∈ F` has `t ∈ K` with `v (φ - t) < v φ` (the existence of the leading term).
* `Singularity.valuation_sub_lt_of_sub_lt`: two such elements `t, t'` have `v (t - t') < v φ` (the uniqueness of the leading term).
* `Singularity.exists_valuation_sub_lt_of_not_mem`: for `y ∉ K` and `c ∈ K` there is `c' ∈ K` with `v (y - c') < v (y - c)`.
* `Singularity.not_exists_best_approximation`: for `y ∉ K` no `c ∈ K` gives the least multiplicative value of `v (y - c)`. In additive notation: the supremum `Λ(y)` of the values `ν(y - c)` is not a maximum.
* `Singularity.exists_valuation_sub_eq`: if `c' ∈ K`, `η ∈ K` and `v (y - c') < v η`, then `v (y - c) = v η` for `c = c' + η ∈ K`. In additive notation: each value `ρ` of `K` with `ρ < ν(y - c')` is a value `ν(y - c)`.

## The proof

Let `φ ≠ 0`. Take `w ∈ K` with `v w = v φ`. Then `v (φ / w) = 1`, so there is `a ∈ K` with `v (φ / w - a) < 1`. Let `t = a w`. Then `φ - t = (φ / w - a) w` has the value `v (φ / w - a) v φ < v φ`. For `y ∉ K` and `c ∈ K` the element `φ = y - c` is not zero, and `c + t` is a better approximation of `y`. For the last statement, `y - (c' + η) = (y - c') - η` has the value `v η`, because `v (y - c') < v η`.

## What is not proved

* The handbook proves the hypotheses from the structure of `F`: the value group is `Γ = ⊕_i ℤν(u_i)`, the residue field is `k`, and the leading term is a monomial `a u^n` with `a ∈ k^×`. Here the two properties of an immediate extension are hypotheses, and the leading term is an element `t` of `K`, not a monomial.
* The supremum `Λ(y)` in `ℝ ∪ {∞}` is not defined here. The statements are about the values `v (y - c)` themselves.
* Local uniformization in characteristic `p` in dimension 4 or more is open. This file does not prove it, and it does not prove a part of a proof of it.

## References

* The handbook, Volume 5, Chapter 4, Section 4.5, Lemma 4.5.7.
-/

namespace Singularity

variable {F Γ₀ : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation F Γ₀)
  (K : Subfield F)

/-- **The leading term exists** (Volume 5, Lemma 4.5.7, of the handbook). Let each value of `F` be a value of `K` (`hval`), and let each element of value `1` be close to an element of `K` (`hres`). Then each nonzero `φ ∈ F` has `t ∈ K` with `v (φ - t) < v φ`. -/
theorem exists_sub_lt_of_immediate (hval : ∀ φ : F, φ ≠ 0 → ∃ w ∈ K, v w = v φ)
    (hres : ∀ φ : F, v φ = 1 → ∃ a ∈ K, v (φ - a) < 1) {φ : F} (hφ : φ ≠ 0) :
    ∃ t ∈ K, v (φ - t) < v φ := by
  obtain ⟨w, hwK, hw⟩ := hval φ hφ
  have hφ0 : v φ ≠ 0 := (Valuation.ne_zero_iff v).mpr hφ
  have hw0 : w ≠ 0 := by
    intro h
    rw [h, map_zero] at hw
    exact hφ0 hw.symm
  have hv1 : v (φ / w) = 1 := by
    rw [map_div₀, hw, div_self hφ0]
  obtain ⟨a, haK, ha⟩ := hres (φ / w) hv1
  refine ⟨a * w, mul_mem haK hwK, ?_⟩
  have heq : φ - a * w = (φ / w - a) * w := by
    rw [sub_mul, div_mul_cancel₀ φ hw0]
  rw [heq, map_mul, hw]
  calc v (φ / w - a) * v φ < 1 * v φ := mul_lt_mul_of_pos_right ha (zero_lt_iff.mpr hφ0)
    _ = v φ := one_mul _

/-- **The leading term is unique** (Volume 5, Lemma 4.5.7, of the handbook). If `v (φ - t) < v φ` and `v (φ - t') < v φ`, then `v (t - t') < v φ`. -/
theorem valuation_sub_lt_of_sub_lt {φ t t' : F} (ht : v (φ - t) < v φ)
    (ht' : v (φ - t') < v φ) : v (t - t') < v φ := by
  have heq : t - t' = (φ - t') - (φ - t) := (sub_sub_sub_cancel_left t' t φ).symm
  rw [heq]
  exact lt_of_le_of_lt (v.map_sub _ _) (max_lt ht' ht)

/-- **A better approximation** (Volume 5, Lemma 4.5.7, of the handbook). Under the hypotheses of `Singularity.exists_sub_lt_of_immediate`, for `y ∉ K` and `c ∈ K` there is `c' ∈ K` with `v (y - c') < v (y - c)`. -/
theorem exists_valuation_sub_lt_of_not_mem (hval : ∀ φ : F, φ ≠ 0 → ∃ w ∈ K, v w = v φ)
    (hres : ∀ φ : F, v φ = 1 → ∃ a ∈ K, v (φ - a) < 1) {y c : F} (hy : y ∉ K)
    (hc : c ∈ K) : ∃ c' ∈ K, v (y - c') < v (y - c) := by
  have hφ : y - c ≠ 0 := by
    intro h
    rw [sub_eq_zero] at h
    rw [h] at hy
    exact hy hc
  obtain ⟨t, htK, ht⟩ := exists_sub_lt_of_immediate v K hval hres hφ
  refine ⟨c + t, add_mem hc htK, ?_⟩
  rw [← sub_sub]
  exact ht

/-- **The supremum is not a maximum** (Volume 5, Lemma 4.5.7, of the handbook). Under the hypotheses of `Singularity.exists_sub_lt_of_immediate`, for `y ∉ K` there is no `c ∈ K` with `v (y - c) ≤ v (y - c')` for each `c' ∈ K`. In additive notation: no `c ∈ K` has the largest value `ν(y - c)`. -/
theorem not_exists_best_approximation (hval : ∀ φ : F, φ ≠ 0 → ∃ w ∈ K, v w = v φ)
    (hres : ∀ φ : F, v φ = 1 → ∃ a ∈ K, v (φ - a) < 1) {y : F} (hy : y ∉ K) :
    ¬ ∃ c ∈ K, ∀ c' ∈ K, v (y - c) ≤ v (y - c') := by
  rintro ⟨c, hc, hbest⟩
  obtain ⟨c', hc', hlt⟩ := exists_valuation_sub_lt_of_not_mem v K hval hres hy hc
  exact absurd (hbest c' hc') (not_le.mpr hlt)

/-- **Each smaller value is attained** (Volume 5, Lemma 4.5.7, of the handbook). If `c' ∈ K`, `η ∈ K` and `v (y - c') < v η`, then `c = c' + η` lies in `K` and `v (y - c) = v η`. In additive notation: if `ρ = ν(η) < ν(y - c')`, then `ν(y - c) = ρ`. -/
theorem exists_valuation_sub_eq {y c' η : F} (hc' : c' ∈ K) (hη : η ∈ K)
    (hlt : v (y - c') < v η) : ∃ c ∈ K, v (y - c) = v η := by
  refine ⟨c' + η, add_mem hc' hη, ?_⟩
  rw [← sub_sub]
  exact v.map_sub_eq_of_lt_right hlt

end Singularity
