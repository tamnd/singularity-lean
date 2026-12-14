/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.NormCosets

/-!
# The norm on a space of dimension two

Let `K` be a field with a valuation `v`, let `V` be a vector space over `K`, and let `N` be an ultrametric norm on `V` over `v`, as in `Singularity/Valuation/NormCosets.lean`. Let `e₁ e₂ : V`. This file studies the norm on the line `e₁ + K e₂` and on the span of `e₁` and `e₂`. There are two cases.

In the first case the norm on the line `e₁ + K e₂` is least at a point `e₁' = e₁ + f₀ • e₂`. Then the norm of `a • e₁' + b • e₂` is the largest of the values `v a * N e₁'` and `v b * N e₂`. So the vectors `e₁'` and `e₂` behave as a basis with norms in different cosets, also when their norms are in the same coset.

In the second case the norm on the line `e₁ + K e₂` has no least value. Then each value of the norm on the line is `v c * N e₂` for a nonzero `c : K`, and the same is true for each nonzero combination `a • e₁ + b • e₂` with `a ≠ 0 ∨ b ≠ 0`. So all these values are in the coset of `N e₂`.

The statement is Lemma 6.19.6 of Volume 9 of the handbook (Section 6.19, "The norm of the differentials and the distances"), in multiplicative notation. The valuations are multiplicative, as in the other files of the repository. So a larger additive norm in the handbook is a smaller value here, and the least value of the norm here is the largest additive norm of the handbook.

## Main results

* `Singularity.norm_smul_add_smul_eq_max_of_le_add_smul`: if `N x ≤ N (x + f • y)` for each `f : K`, then `N (a • x + b • y) = max (v a * N x) (v b * N y)`.
* `Singularity.norm_smul_add_smul_eq_max`: the attained case. If the norm on the line `e₁ + K e₂` is least at `e₁' = e₁ + f₀ • e₂`, then `N (a • e₁' + b • e₂) = max (v a * N e₁') (v b * N e₂)`.
* `Singularity.exists_norm_smul_add_smul_eq_of_forall_le`: in the attained case, the norm of a nonzero combination of `e₁'` and `e₂` is `v c * N e₁'` or `v c * N e₂` for a nonzero `c : K`.
* `Singularity.exists_norm_add_smul_eq_of_forall_exists_lt`: the case that is not attained. If the norm on the line `e₁ + K e₂` has no least value, then each value `N (e₁ + f • e₂)` is `v c * N e₂` for a nonzero `c : K`.
* `Singularity.exists_norm_smul_add_smul_eq_of_forall_exists_lt`: in the case that is not attained, the norm of a nonzero combination of `e₁` and `e₂` is `v c * N e₂` for a nonzero `c : K`.

## The proof

The ultrametric inequality gives `N (a • x + b • y) ≤ max (v a * N x) (v b * N y)`. For the other bound, let `N x` be the least value of the norm on the line `x + K y`. If `a = 0`, then `v a * N x = 0`. If `a ≠ 0`, then `a • x + b • y = a • (x + (b / a) • y)`, so `N (a • x + b • y) = v a * N (x + (b / a) • y)`, and this is at least `v a * N x`. If `v a * N x < v b * N y`, then `N (a • x + b • y) = N (b • y) = v b * N y` by the strict ultrametric equality. If not, then `v b * N y ≤ v a * N x ≤ N (a • x + b • y)`. For the attained case, the line `e₁' + K e₂` is the line `e₁ + K e₂`, because `e₁' + f • e₂ = e₁ + (f₀ + f) • e₂`.

In the case that is not attained, let `f : K` and take `f'` with `N (e₁ + f' • e₂) < N (e₁ + f • e₂)`. Then `(f - f') • e₂ = (e₁ + f • e₂) - (e₁ + f' • e₂)`, and the strict ultrametric equality gives `N (e₁ + f • e₂) = N ((f - f') • e₂) = v (f - f') * N e₂`. Also `f ≠ f'`, because the two norms are different. For a combination, if `a = 0`, then `N (b • e₂) = v b * N e₂` with `b ≠ 0`. If `a ≠ 0`, then `a • e₁ + b • e₂ = a • (e₁ + (b / a) • e₂)`, and the norm is `v a * v c * N e₂ = v (a * c) * N e₂`.

## The choices

* The attained case is first proved for two vectors `x` and `y` with `N x ≤ N (x + f • y)` for each `f : K`. The statement for `e₁' = e₁ + f₀ • e₂` follows. The hypothesis of the handbook, that the norm on the line `e₁ + K e₂` is least at `f₀`, is stated as `∀ f : K, N (e₁ + f₀ • e₂) ≤ N (e₁ + f • e₂)`.
* The case that is not attained is stated as `∀ f : K, ∃ f' : K, N (e₁ + f' • e₂) < N (e₁ + f • e₂)`. This is the negation of the hypothesis of the attained case. The file does not need the dimension of `V`, and it does not need that `e₁` and `e₂` are linearly independent.
* The statement "the value is in the coset of `N e₂`" is stated as `∃ c : K, c ≠ 0 ∧ N (e₁ + f • e₂) = v c * N e₂`, as the coset hypothesis in `Singularity/Valuation/NormCosets.lean`.

## What is not proved

* The file proves only linear algebra over a valued field. It does not construct the norm of the differentials of a complete field, and it does not prove a statement on complete fields, on `p`-th powers or on distances.
* The file does not prove a statement on resolution of singularities. Problem 6.11.13 of the handbook stays open, and this file does not prove a part of a proof of it.
* Local uniformization in characteristic `p` in dimension 4 or more is open. This file does not prove it.

## References

* The handbook, Volume 9, Section 6.19, "The norm of the differentials and the distances", Lemma 6.19.6.
* A. J. Engler and A. Prestel, Valued Fields, Springer (2005), Section 3.2.
-/

namespace Singularity

variable {K Γ₀ V : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀]
  [AddCommGroup V] [Module K V] {v : Valuation K Γ₀} {N : V → Γ₀}

/-- **norm_smul_add_smul_eq_max_of_le_add_smul.** If the norm on the line `x + K y` is least at `x`, then `N (a • x + b • y)` is the largest of the values `v a * N x` and `v b * N y`. -/
theorem norm_smul_add_smul_eq_max_of_le_add_smul (hN : ValuedNorm v N) {x y : V}
    (hx : ∀ f : K, N x ≤ N (x + f • y)) (a b : K) :
    N (a • x + b • y) = max (v a * N x) (v b * N y) := by
  have hle : N (a • x + b • y) ≤ max (v a * N x) (v b * N y) := by
    have h := hN.map_add_le (a • x) (b • y)
    rwa [hN.map_smul, hN.map_smul] at h
  have h1 : v a * N x ≤ N (a • x + b • y) := by
    rcases eq_or_ne a 0 with ha | ha
    · rw [ha, Valuation.map_zero, zero_mul]
      exact zero_le
    · have hs : a • x + b • y = a • (x + (b / a) • y) := by
        rw [smul_add, smul_smul, mul_div_cancel₀ b ha]
      rw [hs, hN.map_smul]
      exact mul_le_mul_right (hx (b / a)) (v a)
  have h2 : v b * N y ≤ N (a • x + b • y) := by
    rcases le_or_gt (v b * N y) (v a * N x) with h | h
    · exact h.trans h1
    · have h' : N (a • x) < N (b • y) := by
        rw [hN.map_smul, hN.map_smul]
        exact h
      rw [add_comm, hN.map_add_eq_of_lt_left h']
      exact (hN.map_smul b y).ge
  exact le_antisymm hle (max_le h1 h2)

/-- **exists_norm_smul_add_smul_eq_of_le_add_smul.** If the norm on the line `x + K y` is least at `x` and `a ≠ 0 ∨ b ≠ 0`, then `N (a • x + b • y)` is `v c * N x` or `v c * N y` for a nonzero `c : K`. -/
theorem exists_norm_smul_add_smul_eq_of_le_add_smul (hN : ValuedNorm v N) {x y : V}
    (hx : ∀ f : K, N x ≤ N (x + f • y)) {a b : K} (hab : a ≠ 0 ∨ b ≠ 0) :
    ∃ c : K, c ≠ 0 ∧ (N (a • x + b • y) = v c * N x ∨ N (a • x + b • y) = v c * N y) := by
  rcases eq_or_ne a 0 with ha | ha
  · refine ⟨b, hab.resolve_left fun h => h ha, Or.inr ?_⟩
    rw [ha, zero_smul, zero_add, hN.map_smul]
  rcases eq_or_ne b 0 with hb | hb
  · refine ⟨a, ha, Or.inl ?_⟩
    rw [hb, zero_smul, add_zero, hN.map_smul]
  rw [norm_smul_add_smul_eq_max_of_le_add_smul hN hx a b]
  rcases le_total (v a * N x) (v b * N y) with h | h
  · exact ⟨b, hb, Or.inr (max_eq_right h)⟩
  · exact ⟨a, ha, Or.inl (max_eq_left h)⟩

/-- **le_norm_add_smul_of_forall_le.** If the norm on the line `e₁ + K e₂` is least at `e₁ + f₀ • e₂`, then the norm on the line `(e₁ + f₀ • e₂) + K e₂` is least at `e₁ + f₀ • e₂`. The two lines are the same line. -/
theorem le_norm_add_smul_of_forall_le {e₁ e₂ : V} {f₀ : K}
    (hf₀ : ∀ f : K, N (e₁ + f₀ • e₂) ≤ N (e₁ + f • e₂)) (f : K) :
    N (e₁ + f₀ • e₂) ≤ N (e₁ + f₀ • e₂ + f • e₂) := by
  rw [add_assoc, ← add_smul]
  exact hf₀ (f₀ + f)

/-- **norm_smul_add_smul_eq_max.** Lemma 6.19.6 of Volume 9 of the handbook, the attained case. If the norm on the line `e₁ + K e₂` is least at `e₁' = e₁ + f₀ • e₂`, then `N (a • e₁' + b • e₂)` is the largest of the values `v a * N e₁'` and `v b * N e₂`. -/
theorem norm_smul_add_smul_eq_max (hN : ValuedNorm v N) {e₁ e₂ : V} {f₀ : K}
    (hf₀ : ∀ f : K, N (e₁ + f₀ • e₂) ≤ N (e₁ + f • e₂)) (a b : K) :
    N (a • (e₁ + f₀ • e₂) + b • e₂) = max (v a * N (e₁ + f₀ • e₂)) (v b * N e₂) :=
  norm_smul_add_smul_eq_max_of_le_add_smul hN (le_norm_add_smul_of_forall_le hf₀) a b

/-- **exists_norm_smul_add_smul_eq_of_forall_le.** Lemma 6.19.6 of Volume 9 of the handbook, the attained case. If the norm on the line `e₁ + K e₂` is least at `e₁' = e₁ + f₀ • e₂` and `a ≠ 0 ∨ b ≠ 0`, then `N (a • e₁' + b • e₂)` is `v c * N e₁'` or `v c * N e₂` for a nonzero `c : K`. -/
theorem exists_norm_smul_add_smul_eq_of_forall_le (hN : ValuedNorm v N) {e₁ e₂ : V} {f₀ : K}
    (hf₀ : ∀ f : K, N (e₁ + f₀ • e₂) ≤ N (e₁ + f • e₂)) {a b : K} (hab : a ≠ 0 ∨ b ≠ 0) :
    ∃ c : K, c ≠ 0 ∧ (N (a • (e₁ + f₀ • e₂) + b • e₂) = v c * N (e₁ + f₀ • e₂) ∨
      N (a • (e₁ + f₀ • e₂) + b • e₂) = v c * N e₂) :=
  exists_norm_smul_add_smul_eq_of_le_add_smul hN (le_norm_add_smul_of_forall_le hf₀) hab

/-- **exists_norm_add_smul_eq_of_forall_exists_lt.** Lemma 6.19.6 of Volume 9 of the handbook, the case that is not attained. If the norm on the line `e₁ + K e₂` has no least value, then for each `f : K` there is a nonzero `c : K` with `N (e₁ + f • e₂) = v c * N e₂`. -/
theorem exists_norm_add_smul_eq_of_forall_exists_lt (hN : ValuedNorm v N) {e₁ e₂ : V}
    (h : ∀ f : K, ∃ f' : K, N (e₁ + f' • e₂) < N (e₁ + f • e₂)) (f : K) :
    ∃ c : K, c ≠ 0 ∧ N (e₁ + f • e₂) = v c * N e₂ := by
  obtain ⟨f', hf'⟩ := h f
  have hne : f ≠ f' := by
    intro hff
    rw [hff] at hf'
    exact lt_irrefl _ hf'
  have hlt : N (-(e₁ + f' • e₂)) < N (e₁ + f • e₂) := by
    rw [hN.map_neg]
    exact hf'
  have hsub : (f - f') • e₂ = e₁ + f • e₂ + -(e₁ + f' • e₂) := by
    rw [sub_smul, ← sub_eq_add_neg, add_sub_add_left_eq_sub]
  refine ⟨f - f', sub_ne_zero.2 hne, ?_⟩
  calc N (e₁ + f • e₂) = N (e₁ + f • e₂ + -(e₁ + f' • e₂)) :=
        (hN.map_add_eq_of_lt_left hlt).symm
    _ = N ((f - f') • e₂) := by rw [hsub]
    _ = v (f - f') * N e₂ := hN.map_smul (f - f') e₂

/-- **exists_norm_smul_add_smul_eq_of_forall_exists_lt.** Lemma 6.19.6 of Volume 9 of the handbook, the case that is not attained. If the norm on the line `e₁ + K e₂` has no least value and `a ≠ 0 ∨ b ≠ 0`, then there is a nonzero `c : K` with `N (a • e₁ + b • e₂) = v c * N e₂`. -/
theorem exists_norm_smul_add_smul_eq_of_forall_exists_lt (hN : ValuedNorm v N) {e₁ e₂ : V}
    (h : ∀ f : K, ∃ f' : K, N (e₁ + f' • e₂) < N (e₁ + f • e₂)) {a b : K}
    (hab : a ≠ 0 ∨ b ≠ 0) :
    ∃ c : K, c ≠ 0 ∧ N (a • e₁ + b • e₂) = v c * N e₂ := by
  rcases eq_or_ne a 0 with ha | ha
  · refine ⟨b, hab.resolve_left fun h => h ha, ?_⟩
    rw [ha, zero_smul, zero_add, hN.map_smul]
  obtain ⟨c, hc, hc'⟩ := exists_norm_add_smul_eq_of_forall_exists_lt hN h (b / a)
  have hs : a • e₁ + b • e₂ = a • (e₁ + (b / a) • e₂) := by
    rw [smul_add, smul_smul, mul_div_cancel₀ b ha]
  refine ⟨a * c, mul_ne_zero ha hc, ?_⟩
  rw [hs, hN.map_smul, hc', Valuation.map_mul, mul_assoc]

end Singularity
