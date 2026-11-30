/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Valuation.Basic

/-!
# The cosets of an ultrametric norm on a vector space

Let `K` be a field with a valuation `v`, and let `V` be a vector space over `K`. Let `N` be an ultrametric norm on `V` with values in the same group with zero as `v`: `N x = 0` only for `x = 0`, `N (a • x) = v a * N x`, and `N (x + y) ≤ max (N x) (N y)`. This file proves that vectors whose norms lie in different cosets of the value group of `K` are linearly independent over `K`, and that the norm of a combination of them is the largest norm of a term. So if `V` has dimension `n` over `K`, the norm takes its nonzero values in at most `n` cosets of the value group.

This is the version for vector spaces of the file `Singularity/Valuation/ValueCosets.lean`, which treats the value of an element of an extension field. The handbook uses the statement for the norm on the differentials of a complete field over its subfield of `p`-th powers (Volume 9, Chapter 6). The statements are Lemma 6.19.4 and the abstract part of Theorem 6.19.5, part 1, of Volume 9 of the handbook.

The valuations are multiplicative, as in the other files of the repository. The value group of `K` is the set of the values `v c` with `c ≠ 0`. The hypothesis that `N (x i)` and `N (x j)` lie in different cosets is stated as: `N (x i) ≠ v c * N (x j)` for each `i ≠ j` and each nonzero `c : K`.

## Main definitions

* `Singularity.ValuedNorm v N`: the function `N : V → Γ₀` is an ultrametric norm on `V` over the valuation `v`. It is zero only at `0`, it is multiplicative for the scalar action, and it satisfies the ultrametric inequality.

## Main results

* `Singularity.ValuedNorm.map_neg` and `Singularity.ValuedNorm.map_add_eq_max`: `N (-x) = N x`, and `N (x + y) = max (N x) (N y)` when `N x ≠ N y`.
* `Singularity.norm_sum_eq_sup'`: if two different terms of a nonempty finite sum never have the same nonzero norm, then the norm of the sum is the largest norm of a term.
* `Singularity.norm_sum_smul_eq_sup'`: if the norms of the `x i` lie in different cosets of the value group, then `N (∑ i ∈ s, a i • x i)` is the largest of the values `v (a i) * N (x i)`.
* `Singularity.linearIndependent_of_norm_cosets`: nonzero vectors with norms in different cosets of the value group are linearly independent over `K`.
* `Singularity.card_le_finrank_of_norm_cosets`: if `V` is finite dimensional, a finite family of such vectors has at most `dim V` elements.

## The proof

First `N (-x) = N ((-1) • x) = v (-1) * N x = N x`. If `N y < N x`, then `N x = N ((x + y) + (-y)) ≤ max (N (x + y)) (N y)`, so `N x ≤ N (x + y)`, and the ultrametric inequality gives the other bound. For the sum, let `c` be an index in `s` with the largest norm `N (f c)`. If `N (f c) = 0`, then each term has norm zero, and so has the sum. Otherwise each other term has a smaller norm, because it does not have the same nonzero norm. So the sum of the other terms has a smaller norm than `f c`, and `N (∑ f i) = N (f c)`. If two terms `a i • x i` and `a j • x j` with `i ≠ j` have the same nonzero norm, then `N (x i) = v (a j / a i) * N (x j)`, and this contradicts the hypothesis. So the norm of a combination is the largest norm of a term, and it is not zero if some coefficient is not zero. This gives the linear independence, and the bound on the number of vectors is the bound of Mathlib for a linearly independent family.

## The choices

* The norm is a function `N : V → Γ₀` with the three properties bundled in the structure `Singularity.ValuedNorm`. The structure is a proposition, so the norm stays a plain function. Mathlib has no ultrametric norm with values in a general group with zero on a vector space.
* The norm has values in the group with zero `Γ₀` of the valuation, so that the coset hypothesis compares `N (x i)` and `v c * N (x j)` in the same group.
* The coset hypothesis is stated for all pairs `i ≠ j` of the index type, as in `Singularity/Valuation/ValueCosets.lean`. The index type is any type for the linear independence, and a finite type for the bound by the dimension.

## What is not proved

* The file proves only linear algebra. It does not construct a norm on the differentials of a complete field, and it does not prove a statement on complete fields or on `p`-th powers.
* Problem 6.11.13 of the handbook stays open. This file does not prove it, and it does not prove a part of a proof of it.
* Local uniformization in characteristic `p` in dimension 4 or more is open. This file does not prove it.

## References

* The handbook, Volume 9, Section 6.19, "The norm of the differentials and the distances". The statements are Lemma 6.19.4 and the abstract part of Theorem 6.19.5, part 1, of Volume 9 of the handbook.
* A. J. Engler and A. Prestel, Valued Fields, Springer (2005), Section 3.2.
-/

namespace Singularity

/-- **ValuedNorm.** The function `N : V → Γ₀` is an ultrametric norm on the vector space `V` over the valuation `v` of `K`: `N 0 = 0`, `N x = 0` only for `x = 0`, `N (a • x) = v a * N x` and `N (x + y) ≤ max (N x) (N y)`. -/
structure ValuedNorm {K Γ₀ V : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀]
    [AddCommGroup V] [Module K V] (v : Valuation K Γ₀) (N : V → Γ₀) : Prop where
  /-- **map_zero.** The norm of `0` is `0`. -/
  map_zero : N 0 = 0
  /-- **eq_zero.** A vector of norm `0` is `0`. -/
  eq_zero : ∀ x, N x = 0 → x = 0
  /-- **map_smul.** The norm of `a • x` is `v a * N x`. -/
  map_smul : ∀ (a : K) (x : V), N (a • x) = v a * N x
  /-- **map_add_le.** The ultrametric inequality. -/
  map_add_le : ∀ x y, N (x + y) ≤ max (N x) (N y)

variable {K Γ₀ V ι : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀]
  [AddCommGroup V] [Module K V] {v : Valuation K Γ₀} {N : V → Γ₀}

namespace ValuedNorm

/-- **ValuedNorm.map_neg.** The norm of `-x` is the norm of `x`. -/
theorem map_neg (hN : ValuedNorm v N) (x : V) : N (-x) = N x := by
  rw [← neg_one_smul K x, hN.map_smul, Valuation.map_neg, Valuation.map_one, one_mul]

/-- **ValuedNorm.map_add_eq_of_lt_left.** If `N y < N x`, then `N (x + y) = N x`. -/
theorem map_add_eq_of_lt_left (hN : ValuedNorm v N) {x y : V} (h : N y < N x) :
    N (x + y) = N x := by
  refine le_antisymm ((hN.map_add_le x y).trans (max_le le_rfl h.le)) ?_
  have h1 : N x ≤ max (N (x + y)) (N y) := by
    have h2 := hN.map_add_le (x + y) (-y)
    rwa [add_neg_cancel_right, hN.map_neg] at h2
  rcases le_max_iff.1 h1 with h2 | h2
  · exact h2
  · exact absurd h2 (not_le.2 h)

/-- **ValuedNorm.map_add_eq_max.** If `N x ≠ N y`, then `N (x + y) = max (N x) (N y)`. -/
theorem map_add_eq_max (hN : ValuedNorm v N) {x y : V} (h : N x ≠ N y) :
    N (x + y) = max (N x) (N y) := by
  rcases lt_or_gt_of_ne h with h | h
  · rw [add_comm, hN.map_add_eq_of_lt_left h, max_eq_right h.le]
  · rw [hN.map_add_eq_of_lt_left h, max_eq_left h.le]

/-- **ValuedNorm.map_sum_le.** If each term of a finite sum has norm at most `b`, then the sum has norm at most `b`. -/
theorem map_sum_le (hN : ValuedNorm v N) {s : Finset ι} {f : ι → V} {b : Γ₀}
    (hf : ∀ i ∈ s, N (f i) ≤ b) : N (∑ i ∈ s, f i) ≤ b :=
  Finset.sum_induction f (fun y => N y ≤ b)
    (fun _ _ h1 h2 => (hN.map_add_le _ _).trans (max_le h1 h2))
    (by
      show N 0 ≤ b
      rw [hN.map_zero]
      exact zero_le) hf

/-- **ValuedNorm.map_sum_lt.** If `b ≠ 0` and each term of a finite sum has norm less than `b`, then the sum has norm less than `b`. -/
theorem map_sum_lt (hN : ValuedNorm v N) {s : Finset ι} {f : ι → V} {b : Γ₀} (hb : b ≠ 0)
    (hf : ∀ i ∈ s, N (f i) < b) : N (∑ i ∈ s, f i) < b :=
  Finset.sum_induction f (fun y => N y < b)
    (fun _ _ h1 h2 => lt_of_le_of_lt (hN.map_add_le _ _) (max_lt h1 h2))
    (by
      show N 0 < b
      rw [hN.map_zero]
      exact zero_lt_iff.2 hb) hf

end ValuedNorm

/-- **norm_sum_eq_sup'.** Let `s` be a nonempty finset and let two different terms `f i`, `f j` with `i, j ∈ s` never have the same nonzero norm. Then the norm of the sum is the largest norm of a term. -/
theorem norm_sum_eq_sup' (hN : ValuedNorm v N) {s : Finset ι} (hs : s.Nonempty) {f : ι → V}
    (hf : ∀ i ∈ s, ∀ j ∈ s, N (f i) = N (f j) → N (f i) ≠ 0 → i = j) :
    N (∑ i ∈ s, f i) = s.sup' hs fun i => N (f i) := by
  classical
  obtain ⟨c, hc, hmax⟩ := Finset.exists_max_image s (fun i => N (f i)) hs
  have hsup : (s.sup' hs fun i => N (f i)) = N (f c) :=
    le_antisymm (Finset.sup'_le _ _ hmax) (Finset.le_sup' (fun i => N (f i)) hc)
  rw [hsup, ← Finset.add_sum_erase s f hc]
  rcases eq_or_ne (N (f c)) 0 with h0 | h0
  · refine le_antisymm ?_ (by rw [h0]; exact zero_le)
    exact (hN.map_add_le _ _).trans
      (max_le le_rfl (hN.map_sum_le fun i hi => hmax i (Finset.mem_of_mem_erase hi)))
  refine hN.map_add_eq_of_lt_left (hN.map_sum_lt h0 fun i hi => ?_)
  refine lt_of_le_of_ne (hmax i (Finset.mem_of_mem_erase hi)) fun h => ?_
  exact Finset.ne_of_mem_erase hi (hf i (Finset.mem_of_mem_erase hi) c hc h (h ▸ h0))

/-- **eq_of_norm_smul_eq.** Two terms `a i • x i` and `a j • x j` with `i ≠ j` and the same nonzero norm give a nonzero `c : K` with `N (x i) = v c * N (x j)`. So if the norms of the `x i` lie in different cosets of the value group, two such terms have the same index. -/
theorem eq_of_norm_smul_eq (hN : ValuedNorm v N) {x : ι → V}
    (hx : ∀ i j, i ≠ j → ∀ c : K, c ≠ 0 → N (x i) ≠ v c * N (x j))
    {a : ι → K} {i j : ι} (h : N (a i • x i) = N (a j • x j)) (h0 : N (a i • x i) ≠ 0) :
    i = j := by
  by_contra hij
  rw [hN.map_smul, hN.map_smul] at h
  rw [hN.map_smul] at h0
  have hai : a i ≠ 0 := by
    intro hai
    rw [hai, Valuation.map_zero, zero_mul] at h0
    exact h0 rfl
  have haj : a j ≠ 0 := by
    intro haj
    rw [haj, Valuation.map_zero, zero_mul] at h
    exact h0 h
  have hvi : v (a i) ≠ 0 := (Valuation.ne_zero_iff v).2 hai
  apply hx i j hij (a j / a i) (div_ne_zero haj hai)
  rw [map_div₀, div_mul_eq_mul_div, ← h, mul_div_cancel_left₀ _ hvi]

/-- **norm_sum_smul_eq_sup'.** The norm formula. If the norms of the `x i` lie in different cosets of the value group of `K`, then for each nonempty finset `s` and each `a : ι → K` the norm of `∑ i ∈ s, a i • x i` is the largest of the values `v (a i) * N (x i)`. -/
theorem norm_sum_smul_eq_sup' (hN : ValuedNorm v N) {x : ι → V}
    (hx : ∀ i j, i ≠ j → ∀ c : K, c ≠ 0 → N (x i) ≠ v c * N (x j))
    {s : Finset ι} (hs : s.Nonempty) (a : ι → K) :
    N (∑ i ∈ s, a i • x i) = s.sup' hs fun i => v (a i) * N (x i) :=
  (norm_sum_eq_sup' hN hs (f := fun i => a i • x i)
    fun _ _ _ _ h h0 => eq_of_norm_smul_eq hN hx (a := a) h h0).trans
    (Finset.sup'_congr hs rfl fun i _ => hN.map_smul (a i) (x i))

/-- **norm_sum_smul_ne_zero.** If the norms of the nonzero `x i` lie in different cosets of the value group of `K` and `a i ≠ 0` for some `i ∈ s`, then `∑ i ∈ s, a i • x i` has a nonzero norm. -/
theorem norm_sum_smul_ne_zero (hN : ValuedNorm v N) {x : ι → V} (hx0 : ∀ i, x i ≠ 0)
    (hx : ∀ i j, i ≠ j → ∀ c : K, c ≠ 0 → N (x i) ≠ v c * N (x j))
    {s : Finset ι} (a : ι → K) {i : ι} (hi : i ∈ s) (hai : a i ≠ 0) :
    N (∑ i ∈ s, a i • x i) ≠ 0 := by
  rw [norm_sum_smul_eq_sup' hN hx ⟨i, hi⟩ a]
  refine ne_of_gt (lt_of_lt_of_le ?_ (Finset.le_sup' (fun i => v (a i) * N (x i)) hi))
  rw [zero_lt_iff]
  exact mul_ne_zero ((Valuation.ne_zero_iff v).2 hai) fun h => hx0 i (hN.eq_zero _ h)

/-- **eq_zero_of_norm_sum_smul_eq_zero.** If the norms of the nonzero `x i` lie in different cosets of the value group of `K` and `∑ i ∈ s, a i • x i = 0`, then `a i = 0` for each `i ∈ s`. -/
theorem eq_zero_of_norm_sum_smul_eq_zero (hN : ValuedNorm v N) {x : ι → V}
    (hx0 : ∀ i, x i ≠ 0) (hx : ∀ i j, i ≠ j → ∀ c : K, c ≠ 0 → N (x i) ≠ v c * N (x j))
    {s : Finset ι} {a : ι → K} (h : ∑ i ∈ s, a i • x i = 0) {i : ι} (hi : i ∈ s) :
    a i = 0 := by
  by_contra hai
  exact norm_sum_smul_ne_zero hN hx0 hx a hi hai (by rw [h, hN.map_zero])

/-- **linearIndependent_of_norm_cosets.** Nonzero vectors with norms in different cosets of the value group of `K` are linearly independent over `K`. -/
theorem linearIndependent_of_norm_cosets (hN : ValuedNorm v N) {x : ι → V}
    (hx0 : ∀ i, x i ≠ 0) (hx : ∀ i j, i ≠ j → ∀ c : K, c ≠ 0 → N (x i) ≠ v c * N (x j)) :
    LinearIndependent K x :=
  linearIndependent_iff'.2 fun _ _ h _ hi => eq_zero_of_norm_sum_smul_eq_zero hN hx0 hx h hi

/-- **card_le_finrank_of_norm_cosets.** If `V` is finite dimensional over `K`, a finite family of nonzero vectors with norms in different cosets of the value group of `K` has at most `dim V` elements. So the nonzero values of the norm lie in at most `dim V` cosets of the value group. -/
theorem card_le_finrank_of_norm_cosets [FiniteDimensional K V] [Fintype ι] (hN : ValuedNorm v N)
    {x : ι → V} (hx0 : ∀ i, x i ≠ 0)
    (hx : ∀ i j, i ≠ j → ∀ c : K, c ≠ 0 → N (x i) ≠ v c * N (x j)) :
    Fintype.card ι ≤ Module.finrank K V :=
  (linearIndependent_of_norm_cosets hN hx0 hx).fintype_card_le_finrank

end Singularity
