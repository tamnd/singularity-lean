/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.Field.Subfield.Basic
import Singularity.Valuation.ValueCosets

/-!
# Values that are independent modulo `p`-th powers

Let `F` be a field of characteristic `p` with a valuation `v`. Let `x_1, ..., x_m ∈ F` be nonzero, and let the values `v(x_1), ..., v(x_m)` be independent modulo the `p`-th powers of the value group. This file proves that the monomials `x_1^(e_1) ... x_m^(e_m)` with `0 ≤ e_i < p` are linearly independent over the subfield `F^p` of the `p`-th powers. The case `m = 1` is stated separately: if the class of `v(x)` modulo the `p`-th powers has order `p`, then `1, x, ..., x^(p-1)` are linearly independent over `F^p`.

This is the valuation step of the reduction of a valued function field with a finitely generated value group to a finite separable extension of a rational function field. It is for a section of Volume 9 that is in work.

The valuations are multiplicative, as in the other files of the repository. The hypothesis on the values is stated for a family `y` indexed by a type `ι`: for `i ≠ j` and each nonzero `c : F`, the value `v (y i)` is not `v c ^ p * v (y j)`. For the monomials, `ι` is `Fin m → Fin p`, the type of the exponent vectors. The statements in the form of a sum `∑ i, a i ^ p * y i = 0` do not use the characteristic. The statements in the form of linear independence take the field `F^p` as `(frobenius F p).fieldRange`, and they use `ExpChar F p`. This covers each field of prime characteristic `p`.

## Main results

* `Singularity.eq_zero_of_sum_eq_zero_of_valuation`: if two different terms of a finite sum never have the same nonzero value and the sum is `0`, then each term is `0`.
* `Singularity.eq_zero_of_sum_pow_mul_eq_zero` and `Singularity.linearIndependent_frobenius_of_valuation`: if the nonzero `y i` have values in different cosets of the `p`-th powers of the values, then `∑ i, a i ^ p * y i = 0` gives `a i = 0` for each `i`, and the `y i` are linearly independent over `F^p`.
* `Singularity.valuation_pow_ne_pow_mul_pow`: if `v x ^ i` is not a `p`-th power of a value for `0 < i < p`, then the powers `x ^ i` with `i < p` have values in different cosets of the `p`-th powers.
* `Singularity.eq_zero_of_sum_pow_mul_pow_eq_zero` and `Singularity.linearIndependent_pow_frobenius_of_valuation`: the case of one element. The relation `∑ i, a i ^ p * x ^ i = 0` gives `a i = 0` for each `i`, and `1, x, ..., x ^ (p - 1)` are linearly independent over `F^p`.
* `Singularity.eq_zero_of_sum_pow_mul_prod_pow_eq_zero` and `Singularity.linearIndependent_prod_pow_frobenius_of_valuation`: the case of several elements. The relation `∑ e, a e ^ p * ∏ i, x i ^ e i = 0` gives `a e = 0` for each exponent vector `e`, and the monomials are linearly independent over `F^p`.
* `Singularity.prod_pow_ne_pow_mul_prod_pow`: if `∏ i, v (x i) ^ d i` is no `p`-th power of a value for each exponent vector `d` with a nonzero entry, then the hypothesis of the two statements on monomials holds.

## The proof

Let `c` be an index with the largest value of a term. If two different terms never have the same nonzero value, then the value of the sum is the value `v (f c)` (`Singularity.valuation_sum_eq_sup'`). If the sum is `0`, then each term has value `0`, so each term is `0`. Assume that `v (a i ^ p * y i) = v (a j ^ p * y j)` is not zero with `i ≠ j`. Then `a i` and `a j` are not zero, and `v (y i) = v (a j / a i) ^ p * v (y j)`. This contradicts the hypothesis. For one element, `v x ^ i = v c ^ p * v x ^ j` with `i < j` gives `v x ^ (j - i) = v (c⁻¹) ^ p`, and with `j < i` it gives `v x ^ (i - j) = v c ^ p`. For the linear independence, each nonzero element of `F^p` is `b ^ p` with `b ≠ 0` in `F`, and its value is `v b ^ p`. So the coset lemma `Singularity.linearIndependent_of_valuation` applies. For the hypothesis on monomials, let `e ≠ e'` and assume `∏ i, v (x i) ^ e i = v c ^ p * ∏ i, v (x i) ^ e' i`. Put `ε i = 0` if `e' i ≤ e i` and `ε i = 1` otherwise, and put `d i = e i + p ε i - e' i`. Then `0 ≤ d i < p`, `d i ≠ 0` for an index with `e i ≠ e' i`, and `∏ i, v (x i) ^ d i = v (c ∏ i, x i ^ ε i) ^ p`. This contradicts the hypothesis.

## What is not proved

* The statement that a `p`-independent family extends to a separating transcendence basis is not proved here.
* The file does not prove that the value group of a valued function field is finitely generated, and it does not construct the family `x_1, ..., x_m` from a basis of the value group.
* Local uniformization in characteristic `p` in dimension 4 or more is open, and this module does not prove it.

## References

* The handbook, Volume 3, Lemma 2.1.2 (the independence lemma, of which this is a variant over `F^p`).
* A. J. Engler and A. Prestel, Valued Fields, Springer (2005), Section 3.2.
* F.-V. Kuhlmann, Valuation theoretic and model theoretic aspects of local uniformization, in: Resolution of Singularities, Progress in Mathematics 181, Birkhäuser (2000).
-/

namespace Singularity

section Sum

variable {F Γ₀ ι : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ₀]

/-- Let two different terms `f i`, `f j` of a finite sum never have the same nonzero value. If the sum is `0`, then each term is `0`. -/
theorem eq_zero_of_sum_eq_zero_of_valuation [Fintype ι] (v : Valuation F Γ₀) {f : ι → F}
    (hf : ∀ i j, v (f i) = v (f j) → v (f i) ≠ 0 → i = j) (h : ∑ i, f i = 0) (i : ι) :
    f i = 0 := by
  have hsum := valuation_sum_eq_sup' v ⟨i, Finset.mem_univ i⟩ fun i _ j _ => hf i j
  rw [h, map_zero] at hsum
  have hle := Finset.le_sup' (fun i => v (f i)) (Finset.mem_univ i)
  rw [← hsum] at hle
  exact (Valuation.zero_iff v).1 (le_antisymm hle (by simp))

/-- Let the nonzero `y i` have values in different cosets of the `p`-th powers of the values: `v (y i) ≠ v c ^ p * v (y j)` for `i ≠ j` and `c ≠ 0`. Then two different terms `a i ^ p * y i` and `a j ^ p * y j` never have the same nonzero value. -/
theorem eq_of_valuation_pow_mul_eq (v : Valuation F Γ₀) {p : ℕ} {y : ι → F}
    (hy : ∀ i j, i ≠ j → ∀ c : F, c ≠ 0 → v (y i) ≠ v c ^ p * v (y j)) {a : ι → F} {i j : ι}
    (h : v (a i ^ p * y i) = v (a j ^ p * y j)) (h0 : v (a i ^ p * y i) ≠ 0) : i = j := by
  by_contra hij
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · exact hy i j hij 1 one_ne_zero (by simpa using h)
  have hai : a i ≠ 0 := by
    rintro hai
    simp [hai, zero_pow hp.ne'] at h0
  have haj : a j ≠ 0 := by
    rintro haj
    rw [h] at h0
    simp [haj, zero_pow hp.ne'] at h0
  have hvi : v (a i) ^ p ≠ 0 := pow_ne_zero _ ((Valuation.ne_zero_iff v).2 hai)
  apply hy i j hij (a j / a i) (div_ne_zero haj hai)
  rw [map_mul, map_mul, map_pow, map_pow] at h
  rw [map_div₀, div_pow, div_mul_eq_mul_div, ← h, mul_div_cancel_left₀ _ hvi]

/-- Let the nonzero `y i` have values in different cosets of the `p`-th powers of the values. If `∑ i, a i ^ p * y i = 0`, then `a i = 0` for each `i`. -/
theorem eq_zero_of_sum_pow_mul_eq_zero [Fintype ι] (v : Valuation F Γ₀) {p : ℕ} {y : ι → F}
    (hy0 : ∀ i, y i ≠ 0)
    (hy : ∀ i j, i ≠ j → ∀ c : F, c ≠ 0 → v (y i) ≠ v c ^ p * v (y j)) {a : ι → F}
    (h : ∑ i, a i ^ p * y i = 0) (i : ι) : a i = 0 := by
  have hi := eq_zero_of_sum_eq_zero_of_valuation v
    (fun _ _ h h0 => eq_of_valuation_pow_mul_eq v hy h h0) h i
  rcases mul_eq_zero.1 hi with hi | hi
  · exact IsReduced.eq_zero _ ⟨p, hi⟩
  · exact absurd hi (hy0 i)

/-- Let `v x ≠ 0` and let `v x ^ i` be no `p`-th power `v a ^ p` for `0 < i < p`. Then the powers `x ^ i` with `i < p` have values in different cosets of the `p`-th powers of the values: `v (x ^ i) ≠ v c ^ p * v (x ^ j)` for `i ≠ j` and `c ≠ 0`. -/
theorem valuation_pow_ne_pow_mul_pow (v : Valuation F Γ₀) {p : ℕ} {x : F} (hx : v x ≠ 0)
    (hxp : ∀ i : ℕ, 0 < i → i < p → ∀ a : F, v x ^ i ≠ v a ^ p) :
    ∀ i j : Fin p, i ≠ j → ∀ c : F, c ≠ 0 → v (x ^ (i : ℕ)) ≠ v c ^ p * v (x ^ (j : ℕ)) := by
  intro i j hij c hc h
  rw [map_pow, map_pow] at h
  have hcp : v c ^ p ≠ 0 := pow_ne_zero _ ((Valuation.ne_zero_iff v).2 hc)
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hlt
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hlt
    refine hxp (k + 1) k.succ_pos (by omega) c⁻¹ ?_
    rw [map_inv₀, inv_pow]
    apply mul_left_cancel₀ (pow_ne_zero (i : ℕ) hx)
    rw [← pow_add, ← add_assoc, ← hk, h, mul_right_comm, mul_inv_cancel₀ hcp, one_mul]
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hlt
    refine hxp (k + 1) k.succ_pos (by omega) c (mul_left_cancel₀ (pow_ne_zero (j : ℕ) hx) ?_)
    rw [← pow_add, ← add_assoc, ← hk, h, mul_comm]

/-- The case of one element, in the form of a sum. Let `v x ≠ 0` and let `v x ^ i` be no `p`-th power `v a ^ p` for `0 < i < p`. If `∑ i, a i ^ p * x ^ i = 0` with `a : Fin p → F`, then `a i = 0` for each `i`. -/
theorem eq_zero_of_sum_pow_mul_pow_eq_zero (v : Valuation F Γ₀) {p : ℕ} {x : F} (hx : v x ≠ 0)
    (hxp : ∀ i : ℕ, 0 < i → i < p → ∀ a : F, v x ^ i ≠ v a ^ p) {a : Fin p → F}
    (h : ∑ i, a i ^ p * x ^ (i : ℕ) = 0) (i : Fin p) : a i = 0 :=
  eq_zero_of_sum_pow_mul_eq_zero v (fun _ => pow_ne_zero _ ((Valuation.ne_zero_iff v).1 hx))
    (valuation_pow_ne_pow_mul_pow v hx hxp) h i

/-- The case of several elements, in the form of a sum. Let `v (x i) ≠ 0` for each `i : Fin m`, and let the values `v (x i)` be independent modulo the `p`-th powers of the values: for two different exponent vectors `e ≠ e'` in `Fin m → Fin p` and `c ≠ 0`, the value `∏ i, v (x i) ^ e i` is not `v c ^ p * ∏ i, v (x i) ^ e' i`. If `∑ e, a e ^ p * ∏ i, x i ^ e i = 0`, then `a e = 0` for each `e`. -/
theorem eq_zero_of_sum_pow_mul_prod_pow_eq_zero (v : Valuation F Γ₀) {m p : ℕ} {x : Fin m → F}
    (hx : ∀ i, v (x i) ≠ 0)
    (hxp : ∀ e e' : Fin m → Fin p, e ≠ e' → ∀ c : F, c ≠ 0 →
      ∏ i, v (x i) ^ (e i : ℕ) ≠ v c ^ p * ∏ i, v (x i) ^ (e' i : ℕ))
    {a : (Fin m → Fin p) → F} (h : ∑ e, a e ^ p * ∏ i, x i ^ (e i : ℕ) = 0)
    (e : Fin m → Fin p) : a e = 0 := by
  refine eq_zero_of_sum_pow_mul_eq_zero v (fun e => ?_) (fun e e' he c hc => ?_) h e
  · exact Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ ((Valuation.ne_zero_iff v).1 (hx i))
  · simp only [map_prod, map_pow]
    exact hxp e e' he c hc

/-- The hypothesis of the statements on monomials from the independence of the values modulo `p`-th powers. Let `v (x i) ≠ 0` for each `i`, and let `∏ i, v (x i) ^ d i` be no `p`-th power `v a ^ p` for each exponent vector `d : Fin m → Fin p` with a nonzero entry. Then for `e ≠ e'` and each `c`, the value `∏ i, v (x i) ^ e i` is not `v c ^ p * ∏ i, v (x i) ^ e' i`. -/
theorem prod_pow_ne_pow_mul_prod_pow (v : Valuation F Γ₀) {m p : ℕ} {x : Fin m → F}
    (hx : ∀ i, v (x i) ≠ 0)
    (hxp : ∀ d : Fin m → Fin p, (∃ i, (d i : ℕ) ≠ 0) → ∀ a : F,
      ∏ i, v (x i) ^ (d i : ℕ) ≠ v a ^ p)
    (e e' : Fin m → Fin p) (he : e ≠ e') (c : F) :
    ∏ i, v (x i) ^ (e i : ℕ) ≠ v c ^ p * ∏ i, v (x i) ^ (e' i : ℕ) := by
  classical
  intro h
  set ε : Fin m → ℕ := fun i => if (e' i : ℕ) ≤ e i then 0 else 1 with hε
  have hlt : ∀ i, (e i : ℕ) + ε i * p - e' i < p := fun i => by
    have := (e i).2
    have := (e' i).2
    simp only [hε]
    split_ifs <;> omega
  set d : Fin m → Fin p := fun i => ⟨e i + ε i * p - e' i, hlt i⟩ with hdef
  have hd : ∀ i, (d i : ℕ) + e' i = e i + ε i * p := fun i => by
    simp only [hdef, hε]
    split_ifs <;> omega
  obtain ⟨i, hi⟩ := Function.ne_iff.1 he
  have hP : ∏ i, v (x i) ^ (e' i : ℕ) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hx i)
  refine hxp d ⟨i, ?_⟩ (c * ∏ i, x i ^ ε i) (mul_right_cancel₀ hP ?_)
  · have := Fin.val_ne_of_ne hi
    simp only [hdef, hε]
    split_ifs <;> omega
  · rw [← Finset.prod_mul_distrib]
    simp_rw [← pow_add, hd, pow_add, pow_mul]
    rw [Finset.prod_mul_distrib, Finset.prod_pow, h, map_mul, mul_pow, map_prod]
    simp only [map_pow]
    ac_rfl

end Sum

section Frobenius

variable {F Γ₀ ι : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ₀] {p : ℕ} [ExpChar F p]

/-- Let the nonzero `y i` have values in different cosets of the `p`-th powers of the values. Then the `y i` are linearly independent over the subfield `F^p` of the `p`-th powers. -/
theorem linearIndependent_frobenius_of_valuation (v : Valuation F Γ₀) {y : ι → F}
    (hy0 : ∀ i, y i ≠ 0)
    (hy : ∀ i j, i ≠ j → ∀ c : F, c ≠ 0 → v (y i) ≠ v c ^ p * v (y j)) :
    LinearIndependent (frobenius F p).fieldRange y := by
  refine linearIndependent_of_valuation (v := v) hy0 fun i j hij c hc => ?_
  obtain ⟨b, hb⟩ := RingHom.mem_fieldRange.1 c.2
  have hb0 : b ≠ 0 := by
    rintro rfl
    exact hc (Subtype.ext (by rw [← hb, map_zero]; rfl))
  have hcb : algebraMap (frobenius F p).fieldRange F c = b ^ p := by
    rw [← frobenius_def, hb]
    rfl
  rw [hcb, map_pow]
  exact hy i j hij b hb0

/-- The case of one element. Let `v x ≠ 0` and let `v x ^ i` be no `p`-th power `v a ^ p` for `0 < i < p`. Then `1, x, ..., x ^ (p - 1)` are linearly independent over the subfield `F^p` of the `p`-th powers. -/
theorem linearIndependent_pow_frobenius_of_valuation (v : Valuation F Γ₀) {x : F}
    (hx : v x ≠ 0) (hxp : ∀ i : ℕ, 0 < i → i < p → ∀ a : F, v x ^ i ≠ v a ^ p) :
    LinearIndependent (frobenius F p).fieldRange fun i : Fin p => x ^ (i : ℕ) :=
  linearIndependent_frobenius_of_valuation v
    (fun _ => pow_ne_zero _ ((Valuation.ne_zero_iff v).1 hx)) (valuation_pow_ne_pow_mul_pow v hx hxp)

/-- The case of several elements. Let `v (x i) ≠ 0` for each `i : Fin m`, and let the values `v (x i)` be independent modulo the `p`-th powers of the values: for two different exponent vectors `e ≠ e'` in `Fin m → Fin p` and `c ≠ 0`, the value `∏ i, v (x i) ^ e i` is not `v c ^ p * ∏ i, v (x i) ^ e' i`. Then the monomials `∏ i, x i ^ e i` are linearly independent over the subfield `F^p` of the `p`-th powers. -/
theorem linearIndependent_prod_pow_frobenius_of_valuation (v : Valuation F Γ₀) {m : ℕ}
    {x : Fin m → F} (hx : ∀ i, v (x i) ≠ 0)
    (hxp : ∀ e e' : Fin m → Fin p, e ≠ e' → ∀ c : F, c ≠ 0 →
      ∏ i, v (x i) ^ (e i : ℕ) ≠ v c ^ p * ∏ i, v (x i) ^ (e' i : ℕ)) :
    LinearIndependent (frobenius F p).fieldRange fun e : Fin m → Fin p => ∏ i, x i ^ (e i : ℕ) := by
  refine linearIndependent_frobenius_of_valuation v (fun e => ?_) (fun e e' he c hc => ?_)
  · exact Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ ((Valuation.ne_zero_iff v).1 (hx i))
  · simp only [map_prod, map_pow]
    exact hxp e e' he c hc

end Frobenius

end Singularity
