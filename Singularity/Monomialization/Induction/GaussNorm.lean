/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Basic.NNReal.Basic
import Mathlib.RingTheory.Valuation.Basic

/-!
# Gauss norms and the zero count

Item (H10) of Proposition 14.1.4 of Volume 10 of the handbook, for a field `K` with a valuation `v` to `ℝ≥0`, written multiplicatively as an absolute value. For a polynomial `P = ∑ P_j Y^j` over `K` and `r > 0`, the Gauss norm is `‖P‖_r = max_j |P_j| r^j`, and `ι_r(P)` is the largest `j` with `|P_j| r^j = ‖P‖_r`.

## Main definitions

* `gaussNorm v r P`: the Gauss norm `‖P‖_r`.
* `gaussIndex v r P`: the index `ι_r(P)`.
* `gaussIndexMin v r P`: the index `i_r(P)`, the smallest `j` with `|P_j| r^j = ‖P‖_r` (Definition 5.3.1).

## Main results

* `valuation_eval_le_gaussNorm`: if `|z| ≤ r`, then `|P(z)| ≤ ‖P‖_r`.
* `gaussNorm_mul`, `gaussIndex_mul`: `‖PQ‖_r = ‖P‖_r ‖Q‖_r` and `ι_r(PQ) = ι_r(P) + ι_r(Q)` for non-zero `P` and `Q`.
* `gaussNorm_C_mul_prod`, `gaussIndex_C_mul_prod`: if `P = c ∏_i (Y - τ_i)` with `c ≠ 0`, then `‖P‖_r = |c| ∏_i max(r, |τ_i|)` and `ι_r(P)` is the number of the `τ_i` in the disc `D(0, r)`, counted with multiplicity.
* `gaussIndexMin_mul`, `gaussIndexMin_C_mul_prod`: Theorem 5.3.3(a) for the smallest index, `i_r(PQ) = i_r(P) + i_r(Q)`, and `i_r(c ∏_i (Y - τ_i))` is the number of the `τ_i` in the open disc `D^-(0, r)`.
* `gaussNorm_sub_of_lt`: a perturbation `H` with `‖H‖_r < ‖P‖_r` changes neither `‖P‖_r` nor `ι_r(P)`.
* `valuation_eval_eq_gaussNorm`: if moreover `u ≠ 0` and `|u - τ_i| = max(|u|, |τ_i|)` for all `i`, then `|P(u)| = ‖P‖_{|u|}`.

## The proof

The proof is the book's. Let `a = ι_r(P)` and `b = ι_r(Q)`. Every term `P_i Q_j` of the coefficient `(PQ)_e` has `|P_i Q_j| r^e ≤ ‖P‖_r ‖Q‖_r`, with strict inequality when `i > a` or `j > b`. In `(PQ)_{a+b}` only the term `P_a Q_b` reaches the bound, and in `(PQ)_e` with `e > a + b` no term does.
-/

open Polynomial NNReal

namespace Singularity.Monomialization

variable {K : Type*} [Field K] (v : Valuation K ℝ≥0) (r : ℝ≥0)

/-- The Gauss norm `‖P‖_r = max_j |P_j| r^j` of a polynomial `P` (Proposition 14.1.4, (H10)). -/
noncomputable def gaussNorm (P : K[X]) : ℝ≥0 :=
  P.support.sup fun j => v (P.coeff j) * r ^ j

/-- The index `ι_r(P)`, the largest `j` with `|P_j| r^j = ‖P‖_r` (Proposition 14.1.4, (H10)). It is `0` for `P = 0`. -/
noncomputable def gaussIndex (P : K[X]) : ℕ :=
  open Classical in (P.support.filter fun j => v (P.coeff j) * r ^ j = gaussNorm v r P).sup id

variable {v r}

theorem le_gaussNorm (P : K[X]) (j : ℕ) : v (P.coeff j) * r ^ j ≤ gaussNorm v r P := by
  by_cases hj : j ∈ P.support
  · exact Finset.le_sup (f := fun j => v (P.coeff j) * r ^ j) hj
  · rw [Polynomial.notMem_support_iff.1 hj, map_zero, zero_mul]
    exact zero_le

/-- The ultrametric inequality for a polynomial: if `|z| ≤ r`, then `|P(z)| ≤ ‖P‖_r`. -/
theorem valuation_eval_le_gaussNorm (P : K[X]) {z : K} (hz : v z ≤ r) :
    v (P.eval z) ≤ gaussNorm v r P := by
  rw [eval_eq_sum, Polynomial.sum_def]
  refine Valuation.map_sum_le _ fun j _ => ?_
  rw [map_mul, map_pow]
  exact (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le hz j)).trans (le_gaussNorm P j)

/-- The Gauss norm is the least common bound of the terms that one of them reaches. -/
theorem gaussNorm_eq_of {P : K[X]} {m : ℝ≥0} {a : ℕ} (hle : ∀ j, v (P.coeff j) * r ^ j ≤ m)
    (ha : v (P.coeff a) * r ^ a = m) : gaussNorm v r P = m :=
  le_antisymm (Finset.sup_le fun j _ => hle j) (ha ▸ le_gaussNorm P a)

theorem gaussNorm_pos (hr : 0 < r) {P : K[X]} (hP : P ≠ 0) : 0 < gaussNorm v r P := by
  obtain ⟨j, hj⟩ : ∃ j, P.coeff j ≠ 0 := by
    by_contra h
    push Not at h
    exact hP (Polynomial.ext fun j => by simp [h j])
  exact (mul_pos (zero_lt_iff.2 ((map_ne_zero v).2 hj)) (pow_pos hr j)).trans_le
    (le_gaussNorm P j)

/-- The index `ι_r(P)` is the index with `|P_a| r^a = ‖P‖_r` and `|P_j| r^j < ‖P‖_r` for `j > a`. -/
theorem gaussIndex_spec (hr : 0 < r) {P : K[X]} (hP : P ≠ 0) :
    v (P.coeff (gaussIndex v r P)) * r ^ gaussIndex v r P = gaussNorm v r P ∧
      ∀ j, gaussIndex v r P < j → v (P.coeff j) * r ^ j < gaussNorm v r P := by
  classical
  set m := gaussNorm v r P
  have hm := gaussNorm_pos (v := v) hr hP
  set S := P.support.filter fun j => v (P.coeff j) * r ^ j = m
  have hS : S.Nonempty := by
    obtain ⟨j, hj, hjm⟩ := Finset.exists_mem_eq_sup P.support (Polynomial.nonempty_support_iff.2 hP)
      fun j => v (P.coeff j) * r ^ j
    exact ⟨j, Finset.mem_filter.2 ⟨hj, hjm.symm⟩⟩
  have hidx : gaussIndex v r P = S.sup id := by simp only [gaussIndex, S, m]
  obtain ⟨a, ha, haS⟩ := Finset.exists_mem_eq_sup S hS id
  rw [hidx, haS]
  refine ⟨(Finset.mem_filter.1 ha).2, fun j hj => (le_gaussNorm P j).lt_of_ne fun hjm => ?_⟩
  have hjS : j ∈ S := by
    refine Finset.mem_filter.2 ⟨Polynomial.mem_support_iff.2 fun h0 => ?_, hjm⟩
    rw [h0, map_zero, zero_mul] at hjm
    exact hm.ne hjm
  have h1 : j ≤ S.sup id := Finset.le_sup (f := id) hjS
  rw [haS] at h1
  simp only [id] at h1 hj
  omega

/-- The index `ι_r(P)` is determined by the two properties of `gaussIndex_spec`. -/
theorem gaussIndex_eq_of (hr : 0 < r) {P : K[X]} (hP : P ≠ 0) {a : ℕ}
    (ha : v (P.coeff a) * r ^ a = gaussNorm v r P)
    (hlt : ∀ j, a < j → v (P.coeff j) * r ^ j < gaussNorm v r P) : gaussIndex v r P = a := by
  obtain ⟨h1, h2⟩ := gaussIndex_spec hr hP
  rcases lt_trichotomy (gaussIndex v r P) a with h | h | h
  · exact absurd ha (h2 a h).ne
  · exact h
  · exact absurd h1 (hlt _ h).ne

/-- Every term of `(PQ)_e` is bounded by `‖P‖_r ‖Q‖_r`, and strictly when `i > ι_r(P)` or `j > ι_r(Q)`. -/
private theorem term_le (P Q : K[X]) (i j : ℕ) :
    v (P.coeff i * Q.coeff j) * r ^ (i + j) =
      (v (P.coeff i) * r ^ i) * (v (Q.coeff j) * r ^ j) := by
  rw [map_mul, pow_add]
  ring

private theorem coeff_mul_le (hr : 0 < r) {P Q : K[X]} {M : ℝ≥0} (e : ℕ)
    (hM : ∀ i j, i + j = e → v (P.coeff i) * r ^ i * (v (Q.coeff j) * r ^ j) ≤ M) :
    v ((P * Q).coeff e) * r ^ e ≤ M := by
  have hre : 0 < r ^ e := pow_pos hr e
  rw [← le_mul_inv_iff₀ hre, Polynomial.coeff_mul]
  refine v.map_sum_le fun x hx => ?_
  rw [le_mul_inv_iff₀ hre, ← (Finset.mem_antidiagonal.1 hx), term_le]
  exact hM _ _ (Finset.mem_antidiagonal.1 hx)

private theorem coeff_mul_lt (hr : 0 < r) {P Q : K[X]} {M : ℝ≥0} (hM0 : M ≠ 0) (e : ℕ)
    (hM : ∀ i j, i + j = e → v (P.coeff i) * r ^ i * (v (Q.coeff j) * r ^ j) < M) :
    v ((P * Q).coeff e) * r ^ e < M := by
  have hre : 0 < r ^ e := pow_pos hr e
  rw [← lt_mul_inv_iff₀ hre, Polynomial.coeff_mul]
  refine v.map_sum_lt (mul_ne_zero hM0 (inv_ne_zero hre.ne')) fun x hx => ?_
  rw [lt_mul_inv_iff₀ hre, ← (Finset.mem_antidiagonal.1 hx), term_le]
  exact hM _ _ (Finset.mem_antidiagonal.1 hx)

/-- A product of two terms is below `‖P‖_r ‖Q‖_r` when one of the indices passes `ι_r`. -/
private theorem term_lt (hr : 0 < r) {P Q : K[X]} (hP : P ≠ 0) (hQ : Q ≠ 0) {i j : ℕ}
    (h : gaussIndex v r P < i ∨ gaussIndex v r Q < j) :
    v (P.coeff i) * r ^ i * (v (Q.coeff j) * r ^ j) < gaussNorm v r P * gaussNorm v r Q := by
  rcases h with h | h
  · exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos ((gaussIndex_spec hr hP).2 i h)
      (le_gaussNorm Q j) zero_le (gaussNorm_pos hr hQ)
  · exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos (le_gaussNorm P i)
      ((gaussIndex_spec hr hQ).2 j h) zero_le (gaussNorm_pos hr hP)

/-- The value of the coefficient `(PQ)_{a+b}`, where `a = ι_r(P)` and `b = ι_r(Q)`. -/
private theorem coeff_mul_gaussIndex (hr : 0 < r) {P Q : K[X]} (hP : P ≠ 0) (hQ : Q ≠ 0) :
    v ((P * Q).coeff (gaussIndex v r P + gaussIndex v r Q)) *
        r ^ (gaussIndex v r P + gaussIndex v r Q) = gaussNorm v r P * gaussNorm v r Q := by
  classical
  set a := gaussIndex v r P
  set b := gaussIndex v r Q
  have hab : (a, b) ∈ Finset.antidiagonal (a + b) := Finset.mem_antidiagonal.2 rfl
  have hval : v (P.coeff a * Q.coeff b) * r ^ (a + b) = gaussNorm v r P * gaussNorm v r Q := by
    rw [term_le, (gaussIndex_spec hr hP).1, (gaussIndex_spec hr hQ).1]
  rw [Polynomial.coeff_mul, v.map_sum_eq_of_lt hab fun x hx => ?_, hval]
  obtain ⟨hx, hne⟩ := Finset.mem_sdiff.1 hx
  have hx' := Finset.mem_antidiagonal.1 hx
  have hor : a < x.1 ∨ b < x.2 := by
    by_contra h
    push Not at h
    exact hne (Finset.mem_singleton.2 (Prod.ext (by omega) (by omega)))
  have hre : 0 < r ^ (a + b) := pow_pos hr _
  rw [← mul_lt_mul_iff_of_pos_right hre, hval]
  conv_lhs => rw [← hx', term_le]
  exact term_lt hr hP hQ hor

/-- (H10): the Gauss norm is multiplicative, `‖PQ‖_r = ‖P‖_r ‖Q‖_r`. -/
theorem gaussNorm_mul (hr : 0 < r) {P Q : K[X]} (hP : P ≠ 0) (hQ : Q ≠ 0) :
    gaussNorm v r (P * Q) = gaussNorm v r P * gaussNorm v r Q :=
  gaussNorm_eq_of (fun e => coeff_mul_le hr e fun i j _ =>
      mul_le_mul' (le_gaussNorm P i) (le_gaussNorm Q j))
    (coeff_mul_gaussIndex hr hP hQ)

/-- (H10): the index is additive, `ι_r(PQ) = ι_r(P) + ι_r(Q)`. -/
theorem gaussIndex_mul (hr : 0 < r) {P Q : K[X]} (hP : P ≠ 0) (hQ : Q ≠ 0) :
    gaussIndex v r (P * Q) = gaussIndex v r P + gaussIndex v r Q := by
  refine gaussIndex_eq_of hr (mul_ne_zero hP hQ) ?_ fun e he => ?_
  · rw [gaussNorm_mul hr hP hQ]
    exact coeff_mul_gaussIndex hr hP hQ
  · rw [gaussNorm_mul hr hP hQ]
    refine coeff_mul_lt hr (mul_pos (gaussNorm_pos hr hP) (gaussNorm_pos hr hQ)).ne' e
      fun i j hij => term_lt hr hP hQ ?_
    by_contra h
    push Not at h
    omega

theorem gaussNorm_C (c : K) : gaussNorm v r (C c) = v c :=
  gaussNorm_eq_of (a := 0) (fun j => by
    rcases j with _ | j
    · simp
    · simp) (by simp)

theorem gaussIndex_C (hr : 0 < r) {c : K} (hc : c ≠ 0) : gaussIndex v r (C c) = 0 :=
  gaussIndex_eq_of hr (C_ne_zero.2 hc) (by simp [gaussNorm_C]) fun j hj => by
    rw [Polynomial.coeff_C_of_ne_zero hj.ne', map_zero, zero_mul, gaussNorm_C]
    exact zero_lt_iff.2 ((map_ne_zero v).2 hc)

private theorem coeff_X_sub_C_le (τ : K) (j : ℕ) :
    v ((X - C τ).coeff j) * r ^ j ≤ max r (v τ) := by
  rcases j with _ | _ | j
  · simp
  · simp
  · simp [Polynomial.coeff_X]

theorem gaussNorm_X_sub_C (τ : K) : gaussNorm v r (X - C τ) = max r (v τ) := by
  rcases le_total (v τ) r with h | h
  · exact gaussNorm_eq_of (a := 1) (coeff_X_sub_C_le τ) (by simp [max_eq_left h])
  · exact gaussNorm_eq_of (a := 0) (coeff_X_sub_C_le τ) (by simp [max_eq_right h])

/-- (H10): `ι_r(Y - τ)` is `1` if `|τ| ≤ r` and `0` otherwise. -/
theorem gaussIndex_X_sub_C (hr : 0 < r) (τ : K) :
    gaussIndex v r (X - C τ) = if v τ ≤ r then 1 else 0 := by
  have hne := X_sub_C_ne_zero τ
  have hm : 0 < max r (v τ) := hr.trans_le (le_max_left _ _)
  split_ifs with h
  · refine gaussIndex_eq_of hr hne (by simp [gaussNorm_X_sub_C, max_eq_left h]) fun j hj => ?_
    rw [gaussNorm_X_sub_C]
    rcases j with _ | _ | j
    · omega
    · omega
    · simpa [Polynomial.coeff_X, Polynomial.coeff_C] using hm
  · push Not at h
    refine gaussIndex_eq_of hr hne (by simp [gaussNorm_X_sub_C, max_eq_right h.le]) fun j hj => ?_
    rw [gaussNorm_X_sub_C, max_eq_right h.le]
    rcases j with _ | _ | j
    · omega
    · simpa using h
    · simpa [Polynomial.coeff_X, Polynomial.coeff_C] using hr.trans h

theorem prod_X_sub_C_ne_zero (s : Multiset K) : (s.map fun τ => X - C τ).prod ≠ 0 :=
  Multiset.prod_ne_zero fun h => by
    obtain ⟨τ, -, hτ⟩ := Multiset.mem_map.1 h
    exact X_sub_C_ne_zero τ hτ

/-- (H10): `‖c ∏_i (Y - τ_i)‖_r = |c| ∏_i max(r, |τ_i|)`. -/
theorem gaussNorm_C_mul_prod (hr : 0 < r) {c : K} (hc : c ≠ 0) (s : Multiset K) :
    gaussNorm v r (C c * (s.map fun τ => X - C τ).prod) =
      v c * (s.map fun τ => max r (v τ)).prod := by
  rw [gaussNorm_mul hr (C_ne_zero.2 hc) (prod_X_sub_C_ne_zero s), gaussNorm_C]
  congr 1
  induction s using Multiset.induction_on with
  | empty => simpa using gaussNorm_C (v := v) (r := r) (1 : K)
  | cons τ s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, gaussNorm_mul hr (X_sub_C_ne_zero τ)
      (prod_X_sub_C_ne_zero s), gaussNorm_X_sub_C, ih, Multiset.map_cons, Multiset.prod_cons]

/-- (H10): `ι_r(c ∏_i (Y - τ_i))` is the number of the `τ_i` in the disc `D(0, r)`, counted with multiplicity. -/
theorem gaussIndex_C_mul_prod (hr : 0 < r) {c : K} (hc : c ≠ 0) (s : Multiset K) :
    gaussIndex v r (C c * (s.map fun τ => X - C τ).prod) =
      Multiset.card (s.filter fun τ => v τ ≤ r) := by
  rw [gaussIndex_mul hr (C_ne_zero.2 hc) (prod_X_sub_C_ne_zero s), gaussIndex_C hr hc, zero_add]
  induction s using Multiset.induction_on with
  | empty => simpa using gaussIndex_C hr (v := v) (one_ne_zero (α := K))
  | cons τ s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, gaussIndex_mul hr (X_sub_C_ne_zero τ)
      (prod_X_sub_C_ne_zero s), gaussIndex_X_sub_C hr, ih, Multiset.filter_cons]
    split_ifs <;> simp [add_comm]

/-- (H10): if `u ≠ 0` and `|u - τ_i| = max(|u|, |τ_i|)` for all `i`, then the value of `P = c ∏_i (Y - τ_i)` at `u` is `|P(u)| = ‖P‖_{|u|} = max_j |P_j| |u|^j`. -/
theorem valuation_eval_eq_gaussNorm {c u : K} (hc : c ≠ 0) (hu : u ≠ 0) (s : Multiset K)
    (hs : ∀ τ ∈ s, v (u - τ) = max (v u) (v τ)) :
    v ((C c * (s.map fun τ => X - C τ).prod).eval u) =
      gaussNorm v (v u) (C c * (s.map fun τ => X - C τ).prod) := by
  rw [gaussNorm_C_mul_prod (zero_lt_iff.2 ((map_ne_zero v).2 hu)) hc, eval_mul, eval_C,
    eval_multiset_prod, map_mul, Multiset.map_map]
  congr 1
  rw [map_multiset_prod, Multiset.map_map]
  exact congrArg Multiset.prod (Multiset.map_congr rfl fun τ hτ => by simpa using hs τ hτ)

/-! ### The smallest index `i_r` -/

/-- Some term `|P_j| r^j` reaches the Gauss norm `‖P‖_r`; for `P = 0` every term does. -/
theorem exists_eq_gaussNorm (P : K[X]) : ∃ j, v (P.coeff j) * r ^ j = gaussNorm v r P := by
  by_cases hP : P = 0
  · exact ⟨0, by simp [hP, gaussNorm]⟩
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup P.support (Polynomial.nonempty_support_iff.2 hP)
    fun j => v (P.coeff j) * r ^ j
  exact ⟨j, hj.symm⟩

variable (v r) in
/-- The index `i_r(P)`, the smallest `j` with `|P_j| r^j = ‖P‖_r` (Definition 5.3.1). It is `0` for `P = 0`. -/
noncomputable def gaussIndexMin (P : K[X]) : ℕ :=
  open Classical in Nat.find (exists_eq_gaussNorm (v := v) (r := r) P)

/-- The index `i_r(P)` is the index with `|P_a| r^a = ‖P‖_r` and `|P_j| r^j < ‖P‖_r` for `j < a`. -/
theorem gaussIndexMin_spec (P : K[X]) :
    v (P.coeff (gaussIndexMin v r P)) * r ^ gaussIndexMin v r P = gaussNorm v r P ∧
      ∀ j, j < gaussIndexMin v r P → v (P.coeff j) * r ^ j < gaussNorm v r P := by
  classical
  refine ⟨Nat.find_spec (exists_eq_gaussNorm (v := v) (r := r) P), fun j hj =>
    (le_gaussNorm P j).lt_of_ne (Nat.find_min (exists_eq_gaussNorm (v := v) (r := r) P) ?_)⟩
  simpa [gaussIndexMin] using hj

/-- The index `i_r(P)` is determined by the two properties of `gaussIndexMin_spec`. -/
theorem gaussIndexMin_eq_of {P : K[X]} {a : ℕ} (ha : v (P.coeff a) * r ^ a = gaussNorm v r P)
    (hlt : ∀ j, j < a → v (P.coeff j) * r ^ j < gaussNorm v r P) : gaussIndexMin v r P = a := by
  obtain ⟨h1, h2⟩ := gaussIndexMin_spec (v := v) (r := r) P
  rcases lt_trichotomy (gaussIndexMin v r P) a with h | h | h
  · exact absurd h1 (hlt _ h).ne
  · exact h
  · exact absurd ha (h2 a h).ne

/-- A product of two terms is below `‖P‖_r ‖Q‖_r` when one of the indices is below `i_r`. -/
private theorem term_lt_min (hr : 0 < r) {P Q : K[X]} (hP : P ≠ 0) (hQ : Q ≠ 0) {i j : ℕ}
    (h : i < gaussIndexMin v r P ∨ j < gaussIndexMin v r Q) :
    v (P.coeff i) * r ^ i * (v (Q.coeff j) * r ^ j) < gaussNorm v r P * gaussNorm v r Q := by
  rcases h with h | h
  · exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos ((gaussIndexMin_spec P).2 i h)
      (le_gaussNorm Q j) zero_le (gaussNorm_pos hr hQ)
  · exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos (le_gaussNorm P i)
      ((gaussIndexMin_spec Q).2 j h) zero_le (gaussNorm_pos hr hP)

/-- The value of the coefficient `(PQ)_{a+b}`, where `a = i_r(P)` and `b = i_r(Q)`. -/
private theorem coeff_mul_gaussIndexMin (hr : 0 < r) {P Q : K[X]} (hP : P ≠ 0) (hQ : Q ≠ 0) :
    v ((P * Q).coeff (gaussIndexMin v r P + gaussIndexMin v r Q)) *
        r ^ (gaussIndexMin v r P + gaussIndexMin v r Q) = gaussNorm v r P * gaussNorm v r Q := by
  classical
  set a := gaussIndexMin v r P
  set b := gaussIndexMin v r Q
  have hab : (a, b) ∈ Finset.antidiagonal (a + b) := Finset.mem_antidiagonal.2 rfl
  have hval : v (P.coeff a * Q.coeff b) * r ^ (a + b) = gaussNorm v r P * gaussNorm v r Q := by
    rw [term_le, (gaussIndexMin_spec P).1, (gaussIndexMin_spec Q).1]
  rw [Polynomial.coeff_mul, v.map_sum_eq_of_lt hab fun x hx => ?_, hval]
  obtain ⟨hx, hne⟩ := Finset.mem_sdiff.1 hx
  have hx' := Finset.mem_antidiagonal.1 hx
  have hor : x.1 < a ∨ x.2 < b := by
    by_contra h
    push Not at h
    exact hne (Finset.mem_singleton.2 (Prod.ext (by omega) (by omega)))
  have hre : 0 < r ^ (a + b) := pow_pos hr _
  rw [← mul_lt_mul_iff_of_pos_right hre, hval]
  conv_lhs => rw [← hx', term_le]
  exact term_lt_min hr hP hQ hor

/-- Theorem 5.3.3(a): the smallest index is additive, `i_r(PQ) = i_r(P) + i_r(Q)`. -/
theorem gaussIndexMin_mul (hr : 0 < r) {P Q : K[X]} (hP : P ≠ 0) (hQ : Q ≠ 0) :
    gaussIndexMin v r (P * Q) = gaussIndexMin v r P + gaussIndexMin v r Q := by
  refine gaussIndexMin_eq_of ?_ fun e he => ?_
  · rw [gaussNorm_mul hr hP hQ]
    exact coeff_mul_gaussIndexMin hr hP hQ
  · rw [gaussNorm_mul hr hP hQ]
    refine coeff_mul_lt hr (mul_pos (gaussNorm_pos hr hP) (gaussNorm_pos hr hQ)).ne' e
      fun i j hij => term_lt_min hr hP hQ ?_
    by_contra h
    push Not at h
    omega

/-- `i_r(c) = 0` for a constant `c`. -/
theorem gaussIndexMin_C (c : K) : gaussIndexMin v r (C c) = 0 :=
  gaussIndexMin_eq_of (by simp [gaussNorm_C]) fun j hj => absurd hj (Nat.not_lt_zero j)

/-- `i_r(Y - τ)` is `1` if `|τ| < r` and `0` otherwise (Step 1 of the proof of Theorem 5.3.3). -/
theorem gaussIndexMin_X_sub_C (τ : K) :
    gaussIndexMin v r (X - C τ) = if v τ < r then 1 else 0 := by
  split_ifs with h
  · refine gaussIndexMin_eq_of (by simp [gaussNorm_X_sub_C, max_eq_left h.le]) fun j hj => ?_
    obtain rfl : j = 0 := by omega
    simpa [gaussNorm_X_sub_C, max_eq_left h.le] using h
  · push Not at h
    exact gaussIndexMin_eq_of (by simp [gaussNorm_X_sub_C, max_eq_right h]) fun j hj =>
      absurd hj (Nat.not_lt_zero j)

/-- Step 4 of the proof of Theorem 5.3.3: `i_r(c ∏_i (Y - τ_i))` is the number of the `τ_i` in the open disc `D^-(0, r)`, counted with multiplicity. -/
theorem gaussIndexMin_C_mul_prod (hr : 0 < r) {c : K} (hc : c ≠ 0) (s : Multiset K) :
    gaussIndexMin v r (C c * (s.map fun τ => X - C τ).prod) =
      Multiset.card (s.filter fun τ => v τ < r) := by
  rw [gaussIndexMin_mul hr (C_ne_zero.2 hc) (prod_X_sub_C_ne_zero s), gaussIndexMin_C, zero_add]
  induction s using Multiset.induction_on with
  | empty => simpa using gaussIndexMin_C (v := v) (r := r) (1 : K)
  | cons τ s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, gaussIndexMin_mul hr (X_sub_C_ne_zero τ)
      (prod_X_sub_C_ne_zero s), gaussIndexMin_X_sub_C, ih, Multiset.filter_cons]
    split_ifs <;> simp [add_comm]


/-! ### Bounds and perturbations -/

/-- The Gauss norm `‖P‖_r` is at most every common bound of the terms `|P_j| r^j`. -/
theorem gaussNorm_le {P : K[X]} {m : ℝ≥0} (h : ∀ j, v (P.coeff j) * r ^ j ≤ m) :
    gaussNorm v r P ≤ m :=
  Finset.sup_le fun j _ => h j

/-- The Gauss norm `‖P‖_r` is monotone in `r`. -/
theorem gaussNorm_mono {r' : ℝ≥0} (h : r ≤ r') (P : K[X]) :
    gaussNorm v r P ≤ gaussNorm v r' P :=
  gaussNorm_le fun j =>
    (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le h j)).trans (le_gaussNorm P j)

/-- `‖-P‖_r = ‖P‖_r`. -/
theorem gaussNorm_neg (P : K[X]) : gaussNorm v r (-P) = gaussNorm v r P :=
  le_antisymm (gaussNorm_le fun j => by simpa using le_gaussNorm (v := v) (r := r) P j)
    (gaussNorm_le fun j => by simpa using le_gaussNorm (v := v) (r := r) (-P) j)

/-- Step 3 of the proof of Theorem 5.3.5: a perturbation `H` with `‖H‖_r < ‖P‖_r` changes neither the Gauss norm nor the index, `‖P - H‖_r = ‖P‖_r` and `ι_r(P - H) = ι_r(P)`. -/
theorem gaussNorm_sub_of_lt (hr : 0 < r) {P H : K[X]} (hH : gaussNorm v r H < gaussNorm v r P) :
    gaussNorm v r (P - H) = gaussNorm v r P ∧ gaussIndex v r (P - H) = gaussIndex v r P := by
  have hP : P ≠ 0 := by
    rintro rfl
    simp [gaussNorm] at hH
  obtain ⟨h1, h2⟩ := gaussIndex_spec hr hP
  set a := gaussIndex v r P
  have hterm : ∀ j, v ((P - H).coeff j) * r ^ j ≤ v (P.coeff j) * r ^ j ∨
      v ((P - H).coeff j) * r ^ j ≤ v (H.coeff j) * r ^ j := fun j => by
    rw [coeff_sub]
    rcases le_max_iff.1 (Valuation.map_sub v (P.coeff j) (H.coeff j)) with h | h
    · exact Or.inl (mul_le_mul' h le_rfl)
    · exact Or.inr (mul_le_mul' h le_rfl)
  have hHj : ∀ j, v (H.coeff j) * r ^ j < gaussNorm v r P := fun j =>
    (le_gaussNorm H j).trans_lt hH
  have hle : ∀ j, v ((P - H).coeff j) * r ^ j ≤ gaussNorm v r P := fun j =>
    (hterm j).elim (fun h => h.trans (le_gaussNorm P j)) fun h => h.trans (hHj j).le
  have ha : v ((P - H).coeff a) * r ^ a = gaussNorm v r P := by
    refine le_antisymm (hle a) ?_
    rw [← h1, coeff_sub]
    refine mul_le_mul' ?_ le_rfl
    have hsum := Valuation.map_add v ((P - H).coeff a) (H.coeff a)
    rw [coeff_sub, sub_add_cancel] at hsum
    rcases le_max_iff.1 hsum with h | h
    · exact h
    · exact absurd ((mul_le_mul' h le_rfl).trans_lt (hHj a)) (by rw [h1]; exact lt_irrefl _)
  have hnorm : gaussNorm v r (P - H) = gaussNorm v r P := gaussNorm_eq_of hle ha
  have hne : P - H ≠ 0 := by
    intro h0
    rw [h0] at hnorm
    exact (gaussNorm_pos (v := v) hr hP).ne' (by simpa [gaussNorm] using hnorm.symm)
  refine ⟨hnorm, gaussIndex_eq_of hr hne (ha.trans hnorm.symm) fun j hj => ?_⟩
  rw [hnorm]
  exact (hterm j).elim (fun h => h.trans_lt (h2 j hj)) fun h => h.trans_lt (hHj j)

end Singularity.Monomialization
