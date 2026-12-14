/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.CharP.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime

/-!
# Affine independence and singular torus zeros

This file is a part of the Lean work on Target T8 of milestone S16 (issue #686). It proves Lemma 4.1 (affine independence) of the research note on re-toricization for K1 (pairs `(F, monomial)` on `A^4`), and its uses in Section 5 of the same note.

Let `K` be a field and `f = ∑_{i=0}^{r} c_i χ^{n_i}` a polynomial in `K[x_j : j ∈ σ]`, with exponent vectors `n_i ∈ σ →₀ ℕ`. If the vectors `n_i - n_0` for `i ≥ 1`, cast to `σ → K`, are linearly independent over `K`, then `f` has no singular zero on the torus `(K^×)^σ`, unless all `c_i` are zero. Casting the exponents to `K` is the reduction modulo the characteristic, so for `char K = p` the hypothesis says that the vectors are independent modulo `p`.

The proof is the one of the note. At a torus point `x` put `a_i = c_i χ^{n_i}(x)`. Then `f(x) = ∑ a_i` and `x_j ∂_j f(x) = ∑ a_i n_{i,j}`. At a singular zero both vanish, so `∑_{i ≥ 1} a_i (n_i - n_0) = 0`, and independence gives `a_i = 0` for `i ≥ 1`, and then `a_0 = 0`. Since `x` is on the torus, `a_i = 0` means `c_i = 0`. The lemma does not need the `n_i` to be distinct, and the strong form (all `c_i` vanish) covers every face of `f` at once: a face is the same sum with some coefficients set to zero.

## Main definitions and results

* `IsSingularTorusZero`: `x` is a point of the torus with `f(x) = 0` and `∂_j f(x) = 0` for all `j`.
* `X_mul_pderiv_monomial`, `eval_X_mul_pderiv_monomial`: the Euler identity `x_j ∂_j (c χ^s) = s_j c χ^s`.
* `eq_zero_of_isSingularTorusZero`: Lemma 4.1 in the strong form. At a singular torus zero of `∑ c_i χ^{n_i}` with independent differences, all `c_i` are zero.
* `not_isSingularTorusZero`, `not_isSingularTorusZero_of_exists_ne_zero`: Lemma 4.1 as stated in the note, and its form for faces.
* `linearIndependent_of_minor`: three exponent vectors are affinely independent over `K` if a `2 × 2` minor of their differences is a unit.
* `faceS`, `caseS_faceFlat_not_isSingularTorusZero`: Lemma 5.2, part 1. The monomials `β^2 u^12`, `u^{2p} t^p` and `u^15` of `F^♭` in case (S), with any coefficients that are not all zero, have no singular torus zero in characteristic `p ≥ 7`. The minor is `-30`.
* `faceR`, `caseR_faceFlat_not_isSingularTorusZero`: Corollary 5.7, the same for case (R), with the third monomial `x u^15`.
* `faceTwo`, `faceTwo_not_isSingularTorusZero`: Lemma 5.3, part 1. The monomials `z'^p`, `w'^2` and `y^3` of procedure 2, with any coefficients that are not all zero, have no singular torus zero when `6 ≠ 0` in `K`. The minor is `-6`.
* `thirty_ne_zero_of_prime`, `six_ne_zero_of_prime`: `30` and `6` are not zero in a field of prime characteristic `p ≥ 7`, resp. `p ≥ 5`.

## References

* The research note on re-toricization for K1, Section 4, Lemma 4.1, and Section 5, Lemma 5.2, part 1, Lemma 5.3, part 1, and Corollary 5.7.
-/

open MvPolynomial

namespace Singularity.T8KernelOneAffineIndependence

section General

variable {σ K : Type*} [Field K]

/-- A singular zero of `f` on the torus: every coordinate of `x` is a unit, `f(x) = 0`, and every partial derivative of `f` vanishes at `x`. -/
def IsSingularTorusZero (f : MvPolynomial σ K) (x : σ → K) : Prop :=
  (∀ j, x j ≠ 0) ∧ eval x f = 0 ∧ ∀ j, eval x (pderiv j f) = 0

/-- On the torus, the term `c χ^s` vanishes only if `c = 0`. -/
theorem eval_monomial_eq_zero_iff {x : σ → K} (hx : ∀ j, x j ≠ 0) (s : σ →₀ ℕ) (c : K) :
    eval x (monomial s c) = 0 ↔ c = 0 := by
  rw [eval_monomial, mul_eq_zero, or_iff_left]
  rw [Finsupp.prod]
  exact Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (hx j)

/-- **The Euler identity for a monomial.** `x_j ∂_j (c χ^s) = s_j c χ^s`. -/
theorem X_mul_pderiv_monomial (j : σ) (s : σ →₀ ℕ) (c : K) :
    X j * pderiv j (monomial s c) = monomial s (c * s j) := by
  rw [pderiv_monomial]
  by_cases h : s j = 0
  · simp [h]
  · rw [X, monomial_mul_monomial, one_mul, add_tsub_cancel_of_le]
    exact Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr h)

/-- **The Euler identity at a point.** `x_j (∂_j (c χ^s))(x) = (c χ^s)(x) s_j`. -/
theorem eval_X_mul_pderiv_monomial (x : σ → K) (j : σ) (s : σ →₀ ℕ) (c : K) :
    x j * eval x (pderiv j (monomial s c)) = eval x (monomial s c) * (s j : K) := by
  have h := congrArg (eval x) (X_mul_pderiv_monomial j s c)
  rw [map_mul, eval_X] at h
  rw [h, eval_monomial, eval_monomial]
  ring

/-- **Lemma 4.1 of the note, strong form.** Let `f = ∑_{i=0}^{r} c_i χ^{n_i}`. If the differences `n_i - n_0` (`i ≥ 1`), cast to `σ → K`, are linearly independent over `K`, and `x` is a singular zero of `f` on the torus, then every `c_i` is zero. -/
theorem eq_zero_of_isSingularTorusZero {r : ℕ} (n : Fin (r + 1) → σ →₀ ℕ) (c : Fin (r + 1) → K)
    (hind : LinearIndependent K fun i : Fin r => fun j => (n i.succ j : K) - n 0 j) {x : σ → K}
    (hsing : IsSingularTorusZero (∑ i, monomial (n i) (c i)) x) : ∀ i, c i = 0 := by
  obtain ⟨hx, h0, h1⟩ := hsing
  obtain ⟨a, ha⟩ : ∃ a : Fin (r + 1) → K, a = fun i => eval x (monomial (n i) (c i)) := ⟨_, rfl⟩
  have hsum : ∑ i, a i = 0 := by
    rw [ha]
    simpa only [map_sum] using h0
  have hj : ∀ j, ∑ i, a i * (n i j : K) = 0 := by
    intro j
    calc ∑ i, a i * (n i j : K) = ∑ i, x j * eval x (pderiv j (monomial (n i) (c i))) := by
          simp only [ha, eval_X_mul_pderiv_monomial]
      _ = x j * eval x (pderiv j (∑ i, monomial (n i) (c i))) := by
          rw [map_sum, map_sum, Finset.mul_sum]
      _ = 0 := by rw [h1 j, mul_zero]
  have hlin : ∑ i : Fin r, a i.succ • (fun j => (n i.succ j : K) - n 0 j) = 0 := by
    funext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    have e1 := hj j
    have e2 := hsum
    rw [Fin.sum_univ_succ] at e1 e2
    calc ∑ i : Fin r, a i.succ * ((n i.succ j : K) - n 0 j)
        = ∑ i : Fin r, a i.succ * (n i.succ j : K) - (∑ i : Fin r, a i.succ) * (n 0 j : K) := by
          rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
          simp only [mul_sub]
      _ = 0 := by linear_combination e1 - (n 0 j : K) * e2
  have hsucc : ∀ i : Fin r, a i.succ = 0 :=
    Fintype.linearIndependent_iff.mp hind (fun i => a i.succ) hlin
  have ha0 : a 0 = 0 := by
    rw [Fin.sum_univ_succ] at hsum
    simpa [hsucc] using hsum
  intro i
  have hai : a i = 0 := by
    induction i using Fin.cases with
    | zero => exact ha0
    | succ i => exact hsucc i
  rw [ha] at hai
  exact (eval_monomial_eq_zero_iff hx (n i) (c i)).mp hai

/-- **Lemma 4.1 of the note.** If all `c_i` are nonzero and the differences `n_i - n_0` (`i ≥ 1`) are linearly independent over `K`, then `∑ c_i χ^{n_i}` has no singular zero on the torus. -/
theorem not_isSingularTorusZero {r : ℕ} (n : Fin (r + 1) → σ →₀ ℕ) (c : Fin (r + 1) → K)
    (hc : ∀ i, c i ≠ 0)
    (hind : LinearIndependent K fun i : Fin r => fun j => (n i.succ j : K) - n 0 j) (x : σ → K) :
    ¬ IsSingularTorusZero (∑ i, monomial (n i) (c i)) x := fun h =>
  hc 0 (eq_zero_of_isSingularTorusZero n c hind h 0)

/-- **Lemma 4.1 of the note, for faces.** If some `c_i` is nonzero and the differences `n_i - n_0` (`i ≥ 1`) are linearly independent over `K`, then `∑ c_i χ^{n_i}` has no singular zero on the torus. A face of `∑ c_i χ^{n_i}` is the same sum with some coefficients replaced by zero, so this covers every face. -/
theorem not_isSingularTorusZero_of_exists_ne_zero {r : ℕ} (n : Fin (r + 1) → σ →₀ ℕ)
    (c : Fin (r + 1) → K) (hc : ∃ i, c i ≠ 0)
    (hind : LinearIndependent K fun i : Fin r => fun j => (n i.succ j : K) - n 0 j) (x : σ → K) :
    ¬ IsSingularTorusZero (∑ i, monomial (n i) (c i)) x := fun h =>
  let ⟨i, hi⟩ := hc
  hi (eq_zero_of_isSingularTorusZero n c hind h i)

/-- **The minor criterion.** Three exponent vectors `n_0, n_1, n_2` are affinely independent over `K` if the `2 × 2` minor of `n_1 - n_0` and `n_2 - n_0` in the coordinates `j` and `k` is nonzero in `K`. -/
theorem linearIndependent_of_minor (n : Fin 3 → σ →₀ ℕ) (j k : σ)
    (h : ((n 1 j : K) - n 0 j) * ((n 2 k : K) - n 0 k) -
      ((n 1 k : K) - n 0 k) * ((n 2 j : K) - n 0 j) ≠ 0) :
    LinearIndependent K fun i : Fin 2 => fun l => (n i.succ l : K) - n 0 l := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have e1 := congrFun hg j
  have e2 := congrFun hg k
  simp only [Fin.sum_univ_two, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Pi.zero_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two] at e1 e2
  rw [Fin.forall_fin_two]
  constructor
  · have h0 : g 0 * (((n 1 j : K) - n 0 j) * ((n 2 k : K) - n 0 k) -
        ((n 1 k : K) - n 0 k) * ((n 2 j : K) - n 0 j)) = 0 := by
      linear_combination ((n 2 k : K) - n 0 k) * e1 - ((n 2 j : K) - n 0 j) * e2
    exact (mul_eq_zero.mp h0).resolve_right h
  · have h1 : g 1 * (((n 1 j : K) - n 0 j) * ((n 2 k : K) - n 0 k) -
        ((n 1 k : K) - n 0 k) * ((n 2 j : K) - n 0 j)) = 0 := by
      linear_combination ((n 1 j : K) - n 0 j) * e2 - ((n 1 k : K) - n 0 k) * e1
    exact (mul_eq_zero.mp h1).resolve_right h

end General

section Units

variable {K : Type*} [Field K] {p : ℕ} [CharP K p]

/-- `30` is not zero in a field of prime characteristic `p ≥ 7`. -/
theorem thirty_ne_zero_of_prime (hp : p.Prime) (h7 : 7 ≤ p) : (30 : K) ≠ 0 := by
  intro h
  have hdvd : p ∣ 30 := (CharP.cast_eq_zero_iff K p 30).mp (by exact_mod_cast h)
  have hle := Nat.le_of_dvd (by norm_num) hdvd
  interval_cases p <;> first | (norm_num at hdvd; done) | norm_num at hp

/-- `6` is not zero in a field of prime characteristic `p ≥ 5`. -/
theorem six_ne_zero_of_prime (hp : p.Prime) (h5 : 5 ≤ p) : (6 : K) ≠ 0 := by
  intro h
  have hdvd : p ∣ 6 := (CharP.cast_eq_zero_iff K p 6).mp (by exact_mod_cast h)
  have hle := Nat.le_of_dvd (by norm_num) hdvd
  interval_cases p <;> first | (norm_num at hdvd; done) | norm_num at hp

end Units

section Instances

variable {K : Type*} [Field K]

/-- The exponents of `F^♭` in case (S), in the coordinates `(x, β, u, t)`: `(0, 2, 12, 0)`, `(0, 0, 2p, p)` and `(0, 0, 15, 0)`. -/
noncomputable def expS (p : ℕ) : Fin 3 → Fin 4 →₀ ℕ :=
  ![Finsupp.single 1 2 + Finsupp.single 2 12, Finsupp.single 2 (2 * p) + Finsupp.single 3 p,
    Finsupp.single 2 15]

/-- The exponents of `F^♭` in case (R), in the coordinates `(x, β, u, t)`: `(0, 2, 12, 0)`, `(0, 0, 2p, p)` and `(1, 0, 15, 0)`. -/
noncomputable def expR (p : ℕ) : Fin 3 → Fin 4 →₀ ℕ :=
  ![Finsupp.single 1 2 + Finsupp.single 2 12, Finsupp.single 2 (2 * p) + Finsupp.single 3 p,
    Finsupp.single 0 1 + Finsupp.single 2 15]

/-- The exponents of the face of `F_2` in procedure 2, in the coordinates `(x, y, w', z')`: `(0, 0, 0, p)`, `(0, 0, 2, 0)` and `(0, 3, 0, 0)`. -/
noncomputable def expTwo (p : ℕ) : Fin 3 → Fin 4 →₀ ℕ :=
  ![Finsupp.single 3 p, Finsupp.single 2 2, Finsupp.single 1 3]

/-- The polynomial `c_0 β^2 u^12 + c_1 u^{2p} t^p + c_2 u^15` in `K[x, β, u, t]`. For `c = (1, 1, 1)` it is `F^♭ = u^12 (β^2 + u^{2p-12} t^p + u^3)` of Lemma 5.2 of the note, and its faces are the cases where some `c_i` are zero. -/
noncomputable def faceS (p : ℕ) (c : Fin 3 → K) : MvPolynomial (Fin 4) K :=
  C (c 0) * X 1 ^ 2 * X 2 ^ 12 + C (c 1) * X 2 ^ (2 * p) * X 3 ^ p + C (c 2) * X 2 ^ 15

/-- The polynomial `c_0 β^2 u^12 + c_1 u^{2p} t^p + c_2 x u^15` in `K[x, β, u, t]`, the `F^♭` of case (R) in Corollary 5.7 of the note and its faces. -/
noncomputable def faceR (p : ℕ) (c : Fin 3 → K) : MvPolynomial (Fin 4) K :=
  C (c 0) * X 1 ^ 2 * X 2 ^ 12 + C (c 1) * X 2 ^ (2 * p) * X 3 ^ p + C (c 2) * X 0 * X 2 ^ 15

/-- The polynomial `c_0 z'^p + c_1 w'^2 + c_2 y^3` in `K[x, y, w', z']`, the faces of `F_2` in Lemma 5.3, part 1, of the note. -/
noncomputable def faceTwo (p : ℕ) (c : Fin 3 → K) : MvPolynomial (Fin 4) K :=
  C (c 0) * X 3 ^ p + C (c 1) * X 2 ^ 2 + C (c 2) * X 1 ^ 3

theorem faceS_eq (p : ℕ) (c : Fin 3 → K) : faceS p c = ∑ i, monomial (expS p i) (c i) := by
  simp [faceS, expS, Fin.sum_univ_three, X_pow_eq_monomial, C_mul_monomial]

theorem faceR_eq (p : ℕ) (c : Fin 3 → K) : faceR p c = ∑ i, monomial (expR p i) (c i) := by
  rw [faceR, show (X 0 : MvPolynomial (Fin 4) K) = monomial (Finsupp.single 0 1) 1 from rfl]
  simp [expR, Fin.sum_univ_three, X_pow_eq_monomial, C_mul_monomial, monomial_mul_monomial]

theorem faceTwo_eq (p : ℕ) (c : Fin 3 → K) : faceTwo p c = ∑ i, monomial (expTwo p i) (c i) := by
  simp [faceTwo, expTwo, Fin.sum_univ_three, X_pow_eq_monomial, C_mul_monomial]

/-- **Lemma 5.2 of the note, part 1, the minor.** In characteristic `p ≥ 7`, the differences `(0, -2, 2p - 12, p) ≡ (0, -2, -12, 0)` and `(0, -2, 3, 0)` of the exponents of `F^♭` in case (S) are independent: their minor in the `(β, u)` entries is `-30`. -/
theorem linearIndependent_expS {p : ℕ} [CharP K p] (hp : p.Prime) (h7 : 7 ≤ p) :
    LinearIndependent K fun i : Fin 2 => fun l => (expS p i.succ l : K) - expS p 0 l := by
  refine linearIndependent_of_minor (expS p) 1 2 ?_
  have h : ((expS p 1 1 : K) - expS p 0 1) * ((expS p 2 2 : K) - expS p 0 2) -
      ((expS p 1 2 : K) - expS p 0 2) * ((expS p 2 1 : K) - expS p 0 1) = -30 := by
    simp [expS, CharP.cast_eq_zero]
    norm_num
  rw [h, neg_ne_zero]
  exact thirty_ne_zero_of_prime hp h7

/-- **Corollary 5.7 of the note, the minor.** In characteristic `p ≥ 7`, the differences `(0, -2, 2p - 12, p)` and `(1, -2, 3, 0)` of the exponents of `F^♭` in case (R) are independent: their minor in the `(β, u)` entries is `-30`. -/
theorem linearIndependent_expR {p : ℕ} [CharP K p] (hp : p.Prime) (h7 : 7 ≤ p) :
    LinearIndependent K fun i : Fin 2 => fun l => (expR p i.succ l : K) - expR p 0 l := by
  refine linearIndependent_of_minor (expR p) 1 2 ?_
  have h : ((expR p 1 1 : K) - expR p 0 1) * ((expR p 2 2 : K) - expR p 0 2) -
      ((expR p 1 2 : K) - expR p 0 2) * ((expR p 2 1 : K) - expR p 0 1) = -30 := by
    simp [expR, CharP.cast_eq_zero]
    norm_num
  rw [h, neg_ne_zero]
  exact thirty_ne_zero_of_prime hp h7

/-- **Lemma 5.3 of the note, part 1, the minor.** If `6 ≠ 0` in `K`, the differences `(0, 0, 2, -p)` and `(0, 3, 0, -p)` of the exponents of the face of `F_2` are independent over `K`: their minor in the `(y, w')` entries is `-6`. No hypothesis on the characteristic is needed. -/
theorem linearIndependent_expTwo {p : ℕ} (h6 : (6 : K) ≠ 0) :
    LinearIndependent K fun i : Fin 2 => fun l => (expTwo p i.succ l : K) - expTwo p 0 l := by
  refine linearIndependent_of_minor (expTwo p) 1 2 ?_
  have h : ((expTwo p 1 1 : K) - expTwo p 0 1) * ((expTwo p 2 2 : K) - expTwo p 0 2) -
      ((expTwo p 1 2 : K) - expTwo p 0 2) * ((expTwo p 2 1 : K) - expTwo p 0 1) = -6 := by
    simp [expTwo]
    norm_num
  rw [h, neg_ne_zero]
  exact h6

/-- **Lemma 5.2 of the note, part 1 (condition (T2) for case (S)).** In characteristic `p ≥ 7`, the polynomial `c_0 β^2 u^12 + c_1 u^{2p} t^p + c_2 u^15` has no singular zero on the torus as soon as some `c_i` is nonzero. So `F^♭ = u^12 (β^2 + u^{2p-12} t^p + u^3)` and each of its faces are non-degenerate. -/
theorem caseS_faceFlat_not_isSingularTorusZero {p : ℕ} [CharP K p] (hp : p.Prime) (h7 : 7 ≤ p)
    (c : Fin 3 → K) (hc : ∃ i, c i ≠ 0) (x : Fin 4 → K) :
    ¬ IsSingularTorusZero (faceS p c) x := by
  rw [faceS_eq]
  exact not_isSingularTorusZero_of_exists_ne_zero _ c hc (linearIndependent_expS hp h7) x

/-- **Corollary 5.7 of the note (condition (T2) for case (R)).** In characteristic `p ≥ 7`, the polynomial `c_0 β^2 u^12 + c_1 u^{2p} t^p + c_2 x u^15` has no singular zero on the torus as soon as some `c_i` is nonzero. So the `F^♭` of case (R) and each of its faces are non-degenerate. -/
theorem caseR_faceFlat_not_isSingularTorusZero {p : ℕ} [CharP K p] (hp : p.Prime) (h7 : 7 ≤ p)
    (c : Fin 3 → K) (hc : ∃ i, c i ≠ 0) (x : Fin 4 → K) :
    ¬ IsSingularTorusZero (faceR p c) x := by
  rw [faceR_eq]
  exact not_isSingularTorusZero_of_exists_ne_zero _ c hc (linearIndependent_expR hp h7) x

/-- **Lemma 5.3 of the note, part 1.** If `6 ≠ 0` in `K` (for example in characteristic `p ≥ 5`), the polynomial `c_0 z'^p + c_1 w'^2 + c_2 y^3` has no singular zero on the torus as soon as some `c_i` is nonzero. These are the faces of `F_2` for `v_y, v_{w'}, v_{z'} > 0`. -/
theorem faceTwo_not_isSingularTorusZero {p : ℕ} (h6 : (6 : K) ≠ 0) (c : Fin 3 → K)
    (hc : ∃ i, c i ≠ 0) (x : Fin 4 → K) :
    ¬ IsSingularTorusZero (faceTwo p c) x := by
  rw [faceTwo_eq]
  exact not_isSingularTorusZero_of_exists_ne_zero _ c hc (linearIndependent_expTwo h6) x

end Instances

end Singularity.T8KernelOneAffineIndependence
