/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Data.Nat.Choose.Dvd
import Singularity.Valuation.ArtinSchreierPeeling

/-!
# The algebra of two examples of the full normalization

This file proves the algebraic computations of Volume 5, Examples 4.8.9 and 4.8.11 of the handbook. Let `R` be a commutative ring of characteristic `p`, with `p` prime. Write `f_k` for the Hasse derivative `Polynomial.hasseDeriv k f` of order `k`.

Example 4.8.9 studies `f = X^{p+1} + G^p X = X (X + G)^p`, the normalization `N_c f = f - c₀^p (X - c)^p` at a center `c`, and the new element `z' = z - c₀ (x - c)`. Example 4.8.11 studies the cubic `f = a X^3 + d X^2 + G X + b` in characteristic `2`.

## Main results

Example 4.8.9:

* `Singularity.X_mul_X_add_C_pow_char`: `X (X + G)^p = X^{p+1} + G^p X`.
* `Singularity.hasseDeriv_one_X_pow_succ_add`, `Singularity.hasseDeriv_char_X_pow_succ_add`, `Singularity.hasseDeriv_char_add_one_X_pow_succ_add` and `Singularity.hasseDeriv_X_pow_succ_add_of_ne`: `f_1 = (X + G)^p`, `f_p = X`, `f_{p+1} = 1`, and `f_k = 0` for the other `k ≥ 2`.
* `Singularity.hasseDeriv_X_sub_C_pow_char`: for `k ≠ 0`, the Hasse derivative of order `k` of `(X - c)^p` is `1` if `k = p` and `0` otherwise.
* `Singularity.hasseDeriv_one_normalize_X_pow_succ_add`, `Singularity.hasseDeriv_char_normalize_X_pow_succ_add` and `Singularity.hasseDeriv_char_add_one_normalize_X_pow_succ_add`: for `f̃ = f - c₀^p (X - c)^p`, `f̃_1 = f_1`, `f̃_p = X - c₀^p` and `f̃_{p+1} = 1`.
* `Singularity.pow_char_sub_mul_sub_eq_eval`: if `z^p = f(x)`, then `(z - c₀ (x - c))^p = f̃(x)`.
* `Singularity.div_add_pow_eq_of_pow_eq` and `Singularity.eq_div_add_pow_succ_add_mul`: in a field, if `z^p = x (x + G)^p` and `x + G ≠ 0`, then `t = z/(x + G)` satisfies `t^p = x` and `z = t^{p+1} + G t`.
* `Singularity.add_pow_char_add_eq` and `Singularity.add_pow_char_sub_eq`: for `x = (c₀ + τ)^p`, `x + G = (c₀^p + G) + τ^p` and `x - c = τ^p - (c - c₀^p)`.
* `Singularity.sub_mul_sub_eq_of_eq_add_pow`: for `x = t^p`, `z = t^{p+1} + G t` and `t = c₀ + τ`, `z - c₀ (x - c) = (c₀^p + G) τ + τ^{p+1} + G c₀ + c₀ c`.

Example 4.8.11:

* `Singularity.hasseDeriv_one_cubic_of_charTwo`, `Singularity.hasseDeriv_two_cubic_of_charTwo` and `Singularity.hasseDeriv_three_cubic`: `f_1 = a X^2 + G`, `f_2 = a X + d` (both in characteristic `2`) and `f_3 = a`.
* `Singularity.cubic_sub_C_sq_mul_X_sub_C_sq`: in characteristic `2`, `f - r^2 (X - c)^2 = a X^3 + (d - r^2) X^2 + G X + (b - r^2 c^2)`.

## The proof

The Hasse derivative of order `k` of `X^n` is `C(n, k) X^{n - k}` (`Polynomial.hasseDeriv_monomial`). For `n = p + 1` we have `C(p + 1, 1) = C(p + 1, p) = p + 1 = 1` in characteristic `p`. For `2 ≤ k < p` the prime `p` divides `C(p + 1, k)` (`Nat.Prime.dvd_choose`), and `C(p + 1, k) = 0` for `k > p + 1`. The Hasse derivatives of order at least `2` of `X` are zero (`Polynomial.hasseDeriv_X`). In characteristic `p` we have `(X - c)^p = X^p - c^p` (`sub_pow_char`), and the Hasse derivatives of `X^p` come from `Singularity.hasseDeriv_X_pow_char_pow`. The other statements are identities in a commutative ring or a field, with `(c₀ + τ)^p = c₀^p + τ^p` (`add_pow_char`).

## What is not proved

* The file does not prove the value statements of the examples: the dominant index, the choice of the center `c` with a large value `ν(x - c)`, and the Hensel step with Proposition 4.7.10 of the handbook. The decomposition (P) and the values of Section 4.5 are not defined in Lean.
* The file takes the element `c₀` as a given element. It does not prove that `c₀^p` is the part of the class `0` of `c`.

## References

* The handbook, Volume 5, Chapter 4, Examples 4.8.9 and 4.8.11.
-/

open Polynomial

namespace Singularity

section Ring

variable {R : Type*} [CommRing R]

/-- The Hasse derivative of order `k` of `X^n` is `C(n, k) X^{n - k}`. -/
theorem hasseDeriv_X_pow_eq_C_choose_mul (n k : ℕ) :
    hasseDeriv k ((X : R[X]) ^ n) = C ((n.choose k : ℕ) : R) * X ^ (n - k) := by
  rw [X_pow_eq_monomial n, hasseDeriv_monomial, mul_one, C_mul_X_pow_eq_monomial]

/-- The Hasse derivatives are linear over the constants: `(C a * g)_k = C a * g_k`. -/
theorem hasseDeriv_C_mul_eq (k : ℕ) (a : R) (g : R[X]) :
    hasseDeriv k (C a * g) = C a * hasseDeriv k g := by
  rw [← smul_eq_C_mul, ← smul_eq_C_mul, map_smul]

/-- Volume 5, Example 4.8.11 of the handbook. The Hasse derivative of order `3` of `f = a X^3 + d X^2 + G X + b` is `f_3 = a`. -/
theorem hasseDeriv_three_cubic (a d G b : R) :
    hasseDeriv 3 (C a * X ^ 3 + C d * X ^ 2 + C G * X + C b) = C a := by
  rw [map_add, map_add, map_add, hasseDeriv_C 3 b (by norm_num), hasseDeriv_C_mul_eq 3 G,
    hasseDeriv_X 3 (by norm_num), hasseDeriv_C_mul_eq 3 d, hasseDeriv_X_pow_eq_C_choose_mul 2 3,
    Nat.choose_eq_zero_of_lt (show 2 < 3 by norm_num), hasseDeriv_C_mul_eq 3 a,
    hasseDeriv_X_pow_eq_C_choose_mul 3 3, Nat.choose_self, Nat.sub_self]
  simp only [Nat.cast_zero, Nat.cast_one, C_0, C_1, pow_zero, zero_mul, mul_zero, mul_one,
    add_zero]

end Ring

section CharP

variable {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime] [CharP R p]

/-- In characteristic `p`, `p + 1 = 1`. -/
theorem natCast_char_add_one : ((p + 1 : ℕ) : R) = 1 := by
  rw [Nat.cast_add, CharP.cast_eq_zero R p, Nat.cast_one, zero_add]

/-- Volume 5, Example 4.8.9 of the handbook. In characteristic `p`, `X (X + G)^p = X^{p+1} + G^p X`. -/
theorem X_mul_X_add_C_pow_char (G : R) :
    (X : R[X]) * (X + C G) ^ p = X ^ (p + 1) + C (G ^ p) * X := by
  rw [add_pow_char, C_pow]
  ring

/-- Volume 5, Example 4.8.9 of the handbook. For `f = X^{p+1} + G^p X`, `f_1 = (X + G)^p`. -/
theorem hasseDeriv_one_X_pow_succ_add (G : R) :
    hasseDeriv 1 ((X : R[X]) ^ (p + 1) + C (G ^ p) * X) = (X + C G) ^ p := by
  rw [map_add, hasseDeriv_C_mul_eq, hasseDeriv_one' (X : R[X]), derivative_X, mul_one,
    hasseDeriv_X_pow_eq_C_choose_mul, Nat.choose_one_right, Nat.add_sub_cancel,
    natCast_char_add_one, C_1, one_mul, add_pow_char, C_pow]

/-- Volume 5, Example 4.8.9 of the handbook. For `f = X^{p+1} + G^p X`, `f_p = X`. -/
theorem hasseDeriv_char_X_pow_succ_add (G : R) :
    hasseDeriv p ((X : R[X]) ^ (p + 1) + C (G ^ p) * X) = X := by
  rw [map_add, hasseDeriv_C_mul_eq, hasseDeriv_X p (Fact.out : p.Prime).one_lt, mul_zero,
    add_zero, hasseDeriv_X_pow_eq_C_choose_mul, Nat.choose_succ_self_right,
    Nat.add_sub_cancel_left, pow_one, natCast_char_add_one, C_1, one_mul]

/-- Volume 5, Example 4.8.9 of the handbook. For `f = X^{p+1} + G^p X`, `f_{p+1} = 1`. -/
theorem hasseDeriv_char_add_one_X_pow_succ_add (G : R) :
    hasseDeriv (p + 1) ((X : R[X]) ^ (p + 1) + C (G ^ p) * X) = 1 := by
  have hp := (Fact.out : p.Prime).pos
  rw [map_add, hasseDeriv_C_mul_eq, hasseDeriv_X (p + 1) (show 1 < p + 1 by omega), mul_zero,
    add_zero, hasseDeriv_X_pow_eq_C_choose_mul, Nat.choose_self, Nat.sub_self, pow_zero,
    Nat.cast_one, C_1, mul_one]

/-- Volume 5, Example 4.8.9 of the handbook. For `f = X^{p+1} + G^p X` and `k ≥ 2` with `k ≠ p` and `k ≠ p + 1`, `f_k = 0`. -/
theorem hasseDeriv_X_pow_succ_add_of_ne (G : R) {k : ℕ} (hk : 2 ≤ k) (hkp : k ≠ p)
    (hkp1 : k ≠ p + 1) : hasseDeriv k ((X : R[X]) ^ (p + 1) + C (G ^ p) * X) = 0 := by
  have hdvd : p ∣ (p + 1).choose k := by
    rcases Nat.lt_or_gt_of_ne hkp with h | h
    · exact Nat.Prime.dvd_choose (Fact.out : p.Prime) h (by omega) (by omega)
    · rw [Nat.choose_eq_zero_of_lt (show p + 1 < k by omega)]
      exact dvd_zero p
  have hc : (((p + 1).choose k : ℕ) : R) = 0 := (CharP.cast_eq_zero_iff R p _).mpr hdvd
  rw [map_add, hasseDeriv_C_mul_eq, hasseDeriv_X k (show 1 < k by omega), mul_zero, add_zero,
    hasseDeriv_X_pow_eq_C_choose_mul, hc, C_0, zero_mul]

/-- In characteristic `p` and for `k ≠ 0`, the Hasse derivative of order `k` of `(X - c)^p` is `1` if `k = p` and `0` otherwise. -/
theorem hasseDeriv_X_sub_C_pow_char {k : ℕ} (hk : k ≠ 0) (c : R) :
    hasseDeriv k ((X - C c) ^ p) = if k = p then 1 else 0 := by
  have h := hasseDeriv_X_pow_char_pow (R := R) (p := p) hk 1
  rw [pow_one] at h
  rw [sub_pow_char, map_sub, ← C_pow, hasseDeriv_C k _ (Nat.pos_of_ne_zero hk), sub_zero, h]

/-- Volume 5, Example 4.8.9, part 1, of the handbook. For `f̃ = f - c₀^p (X - c)^p` with `f = X^{p+1} + G^p X`, `f̃_1 = f_1 = (X + G)^p`. -/
theorem hasseDeriv_one_normalize_X_pow_succ_add (G c₀ c : R) :
    hasseDeriv 1 ((X : R[X]) ^ (p + 1) + C (G ^ p) * X - C (c₀ ^ p) * (X - C c) ^ p) =
      (X + C G) ^ p := by
  rw [map_sub, hasseDeriv_one_X_pow_succ_add, hasseDeriv_C_mul_eq,
    hasseDeriv_X_sub_C_pow_char one_ne_zero, if_neg (Fact.out : p.Prime).one_lt.ne, mul_zero,
    sub_zero]

/-- Volume 5, Example 4.8.9, part 1, of the handbook. For `f̃ = f - c₀^p (X - c)^p` with `f = X^{p+1} + G^p X`, `f̃_p = X - c₀^p`. -/
theorem hasseDeriv_char_normalize_X_pow_succ_add (G c₀ c : R) :
    hasseDeriv p ((X : R[X]) ^ (p + 1) + C (G ^ p) * X - C (c₀ ^ p) * (X - C c) ^ p) =
      X - C (c₀ ^ p) := by
  rw [map_sub, hasseDeriv_char_X_pow_succ_add, hasseDeriv_C_mul_eq,
    hasseDeriv_X_sub_C_pow_char (Fact.out : p.Prime).ne_zero, if_pos rfl, mul_one]

/-- Volume 5, Example 4.8.9, part 1, of the handbook. For `f̃ = f - c₀^p (X - c)^p` with `f = X^{p+1} + G^p X`, `f̃_{p+1} = 1`. -/
theorem hasseDeriv_char_add_one_normalize_X_pow_succ_add (G c₀ c : R) :
    hasseDeriv (p + 1) ((X : R[X]) ^ (p + 1) + C (G ^ p) * X - C (c₀ ^ p) * (X - C c) ^ p) =
      1 := by
  rw [map_sub, hasseDeriv_char_add_one_X_pow_succ_add, hasseDeriv_C_mul_eq,
    hasseDeriv_X_sub_C_pow_char (show p + 1 ≠ 0 by omega), if_neg (show p + 1 ≠ p by omega),
    mul_zero, sub_zero]

/-- Volume 5, Example 4.8.9, part 1, of the handbook. If `z^p = f(x)`, then `(z - c₀ (x - c))^p = (f - c₀^p (X - c)^p)(x)`. -/
theorem pow_char_sub_mul_sub_eq_eval {f : R[X]} {z x : R} (hz : z ^ p = f.eval x) (c₀ c : R) :
    (z - c₀ * (x - c)) ^ p = (f - C (c₀ ^ p) * (X - C c) ^ p).eval x := by
  rw [sub_pow_char z (c₀ * (x - c)), mul_pow, hz]
  simp only [eval_sub, eval_mul, eval_C, eval_pow, eval_X]

/-- Volume 5, Example 4.8.9, part 4, of the handbook. In characteristic `p`, `(c₀ + τ)^p + G = (c₀^p + G) + τ^p`. -/
theorem add_pow_char_add_eq (G c₀ τ : R) : (c₀ + τ) ^ p + G = (c₀ ^ p + G) + τ ^ p := by
  rw [add_pow_char c₀ τ]
  ring

/-- Volume 5, Example 4.8.9, part 3, of the handbook. In characteristic `p`, `(c₀ + τ)^p - c = τ^p - (c - c₀^p)`. -/
theorem add_pow_char_sub_eq (c₀ τ c : R) : (c₀ + τ) ^ p - c = τ ^ p - (c - c₀ ^ p) := by
  rw [add_pow_char c₀ τ]
  ring

/-- Volume 5, Example 4.8.9, part 4, of the handbook. In characteristic `p`, let `x = (c₀ + τ)^p` and `z = (c₀ + τ)^{p+1} + G (c₀ + τ)`. Then `z - c₀ (x - c) = (c₀^p + G) τ + τ^{p+1} + G c₀ + c₀ c`. -/
theorem sub_mul_sub_eq_of_eq_add_pow {G c₀ τ c x z : R} (hx : x = (c₀ + τ) ^ p)
    (hz : z = (c₀ + τ) ^ (p + 1) + G * (c₀ + τ)) :
    z - c₀ * (x - c) = (c₀ ^ p + G) * τ + τ ^ (p + 1) + G * c₀ + c₀ * c := by
  rw [hx, hz, pow_succ (c₀ + τ) p, add_pow_char c₀ τ]
  ring

end CharP

section Field

variable {K : Type*} [Field K] {p : ℕ}

/-- Volume 5, Example 4.8.9 of the handbook. If `z^p = x (x + G)^p` and `x + G ≠ 0`, then `(z/(x + G))^p = x`. -/
theorem div_add_pow_eq_of_pow_eq {x z G : K} (hz : z ^ p = x * (x + G) ^ p) (h : x + G ≠ 0) :
    (z / (x + G)) ^ p = x := by
  rw [div_pow, hz, mul_div_assoc, div_self (pow_ne_zero p h), mul_one]

/-- Volume 5, Example 4.8.9 of the handbook. If `z^p = x (x + G)^p` and `x + G ≠ 0`, then `t = z/(x + G)` satisfies `z = t^{p+1} + G t`. -/
theorem eq_div_add_pow_succ_add_mul {x z G : K} (hz : z ^ p = x * (x + G) ^ p) (h : x + G ≠ 0) :
    z = (z / (x + G)) ^ (p + 1) + G * (z / (x + G)) := by
  rw [pow_succ, div_add_pow_eq_of_pow_eq hz h, ← add_mul, mul_div_cancel₀ z h]

end Field

section CharTwo

variable {R : Type*} [CommRing R] [CharP R 2]

/-- Volume 5, Example 4.8.11 of the handbook. In characteristic `2`, the Hasse derivative of order `1` of `f = a X^3 + d X^2 + G X + b` is `f_1 = a X^2 + G`. -/
theorem hasseDeriv_one_cubic_of_charTwo (a d G b : R) :
    hasseDeriv 1 (C a * X ^ 3 + C d * X ^ 2 + C G * X + C b) = C a * X ^ 2 + C G := by
  have h3 : ((3 : ℕ) : R) = 1 := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, Nat.cast_add, CharP.cast_eq_zero R 2, Nat.cast_one,
      zero_add]
  rw [map_add, map_add, map_add, hasseDeriv_C 1 b one_pos, hasseDeriv_C_mul_eq 1 G,
    hasseDeriv_one' (X : R[X]), derivative_X, hasseDeriv_C_mul_eq 1 d,
    hasseDeriv_X_pow_eq_C_choose_mul 2 1, hasseDeriv_C_mul_eq 1 a,
    hasseDeriv_X_pow_eq_C_choose_mul 3 1, Nat.choose_one_right 2, Nat.choose_one_right 3,
    show 3 - 1 = 2 from rfl, h3, CharP.cast_eq_zero R 2]
  simp only [C_0, C_1, one_mul, zero_mul, mul_zero, mul_one, add_zero]

/-- Volume 5, Example 4.8.11 of the handbook. In characteristic `2`, the Hasse derivative of order `2` of `f = a X^3 + d X^2 + G X + b` is `f_2 = a X + d`. -/
theorem hasseDeriv_two_cubic_of_charTwo (a d G b : R) :
    hasseDeriv 2 (C a * X ^ 3 + C d * X ^ 2 + C G * X + C b) = C a * X + C d := by
  have h3 : ((3 : ℕ) : R) = 1 := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, Nat.cast_add, CharP.cast_eq_zero R 2, Nat.cast_one,
      zero_add]
  rw [map_add, map_add, map_add, hasseDeriv_C 2 b (by norm_num), hasseDeriv_C_mul_eq 2 G,
    hasseDeriv_X 2 (by norm_num), hasseDeriv_C_mul_eq 2 d, hasseDeriv_X_pow_eq_C_choose_mul 2 2,
    hasseDeriv_C_mul_eq 2 a, hasseDeriv_X_pow_eq_C_choose_mul 3 2,
    show Nat.choose 3 2 = 3 from rfl, show 3 - 2 = 1 from rfl, h3, Nat.choose_self, Nat.sub_self]
  simp only [Nat.cast_one, C_1, pow_zero, pow_one, one_mul, mul_one, mul_zero, add_zero]

/-- Volume 5, Example 4.8.11, part 1, of the handbook. In characteristic `2`, `f - r^2 (X - c)^2 = a X^3 + (d - r^2) X^2 + G X + (b - r^2 c^2)` for `f = a X^3 + d X^2 + G X + b`. -/
theorem cubic_sub_C_sq_mul_X_sub_C_sq (a d G b r c : R) :
    C a * X ^ 3 + C d * X ^ 2 + C G * X + C b - C (r ^ 2) * (X - C c) ^ 2 =
      C a * X ^ 3 + C (d - r ^ 2) * X ^ 2 + C G * X + C (b - r ^ 2 * c ^ 2) := by
  have h2 : (2 : R) = 0 := by exact_mod_cast CharP.cast_eq_zero R 2
  have h : (2 : R[X]) = 0 := by rw [← map_ofNat C 2, h2, map_zero]
  calc _ = C a * X ^ 3 + C (d - r ^ 2) * X ^ 2 + C G * X + C (b - r ^ 2 * c ^ 2) +
        2 * (C (r ^ 2) * C c * X) := by
        simp only [map_sub, map_mul, map_pow]
        ring
    _ = _ := by rw [h, zero_mul, add_zero]

end CharTwo

end Singularity
