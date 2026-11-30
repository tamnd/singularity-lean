/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.RingTheory.Coprime.Basic

/-!
# Polynomials of degree less than `p` with zero derivative

Let `K` be a field of characteristic `p`. This file proves three elementary facts. A polynomial over `K` of degree less than `p` with zero derivative is constant. If two coprime polynomials `A` and `B` of degree less than `p` have zero Wronskian, that is `A' B = A B'`, then both are constant. If `e > 0` and `e p ^ j ≤ n < p`, then `j = 0`. These are the elementary steps in the proof that the step by a `p`-th root of a rational function of degree less than `p` in one coordinate is a tame extension (Volume 9, Chapter 6 of the handbook). The rational function is `A / B` with `A` and `B` coprime, and the third fact says that an extension of degree less than `p` has no defect.

## Main definitions

None.

## Main results

* `Singularity.derivative_eq_zero_natDegree_lt`: if `A' = 0` and `deg A < p`, then `deg A = 0`.
* `Singularity.eq_C_of_derivative_eq_zero_of_natDegree_lt`: the same statement in the form `A = C (A.coeff 0)`.
* `Singularity.derivative_eq_zero_of_dvd_derivative`: if `A` divides `A'`, then `A' = 0`.
* `Singularity.natDegree_eq_zero_of_wronskian_eq_zero`: if `A` and `B` are coprime, `deg A < p`, `deg B < p` and `A' B = A B'`, then `deg A = 0` and `deg B = 0`.
* `Singularity.defect_exponent_eq_zero`: if `0 < e`, `e * p ^ j ≤ n` and `n < p`, then `j = 0`.

## The proof

Let `d = deg A` with `0 < d < p`. The coefficient of `X ^ (d - 1)` in `A'` is `d` times the leading coefficient of `A` (`Polynomial.coeff_derivative`). The number `d` is not divisible by `p`, so it is not zero in `K` (`CharP.cast_eq_zero_iff`). So `A' ≠ 0`.

For the Wronskian, `A` divides `A' B`, and `A` is coprime to `B`, so `A` divides `A'`. If `A' ≠ 0`, then `deg A ≤ deg A'` (`Polynomial.natDegree_le_of_dvd`). This is false: `deg A' < deg A` when `deg A ≠ 0` (`Polynomial.natDegree_derivative_lt`), and `A' = 0` when `deg A = 0`. So `A' = 0`, and the first fact gives `deg A = 0`. The same holds for `B`, since `B` divides `A B'`.

For the defect, if `j ≠ 0` then `p ≤ p ^ j ≤ e * p ^ j ≤ n < p`.

## The choices

The characteristic is given by `CharP K p`, and `p` is not asked to be prime. The proofs use only that `p` does not divide a positive number less than `p`. The third fact needs no hypothesis on `p` at all. The degree is the natural number `Polynomial.natDegree`, so the zero polynomial has degree `0`.

## What is not proved

* The statement that the step by a `p`-th root of a rational function of degree less than `p` in one coordinate is a tame extension is not proved here. This file gives only the elementary steps.
* The statement is Theorem 6.17.9 of the handbook (Volume 9, Section 6.17). It is not in Lean.

## References

* Volume 9, Section 6.17 of the singularity handbook.
* Mathlib, `Mathlib.Algebra.Polynomial.Derivative` (the derivative of a polynomial and `Polynomial.natDegree_derivative_lt`).
-/

namespace Singularity

open Polynomial

variable {K : Type*} [Field K]

/-- **A polynomial of degree less than `p` with zero derivative is constant.** Let `K` be a field of characteristic `p` and let `A` be a polynomial over `K` with `A' = 0` and `deg A < p`. Then `deg A = 0`. If `0 < deg A`, the coefficient of `X ^ (deg A - 1)` in `A'` is `deg A` times the leading coefficient of `A`, and `deg A` is not zero in `K`. -/
theorem derivative_eq_zero_natDegree_lt (p : ℕ) [CharP K p] {A : K[X]}
    (hA : derivative A = 0) (hdeg : A.natDegree < p) : A.natDegree = 0 := by
  by_contra h
  have hn : A.natDegree - 1 + 1 = A.natDegree := Nat.sub_add_cancel (Nat.pos_of_ne_zero h)
  have hcast : (A.natDegree : K) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff K p]
    exact Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero h) hdeg
  have hcoeff := Polynomial.coeff_derivative A (A.natDegree - 1)
  rw [hA, Polynomial.coeff_zero, ← Nat.cast_add_one, hn] at hcoeff
  have h0 : A.coeff A.natDegree = 0 := (mul_eq_zero.mp hcoeff.symm).resolve_right hcast
  rw [Polynomial.coeff_natDegree] at h0
  have hA0 : A = 0 := Polynomial.leadingCoeff_eq_zero.mp h0
  exact h (by rw [hA0, Polynomial.natDegree_zero])

/-- **A polynomial of degree less than `p` with zero derivative is a constant.** In the situation of `derivative_eq_zero_natDegree_lt`, `A` is the constant `C (A.coeff 0)`. -/
theorem eq_C_of_derivative_eq_zero_of_natDegree_lt (p : ℕ) [CharP K p] {A : K[X]}
    (hA : derivative A = 0) (hdeg : A.natDegree < p) : A = C (A.coeff 0) :=
  Polynomial.eq_C_of_natDegree_eq_zero (derivative_eq_zero_natDegree_lt p hA hdeg)

/-- **A polynomial that divides its derivative.** If a polynomial `A` over a field divides its derivative `A'`, then `A' = 0`. If `A' ≠ 0`, then `deg A ≤ deg A'`, but the derivative lowers the degree of a polynomial that is not constant, and the derivative of a constant is zero. -/
theorem derivative_eq_zero_of_dvd_derivative {A : K[X]} (h : A ∣ derivative A) :
    derivative A = 0 := by
  by_contra hne
  have hle : A.natDegree ≤ (derivative A).natDegree := Polynomial.natDegree_le_of_dvd h hne
  rcases eq_or_ne A.natDegree 0 with h0 | h0
  · exact hne (by rw [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.derivative_C])
  · exact absurd hle (not_le.mpr (Polynomial.natDegree_derivative_lt h0))

/-- **Coprime polynomials of degree less than `p` with zero Wronskian are constant.** Let `K` be a field of characteristic `p`, and let `A` and `B` be coprime polynomials over `K` of degree less than `p` with `A' B = A B'`. Then `deg A = 0` and `deg B = 0`. The polynomial `A` divides `A' B` and is coprime to `B`, so it divides `A'`, and `A' = 0`. The same holds for `B`. -/
theorem natDegree_eq_zero_of_wronskian_eq_zero (p : ℕ) [CharP K p] {A B : K[X]}
    (hAB : IsCoprime A B) (hA : A.natDegree < p) (hB : B.natDegree < p)
    (h : derivative A * B = A * derivative B) : A.natDegree = 0 ∧ B.natDegree = 0 := by
  have hdA : A ∣ derivative A := hAB.dvd_of_dvd_mul_right ⟨derivative B, h⟩
  have hdB : B ∣ derivative B :=
    hAB.symm.dvd_of_dvd_mul_left ⟨derivative A, h.symm.trans (mul_comm _ _)⟩
  exact ⟨derivative_eq_zero_natDegree_lt p (derivative_eq_zero_of_dvd_derivative hdA) hA,
    derivative_eq_zero_natDegree_lt p (derivative_eq_zero_of_dvd_derivative hdB) hB⟩

/-- **An extension of degree less than `p` has no defect.** Let `e`, `j`, `n` and `p` be natural numbers with `0 < e`, `e * p ^ j ≤ n` and `n < p`. Then `j = 0`. Here `n` is the degree of the extension, `e` is a factor of it and `p ^ j` is the defect. If `j ≠ 0`, then `p ≤ p ^ j ≤ e * p ^ j ≤ n < p`. -/
theorem defect_exponent_eq_zero {p e j n : ℕ} (he : 0 < e) (hle : e * p ^ j ≤ n)
    (hn : n < p) : j = 0 := by
  by_contra hj
  have h1 : p ≤ p ^ j := Nat.le_self_pow hj p
  have h2 : p ^ j ≤ e * p ^ j := Nat.le_mul_of_pos_left (p ^ j) he
  exact absurd (lt_of_le_of_lt (h1.trans (h2.trans hle)) hn) (lt_irrefl p)

end Singularity
