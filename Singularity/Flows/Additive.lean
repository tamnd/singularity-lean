/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Multiplicity
import Mathlib.Tactic.LinearCombination
import Singularity.Valuation.T1TieAdditive

/-!
# Additive polynomials

This file states Definition 5.4.1 of Volume 10 and proves Theorem 5.4.2(a) of Ore. A polynomial `A ∈ K[T]` is additive if `A(X + Y) = A(X) + A(Y)` in `K[X, Y]`, and it is a `p`-polynomial if it has the form `∑_i a_i T^{p^i}`. Over a field of characteristic `p` the two notions agree, and over an infinite field `A` is additive as soon as `A(x + y) = A(x) + A(y)` for all `x, y ∈ K`. That a `p`-polynomial is additive as a function is `Singularity.eval_add_of_coeff_ne_zero`.

The proof goes through the Hasse derivatives `D_n`. The Taylor expansion `A(X + Y) = ∑_n (D_n A)(X) Y^n` shows that `A` is additive exactly when `A(0) = 0` and `D_n A` is the constant `a_n` for every `n ≥ 1` (`Singularity.isAdditivePoly_iff_hasseDeriv`). The coefficient of `T^j` in `D_n A` is `C(j + n, n) a_{j + n}`. If `m` is a power of `p`, then `p` divides `C(m, n)` for `0 < n < m`. If `m ≥ 1` is not a power of `p`, then some `C(m, n)` with `0 < n < m` is prime to `p`, by Lucas (`Choose.eq_pow_multiplicity_of_choose_modEq_zero_nat`).

## Main definitions

* `Singularity.IsAdditivePoly A`: Definition 5.4.1, `A(X + Y) = A(X) + A(Y)` in `K[X][Y]`.
* `Singularity.IsPPolynomial p A`: Definition 5.4.1, every exponent of `A` is a power of `p`.

## Main results

* `Singularity.isAdditivePoly_iff_hasseDeriv`: `A` is additive exactly when `A(0) = 0` and `D_n A = a_n` for `n ≥ 1`.
* `Singularity.isAdditivePoly_iff_isPPolynomial`: Theorem 5.4.2(a), over a field of characteristic `p` a polynomial is additive exactly when it is a `p`-polynomial.
* `Singularity.isAdditivePoly_iff_eval_add`: Theorem 5.4.2(a), over an infinite field of characteristic `p` a polynomial is additive exactly when it is additive as a function.
-/

open Polynomial

namespace Singularity

section CommRing

variable {K : Type*} [CommRing K]

/-- Definition 5.4.1: a polynomial `A` is additive if `A(X + Y) = A(X) + A(Y)` in `K[X, Y]`. We write `K[X, Y]` as `K[X][Y]`, so `X` is the constant `C X` and `Y` is the variable. -/
def IsAdditivePoly (A : K[X]) : Prop :=
  (A.map C : K[X][X]).comp (X + C X) = A.map C + C A

/-- Definition 5.4.1: `A` is a `p`-polynomial if every exponent of `A` is a power of `p`, that is, `A = ∑_i a_i T^{p^i}`. -/
def IsPPolynomial (p : ℕ) (A : K[X]) : Prop :=
  ∀ m, A.coeff m ≠ 0 → ∃ i, m = p ^ i

/-- By the Taylor expansion `A(X + Y) = ∑_n (D_n A)(X) Y^n`, a polynomial `A` is additive exactly when `A(0) = 0` and its Hasse derivative `D_n A` is the constant `a_n` for every `n ≥ 1`. -/
theorem isAdditivePoly_iff_hasseDeriv {A : K[X]} :
    IsAdditivePoly A ↔ A.coeff 0 = 0 ∧ ∀ n, 0 < n → hasseDeriv n A = C (A.coeff n) := by
  have hl : ∀ n, ((A.map C : K[X][X]).comp (X + C X)).coeff n = hasseDeriv n A := fun n => by
    rw [← taylor_apply, taylor_coeff, hasseDeriv_map, eval_map, eval₂_C_X]
  have hr : ∀ n, (A.map C + C A : K[X][X]).coeff n = C (A.coeff n) + if n = 0 then A else 0 :=
    fun n => by rw [coeff_add, coeff_map, coeff_C]
  rw [IsAdditivePoly, Polynomial.ext_iff]
  simp only [hl, hr]
  constructor
  · intro h
    refine ⟨C_eq_zero.1 ?_, fun n hn => by simpa [hn.ne'] using h n⟩
    have h0 := h 0
    simp only [hasseDeriv_zero', ↓reduceIte] at h0
    linear_combination -h0
  · rintro ⟨h0, h⟩ n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [h0]
    · simp [h n hn, hn.ne']

/-- The Hasse derivative `D_n A` is the constant `a_n` exactly when `C(j + n, n) a_{j + n} = 0` for every `j ≥ 1`. -/
theorem hasseDeriv_eq_C_coeff_iff {A : K[X]} {n : ℕ} :
    hasseDeriv n A = C (A.coeff n) ↔ ∀ j, 0 < j → ((j + n).choose n : K) * A.coeff (j + n) = 0 := by
  rw [Polynomial.ext_iff]
  refine forall_congr' fun j => ?_
  rw [hasseDeriv_coeff, coeff_C]
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp
  · simp [hj.ne', hj]

end CommRing

section Field

variable {K : Type*} [Field K] (p : ℕ) [hp : Fact p.Prime] [hK : CharP K p]

/-- Theorem 5.4.2(a) of Ore: over a field of characteristic `p`, a polynomial is additive exactly when it is a `p`-polynomial. -/
theorem isAdditivePoly_iff_isPPolynomial {A : K[X]} : IsAdditivePoly A ↔ IsPPolynomial p A := by
  rw [isAdditivePoly_iff_hasseDeriv]
  simp only [hasseDeriv_eq_C_coeff_iff]
  constructor
  · rintro ⟨h0, h⟩ m hm
    have hm0 : 0 < m := Nat.pos_of_ne_zero fun e => hm (e ▸ h0)
    refine ⟨multiplicity p m, Choose.eq_pow_multiplicity_of_choose_modEq_zero_nat hm0 fun i hi => ?_⟩
    obtain ⟨hi1, hi2⟩ := Finset.mem_Icc.1 hi
    have hc := h i (by omega) (m - i) (by omega)
    rw [Nat.sub_add_cancel (by omega)] at hc
    exact Nat.modEq_zero_iff_dvd.2
      ((CharP.cast_eq_zero_iff K p _).1 ((mul_eq_zero.1 hc).resolve_right hm))
  · intro h
    refine ⟨?_, fun n hn j hj => ?_⟩
    · by_contra h0
      obtain ⟨i, hi⟩ := h 0 h0
      exact (pow_pos hp.out.pos i).ne hi
    · by_cases hc : A.coeff (j + n) = 0
      · rw [hc, mul_zero]
      obtain ⟨i, hi⟩ := h _ hc
      have hni : n ≠ p ^ i := by
        rw [← hi]
        omega
      rw [hi, (CharP.cast_eq_zero_iff K p _).2 (hp.out.dvd_choose_pow hn.ne' hni), zero_mul]

/-- Over an infinite field of characteristic `p`, a polynomial that is additive as a function is a `p`-polynomial. For each `y` the polynomials `A(T + y)` and `A(T) + A(y)` agree on `K`, so they are equal, and comparing the coefficients of `T^n` gives `(D_n A)(y) = a_n` for `n ≥ 1`. -/
theorem isPPolynomial_of_eval_add [Infinite K] {A : K[X]}
    (h : ∀ x y, A.eval (x + y) = A.eval x + A.eval y) : IsPPolynomial p A := by
  rw [← isAdditivePoly_iff_isPPolynomial, isAdditivePoly_iff_hasseDeriv]
  refine ⟨?_, fun n hn => Polynomial.funext fun y => ?_⟩
  · rw [coeff_zero_eq_eval_zero, eval_zero_of_additive h]
  · have ht : taylor y A = A + C (A.eval y) := Polynomial.funext fun x => by
      rw [taylor_eval, eval_add, eval_C, h]
    have hn' := Polynomial.ext_iff.1 ht n
    rw [taylor_coeff, coeff_add, coeff_C_of_ne_zero hn.ne', add_zero] at hn'
    rw [eval_C, hn']

include hp hK in
/-- Theorem 5.4.2(a) of Ore: over an infinite field of characteristic `p`, a polynomial is additive exactly when `A(x + y) = A(x) + A(y)` for all `x, y ∈ K`. -/
theorem isAdditivePoly_iff_eval_add [Infinite K] {A : K[X]} :
    IsAdditivePoly A ↔ ∀ x y, A.eval (x + y) = A.eval x + A.eval y :=
  ⟨fun h => eval_add_of_coeff_ne_zero ((isAdditivePoly_iff_isPPolynomial p).1 h),
    fun h => (isAdditivePoly_iff_isPPolynomial p).2 (isPPolynomial_of_eval_add p h)⟩

end Field

end Singularity
