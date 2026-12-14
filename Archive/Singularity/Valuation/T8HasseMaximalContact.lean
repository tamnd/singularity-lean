/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-!
# Persistence of maximal contact for every order: the Hasse derivative core

This file is a part of the Lean work on Target T8 of milestone S16 (issue #686). It proves the one-variable algebraic core of Giraud's lemma for all orders (Lemma 1.1 of the research note on M5.6.1) and of the persistence of maximal contact for every order `m` (Corollary 1.2 there). The note replaces the induction `D^j = D^1(D^(j-1))` of handbook Lemma 12.21.11, which needs `j < p`, by an identity of Taylor maps. The referee report on that note checks that the argument works for all `j ≤ m` and every characteristic, since no `j!` is inverted. Here the Hasse derivatives are Mathlib's `Polynomial.hasseDeriv`, the coefficients of the Taylor map `Polynomial.taylor`.

The base ring `A` is an arbitrary commutative ring. For the geometric statements `A` is the ring of the other coordinates (for example an `MvPolynomial` ring), and the variable `X` of `A[X]` is the coordinate `z` that is differentiated.

**Vanishing order.** `(X - C a)^m ∣ f` if and only if `D^j f (a) = 0` for all `j < m` (`pow_dvd_iff_hasseDeriv_eval_eq_zero`). The proof moves `a` to `0` with the Taylor automorphism and reads off the coefficients. With ordinary derivatives the criterion fails in characteristic `p`: `X^p` over `ZMod p` has all iterated derivatives zero at `0`, but `X^(p+1)` does not divide it (`not_dvd_of_iterate_derivative_eval_zero`).

**Order of Hasse derivatives.** If `(X - C a)^m ∣ f` and `j ≤ m`, then `(X - C a)^(m-j) ∣ D^j f` (`pow_sub_dvd_hasseDeriv`). This is `D^j((z)^m) ⊆ (z)^(m-j)` with no condition on `p`.

**The blowup chart.** In the chart `z = x z'` the pullback of `f` is `f.comp (C x * X)`. The Taylor maps satisfy `taylor r (f(x z')) = (taylor (x r) f)(x z')` (`taylor_comp_C_mul_X`), which is the one-variable case of the identity `Φ = ψ ∘ σ^*` of the note. Comparing coefficients gives `D^j_(z') (f(x z')) = x^j (D^j f)(x z')` (`hasseDeriv_comp_C_mul_X`). If `f(x z') = x^m f'` and `x` is a nonzerodivisor, then `(D^j f)(x z') = x^(m-j) D^j f'` for `j ≤ m` (`hasseDeriv_comp_C_mul_X_of_eq`): this is Lemma 1.1 in the chart, `e^(-(m-j)) σ^* D^j(I) ⊆ D^j(I_1)`. For `j = m - 1` this is the step of Corollary 1.2: the transform of an element of `D^(m-1)(I)` divided by `x` lies in `D^(m-1)(I_1)` (`hasseDeriv_pred_comp_C_mul_X_of_eq`).

## Main results

* `pow_dvd_iff_X_pow_dvd_taylor`: `(X - C a)^m ∣ f` if and only if `X^m ∣ taylor a f`.
* `pow_dvd_iff_hasseDeriv_eval_eq_zero`: the vanishing criterion with Hasse derivatives, for every commutative ring.
* `X_pow_dvd_iff_hasseDeriv_eval_zero`: the case `a = 0`.
* `pow_sub_dvd_hasseDeriv`, `X_pow_sub_dvd_hasseDeriv`: Hasse derivatives lower the order by at most `j`.
* `pow_dvd_iff_forall_pow_sub_dvd_hasseDeriv`: `(X - C a)^m ∣ f` if and only if `(X - C a)^(m-j) ∣ D^j f` for all `j ≤ m`.
* `iterate_derivative_X_pow_char`, `hasseDeriv_X_pow_self_eval_zero`, `not_dvd_of_iterate_derivative_eval_zero`: the criterion with ordinary derivatives fails in characteristic `p`, while the Hasse derivative `D^p (X^p) = 1` detects the order.
* `taylor_comp_C_mul_X`: the Taylor maps and the blowup substitution.
* `hasseDeriv_comp_C_mul_X`: `D^j (f(x z')) = x^j (D^j f)(x z')`.
* `hasseDeriv_comp_C_mul_X_of_eq`, `hasseDeriv_pred_comp_C_mul_X_of_eq`: Lemma 1.1 and the step of Corollary 1.2 in the chart, for every `m` and every characteristic.

## References

* The research note on M5.6.1 in the below-`p` route, Part 1 (Lemma 1.1 and Corollary 1.2), and its referee report.
* The handbook, Section 12.21, Lemma 12.21.11.
* J. Giraud, Contact maximal en caractéristique positive, Ann. Sci. École Norm. Sup. 8 (1975).
-/

open Polynomial

namespace Singularity.T8HasseMaximalContact

section VanishingOrder

variable {A : Type*} [CommRing A]

/-- The Taylor map at `a` sends `X - C a` to `X`. -/
theorem taylor_X_sub_C (a : A) : taylor a (X - C a) = X := by
  simp [taylor_apply]

/-- `(X - C a)^m` divides `f` if and only if `X^m` divides the Taylor expansion of `f` at `a`. The Taylor map is a ring automorphism of `A[X]` that sends `X - C a` to `X`. -/
theorem pow_dvd_iff_X_pow_dvd_taylor (f : A[X]) (a : A) (m : ℕ) :
    (X - C a) ^ m ∣ f ↔ X ^ m ∣ taylor a f := by
  rw [← map_dvd_iff (taylorEquiv a), map_pow]
  change taylor a (X - C a) ^ m ∣ taylor a f ↔ _
  rw [taylor_X_sub_C]

/-- **The vanishing criterion with Hasse derivatives.** Over any commutative ring, `(X - C a)^m` divides `f` if and only if the Hasse derivatives `D^j f` vanish at `a` for all `j < m`. No integer is inverted, so this holds in every characteristic. -/
theorem pow_dvd_iff_hasseDeriv_eval_eq_zero (f : A[X]) (a : A) (m : ℕ) :
    (X - C a) ^ m ∣ f ↔ ∀ j < m, (hasseDeriv j f).eval a = 0 := by
  rw [pow_dvd_iff_X_pow_dvd_taylor, X_pow_dvd_iff]
  simp only [taylor_coeff]

/-- The vanishing criterion at `a = 0`: `X^m ∣ f` if and only if `D^j f (0) = 0` for all `j < m`. -/
theorem X_pow_dvd_iff_hasseDeriv_eval_zero (f : A[X]) (m : ℕ) :
    X ^ m ∣ f ↔ ∀ j < m, (hasseDeriv j f).eval 0 = 0 := by
  simpa using pow_dvd_iff_hasseDeriv_eval_eq_zero f 0 m

/-- **Hasse derivatives lower the order by at most `j`.** If `(X - C a)^m` divides `f` and `j ≤ m`, then `(X - C a)^(m-j)` divides `D^j f`. The proof uses `D^i ∘ D^j = binom(i+j, i) D^(i+j)`, so no `j!` is inverted and there is no condition on the characteristic. -/
theorem pow_sub_dvd_hasseDeriv {f : A[X]} {a : A} {m : ℕ} (hf : (X - C a) ^ m ∣ f) (j : ℕ) :
    (X - C a) ^ (m - j) ∣ hasseDeriv j f := by
  rw [pow_dvd_iff_hasseDeriv_eval_eq_zero] at hf ⊢
  intro i hi
  have h := congrArg (fun L : A[X] →ₗ[A] A[X] => L f) (hasseDeriv_comp (R := A) i j)
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.smul_apply] at h
  rw [h, nsmul_eq_mul, eval_mul, hf (i + j) (by omega), mul_zero]

/-- The case `a = 0` of `pow_sub_dvd_hasseDeriv`: `D^j((z)^m) ⊆ (z)^(m-j)`. -/
theorem X_pow_sub_dvd_hasseDeriv {f : A[X]} {m : ℕ} (hf : X ^ m ∣ f) (j : ℕ) :
    X ^ (m - j) ∣ hasseDeriv j f := by
  have hf' : (X - C (0 : A)) ^ m ∣ f := by simpa using hf
  simpa using pow_sub_dvd_hasseDeriv hf' j

/-- `(X - C a)^m` divides `f` if and only if `(X - C a)^(m-j)` divides `D^j f` for every `j ≤ m`. -/
theorem pow_dvd_iff_forall_pow_sub_dvd_hasseDeriv (f : A[X]) (a : A) (m : ℕ) :
    (X - C a) ^ m ∣ f ↔ ∀ j ≤ m, (X - C a) ^ (m - j) ∣ hasseDeriv j f := by
  refine ⟨fun hf j _ => pow_sub_dvd_hasseDeriv hf j, fun h => ?_⟩
  simpa using h 0 (Nat.zero_le m)

end VanishingOrder

section Counterexample

variable (p : ℕ)

/-- Over `ZMod p`, every iterated ordinary derivative of `X^p` of positive order is zero. -/
theorem iterate_derivative_X_pow_char {j : ℕ} (hj : 0 < j) :
    derivative^[j] (X ^ p : (ZMod p)[X]) = 0 := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  rw [Function.iterate_succ_apply, derivative_X_pow]
  have : ((p : ℕ) : (ZMod p)[X]) = 0 := by
    rw [← map_natCast C, ZMod.natCast_self, map_zero]
  rw [C_eq_natCast, this, zero_mul, iterate_derivative_zero]

/-- The `p`-th Hasse derivative of `X^p` is `1`, so it does not vanish at `0`. -/
theorem hasseDeriv_X_pow_self_eval_zero : (hasseDeriv p (X ^ p : (ZMod p)[X])).eval 0 = 1 := by
  rw [← monomial_one_right_eq_X_pow, hasseDeriv_monomial]
  simp

/-- **The ordinary derivative criterion fails in characteristic `p`.** Over `ZMod p`, all iterated derivatives of `f = X^p` vanish at `0`, for every order, but `X^(p+1)` does not divide `f`. So the classical version of `X_pow_dvd_iff_hasseDeriv_eval_zero` with `derivative^[j]` in place of `hasseDeriv j` is false for `m = p + 1`. The Hasse derivative `D^p f = 1` sees the order. -/
theorem not_dvd_of_iterate_derivative_eval_zero [hp : Fact p.Prime] :
    (∀ j, (derivative^[j] (X ^ p : (ZMod p)[X])).eval 0 = 0) ∧
      ¬ (X ^ (p + 1) ∣ (X ^ p : (ZMod p)[X])) := by
  refine ⟨fun j => ?_, fun h => ?_⟩
  · rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp [hp.out.ne_zero]
    · rw [iterate_derivative_X_pow_char p hj, eval_zero]
  · rw [X_pow_dvd_iff] at h
    have := h p (Nat.lt_succ_self p)
    simp at this

end Counterexample

section BlowupChart

variable {A : Type*} [CommRing A]

/-- **The Taylor maps and the blowup chart.** For the substitution `z = x z'`, the Taylor expansion of `f(x z')` at `r` is the Taylor expansion of `f` at `x r`, followed by the substitution. This is the one-variable case of the identity `Φ = ψ ∘ σ^*` of Lemma 1.1 in the research note on M5.6.1. -/
theorem taylor_comp_C_mul_X (f : A[X]) (x r : A) :
    taylor r (f.comp (C x * X)) = (taylor (x * r) f).comp (C x * X) := by
  simp only [taylor_apply, comp_assoc, mul_comp, C_comp, X_comp, add_comp, C_mul]
  congr 1
  ring

/-- **Hasse derivatives in the blowup chart.** `D^j_(z') (f(x z')) = x^j (D^j f)(x z')` for every `j`, over any commutative ring. This is the coefficient form of `taylor_comp_C_mul_X`, and it is the identity that makes maximal contact persist. -/
theorem hasseDeriv_comp_C_mul_X (f : A[X]) (x : A) (j : ℕ) :
    hasseDeriv j (f.comp (C x * X)) = C x ^ j * (hasseDeriv j f).comp (C x * X) := by
  ext d
  rw [← C_pow, coeff_C_mul, comp_C_mul_X_coeff, hasseDeriv_coeff, hasseDeriv_coeff,
    comp_C_mul_X_coeff]
  ring

/-- **Lemma 1.1 in the chart (Giraud's lemma for all orders).** Let `x` be a nonzerodivisor of `A`, and suppose that the pullback `f(x z')` of `f` is `x^m f'`. Then for every `j ≤ m`, the pullback of `D^j f` is `x^(m-j) D^j f'`. So `x^(-(m-j))` times the pullback of `D^j f` is a Hasse derivative of order `j` of the controlled transform `f'`. There is no condition on `j`, `m` or the characteristic. -/
theorem hasseDeriv_comp_C_mul_X_of_eq {f f' : A[X]} {x : A} {m : ℕ} (hx : IsLeftRegular x)
    (hf : f.comp (C x * X) = C x ^ m * f') {j : ℕ} (hj : j ≤ m) :
    (hasseDeriv j f).comp (C x * X) = C x ^ (m - j) * hasseDeriv j f' := by
  have key := hasseDeriv_comp_C_mul_X f x j
  rw [hf, ← C_pow, ← smul_eq_C_mul, LinearMap.map_smul, smul_eq_C_mul, C_pow] at key
  have hm : C x ^ m = C x ^ j * C x ^ (m - j) := by rw [← pow_add, Nat.add_sub_cancel' hj]
  rw [hm, mul_assoc] at key
  ext d
  have hd := congrArg (fun g : A[X] => g.coeff d) key
  simp only [← C_pow, coeff_C_mul] at hd
  rw [← C_pow, coeff_C_mul]
  exact (hx.pow j) hd.symm

/-- **The step of Corollary 1.2 (persistence of maximal contact, all `m`).** In the setting of `hasseDeriv_comp_C_mul_X_of_eq` with `0 < m`, the pullback of `D^(m-1) f` is `x` times `D^(m-1) f'`. So the pullback of an element of `D^(m-1)(I)`, divided by the equation `x` of the exceptional divisor, lies in `D^(m-1)(I_1)`: a maximal contact hypersurface has its strict transform in `D^(m-1)` of the controlled transform. There is no condition `m < p`. -/
theorem hasseDeriv_pred_comp_C_mul_X_of_eq {f f' : A[X]} {x : A} {m : ℕ} (hx : IsLeftRegular x)
    (hf : f.comp (C x * X) = C x ^ m * f') (hm : 0 < m) :
    (hasseDeriv (m - 1) f).comp (C x * X) = C x * hasseDeriv (m - 1) f' := by
  rw [hasseDeriv_comp_C_mul_X_of_eq hx hf (Nat.sub_le m 1), Nat.sub_sub_self hm, pow_one]

end BlowupChart

end Singularity.T8HasseMaximalContact
