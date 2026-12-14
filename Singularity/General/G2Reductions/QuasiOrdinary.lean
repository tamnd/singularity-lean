/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Singularity.Statements.Embedded

/-!
# The discriminant of the Artin-Schreier core

This file proves sub-target G2.6 of the target tree: note 08, Proposition 2.4.1 and Corollary 2.4.2.

Let `R` be a commutative ring of characteristic `p`, with `p` prime. The discriminant in `t` of `t ^ p + a t + b` is `(-1) ^ (p (p - 1) / 2) a ^ p`. The proof is short. The derivative of `F = t ^ p + a t + b` is the constant `a`, because `p = 0` in `R`. For a monic `F` of degree `n`, Mathlib gives `Res(F, F') = (-1) ^ (n (n - 1) / 2) disc(F)` (`Polynomial.resultant_deriv`), and the resultant of `F` with a constant `a` is `a ^ n`.

As a consequence, the Artin-Schreier core equation `t ^ p - g ^ (p - 1) t - f` has discriminant `± g ^ (p (p - 1))`, which does not depend on `f`. If `g` is a unit times a monomial in a regular system of parameters, then the equation is quasi-ordinary.

## Main definitions

* `IsQuasiOrdinary s F`: the monic polynomial `F` over the local ring `R` is quasi-ordinary with respect to the regular system of parameters `s`. Its discriminant is a unit times a monomial in the members of `s`.

## Main results

* `discr_X_pow_char_add`: `disc(t ^ p + a t + b) = (-1) ^ (p (p - 1) / 2) a ^ p` (note 08, Proposition 2.4.1).
* `discr_artinSchreier`: `disc(t ^ p - g ^ (p - 1) t - f) = (-1) ^ (p (p - 1) / 2) (-1) ^ p g ^ (p (p - 1))` (note 08, Proposition 2.4.1, second part).
* `isQuasiOrdinary_artinSchreier_of_monomial`: if `g` is a unit times a monomial in a regular system of parameters `s`, then `t ^ p - g ^ (p - 1) t - f` is quasi-ordinary with respect to `s`, for every `f` (note 08, Corollary 2.4.2).

## The choices

The discriminant is Mathlib's `Polynomial.discr`. Its sign is the standard one: `disc(F) = (-1) ^ (n (n - 1) / 2) Res(F, F')` for monic `F` of degree `n`.

The predicate `IsQuasiOrdinary` follows note 08, Section 2.4: a monic polynomial in `t` over a regular local ring is quasi-ordinary if its discriminant in `t` is a unit times a monomial in a regular system of parameters. The regular system of parameters is `Singularity.IsRegularSystemOfParameters` of `Singularity/Statements/Embedded.lean`. A local ring with a regular system of parameters is a regular local ring if it is Noetherian (`Singularity.isRegularLocalRing_of_isRegularSystemOfParameters`). The corollary does not need the Noetherian hypothesis, so this file does not assume it.

## What is not proved

Corollary 2.4.2 also says that the cover `R[t] / (t ^ p - g ^ (p - 1) t - f)` is étale outside `x ^ β = 0`. This file does not prove that part.
-/

namespace Singularity.General

open Polynomial

variable {R : Type*} [CommRing R]

section Discriminant

variable (p : ℕ) [hp : Fact p.Prime] [CharP R p]

omit [CharP R p] in
/-- The polynomial `t ^ p + a t + b` is monic. -/
theorem monic_X_pow_add_C_mul_X_add_C (a b : R) : (X ^ p + C a * X + C b : R[X]).Monic := by
  rw [add_assoc]
  exact monic_X_pow_add (degree_linear_lt.trans_le (by exact_mod_cast hp.out.two_le))

/-- The polynomial `t ^ p + a t + b` has degree `p`. -/
theorem natDegree_X_pow_add_C_mul_X_add_C (a b : R) :
    (X ^ p + C a * X + C b : R[X]).natDegree = p := by
  have := CharP.nontrivial_of_char_ne_one (R := R) hp.out.ne_one
  rw [add_assoc, natDegree_add_eq_left_of_degree_lt, natDegree_X_pow]
  rw [degree_X_pow]
  exact degree_linear_lt.trans_le (by exact_mod_cast hp.out.two_le)

omit hp in
/-- In characteristic `p`, the derivative of `t ^ p + a t + b` is the constant `a`. -/
theorem derivative_X_pow_add_C_mul_X_add_C (a b : R) :
    derivative (X ^ p + C a * X + C b : R[X]) = C a := by
  simp [derivative_X_pow, CharP.cast_eq_zero]

/-- Note 08, Proposition 2.4.1. Over a commutative ring of characteristic `p`, with `p` prime, the discriminant of `t ^ p + a t + b` is `(-1) ^ (p (p - 1) / 2) a ^ p`. -/
theorem discr_X_pow_char_add (a b : R) :
    (X ^ p + C a * X + C b : R[X]).discr = (-1) ^ (p * (p - 1) / 2) * a ^ p := by
  have := CharP.nontrivial_of_char_ne_one (R := R) hp.out.ne_one
  set F : R[X] := X ^ p + C a * X + C b with hF
  have hmon : F.Monic := monic_X_pow_add_C_mul_X_add_C p a b
  have hdeg : F.natDegree = p := natDegree_X_pow_add_C_mul_X_add_C p a b
  have hder : derivative F = C a := derivative_X_pow_add_C_mul_X_add_C p a b
  have hcoeff : F.coeff p = 1 := by rw [← hdeg]; exact hmon.coeff_natDegree
  have hpos : 0 < F.degree := by
    rw [degree_eq_natDegree hmon.ne_zero, hdeg]; exact_mod_cast hp.out.pos
  have h := resultant_deriv hpos
  rw [hmon.leadingCoeff, hdeg, hder, resultant_C_right, hcoeff, one_pow, one_mul, mul_one] at h
  rw [h, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]

omit hp [CharP R p] in
/-- The Artin-Schreier core equation `t ^ p - g ^ (p - 1) t - f`, written in the form `t ^ p + a t + b`. -/
theorem artinSchreier_eq (f g : R) :
    (X ^ p - C (g ^ (p - 1)) * X - C f : R[X]) = X ^ p + C (-(g ^ (p - 1))) * X + C (-f) := by
  simp only [C_neg]
  ring

/-- Note 08, Proposition 2.4.1, second part. The discriminant of the Artin-Schreier core equation `t ^ p - g ^ (p - 1) t - f` is `± g ^ (p (p - 1))`. It does not depend on `f`. -/
theorem discr_artinSchreier (f g : R) :
    (X ^ p - C (g ^ (p - 1)) * X - C f : R[X]).discr =
      (-1) ^ (p * (p - 1) / 2) * (-1) ^ p * g ^ (p * (p - 1)) := by
  rw [artinSchreier_eq, discr_X_pow_char_add, neg_pow (g ^ (p - 1)) p, ← pow_mul, Nat.mul_comm (p - 1) p]
  ring

end Discriminant

section QuasiOrdinary

/-- Note 08, Section 2.4. Let `R` be a local ring and `s` a regular system of parameters of `R`. A polynomial `F` in `R[t]` is quasi-ordinary with respect to `s` if `F` is monic and its discriminant in `t` is a unit times a monomial in the members of `s`. -/
def IsQuasiOrdinary [IsLocalRing R] (s : Finset R) (F : R[X]) : Prop :=
  IsRegularSystemOfParameters s ∧ F.Monic ∧
    ∃ (u : Rˣ) (β : R → ℕ), F.discr = u * ∏ x ∈ s, x ^ β x

variable (p : ℕ) [hp : Fact p.Prime] [CharP R p]

/-- Note 08, Corollary 2.4.2. Let `R` be a local ring of characteristic `p`, with `p` prime, and `s` a regular system of parameters of `R`. Let `g = u x ^ β` be a unit times a monomial in the members of `s`, and let `f` be any element of `R`. Then the Artin-Schreier core equation `t ^ p - g ^ (p - 1) t - f` is quasi-ordinary with respect to `s`. -/
theorem isQuasiOrdinary_artinSchreier_of_monomial [IsLocalRing R] {s : Finset R}
    (hs : IsRegularSystemOfParameters s) (u : Rˣ) (β : R → ℕ) (f : R) :
    IsQuasiOrdinary s
      (X ^ p - C ((u * ∏ x ∈ s, x ^ β x) ^ (p - 1)) * X - C f : R[X]) := by
  refine ⟨hs, ?_, (-1) ^ (p * (p - 1) / 2) * (-1) ^ p * u ^ (p * (p - 1)),
    fun x => β x * (p * (p - 1)), ?_⟩
  · rw [artinSchreier_eq]
    exact monic_X_pow_add_C_mul_X_add_C p _ _
  · rw [discr_artinSchreier, mul_pow, ← Finset.prod_pow]
    simp only [← pow_mul]
    push_cast
    ring

end QuasiOrdinary

end Singularity.General
