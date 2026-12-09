/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic.LinearCombination

/-!
# The surface `z^2 + x^3 + y^3 = 0` in characteristic 2 is integral

Handbook: Volume 10, Example 2.5.1, Step 1.

Let `k` be a field of characteristic 2 and `f = z^2 + x^3 + y^3` in `k[x, y, z]`. Step 1 of Example 2.5.1 shows that `f` is irreducible, so that `X = V(f)` is an integral hypersurface. A factorization would be `(z + h)(z + h')` with `h, h' ∈ k[x, y]`, and then `h' = h` and `x^3 + y^3 = h^2`. This is impossible: the partial derivative of a square along `x` is `2 h ∂h/∂x = 0`, and that of `x^3 + y^3` is `3 x^2 = x^2`. The book argues instead that squares in `k[x, y]` are polynomials in `x^2` and `y^2`, which uses that `k` is perfect. The argument with the derivative works over every field of characteristic 2.

Over a ring with a primitive cube root of unity `ω`, the cubic splits, `x^3 + y^3 = (x + y)(x + ω y)(x + ω^2 y)`, in every characteristic.

## Main results

* `Singularity.DFourOneIdeal.cube_add_cube_eq`: `x^3 + y^3 = (x + y)(x + ω y)(x + ω^2 y)` when `ω^2 + ω + 1 = 0`.
* `Singularity.DFourOneIdeal.sq_ne_cube_add_cube`: in characteristic 2, `x^3 + y^3` is not a square in `k[x, y]`.
* `Singularity.DFourOneIdeal.irreducible_X_sq_add_C`: over a domain in which `2 = 0`, `Z^2 + c` is irreducible when `c` is not a square.
* `Singularity.DFourOneIdeal.irreducible_f`: `f = z^2 + x^3 + y^3` is irreducible in `k[x, y, z]`.
* `Singularity.DFourOneIdeal.isDomain_quotient_f`: the coordinate ring `k[x, y, z]/(f)` of `X` is a domain.
-/

namespace Singularity.DFourOneIdeal

open MvPolynomial

section Factor

variable {R : Type*} [CommRing R]

/-- **The cubic splits** (Example 2.5.1). If `ω^2 + ω + 1 = 0`, then `x^3 + y^3 = (x + y)(x + ω y)(x + ω^2 y)`, since `(x + ω y)(x + ω^2 y) = x^2 - x y + y^2`. -/
theorem cube_add_cube_eq {ω : R} (hω : ω ^ 2 + ω + 1 = 0) (x y : R) :
    x ^ 3 + y ^ 3 = (x + y) * (x + ω * y) * (x + ω ^ 2 * y) := by
  linear_combination (-(x + y) * (x * y + (ω - 1) * y ^ 2)) * hω

end Factor

section Irreducible

/-- Over a domain in which `2 = 0`, the polynomial `Z^2 + c` is irreducible when `c` is not a square: it has degree 2, and a root `r` would give `r^2 = -c = c`. -/
theorem irreducible_X_sq_add_C {R : Type*} [CommRing R] [IsDomain R] (h2 : (2 : R) = 0) {c : R}
    (hc : ∀ r : R, r ^ 2 ≠ c) : Irreducible (Polynomial.X ^ 2 + Polynomial.C c : Polynomial R) := by
  have hm : (Polynomial.X ^ 2 + Polynomial.C c : Polynomial R).Monic :=
    Polynomial.monic_X_pow_add_C c two_ne_zero
  have hdeg : (Polynomial.X ^ 2 + Polynomial.C c : Polynomial R).natDegree = 2 :=
    Polynomial.natDegree_X_pow_add_C
  rw [hm.irreducible_iff_roots_eq_zero_of_degree_le_three hdeg.ge (by rw [hdeg]; norm_num)]
  refine Multiset.eq_zero_of_forall_notMem fun r hr => hc r ?_
  rw [Polynomial.mem_roots hm.ne_zero, Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C] at hr
  linear_combination hr - c * h2

variable {k : Type*} [Field k] [CharP k 2]

/-- In characteristic 2, `2 = 0` in a polynomial ring. -/
theorem two_eq_zero_mvPolynomial {σ : Type*} : (2 : MvPolynomial σ k) = 0 := by
  have h : (2 : k) = 0 := by exact_mod_cast CharP.cast_eq_zero k 2
  rw [← map_ofNat (C : k →+* MvPolynomial σ k) 2, h, map_zero]

/-- **`x^3 + y^3` is not a square** in `k[x, y]` for `k` of characteristic 2 (Example 2.5.1, Step 1). The partial derivative along `x` of `h^2` is `2 h ∂h/∂x = 0`, and that of `x^3 + y^3` is `3 x^2 = x^2 ≠ 0`. -/
theorem sq_ne_cube_add_cube (h : MvPolynomial (Fin 2) k) : h ^ 2 ≠ X 0 ^ 3 + X 1 ^ 3 := by
  intro hh
  have h1 := congrArg (pderiv 0) hh
  have h2 : (2 : MvPolynomial (Fin 2) k) = 0 := two_eq_zero_mvPolynomial
  have h3 : (3 : MvPolynomial (Fin 2) k) = 1 := by
    rw [show (3 : MvPolynomial (Fin 2) k) = 2 + 1 by norm_num, h2, zero_add]
  rw [Derivation.leibniz_pow, map_add, Derivation.leibniz_pow, Derivation.leibniz_pow,
    pderiv_X_self, pderiv_X_of_ne (show (1 : Fin 2) ≠ 0 by decide)] at h1
  simp only [nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat, h2, h3, zero_mul, one_mul, mul_one,
    mul_zero, add_zero] at h1
  exact pow_ne_zero _ (X_ne_zero (0 : Fin 2)) h1.symm

/-- **`f` is irreducible** (Volume 10, Example 2.5.1, Step 1). For a field `k` of characteristic 2, `f = z^2 + x^3 + y^3` is irreducible in `k[x, y, z]`, with `x, y, z` the variables `0, 1, 2`. As a polynomial in `z` over `k[x, y]` it is `z^2 + (x^3 + y^3)`, and `x^3 + y^3` is not a square. -/
theorem irreducible_f : Irreducible (X 2 ^ 2 + X 0 ^ 3 + X 1 ^ 3 : MvPolynomial (Fin 3) k) := by
  let e : MvPolynomial (Fin 3) k ≃ₐ[k] Polynomial (MvPolynomial (Fin 2) k) :=
    (renameEquiv k (finRotate 3)).trans (finSuccEquiv k 2)
  have h0 : e (X 0) = Polynomial.C (X 0) := by
    change finSuccEquiv k 2 (rename (finRotate 3) (X 0)) = _
    rw [rename_X, show finRotate 3 0 = (0 : Fin 2).succ by decide, finSuccEquiv_X_succ]
  have h1 : e (X 1) = Polynomial.C (X 1) := by
    change finSuccEquiv k 2 (rename (finRotate 3) (X 1)) = _
    rw [rename_X, show finRotate 3 1 = (1 : Fin 2).succ by decide, finSuccEquiv_X_succ]
  have h2 : e (X 2) = Polynomial.X := by
    change finSuccEquiv k 2 (rename (finRotate 3) (X 2)) = _
    rw [rename_X, show finRotate 3 2 = 0 by decide, finSuccEquiv_X_zero]
  have he : e (X 2 ^ 2 + X 0 ^ 3 + X 1 ^ 3) =
      Polynomial.X ^ 2 + Polynomial.C (X 0 ^ 3 + X 1 ^ 3) := by
    rw [map_add, map_add, map_pow, map_pow, map_pow, h0, h1, h2, Polynomial.C_add,
      Polynomial.C_pow, Polynomial.C_pow, add_assoc]
  rw [← MulEquiv.irreducible_iff e, he]
  exact irreducible_X_sq_add_C two_eq_zero_mvPolynomial sq_ne_cube_add_cube

/-- **`X` is integral** (Volume 10, Example 2.5.1, Step 1). For a field `k` of characteristic 2, the coordinate ring `k[x, y, z]/(z^2 + x^3 + y^3)` is a domain, since `k[x, y, z]` is a unique factorization domain and `f` is irreducible. -/
theorem isDomain_quotient_f :
    IsDomain (MvPolynomial (Fin 3) k ⧸ Ideal.span {(X 2 ^ 2 + X 0 ^ 3 + X 1 ^ 3 :
      MvPolynomial (Fin 3) k)}) :=
  (Ideal.Quotient.isDomain_iff_prime _).2
    ((Ideal.span_singleton_prime irreducible_f.ne_zero).2 irreducible_f.prime)

end Irreducible

end Singularity.DFourOneIdeal
