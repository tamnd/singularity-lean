/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Surface.Regular.RationalPoint

/-!
# The rational points of the surface `xy = z^n`

Handbook: Volume 4, Section 2.3 (Examples in characteristic p).

This file proves the claim of Volume 4, Proposition 2.3.2, part 1 of the handbook on the singular points of `X_n = V(xy - z^n)`, for the rational points. Let `k` be a field and let `n ≥ 1`. Let `x = (a, b, c)` be a point of `X_n` with coordinates in `k`. Then `X_n` is regular at `x` if and only if `a ≠ 0`, `b ≠ 0` or `n = 1`. Thus `X_n` is regular at each rational point other than the origin, and it is regular at the origin if and only if `n = 1`. The variables are `x = X 0`, `y = X 1` and `z = X 2`.

The proof uses `Singularity.Algebra.isRegularLocalRing_quotient_localization_pointIdeal_iff` (Volume 4, Lemma 2.3.1 at a rational point). The partial derivatives of `F = xy - z^n` are `y`, `x` and `-n z^(n-1)`. If `a = b = 0`, then `c^n = ab = 0`, so `c = 0`, and the last derivative vanishes at the origin if and only if `n ≠ 1`.

## Main results

* `Singularity.Algebra.anSurface_ne_zero`: for `n ≠ 0`, the polynomial `xy - z^n` is not zero.
* `Singularity.Algebra.isRegularLocalRing_anSurface_iff`: `X_n` is regular at a rational point `(a, b, c)` if and only if `a ≠ 0`, `b ≠ 0` or `n = 1`.
* `Singularity.Algebra.isRegularLocalRing_anSurface_origin_iff`: `X_n` is regular at the origin if and only if `n = 1`.

## What is not proved

The results are for rational points. The closed points of `X_n` with a residue field larger than `k`, the integrality and the normality of `X_n`, and parts 3 and 4 of Proposition 2.3.2 are not proved here.

## References

* [Har77] R. Hartshorne, Algebraic Geometry.
-/

open IsLocalRing Ideal MvPolynomial

namespace Singularity.Algebra

variable {k : Type*} [Field k]

/-- For `n ≠ 0`, the polynomial `xy - z^n` is not zero, since its value at `(1, 1, 0)` is `1`. -/
theorem anSurface_ne_zero {n : ℕ} (hn : n ≠ 0) :
    (X 0 * X 1 - X 2 ^ n : MvPolynomial (Fin 3) k) ≠ 0 := by
  intro h
  have h1 := congrArg (eval (![1, 1, 0] : Fin 3 → k)) h
  rw [map_sub, map_mul, map_pow, eval_X, eval_X, eval_X, map_zero] at h1
  change (1 : k) * 1 - 0 ^ n = 0 at h1
  rw [zero_pow hn, mul_one, sub_zero] at h1
  exact one_ne_zero h1

/-- The partial derivative of `xy - z^n` in `x` is `y`. -/
theorem eval_pderiv_zero_anSurface (n : ℕ) (x : Fin 3 → k) :
    eval x (pderiv 0 (X 0 * X 1 - X 2 ^ n : MvPolynomial (Fin 3) k)) = x 1 := by
  rw [map_sub, Derivation.leibniz, pderiv_X_self, pderiv_X_of_ne (by decide : (1 : Fin 3) ≠ 0),
    pderiv_X_pow_of_ne (by decide : (2 : Fin 3) ≠ 0), smul_zero, smul_eq_mul, mul_one, zero_add,
    sub_zero, eval_X]

/-- The partial derivative of `xy - z^n` in `y` is `x`. -/
theorem eval_pderiv_one_anSurface (n : ℕ) (x : Fin 3 → k) :
    eval x (pderiv 1 (X 0 * X 1 - X 2 ^ n : MvPolynomial (Fin 3) k)) = x 0 := by
  rw [map_sub, Derivation.leibniz, pderiv_X_self, pderiv_X_of_ne (by decide : (0 : Fin 3) ≠ 1),
    pderiv_X_pow_of_ne (by decide : (2 : Fin 3) ≠ 1), smul_zero, smul_eq_mul, mul_one, add_zero,
    sub_zero, eval_X]

/-- The partial derivative of `xy - z^n` in `z` is `-n z^(n-1)`. -/
theorem eval_pderiv_two_anSurface (n : ℕ) (x : Fin 3 → k) :
    eval x (pderiv 2 (X 0 * X 1 - X 2 ^ n : MvPolynomial (Fin 3) k)) =
      -((n : k) * x 2 ^ (n - 1)) := by
  rw [map_sub, Derivation.leibniz, pderiv_X_of_ne (by decide : (1 : Fin 3) ≠ 2),
    pderiv_X_of_ne (by decide : (0 : Fin 3) ≠ 2), smul_zero, smul_zero, add_zero, zero_sub,
    pderiv_pow, pderiv_X_self, mul_one, map_neg, map_mul, map_natCast, map_pow, eval_X]

/-- The claim of Volume 4, Proposition 2.3.2, part 1 of the handbook, at the rational points. Let `n ≠ 0` and let `(a, b, c) = (x 0, x 1, x 2)` be a point of `X_n = V(xy - z^n)` with coordinates in `k`. Then `X_n` is regular at this point if and only if `a ≠ 0`, `b ≠ 0` or `n = 1`. -/
theorem isRegularLocalRing_anSurface_iff {n : ℕ} (hn : n ≠ 0) (x : Fin 3 → k)
    (hx : x 0 * x 1 = x 2 ^ n) :
    IsRegularLocalRing (Localization.AtPrime (pointIdeal x) ⧸
      span {(algebraMap (MvPolynomial (Fin 3) k) (Localization.AtPrime (pointIdeal x))
        (X 0 * X 1 - X 2 ^ n))}) ↔
      x 0 ≠ 0 ∨ x 1 ≠ 0 ∨ n = 1 := by
  have hF : eval x (X 0 * X 1 - X 2 ^ n : MvPolynomial (Fin 3) k) = 0 := by
    rw [map_sub, map_mul, map_pow, eval_X, eval_X, eval_X, hx, sub_self]
  refine (isRegularLocalRing_quotient_localization_pointIdeal_iff x hF
    (anSurface_ne_zero hn)).trans ?_
  have h0 := eval_pderiv_zero_anSurface (k := k) n x
  have h1 := eval_pderiv_one_anSurface (k := k) n x
  have h2 := eval_pderiv_two_anSurface (k := k) n x
  constructor
  · rintro ⟨i, hi⟩
    by_contra hne
    have ha : x 0 = 0 := Classical.byContradiction fun h => hne (Or.inl h)
    have hb : x 1 = 0 := Classical.byContradiction fun h => hne (Or.inr (Or.inl h))
    have hn1 : n ≠ 1 := fun h => hne (Or.inr (Or.inr h))
    have hc : x 2 = 0 := by
      rw [ha, zero_mul] at hx
      exact (pow_eq_zero_iff hn).mp hx.symm
    have hn' : n - 1 ≠ 0 := by omega
    have hz : -((n : k) * x 2 ^ (n - 1)) = 0 := by
      rw [hc, zero_pow hn', mul_zero, neg_zero]
    have hall : ∀ j : Fin 3,
        eval x (pderiv j (X 0 * X 1 - X 2 ^ n : MvPolynomial (Fin 3) k)) = 0 := by
      intro j
      fin_cases j
      · exact h0.trans hb
      · exact h1.trans ha
      · exact h2.trans hz
    exact hi (hall i)
  · rintro (h | h | h)
    · refine ⟨1, ?_⟩
      rw [h1]
      exact h
    · refine ⟨0, ?_⟩
      rw [h0]
      exact h
    · refine ⟨2, ?_⟩
      rw [h2, h, Nat.cast_one, Nat.sub_self, pow_zero, mul_one]
      exact neg_ne_zero.mpr one_ne_zero

/-- The claim of Volume 4, Proposition 2.3.2, part 1 of the handbook, at the origin. Let `n ≠ 0`. Then `X_n = V(xy - z^n)` is regular at the origin if and only if `n = 1`. -/
theorem isRegularLocalRing_anSurface_origin_iff {n : ℕ} (hn : n ≠ 0) :
    IsRegularLocalRing (Localization.AtPrime (pointIdeal (0 : Fin 3 → k)) ⧸
      span {(algebraMap (MvPolynomial (Fin 3) k) (Localization.AtPrime (pointIdeal (0 : Fin 3 → k)))
        (X 0 * X 1 - X 2 ^ n))}) ↔ n = 1 := by
  have hx : (0 : Fin 3 → k) 0 * (0 : Fin 3 → k) 1 = (0 : Fin 3 → k) 2 ^ n := by
    show (0 : k) * 0 = 0 ^ n
    rw [zero_mul, zero_pow hn]
  rw [isRegularLocalRing_anSurface_iff hn 0 hx]
  simp

end Singularity.Algebra
