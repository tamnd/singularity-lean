/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.Temkin.PthPowerApproximation
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.FieldTheory.RatFunc.Basic

/-!
# Two cases of a best approximation by `p`-th powers

This file proves the valuation computations of Volume 5, Example 4.6.9 of the handbook. Let `k` be a field, let `K = k(t)` be the field of rational functions (`RatFunc k`, with `t = RatFunc.X`), and let `v` be the `t`-adic valuation of `K` (`(Polynomial.idealX k).valuation (RatFunc k)`). The valuation is multiplicative with values in `ℤᵐ⁰`, and `v(t) = exp(-1)`. So the additive value `1` of the handbook is `exp(-1)` here, and a large additive value is a small multiplicative value.

## Main results

The general statements, for a valuation `v` of a field `K`:

* `Singularity.valuation_sub_pow_eq_max`: if `v(f)` is not the `p`-th power of a value of `v`, then `v(f - h^p) = max(v(f), v(h)^p)` for each `h`.
* `Singularity.valuation_le_valuation_sub_pow_of_forall_ne`: in the same case `v(f) ≤ v(f - h^p)`, so `h = 0` gives the best approximation.
* `Singularity.valuation_ne_of_pow_eq`: in the same case, if `θ^p = f` and `w` extends `v`, then `w(θ)` is not a value of `v`.
* `Singularity.pow_add_pow_succ_sub_pow`: in characteristic `p`, `t^p + t^{p+1} - h^p = t^{p+1} - (h - t)^p`.
* `Singularity.pow_ne_exp_neg_of_not_dvd`: in `ℤᵐ⁰`, `x^p ≠ exp(-n)` if `p ∤ n`.

The example, for the `t`-adic valuation of `k(t)` and a prime `p`:

* `Singularity.idealX_valuation_pow_ne_X` and `Singularity.idealX_valuation_X_sub_pow`: part 1. The value `v(t)` is not a `p`-th power of a value, and `v(t - h^p) = max(exp(-1), v(h)^p)`.
* `Singularity.idealX_valuation_X_sub_zero_pow_le`: part 1. The best approximation of `t` is `h = 0`, with the value `exp(-1)`, that is, `δ(t) = 1` is a maximum.
* `Singularity.idealX_valuation_ne_of_pow_eq_X`: part 1. If `θ^p = t` and `w` extends `v`, then `w(θ)` is not a value of `v`.
* `Singularity.idealX_valuation_pow_ne_X_pow_succ`, `Singularity.idealX_valuation_X_pow_add_sub_pow` and `Singularity.idealX_valuation_X_pow_add_sub_X_pow_le`: part 2, for `f = t^p + t^{p+1}` and `k` of characteristic `p`. We have `v(f - h^p) = max(exp(-1)^{p+1}, v(h - t)^p)`, and the best approximation is `h = t`, with the value `exp(-1)^{p+1}`, that is, `δ(f) = p + 1` is a maximum.
* `Singularity.idealX_valuation_sub_X_ne`: part 2. If `θ^p = f` and `w` extends `v`, then `w(θ - t)` is not a value of `v`.

## The proof

If two elements have different values, the value of their sum is the larger value (`Valuation.map_add_of_distinct_val`). The value `v(h^p) = v(h)^p` is a `p`-th power, and `v(f)` is not. This gives the formula `v(f - h^p) = max(v(f), v(h)^p)`. For `x ≠ 0` in `ℤᵐ⁰` we have `x = exp(log x)` and `x^p = exp(p log x)`, so `x^p = exp(-n)` gives `p ∣ n`. The value of `t` is `exp(-1)` (`Polynomial.valuation_X_eq_neg_one`), and `v(t^{p+1}) = exp(-(p + 1))`. In characteristic `p`, `(h - t)^p = h^p - t^p` (`sub_pow_char`). This gives the identity of part 2, and part 2 follows from the formula for `t^{p+1}`. If `w(θ - t) = v(x)`, then `v(x)^p = w(θ - t)^p = v(f - t^p) = v(t^{p+1})` (`Singularity.valuation_sub_algebraMap_pow`), and this is false.

## What is not proved

* The file does not prove that the residue field of `v` is `k` or that the value group is `ℤ`.
* The file does not construct the extension `w` of `v` to `L = K(θ)`. It takes `w` as a hypothesis, as `Singularity.valuation_sub_algebraMap_ne_of_isLeast` does. It proves that `w(θ)` (part 1) and `w(θ - t)` (part 2) are not values of `v`, so the group of values grows. It does not prove that the group of values of `w` is `(1/p)ℤ` or that `e(L/K) = p` in this example.
* The file does not prove the improvement step at `h = 0` in part 2, `v(f) = v(t^p)`. It proves the formula for each `h` directly.

## References

* The handbook, Volume 5, Chapter 4, Example 4.6.9 (a maximum).
-/

namespace Singularity

section General

variable {K Γ₀ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀)
  {p : ℕ}

/-- If `v(f)` is not the `p`-th power of a value of `v`, then `v(f - h^p) = max(v(f), v(h)^p)` for each `h`. In additive notation, `v(f - h^p) = min(v(f), p v(h))`. -/
theorem valuation_sub_pow_eq_max {f : K} (hf : ∀ a : K, v a ^ p ≠ v f) (h : K) :
    v (f - h ^ p) = max (v f) (v h ^ p) := by
  have hne : v f ≠ v (-(h ^ p)) := by
    rw [Valuation.map_neg, map_pow]
    exact (hf h).symm
  rw [sub_eq_add_neg, v.map_add_of_distinct_val hne, Valuation.map_neg, map_pow]

/-- If `v(f)` is not the `p`-th power of a value of `v`, then `v(f) ≤ v(f - h^p)` for each `h`. So `h = 0` gives the best approximation of `f` by `p`-th powers, and `δ(f) = v(f)` is a maximum. -/
theorem valuation_le_valuation_sub_pow_of_forall_ne {f : K} (hf : ∀ a : K, v a ^ p ≠ v f)
    (h : K) : v f ≤ v (f - h ^ p) := by
  rw [valuation_sub_pow_eq_max v hf h]
  exact le_max_left _ _

variable {L : Type*} [Field L] [Algebra K L] (w : Valuation L Γ₀)

/-- If `v(f)` is not the `p`-th power of a value of `v`, `θ^p = f`, and `w` extends `v`, then `w(θ)` is not a value of `v`. -/
theorem valuation_ne_of_pow_eq (hw : ∀ x : K, w (algebraMap K L x) = v x) {f : K}
    (hf : ∀ a : K, v a ^ p ≠ v f) {θ : L} (hθ : θ ^ p = algebraMap K L f) (x : K) :
    w θ ≠ v x := by
  intro hx
  apply hf x
  rw [← hx, ← map_pow, hθ, hw]

end General

/-- In characteristic `p`, `t^p + t^{p+1} - h^p = t^{p+1} - (h - t)^p`. -/
theorem pow_add_pow_succ_sub_pow {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime] [CharP R p]
    (t h : R) : t ^ p + t ^ (p + 1) - h ^ p = t ^ (p + 1) - (h - t) ^ p := by
  rw [sub_pow_char]
  ring

/-- In `ℤᵐ⁰`, if `p ≠ 0` and `p ∤ n`, then `x^p ≠ exp(-n)` for each `x`. -/
theorem pow_ne_exp_neg_of_not_dvd {p n : ℕ} (hp : p ≠ 0) (hn : ¬ p ∣ n)
    (x : WithZero (Multiplicative ℤ)) : x ^ p ≠ WithZero.exp (-(n : ℤ)) := by
  intro hx
  by_cases h0 : x = 0
  · rw [h0, zero_pow hp] at hx
    exact WithZero.exp_ne_zero hx.symm
  · rw [← WithZero.exp_log h0, ← WithZero.exp_nsmul, WithZero.exp_inj, nsmul_eq_mul] at hx
    exact hn (Int.natCast_dvd_natCast.mp ⟨-WithZero.log x, by rw [mul_neg, hx, neg_neg]⟩)

section Example

variable (k : Type*) [Field k] {p : ℕ}

/-- Volume 5, Example 4.6.9, part 1, of the handbook. For the `t`-adic valuation `v` of `k(t)` and a prime `p`, the value `v(t) = exp(-1)` is not the `p`-th power of a value: `1 ∉ pℤ`. -/
theorem idealX_valuation_pow_ne_X (hp : p.Prime) (a : RatFunc k) :
    (Polynomial.idealX k).valuation (RatFunc k) a ^ p ≠
      (Polynomial.idealX k).valuation (RatFunc k) RatFunc.X := by
  have h1 : ¬ p ∣ 1 := fun h => hp.one_lt.ne' (Nat.dvd_one.mp h)
  have := pow_ne_exp_neg_of_not_dvd hp.ne_zero h1 ((Polynomial.idealX k).valuation (RatFunc k) a)
  rw [Polynomial.valuation_X_eq_neg_one]
  exact_mod_cast this

/-- Volume 5, Example 4.6.9, part 1, of the handbook. For the `t`-adic valuation `v` of `k(t)`, `v(t - h^p) = max(exp(-1), v(h)^p)`, that is, `v(t - h^p) = min(1, p v(h))` in additive notation. -/
theorem idealX_valuation_X_sub_pow (hp : p.Prime) (h : RatFunc k) :
    (Polynomial.idealX k).valuation (RatFunc k) (RatFunc.X - h ^ p) =
      max (WithZero.exp (-1 : ℤ)) ((Polynomial.idealX k).valuation (RatFunc k) h ^ p) := by
  rw [valuation_sub_pow_eq_max _ (idealX_valuation_pow_ne_X k hp) h,
    Polynomial.valuation_X_eq_neg_one]

/-- Volume 5, Example 4.6.9, part 1, of the handbook. The best approximation of `t` by `p`-th powers is `h = 0`: `v(t - 0^p) ≤ v(t - h'^p)` for each `h'`. So `δ(t) = 1` is a maximum. -/
theorem idealX_valuation_X_sub_zero_pow_le (hp : p.Prime) (h' : RatFunc k) :
    (Polynomial.idealX k).valuation (RatFunc k) (RatFunc.X - 0 ^ p) ≤
      (Polynomial.idealX k).valuation (RatFunc k) (RatFunc.X - h' ^ p) := by
  rw [zero_pow hp.ne_zero, sub_zero]
  exact valuation_le_valuation_sub_pow_of_forall_ne _ (idealX_valuation_pow_ne_X k hp) h'

/-- Volume 5, Example 4.6.9, part 1, of the handbook. If `θ^p = t` and `w` extends the `t`-adic valuation `v`, then `w(θ)` is not a value of `v`. In additive notation, `w(θ) = 1/p ∉ ℤ`. -/
theorem idealX_valuation_ne_of_pow_eq_X (hp : p.Prime) {L : Type*} [Field L]
    [Algebra (RatFunc k) L] (w : Valuation L (WithZero (Multiplicative ℤ)))
    (hw : ∀ x : RatFunc k,
      w (algebraMap (RatFunc k) L x) = (Polynomial.idealX k).valuation (RatFunc k) x)
    {θ : L} (hθ : θ ^ p = algebraMap (RatFunc k) L RatFunc.X) (x : RatFunc k) :
    w θ ≠ (Polynomial.idealX k).valuation (RatFunc k) x :=
  valuation_ne_of_pow_eq _ w hw (idealX_valuation_pow_ne_X k hp) hθ x

/-- Volume 5, Example 4.6.9, part 2, of the handbook. The value `v(t^{p+1}) = exp(-1)^{p+1}` is not the `p`-th power of a value: `p + 1 ∉ pℤ`. -/
theorem idealX_valuation_pow_ne_X_pow_succ (hp : p.Prime) (a : RatFunc k) :
    (Polynomial.idealX k).valuation (RatFunc k) a ^ p ≠
      (Polynomial.idealX k).valuation (RatFunc k) (RatFunc.X ^ (p + 1)) := by
  have h1 : ¬ p ∣ p + 1 := fun h =>
    hp.one_lt.ne' (Nat.dvd_one.mp ((Nat.dvd_add_right (dvd_refl p)).mp h))
  have h2 : WithZero.exp (-1 : ℤ) ^ (p + 1) = WithZero.exp (-((p + 1 : ℕ) : ℤ)) := by
    rw [← WithZero.exp_nsmul, nsmul_eq_mul, mul_neg_one]
  rw [map_pow, Polynomial.valuation_X_eq_neg_one, h2]
  exact pow_ne_exp_neg_of_not_dvd hp.ne_zero h1 _

/-- Volume 5, Example 4.6.9, part 2, of the handbook. Let `k` have characteristic `p` and let `f = t^p + t^{p+1}`. Then `v(f - h^p) = max(v(t^{p+1}), v(h - t)^p)` for each `h`, that is, `v(f - h^p) = min(p + 1, p v(h - t))` in additive notation. -/
theorem idealX_valuation_X_pow_add_sub_pow (hp : p.Prime) [CharP k p] (h : RatFunc k) :
    (Polynomial.idealX k).valuation (RatFunc k) (RatFunc.X ^ p + RatFunc.X ^ (p + 1) - h ^ p) =
      max ((Polynomial.idealX k).valuation (RatFunc k) (RatFunc.X ^ (p + 1)))
        ((Polynomial.idealX k).valuation (RatFunc k) (h - RatFunc.X) ^ p) := by
  haveI := Fact.mk hp
  rw [pow_add_pow_succ_sub_pow]
  exact valuation_sub_pow_eq_max _ (idealX_valuation_pow_ne_X_pow_succ k hp) _

/-- Volume 5, Example 4.6.9, part 2, of the handbook. The best approximation of `f = t^p + t^{p+1}` by `p`-th powers is `h = t`: `v(f - t^p) ≤ v(f - h'^p)` for each `h'`. So `δ(f) = p + 1` is a maximum, attained at `h = t`. -/
theorem idealX_valuation_X_pow_add_sub_X_pow_le (hp : p.Prime) [CharP k p] (h' : RatFunc k) :
    (Polynomial.idealX k).valuation (RatFunc k)
        (RatFunc.X ^ p + RatFunc.X ^ (p + 1) - RatFunc.X ^ p) ≤
      (Polynomial.idealX k).valuation (RatFunc k)
        (RatFunc.X ^ p + RatFunc.X ^ (p + 1) - h' ^ p) := by
  rw [add_sub_cancel_left, idealX_valuation_X_pow_add_sub_pow k hp h']
  exact le_max_left _ _

/-- Volume 5, Example 4.6.9, part 2, of the handbook. Let `k` have characteristic `p`. If `θ^p = t^p + t^{p+1}` and `w` extends the `t`-adic valuation `v`, then `w(θ - t)` is not a value of `v`. In additive notation, `w(θ - t) = (p + 1)/p ∉ ℤ`. -/
theorem idealX_valuation_sub_X_ne (hp : p.Prime) [CharP k p] {L : Type*} [Field L]
    [Algebra (RatFunc k) L] (w : Valuation L (WithZero (Multiplicative ℤ)))
    (hw : ∀ x : RatFunc k,
      w (algebraMap (RatFunc k) L x) = (Polynomial.idealX k).valuation (RatFunc k) x)
    {θ : L} (hθ : θ ^ p = algebraMap (RatFunc k) L (RatFunc.X ^ p + RatFunc.X ^ (p + 1)))
    (x : RatFunc k) :
    w (θ - algebraMap (RatFunc k) L RatFunc.X) ≠
      (Polynomial.idealX k).valuation (RatFunc k) x := by
  haveI := Fact.mk hp
  intro hx
  apply idealX_valuation_pow_ne_X_pow_succ k hp x
  rw [← hx, valuation_sub_algebraMap_pow ((Polynomial.idealX k).valuation (RatFunc k)) w hw hθ,
    add_sub_cancel_left]

end Example

end Singularity
