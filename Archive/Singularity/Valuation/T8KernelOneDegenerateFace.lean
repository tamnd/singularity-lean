/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.CharP.Reduced
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The degenerate face `β^p + x t^p + x^(p+2)`: the identities of handbook Section 12.37

This file is a part of the Lean work on Target T8 of milestone S16 (issue #686). It proves the exact algebraic identities behind the degenerate face
`h₀ = β^p + x t^p + x^(p+2)`
of handbook Example 12.30.38, which is left after the cleaning of Theorem 12.30.33 and is treated in Section 12.37 (the research note on the degenerate face of Example 12.30.38, Propositions 1.1 and 1.2 and Section 3, with the fixes of its referee report). Here `x, t` are characters of `M_P` and `β` is the coordinate of the re-embedding. Put
`P = t^p + 2 x^(p+1) = ∂_x h₀` and `R = x β - t^2/4`.

**The identity.** In characteristic `p`, `4 x^p h₀ = P^2 + 4 R^p` (`four_mul_pow_mul_h0`). It is the case `a = x^p`, `b = t^p` of `4 a h = (2 a x + b)^2 + 4 (A₂ r - A₁^2/4)^p` for `h = r^p + b x + a x^2`, `a = A₂^p`, `b = A₁^p` (`four_mul_rankOne`). The ring statements use an element `d` with `4 d = 1` in place of `1/4`; the field statements use `1/4` and need `p ≠ 2`.

**The singular zeros.** In characteristic `p`, `∂_t h₀ = ∂_β h₀ = 0` and `∂_x h₀ = P` (`pderiv_zero_hPoly`, `pderiv_one_hPoly`, `pderiv_two_hPoly`). So on the torus the singular zeros of `h₀` are the zeros of `h₀` and `P`. By the identity these are the points with `P = R = 0`, that is `t^p = -2 x^(p+1)` and `β^p = x^(p+2)` (`hPoly_singular_iff`). At a singular zero `(x₀, t₀, β₀)`, `h₀(x₀ + X, t₀ + T, β₀ + B) = x₀^p X^2 + B^p + (x₀ + X) T^p + X^p (x₀ + X)^2` (`h0_add_of_singular`). The remainder has degree at least `p ≥ 3`, so `h₀` has order 2 there, with tangent cone `x₀^p X^2`.

**The orbit form.** With `A = t^p / x^(p+1)` and `μ = x β / t^2`, `h₀ = x^(p+2) f(A, μ)` with `f = μ^p A^2 + A + 1` (`h0_eq_orbit`). In the chart `x = Y^p / A`, `t = Y^(p+1) / A`, `β = μ Y^(p+2) / A` this is `A^(p+2) h₀ = Y^(p(p+2)) f` (`h0_chart`). Also `f = (A + 2)^2/4 + (μ^p - 1/4) A^2` (`orbitF_eq_field`), and with `a = A + 2`, `m = μ - 1/4`, in characteristic `p`, `f = a^2/4 + m^p (2 - a)^2` (`orbitF_sub_two_add_field`).

**The singular point.** The Jacobian of `f` uses the variables `A` and `μ`. In characteristic `p` the partial derivative `∂_μ f = p μ^(p-1) A^2` is zero (`pderiv_one_fPoly`), and `∂_A f = 2 μ^p A + 1`. So the singular points of `V(f)` are the common zeros of `f` and `∂_A f`. Over a field of characteristic `p ≠ 2` the only one is `q = (A, μ) = (-2, 1/4)` (`fPoly_singular_iff`): `2 f - A ∂_A f = A + 2` gives `A = -2`, then `μ^p = 1/4 = (1/4)^p`, and the Frobenius map is injective on a field, so `μ = 1/4`. The second partial derivative `∂_A^2 f = 2 μ^p` is `2 · (1/4) ≠ 0` at `q` (`eval_q_pderiv_zero_zero_fPoly`), so `q` is a point of order 2.

**Two-term `B` (Section 3.3).** For `G = c₁ x^i + c₂ x^j` with `i < j`, `c₁ c₂ ≠ 0`, over an algebraically closed field of characteristic `p`, and with `p` not dividing both `i` and `j` (that case is a hidden `p`-th power, removed by Theorem 12.30.33): `G` has a critical point `x₀ ≠ 0` with `G(x₀) ≠ 0` if and only if `p` divides none of `i`, `j`, `j - i` (`twoTerm_degenerate_iff`). At such a point `G''(x₀) = c₁ i (i - j) x₀^(i-2) ≠ 0`, so the order is 2 (`twoTerm_order_two`). The example of Section 3.2 is `i = 1`, `j = 2` with `C = t^2/x` (not `C = t`, the typo fixed by the referee report) and `X = x^(p+1)/t^p` (`rankOne_example`).

## Main definitions and results

* `h0`, `P`, `orbitF`: the face `h₀`, the derivative `P = ∂_x h₀`, and the orbit form `f(A, μ) = μ^p A^2 + A + 1`.
* `natCast_pow_char`, `four_pow_char`, `pow_char_eq_self_of_four_mul`: `n^p = n` for a natural number `n` in characteristic `p`, and `d^p = d` when `4 d = 1`.
* `four_mul_rankOne`, `four_mul_pow_mul_h0`, `four_mul_pow_mul_h0_field`: Proposition 1.1, part 1. `4 x^p h₀ = P^2 + 4 R^p`.
* `h0_eq_zero_and_P_eq_zero_iff`, `P_eq_zero_and_R_eq_zero_iff`: Proposition 1.1, part 2. On the torus, `h₀ = P = 0` if and only if `P = R = 0`, if and only if `t^p = -2 x^(p+1)` and `β^p = x^(p+2)`.
* `h0_add`, `h0_add_of_singular`: Proposition 1.1, part 3. The expansion of `h₀` at a point, and order 2 with tangent cone `x₀^p X^2` at a singular zero.
* `x_mul_P_eq_orbit`: Proposition 1.3, part 2. `x ∂_x h₀ = x P = x^(p+2) (A + 2)`.
* `h0_chart`, `chart_inverse`, `h0_eq_orbit`: Proposition 1.2, part 1. The orbit form `h₀ = x^(p+2) f(A, μ)`.
* `four_mul_orbitF`, `orbitF_eq_field`, `orbitF_sub_two_add`, `orbitF_sub_two_add_field`: Proposition 1.2, parts 2 and 3.
* `orbitF_singular_iff`: Proposition 1.2, part 2, with the variables written out. `f = 2 μ^p A + 1 = 0` if and only if `(A, μ) = (-2, 1/4)`.
* `hPoly`, `fPoly`: `h₀` in `R[x, t, β]` and `f` in `R[A, μ]`, as `MvPolynomial`s.
* `pderiv_zero_hPoly`, `pderiv_one_hPoly`, `pderiv_two_hPoly`, `hPoly_singular_iff`: the Jacobian criterion for `h₀` on the torus.
* `pderiv_zero_fPoly`, `pderiv_one_fPoly`, `pderiv_zero_zero_fPoly`, `fPoly_singular_iff`, `eval_q_pderiv_zero_zero_fPoly`: the Jacobian criterion for `f`, the unique singular point `q = (-2, 1/4)`, and the nonzero second derivative there.
* `twoTerm`, `X_mul_derivative_twoTerm`, `X_sq_mul_derivative_derivative_twoTerm`, `twoTerm_critical`, `twoTerm_order_two`, `twoTerm_degenerate_iff`: Section 3.3, the two-term criterion.
* `rankOne_example`: Section 3.2 with the referee fix, `(t^2/x)^p (X + X^2) = x t^p + x^(p+2)` for `X = x^(p+1)/t^p`.

## References

* The handbook, Section 12.30 (Lemma 12.30.31, Theorem 12.30.33, Example 12.30.38, Problem 12.30.40) and Section 12.37 (the degenerate face).
* The research note on the degenerate face of Example 12.30.38 after cleaning, Propositions 1.1, 1.2, 1.3 and Sections 3.2, 3.3, and its referee report (the fix `C = t^2/x` of Section 3.2 and the excluded case `p ∣ i`, `p ∣ j` of Section 3.3).
-/

namespace Singularity.T8KernelOneDegenerateFace

section Definitions

variable {R : Type*} [CommRing R] (p : ℕ)

/-- The degenerate face `h₀ = β^p + x t^p + x^(p+2)` of Example 12.30.38 in the handbook, as a function of `x, t, β`. -/
def h0 (x t β : R) : R :=
  β ^ p + x * t ^ p + x ^ (p + 2)

/-- The polynomial `P = t^p + 2 x^(p+1)`. In characteristic `p` it is `∂_x h₀`. -/
def P (x t : R) : R :=
  t ^ p + 2 * x ^ (p + 1)

/-- The orbit form `f(A, μ) = μ^p A^2 + A + 1` of `h₀` (Proposition 1.2 of the note). -/
def orbitF (A μ : R) : R :=
  μ ^ p * A ^ 2 + A + 1

end Definitions

section Char

variable {R : Type*} [CommRing R] (p : ℕ) [hp : Fact p.Prime] [CharP R p]

/-- In characteristic `p`, `n^p = n` for every natural number `n` (Fermat's little theorem). -/
theorem natCast_pow_char (n : ℕ) : (n : R) ^ p = n := by
  have h := map_natCast (frobenius R p) n
  rwa [frobenius_def] at h

/-- In characteristic `p`, `4^p = 4`. -/
theorem four_pow_char : (4 : R) ^ p = 4 := by
  exact_mod_cast natCast_pow_char (R := R) p 4

/-- In characteristic `p`, if `4 d = 1` then `d^p = d`. So `(1/4)^p = 1/4`. -/
theorem pow_char_eq_self_of_four_mul {d : R} (hd : 4 * d = 1) : d ^ p = d := by
  have h1 : 4 * d ^ p = 1 := by
    rw [← four_pow_char (R := R) p, ← mul_pow, hd, one_pow]
  linear_combination d * h1 - d ^ p * hd

/-- **The rank-one identity (Proposition 1.1, part 1, the general form).** In characteristic `p`, with `4 d = 1`, for `h = r^p + b x + a x^2` with `a = A₂^p` and `b = A₁^p`,
`4 a h = (2 a x + b)^2 + 4 (A₂ r - A₁^2 d)^p`. -/
theorem four_mul_rankOne {d : R} (hd : 4 * d = 1) (A₁ A₂ r x : R) :
    4 * A₂ ^ p * (r ^ p + A₁ ^ p * x + A₂ ^ p * x ^ 2) =
      (2 * A₂ ^ p * x + A₁ ^ p) ^ 2 + 4 * (A₂ * r - A₁ ^ 2 * d) ^ p := by
  rw [sub_pow_char, mul_pow, mul_pow, pow_char_eq_self_of_four_mul p hd]
  linear_combination (A₁ ^ p) ^ 2 * hd

/-- **Proposition 1.1, part 1.** In characteristic `p`, with `4 d = 1`, `P = t^p + 2 x^(p+1)` and `R = x β - t^2 d`,
`4 x^p h₀ = P^2 + 4 R^p`. -/
theorem four_mul_pow_mul_h0 {d : R} (hd : 4 * d = 1) (x t β : R) :
    4 * x ^ p * h0 p x t β = P p x t ^ 2 + 4 * (x * β - t ^ 2 * d) ^ p := by
  have h := four_mul_rankOne p hd t x β x
  simp only [h0, P]
  linear_combination h

/-- **The expansion of `h₀` at a point (Proposition 1.1, part 3).** In characteristic `p`,
`h₀(x₀ + X, t₀ + T, β₀ + B) = h₀(x₀, t₀, β₀) + P(x₀, t₀) X + x₀^p X^2 + (B^p + (x₀ + X) T^p + X^p (x₀ + X)^2)`.
The last group has degree at least `p` in `X, T, B`. -/
theorem h0_add (x₀ t₀ β₀ X T B : R) :
    h0 p (x₀ + X) (t₀ + T) (β₀ + B) =
      h0 p x₀ t₀ β₀ + P p x₀ t₀ * X + x₀ ^ p * X ^ 2 +
        (B ^ p + (x₀ + X) * T ^ p + X ^ p * (x₀ + X) ^ 2) := by
  simp only [h0, P]
  rw [add_pow_char, add_pow_char, pow_add (x₀ + X) p 2, add_pow_char]
  ring

/-- **Order 2 at a singular zero (Proposition 1.1, part 3).** In characteristic `p`, at a point with `h₀ = P = 0`,
`h₀(x₀ + X, t₀ + T, β₀ + B) = x₀^p X^2 + (B^p + (x₀ + X) T^p + X^p (x₀ + X)^2)`.
For `p ≥ 3` the last group has degree at least 3, so on the torus (`x₀ ≠ 0`) the order of `h₀` at the point is 2 and the tangent cone is `x₀^p X^2`. -/
theorem h0_add_of_singular {x₀ t₀ β₀ : R} (hh : h0 p x₀ t₀ β₀ = 0) (hP : P p x₀ t₀ = 0)
    (X T B : R) :
    h0 p (x₀ + X) (t₀ + T) (β₀ + B) =
      x₀ ^ p * X ^ 2 + (B ^ p + (x₀ + X) * T ^ p + X ^ p * (x₀ + X) ^ 2) := by
  rw [h0_add, hh, hP]
  ring

/-- **Proposition 1.2, part 3.** In characteristic `p`, with `4 d = 1`, `a = A + 2` and `m = μ - d`,
`f = d a^2 + m^p (2 - a)^2 = d a^2 + 4 m^p - 4 a m^p + a^2 m^p`. -/
theorem orbitF_sub_two_add {d : R} (hd : 4 * d = 1) (a m : R) :
    orbitF p (a - 2) (m + d) = d * a ^ 2 + m ^ p * (2 - a) ^ 2 := by
  simp only [orbitF]
  rw [add_pow_char, pow_char_eq_self_of_four_mul p hd]
  linear_combination (1 - a) * hd

end Char

section Orbit

variable {R : Type*} [CommRing R] (p : ℕ)

/-- **The chart of Proposition 1.2, part 1.** For `A A' = 1` (so `A' = A⁻¹`), in the chart `x = Y^p A'`, `t = Y^(p+1) A'`, `β = μ Y^(p+2) A'`,
`h₀ = Y^(p(p+2)) A'^(p+2) f(A, μ)`. This holds in any characteristic. -/
theorem h0_chart {A A' : R} (hA : A * A' = 1) (Y μ : R) :
    h0 p (Y ^ p * A') (Y ^ (p + 1) * A') (μ * Y ^ (p + 2) * A') =
      Y ^ (p * (p + 2)) * A' ^ (p + 2) * orbitF p A μ := by
  simp only [h0, orbitF]
  linear_combination
    (-(Y ^ (p * (p + 2))) * (μ ^ p * A' ^ p * (1 + A * A') + A' ^ (p + 1))) * hA

/-- **Proposition 1.2, part 2, the first form.** `4 f = (A + 2)^2 + (4 μ^p - 1) A^2`. This holds in any characteristic. -/
theorem four_mul_orbitF (A μ : R) :
    4 * orbitF p A μ = (A + 2) ^ 2 + (4 * μ ^ p - 1) * A ^ 2 := by
  simp only [orbitF]
  ring

end Orbit

section Field

variable {K : Type*} [Field K] (p : ℕ) [hp : Fact p.Prime] [CharP K p]

/-- In characteristic `p ≠ 2`, `2 ≠ 0`. -/
theorem two_ne_zero_of_ne_two (hp2 : p ≠ 2) : (2 : K) ≠ 0 := by
  intro h
  have h' : ((2 : ℕ) : K) = 0 := by exact_mod_cast h
  rw [CharP.cast_eq_zero_iff K p] at h'
  exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1 h')

/-- In characteristic `p ≠ 2`, `4 ≠ 0`. -/
theorem four_ne_zero_of_ne_two (hp2 : p ≠ 2) : (4 : K) ≠ 0 := by
  have h2 := two_ne_zero_of_ne_two (K := K) p hp2
  have h : (4 : K) = 2 * 2 := by norm_num
  rw [h]
  exact mul_ne_zero h2 h2

/-- In characteristic `p ≠ 2`, `4 · (1/4) = 1`. -/
theorem four_mul_one_div_four (hp2 : p ≠ 2) : (4 : K) * (1 / 4) = 1 :=
  mul_one_div_cancel (four_ne_zero_of_ne_two p hp2)

/-- **Proposition 1.1, part 1, over a field.** In characteristic `p ≠ 2`, with `R = x β - t^2/4`,
`4 x^p h₀ = P^2 + 4 R^p`. -/
theorem four_mul_pow_mul_h0_field (hp2 : p ≠ 2) (x t β : K) :
    4 * x ^ p * h0 p x t β = P p x t ^ 2 + 4 * (x * β - t ^ 2 / 4) ^ p := by
  rw [div_eq_mul_one_div]
  exact four_mul_pow_mul_h0 p (four_mul_one_div_four p hp2) x t β

/-- **Proposition 1.1, part 2, the first step.** In characteristic `p ≠ 2`, on the torus (`x ≠ 0`), `h₀ = P = 0` if and only if `P = R = 0`, with `R = x β - t^2/4`. -/
theorem h0_eq_zero_and_P_eq_zero_iff (hp2 : p ≠ 2) {x : K} (hx : x ≠ 0) (t β : K) :
    h0 p x t β = 0 ∧ P p x t = 0 ↔ P p x t = 0 ∧ x * β - t ^ 2 / 4 = 0 := by
  have h4 := four_ne_zero_of_ne_two (K := K) p hp2
  have key := four_mul_pow_mul_h0_field p hp2 x t β
  constructor
  · rintro ⟨hh, hP⟩
    refine ⟨hP, ?_⟩
    rw [hh, hP] at key
    have h' : 4 * (x * β - t ^ 2 / 4) ^ p = 0 := by linear_combination -key
    exact (pow_eq_zero_iff hp.out.ne_zero).1 ((mul_eq_zero.1 h').resolve_left h4)
  · rintro ⟨hP, hR⟩
    refine ⟨?_, hP⟩
    rw [hP, hR, zero_pow hp.out.ne_zero] at key
    have h' : 4 * x ^ p * h0 p x t β = 0 := by linear_combination key
    exact (mul_eq_zero.1 h').resolve_left (mul_ne_zero h4 (pow_ne_zero _ hx))

/-- **Proposition 1.1, part 2, the surface `S`.** In characteristic `p ≠ 2`, on the torus (`x ≠ 0`), `P = R = 0` if and only if `t^p = -2 x^(p+1)` and `β^p = x^(p+2)`. -/
theorem P_eq_zero_and_R_eq_zero_iff (hp2 : p ≠ 2) {x : K} (hx : x ≠ 0) (t β : K) :
    P p x t = 0 ∧ x * β - t ^ 2 / 4 = 0 ↔ t ^ p = -2 * x ^ (p + 1) ∧ β ^ p = x ^ (p + 2) := by
  have h4 := four_mul_one_div_four (K := K) p hp2
  have hRp : (x * β - t ^ 2 / 4) ^ p = x ^ p * β ^ p - (t ^ p) ^ 2 / 4 := by
    rw [sub_pow_char, mul_pow, div_pow, four_pow_char p]
    ring
  constructor
  · rintro ⟨hP, hR⟩
    have ht : t ^ p = -2 * x ^ (p + 1) := by
      simp only [P] at hP
      linear_combination hP
    refine ⟨ht, ?_⟩
    have h0' : (x * β - t ^ 2 / 4) ^ p = 0 := by rw [hR, zero_pow hp.out.ne_zero]
    rw [hRp, ht] at h0'
    have h1 : x ^ p * (β ^ p - x ^ (p + 2)) = 0 := by
      linear_combination h0' + (x ^ (p + 1)) ^ 2 * h4
    have h2 := (mul_eq_zero.1 h1).resolve_left (pow_ne_zero _ hx)
    linear_combination h2
  · rintro ⟨ht, hβ⟩
    refine ⟨by simp only [P]; linear_combination ht, ?_⟩
    have h1 : (x * β - t ^ 2 / 4) ^ p = 0 := by
      rw [hRp, ht, hβ]
      linear_combination (-(x ^ (p + 1)) ^ 2) * h4
    exact (pow_eq_zero_iff hp.out.ne_zero).1 h1

/-- **Proposition 1.2, part 2, the second form.** In characteristic `p ≠ 2`, `f = (A + 2)^2/4 + (μ^p - 1/4) A^2`. -/
theorem orbitF_eq_field (hp2 : p ≠ 2) (A μ : K) :
    orbitF p A μ = (A + 2) ^ 2 / 4 + (μ ^ p - 1 / 4) * A ^ 2 := by
  have h4 := four_mul_one_div_four (K := K) p hp2
  simp only [orbitF]
  linear_combination (-(A + 1)) * h4

/-- **Proposition 1.2, part 3, over a field.** In characteristic `p ≠ 2`, with `a = A + 2` and `m = μ - 1/4`, `f = a^2/4 + m^p (2 - a)^2`. -/
theorem orbitF_sub_two_add_field (hp2 : p ≠ 2) (a m : K) :
    orbitF p (a - 2) (m + 1 / 4) = a ^ 2 / 4 + m ^ p * (2 - a) ^ 2 := by
  rw [orbitF_sub_two_add p (four_mul_one_div_four p hp2)]
  ring

/-- **Proposition 1.2, part 2, the singular point.** In characteristic `p ≠ 2`, `f(A, μ) = 0` and `∂_A f = 2 μ^p A + 1 = 0` if and only if `(A, μ) = (-2, 1/4)`. The proof uses `2 f - A ∂_A f = A + 2` and the injectivity of the Frobenius map. -/
theorem orbitF_singular_iff (hp2 : p ≠ 2) (A μ : K) :
    orbitF p A μ = 0 ∧ 2 * μ ^ p * A + 1 = 0 ↔ A = -2 ∧ μ = 1 / 4 := by
  have h4 := four_mul_one_div_four (K := K) p hp2
  have hq : (1 / 4 : K) ^ p = 1 / 4 := pow_char_eq_self_of_four_mul p h4
  constructor
  · rintro ⟨hf, hd⟩
    simp only [orbitF] at hf
    have hA2 : A + 2 = 0 := by linear_combination 2 * hf - A * hd
    have hA : A = -2 := by linear_combination hA2
    subst hA
    have hμp : μ ^ p = (1 / 4 : K) ^ p := by
      rw [hq]
      linear_combination (-(1 / 4 : K)) * hd - μ ^ p * h4
    refine ⟨rfl, frobenius_inj K p ?_⟩
    rw [frobenius_def, frobenius_def]
    exact hμp
  · rintro ⟨rfl, rfl⟩
    simp only [orbitF]
    rw [hq]
    exact ⟨by linear_combination h4, by linear_combination -h4⟩

end Field

section FieldAnyChar

variable {K : Type*} [Field K] (p : ℕ)

/-- **Proposition 1.2, part 1, the inverse chart.** On the torus (`x t ≠ 0`), with `Y = t/x`, `A = t^p / x^(p+1)` and `μ = x β / t^2`, `x = Y^p / A`, `t = Y^(p+1) / A` and `β = μ Y^(p+2) / A`. -/
theorem chart_inverse {x t : K} (hx : x ≠ 0) (ht : t ≠ 0) (β : K) :
    (t / x) ^ p / (t ^ p / x ^ (p + 1)) = x ∧
      (t / x) ^ (p + 1) / (t ^ p / x ^ (p + 1)) = t ∧
        x * β / t ^ 2 * (t / x) ^ (p + 2) / (t ^ p / x ^ (p + 1)) = β := by
  simp only [div_pow]
  refine ⟨?_, ?_, ?_⟩
  · field_simp
    ring
  · field_simp
    ring
  · field_simp
    ring

/-- **Proposition 1.2, part 1, the orbit form.** On the torus (`x t ≠ 0`), with `A = t^p / x^(p+1)` and `μ = x β / t^2`, `h₀ = x^(p+2) f(A, μ)`. This holds in any characteristic. -/
theorem h0_eq_orbit {x t : K} (hx : x ≠ 0) (ht : t ≠ 0) (β : K) :
    h0 p x t β = x ^ (p + 2) * orbitF p (t ^ p / x ^ (p + 1)) (x * β / t ^ 2) := by
  simp only [h0, orbitF, div_pow, mul_pow, ← pow_mul]
  field_simp
  ring

/-- **Proposition 1.3, part 2.** On the torus, `x ∂_x h₀ = x P = x^(p+2) (A + 2)` with `A = t^p / x^(p+1)`. So the contact hypersurface `H_Σ` meets the orbit in `V(A + 2)`. -/
theorem x_mul_P_eq_orbit {x : K} (hx : x ≠ 0) (t : K) :
    x * P p x t = x ^ (p + 2) * (t ^ p / x ^ (p + 1) + 2) := by
  simp only [P]
  field_simp
  ring

/-- **Section 3.2 with the referee fix.** On the torus, with `C = t^2/x` and `X = x^(p+1)/t^p`, `C^p (X + X^2) = x t^p + x^(p+2)`. So the face is `r^p + C^p G(X)` with `G(X) = X + X^2`, the two-term case `i = 1`, `j = 2`. This holds in any characteristic. -/
theorem rankOne_example {x t : K} (hx : x ≠ 0) (ht : t ≠ 0) :
    (t ^ 2 / x) ^ p * (x ^ (p + 1) / t ^ p + (x ^ (p + 1) / t ^ p) ^ 2) =
      x * t ^ p + x ^ (p + 2) := by
  simp only [div_pow, ← pow_mul]
  field_simp
  ring

end FieldAnyChar

section Jacobian

open MvPolynomial

variable {R : Type*} [CommRing R] (p : ℕ)

/-- The face `h₀ = β^p + x t^p + x^(p+2)` in `R[x, t, β]`, with `x, t, β = X 0, X 1, X 2`. -/
noncomputable def hPoly : MvPolynomial (Fin 3) R :=
  X 2 ^ p + X 0 * X 1 ^ p + X 0 ^ (p + 2)

/-- The orbit form `f = μ^p A^2 + A + 1` in `R[A, μ]`, with `A, μ = X 0, X 1`. -/
noncomputable def fPoly : MvPolynomial (Fin 2) R :=
  X 1 ^ p * X 0 ^ 2 + X 0 + 1

/-- The value of `hPoly` at a point is `h₀`. -/
theorem eval_hPoly (v : Fin 3 → R) : eval v (hPoly p) = h0 p (v 0) (v 1) (v 2) := by
  simp [hPoly, h0]

/-- The value of `fPoly` at a point is `f`. -/
theorem eval_fPoly (v : Fin 2 → R) : eval v (fPoly p) = orbitF p (v 0) (v 1) := by
  simp [fPoly, orbitF]

/-- **`∂_A f = 2 μ^p A + 1` (Proposition 1.2).** This holds in any characteristic. -/
theorem pderiv_zero_fPoly :
    pderiv 0 (fPoly p : MvPolynomial (Fin 2) R) = 2 * X 1 ^ p * X 0 + 1 := by
  simp [fPoly, pderiv_X, Derivation.leibniz_pow]
  ring

/-- The value of `∂_A f` at a point. -/
theorem eval_pderiv_zero_fPoly (v : Fin 2 → R) :
    eval v (pderiv 0 (fPoly p : MvPolynomial (Fin 2) R)) = 2 * v 1 ^ p * v 0 + 1 := by
  rw [pderiv_zero_fPoly]
  simp

/-- **`∂_A^2 f = 2 μ^p`.** This holds in any characteristic. -/
theorem pderiv_zero_zero_fPoly :
    pderiv 0 (pderiv 0 (fPoly p : MvPolynomial (Fin 2) R)) = 2 * X 1 ^ p := by
  have h2 : pderiv 0 (2 : MvPolynomial (Fin 2) R) = 0 := by
    simpa using (pderiv (R := R) (0 : Fin 2)).map_natCast 2
  rw [pderiv_zero_fPoly]
  simp [pderiv_X, Derivation.leibniz_pow, h2]

variable [CharP R p]

/-- **`∂_x h₀ = P` (Proposition 1.1).** In characteristic `p`, `∂_x h₀ = t^p + (p + 2) x^(p+1) = t^p + 2 x^(p+1)`. -/
theorem pderiv_zero_hPoly :
    pderiv 0 (hPoly p : MvPolynomial (Fin 3) R) = X 1 ^ p + 2 * X 0 ^ (p + 1) := by
  simp [hPoly, pderiv_X, Derivation.leibniz_pow]

/-- The value of `∂_x h₀` at a point is `P`. -/
theorem eval_pderiv_zero_hPoly (v : Fin 3 → R) :
    eval v (pderiv 0 (hPoly p : MvPolynomial (Fin 3) R)) = P p (v 0) (v 1) := by
  rw [pderiv_zero_hPoly]
  simp [P]

/-- **`∂_t h₀ = 0` (Proposition 1.1).** In characteristic `p`, `∂_t h₀ = p x t^(p-1) = 0`. -/
theorem pderiv_one_hPoly : pderiv 1 (hPoly p : MvPolynomial (Fin 3) R) = 0 := by
  simp [hPoly, pderiv_X, Derivation.leibniz_pow]

/-- **`∂_β h₀ = 0` (Proposition 1.1).** In characteristic `p`, `∂_β h₀ = p β^(p-1) = 0`. -/
theorem pderiv_two_hPoly : pderiv 2 (hPoly p : MvPolynomial (Fin 3) R) = 0 := by
  simp [hPoly, pderiv_X, Derivation.leibniz_pow]

/-- **`∂_μ f = 0` (Proposition 1.2).** In characteristic `p`, `∂_μ f = p μ^(p-1) A^2 = 0`. So the Jacobian criterion for `V(f)` reduces to `f = ∂_A f = 0`. -/
theorem pderiv_one_fPoly : pderiv 1 (fPoly p : MvPolynomial (Fin 2) R) = 0 := by
  simp [fPoly, pderiv_X, Derivation.leibniz_pow]

end Jacobian

section JacobianField

open MvPolynomial

variable {K : Type*} [Field K] (p : ℕ) [hp : Fact p.Prime] [CharP K p]

/-- **The singular zeros of `h₀` on the torus (Proposition 1.1, part 2).** In characteristic `p ≠ 2`, at a point `v = (x, t, β)` with `x ≠ 0`, `h₀` and its three partial derivatives vanish if and only if `t^p = -2 x^(p+1)` and `β^p = x^(p+2)`. -/
theorem hPoly_singular_iff (hp2 : p ≠ 2) (v : Fin 3 → K) (hx : v 0 ≠ 0) :
    (eval v (hPoly p) = 0 ∧ ∀ i, eval v (pderiv i (hPoly p)) = 0) ↔
      v 1 ^ p = -2 * v 0 ^ (p + 1) ∧ v 2 ^ p = v 0 ^ (p + 2) := by
  rw [← P_eq_zero_and_R_eq_zero_iff p hp2 hx, ← h0_eq_zero_and_P_eq_zero_iff p hp2 hx,
    eval_hPoly]
  constructor
  · rintro ⟨h, hi⟩
    have h' := hi 0
    rw [eval_pderiv_zero_hPoly] at h'
    exact ⟨h, h'⟩
  · rintro ⟨h, hP⟩
    refine ⟨h, fun i => ?_⟩
    fin_cases i
    · simpa [eval_pderiv_zero_hPoly] using hP
    · simp [pderiv_one_hPoly]
    · simp [pderiv_two_hPoly]

/-- **The unique singular point of `V(f)` (Proposition 1.2, part 2).** In characteristic `p ≠ 2`, `f` and both partial derivatives `∂_A f`, `∂_μ f` vanish at `v = (A, μ)` if and only if `v = q = (-2, 1/4)`. -/
theorem fPoly_singular_iff (hp2 : p ≠ 2) (v : Fin 2 → K) :
    (eval v (fPoly p) = 0 ∧ ∀ i, eval v (pderiv i (fPoly p)) = 0) ↔ v = ![-2, 1 / 4] := by
  have hv : v = ![-2, 1 / 4] ↔ v 0 = -2 ∧ v 1 = 1 / 4 := by
    constructor
    · rintro rfl
      simp
    · rintro ⟨h0, h1⟩
      ext i
      fin_cases i
      · simpa using h0
      · simpa using h1
  rw [hv, ← orbitF_singular_iff p hp2, Fin.forall_fin_two, eval_fPoly, eval_pderiv_zero_fPoly,
    pderiv_one_fPoly, map_zero]
  simp only [and_true]

/-- **The second derivative at `q`.** In characteristic `p ≠ 2`, `∂_A^2 f = 2 μ^p` is `2 · (1/4) ≠ 0` at `q = (-2, 1/4)`. So `f` has order 2 at `q`. -/
theorem eval_q_pderiv_zero_zero_fPoly (hp2 : p ≠ 2) :
    eval ![-2, 1 / 4] (pderiv 0 (pderiv 0 (fPoly p : MvPolynomial (Fin 2) K))) = 2 * (1 / 4) ∧
      eval ![-2, 1 / 4] (pderiv 0 (pderiv 0 (fPoly p : MvPolynomial (Fin 2) K))) ≠ 0 := by
  have h4 := four_mul_one_div_four (K := K) p hp2
  have hq : (1 / 4 : K) ^ p = 1 / 4 := pow_char_eq_self_of_four_mul p h4
  have hval : eval ![-2, 1 / 4] (pderiv 0 (pderiv 0 (fPoly p : MvPolynomial (Fin 2) K))) =
      2 * (1 / 4) := by
    rw [pderiv_zero_zero_fPoly, map_mul, map_pow, eval_X, map_ofNat]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [hq]
  refine ⟨hval, ?_⟩
  rw [hval]
  exact mul_ne_zero (two_ne_zero_of_ne_two p hp2) (one_div_ne_zero (four_ne_zero_of_ne_two p hp2))

end JacobianField

section TwoTerm

open Polynomial

variable {R : Type*} [CommRing R]

/-- The two-term polynomial `G = c₁ X^i + c₂ X^j` of Section 3.3. -/
noncomputable def twoTerm (c₁ c₂ : R) (i j : ℕ) : R[X] :=
  C c₁ * X ^ i + C c₂ * X ^ j

/-- `X (X^n)' = n X^n`, also for `n = 0`. -/
theorem X_mul_derivative_X_pow (n : ℕ) :
    (X : R[X]) * derivative (X ^ n) = C (n : R) * X ^ n := by
  rcases n with _ | n
  · simp
  · rw [derivative_X_pow]
    simp only [Nat.add_sub_cancel]
    ring

/-- `X^2 (X^n)'' = n (n - 1) X^n`, also for `n = 0, 1`. -/
theorem X_sq_mul_derivative_derivative_X_pow (n : ℕ) :
    (X : R[X]) ^ 2 * derivative (derivative (X ^ n)) = C ((n : R) * ((n : R) - 1)) * X ^ n := by
  rcases n with _ | _ | n
  · simp
  · simp
  · simp only [derivative_X_pow, derivative_C_mul, Nat.add_sub_cancel]
    push_cast
    simp only [map_mul, map_sub, map_add, map_natCast, map_one]
    ring

/-- `X G' = i c₁ X^i + j c₂ X^j`. -/
theorem X_mul_derivative_twoTerm (c₁ c₂ : R) (i j : ℕ) :
    X * derivative (twoTerm c₁ c₂ i j) = C ((i : R) * c₁) * X ^ i + C ((j : R) * c₂) * X ^ j := by
  have hi := X_mul_derivative_X_pow (R := R) i
  have hj := X_mul_derivative_X_pow (R := R) j
  simp only [twoTerm, derivative_add, derivative_C_mul, map_mul]
  linear_combination C c₁ * hi + C c₂ * hj

/-- `X^2 G'' = i (i - 1) c₁ X^i + j (j - 1) c₂ X^j`. -/
theorem X_sq_mul_derivative_derivative_twoTerm (c₁ c₂ : R) (i j : ℕ) :
    X ^ 2 * derivative (derivative (twoTerm c₁ c₂ i j)) =
      C ((i : R) * ((i : R) - 1) * c₁) * X ^ i + C ((j : R) * ((j : R) - 1) * c₂) * X ^ j := by
  have hi := X_sq_mul_derivative_derivative_X_pow (R := R) i
  have hj := X_sq_mul_derivative_derivative_X_pow (R := R) j
  simp only [map_mul] at hi hj
  simp only [twoTerm, derivative_add, derivative_C_mul, map_mul]
  linear_combination C c₁ * hi + C c₂ * hj

variable {K : Type*} [Field K]

/-- `x₀ G'(x₀) = i c₁ x₀^i + j c₂ x₀^j`. -/
theorem mul_eval_derivative_twoTerm (c₁ c₂ : K) (i j : ℕ) (x₀ : K) :
    x₀ * eval x₀ (derivative (twoTerm c₁ c₂ i j)) = (i : K) * c₁ * x₀ ^ i + (j : K) * c₂ * x₀ ^ j := by
  have h := congrArg (eval x₀) (X_mul_derivative_twoTerm c₁ c₂ i j)
  simpa only [eval_mul, eval_add, eval_X, eval_C, eval_pow] using h

/-- **The values at a critical point (Section 3.3).** If `G'(x₀) = 0`, then `j G(x₀) = (j - i) c₁ x₀^i` and `x₀^2 G''(x₀) = i (i - j) c₁ x₀^i`. -/
theorem twoTerm_critical {c₁ c₂ : K} {i j : ℕ} {x₀ : K}
    (hd : eval x₀ (derivative (twoTerm c₁ c₂ i j)) = 0) :
    (j : K) * eval x₀ (twoTerm c₁ c₂ i j) = ((j : K) - i) * c₁ * x₀ ^ i ∧
      x₀ ^ 2 * eval x₀ (derivative (derivative (twoTerm c₁ c₂ i j))) =
        (i : K) * (i - j) * c₁ * x₀ ^ i := by
  have h1 := mul_eval_derivative_twoTerm c₁ c₂ i j x₀
  rw [hd, mul_zero] at h1
  have h2 := congrArg (eval x₀) (X_sq_mul_derivative_derivative_twoTerm c₁ c₂ i j)
  simp only [eval_mul, eval_add, eval_X, eval_C, eval_pow] at h2
  constructor
  · simp only [twoTerm, eval_add, eval_mul, eval_C, eval_pow, eval_X]
    linear_combination -h1
  · linear_combination h2 - ((j : K) - 1) * h1

/-- **Order 2 at a critical point (Section 3.3).** If `c₁ ≠ 0`, `i ≠ 0` and `i ≠ j` in `K` (that is, `p ∤ i` and `p ∤ j - i` in characteristic `p`), then at every critical point `x₀ ≠ 0` of `G`, `G(x₀) ≠ 0` and `G''(x₀) ≠ 0`. -/
theorem twoTerm_order_two {c₁ c₂ : K} (hc₁ : c₁ ≠ 0) {i j : ℕ} (hi : (i : K) ≠ 0)
    (hij : (i : K) ≠ j) {x₀ : K} (hx : x₀ ≠ 0)
    (hd : eval x₀ (derivative (twoTerm c₁ c₂ i j)) = 0) :
    eval x₀ (twoTerm c₁ c₂ i j) ≠ 0 ∧ eval x₀ (derivative (derivative (twoTerm c₁ c₂ i j))) ≠ 0 := by
  obtain ⟨h1, h2⟩ := twoTerm_critical hd
  have hxi : x₀ ^ i ≠ 0 := pow_ne_zero _ hx
  constructor
  · intro hG
    rw [hG, mul_zero] at h1
    exact (mul_ne_zero (mul_ne_zero (sub_ne_zero.2 (Ne.symm hij)) hc₁) hxi) h1.symm
  · intro hG
    rw [hG, mul_zero] at h2
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero hi (sub_ne_zero.2 hij)) hc₁) hxi) h2.symm

/-- **The two-term criterion (Section 3.3, with the referee fix).** Over an algebraically closed field of characteristic `p`, let `G = c₁ x^i + c₂ x^j` with `c₁ c₂ ≠ 0` and `i < j`, and assume that `p` does not divide both `i` and `j` (that case is a hidden `p`-th power, removed by Theorem 12.30.33). Then `G` has a critical point `x₀ ≠ 0` with `G(x₀) ≠ 0` if and only if `p` divides none of `i`, `j`, `j - i`. -/
theorem twoTerm_degenerate_iff (p : ℕ) [CharP K p] [IsAlgClosed K] {c₁ c₂ : K} (hc₁ : c₁ ≠ 0)
    (hc₂ : c₂ ≠ 0) {i j : ℕ} (hij : i < j) (hpij : ¬ (p ∣ i ∧ p ∣ j)) :
    (∃ x₀ : K, x₀ ≠ 0 ∧ eval x₀ (derivative (twoTerm c₁ c₂ i j)) = 0 ∧
        eval x₀ (twoTerm c₁ c₂ i j) ≠ 0) ↔
      ¬ p ∣ i ∧ ¬ p ∣ j ∧ ¬ p ∣ (j - i) := by
  rw [← CharP.cast_eq_zero_iff K p i, ← CharP.cast_eq_zero_iff K p j] at hpij ⊢
  rw [← CharP.cast_eq_zero_iff K p (j - i), Nat.cast_sub hij.le, sub_eq_zero]
  constructor
  · rintro ⟨x₀, hx, hd, hG⟩
    have hE := mul_eval_derivative_twoTerm c₁ c₂ i j x₀
    rw [hd, mul_zero] at hE
    obtain ⟨h1, -⟩ := twoTerm_critical hd
    have hxi : x₀ ^ i ≠ 0 := pow_ne_zero _ hx
    have hxj : x₀ ^ j ≠ 0 := pow_ne_zero _ hx
    refine ⟨fun hi => ?_, fun hj => ?_, fun hji => ?_⟩
    · rw [hi, zero_mul, zero_mul, zero_add] at hE
      have hj : (j : K) = 0 := by
        rcases mul_eq_zero.1 hE.symm with h | h
        · exact (mul_eq_zero.1 h).resolve_right hc₂
        · exact absurd h hxj
      exact hpij ⟨hi, hj⟩
    · rw [hj, zero_mul, zero_mul, add_zero] at hE
      have hi : (i : K) = 0 := by
        rcases mul_eq_zero.1 hE.symm with h | h
        · exact (mul_eq_zero.1 h).resolve_right hc₁
        · exact absurd h hxi
      exact hpij ⟨hi, hj⟩
    · rw [hji, sub_self, zero_mul, zero_mul] at h1
      have hi : (i : K) = 0 := (mul_eq_zero.1 h1).resolve_right hG
      exact hpij ⟨hi, hji ▸ hi⟩
  · rintro ⟨hi, hj, hji⟩
    have hpos : 0 < j - i := Nat.sub_pos_of_lt hij
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (-((i : K) * c₁) / ((j : K) * c₂)) hpos
    have hne : -((i : K) * c₁) / ((j : K) * c₂) ≠ 0 :=
      div_ne_zero (neg_ne_zero.2 (mul_ne_zero hi hc₁)) (mul_ne_zero hj hc₂)
    have hz0 : z ≠ 0 := by
      rintro rfl
      rw [zero_pow hpos.ne'] at hz
      exact hne hz.symm
    have hw : (j : K) * c₂ * z ^ (j - i) = -((i : K) * c₁) := by
      rw [hz]
      field_simp
    have hzj : z ^ j = z ^ i * z ^ (j - i) := by
      rw [← pow_add, Nat.add_sub_cancel' hij.le]
    have hE : z * eval z (derivative (twoTerm c₁ c₂ i j)) = 0 := by
      rw [mul_eval_derivative_twoTerm, hzj]
      linear_combination z ^ i * hw
    have hd : eval z (derivative (twoTerm c₁ c₂ i j)) = 0 :=
      (mul_eq_zero.1 hE).resolve_left hz0
    exact ⟨z, hz0, hd, (twoTerm_order_two hc₁ hi (fun h => hji h.symm) hz0 hd).1⟩

end TwoTerm

end Singularity.T8KernelOneDegenerateFace
