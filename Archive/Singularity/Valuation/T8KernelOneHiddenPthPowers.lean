/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.Ring

/-!
# Hidden `p`-th powers: the identities of handbook Section 12.30

This file is a part of the Lean work on Target T8 of milestone S16 (issue #686). It proves the exact algebraic identities behind Section 12.30 of the handbook (hidden `p`-th powers and a second re-embedding), which is Sections 4 and 5 of the research note on `LRE_p` with several hidden coordinates.

The test polynomial (12.30.1) is
`F = (w^2 - y^3)^p + y^(2p-3) w^2 z^p + x y^(3p)`
in the coordinates `x, y, w, z` of `A^4`, with the hidden coordinates `q = w^2 - y^3` and `q' = q + y^2 z`. In characteristic `p` the Frobenius map is additive, `(a + b)^p = a^p + b^p`, and this rewrites `F` in several ways. Over `ℚ` the same rewritings fail (Lemma 12.30.2, part 4), so every identity here that rewrites `F` uses `CharP R p`.

The identities are stated in an arbitrary commutative ring `R` of characteristic `p`, with `p` a general prime, and the elements `x, y, w, z` of `R`. The case `R = MvPolynomial (Fin 4) K` with `x, y, w, z = X 0, X 1, X 2, X 3` is `mvTestF_eq`. The β-chart identity is also stated as the image of `F` under the algebra map of the chart (`betaChart_testF`).

## Main definitions and results

* `testF`: the polynomial `F` of (12.30.1), as a function of `x, y, w, z`.
* `testF_eq_four_terms`: in characteristic `p`, `F = w^(2p) - y^(3p) + y^(2p-3) w^2 z^p + x y^(3p)`, the four terms `A, B, C, B_x` of Section 12.30.
* `testF_eq_P₂`: Lemma 12.30.2, part 1. `F = q'^p + y^(2p-3) z^p q + x y^(3p) = P₂(x, q, q')`.
* `testF_eq_P'`: Lemma 12.30.2, part 2. `F = q'^p + y^(2p-3) z^p q' - y^(2p-1) z^(p+1) + x y^(3p) = P'(x, q')`.
* `PT_sub_P₁`: Lemma 12.30.2, part 3. `P_T(x, s, s + y^2 z) - P₁(x, s) = y^(2p-3) z^p (s - q)`.
* `hiddenFace_eq_pow`: Example 12.30.5, part 2. On `w^2 = y^3` the face `s^p + y^(2p-3) w^2 z^p` is the `p`-th power `(s + y^2 z)^p`: the hidden `p`-th power.
* `betaChart_q`, `testF_betaChart`: Lemma 12.30.3, parts 1 and 2. In the chart `y = u^2 b₀`, `w = u^3 b₀^2`, `z = t u^2 b₀`, `q = y^3 β`, `q' = y^3 (β + t)` and `F = u^(6p) b₀^(3p) h_r` with `h_r = r^p + r t^p - t^(p+1) + x`, `r = β + t`. In `β`, `h_r = β^p + (1 + β) t^p + x`.
* `artinSchreier_comp`: the substitution `β = r - c` of (12.30.3), used in Theorem 12.30.33 and Lemma 12.30.36. In `R[X]`, `(X^p + a₁ X + a₀) ∘ (X - c) = X^p + a₁ X + (a₀ - c^p - a₁ c)`.
* `artinSchreier_add`: the map `c ↦ c^p + a₁ c` is additive (the rounds of Theorem 12.30.33, part 1).
* `sum_monomial_pow_char`: `(∑ C_γ χ^γ)^p = ∑ C_γ^p χ^(pγ)`, the form of `c^p` in step 2 of the proof of Lemma 12.30.36.
* `testCleaning`: Example 12.30.34. The substitution `β = r - t` turns `β^p + t^p β + t^p + x` into `r^p + t^p r + (x - t^(p+1))`.
* `cycle_smul`: Lemma 12.30.37. Along a chain `p γ_(j+1) = α_j + γ_j`, `p^l γ_l = γ_0 + ∑_(j<l) p^j α_j`.

## References

* The handbook, Section 12.30 (hidden `p`-th powers and a second re-embedding), (12.30.1), (12.30.3), Lemmas 12.30.2, 12.30.3, Example 12.30.5, Theorem 12.30.33, Example 12.30.34, Lemmas 12.30.36 and 12.30.37.
* The research note on `LRE_p` with several hidden coordinates, Lemma 4.2, Lemma 4.5, Section 4.2 (the first stage), and Section 5.
-/

namespace Singularity.T8KernelOneHiddenPthPowers

section TestPolynomial

variable {R : Type*} [CommRing R]

/-- The test polynomial `F = (w^2 - y^3)^p + y^(2p-3) w^2 z^p + x y^(3p)` of (12.30.1) in the handbook, as a function of the coordinates `x, y, w, z`. -/
def testF (p : ℕ) (x y w z : R) : R :=
  (w ^ 2 - y ^ 3) ^ p + y ^ (2 * p - 3) * w ^ 2 * z ^ p + x * y ^ (3 * p)

/-- A prime is `k + 2` for some `k`, so that `2p - 3 = 2k + 1` and `2p - 1 = 2k + 3`. -/
private theorem exists_eq_add_two {p : ℕ} (hp : p.Prime) : ∃ k, p = k + 2 :=
  ⟨p - 2, by have := hp.two_le; omega⟩

variable (p : ℕ) [hp : Fact p.Prime] [CharP R p]

/-- **The four terms of `F` (Section 12.30, after (12.30.1)).** In characteristic `p`, `(w^2 - y^3)^p = w^(2p) - y^(3p)`, so `F = A + B + C + B_x` with `A = w^(2p)`, `B = -y^(3p)`, `C = y^(2p-3) w^2 z^p` and `B_x = x y^(3p)`. -/
theorem testF_eq_four_terms (x y w z : R) :
    testF p x y w z =
      w ^ (2 * p) - y ^ (3 * p) + y ^ (2 * p - 3) * w ^ 2 * z ^ p + x * y ^ (3 * p) := by
  rw [testF, sub_pow_char, ← pow_mul, ← pow_mul]

/-- **Lemma 12.30.2, part 1 (Lemma 4.2 of the note).** In characteristic `p`, with `q = w^2 - y^3` and `q' = q + y^2 z`,
`F = q'^p + y^(2p-3) z^p q + x y^(3p)`. So `F = P₂(x, q, q')` with `P₂ = s₂^p + y^(2p-3) z^p s₁ + x y^(3p)`. -/
theorem testF_eq_P₂ (x y w z : R) :
    testF p x y w z =
      (w ^ 2 - y ^ 3 + y ^ 2 * z) ^ p + y ^ (2 * p - 3) * z ^ p * (w ^ 2 - y ^ 3) +
        x * y ^ (3 * p) := by
  obtain ⟨k, rfl⟩ := exists_eq_add_two hp.out
  rw [testF, add_pow_char, show 2 * (k + 2) - 3 = 2 * k + 1 by omega]
  ring

/-- **Lemma 12.30.2, part 2 (Lemma 4.2 of the note).** In characteristic `p`, with `q' = w^2 - y^3 + y^2 z`,
`F = q'^p + y^(2p-3) z^p q' - y^(2p-1) z^(p+1) + x y^(3p) = P'(x, q')`. -/
theorem testF_eq_P' (x y w z : R) :
    testF p x y w z =
      (w ^ 2 - y ^ 3 + y ^ 2 * z) ^ p + y ^ (2 * p - 3) * z ^ p * (w ^ 2 - y ^ 3 + y ^ 2 * z) -
        y ^ (2 * p - 1) * z ^ (p + 1) + x * y ^ (3 * p) := by
  rw [testF_eq_P₂]
  obtain ⟨k, rfl⟩ := exists_eq_add_two hp.out
  rw [show 2 * (k + 2) - 3 = 2 * k + 1 by omega, show 2 * (k + 2) - 1 = 2 * k + 3 by omega]
  ring

/-- **Lemma 12.30.2, part 3 (the iterated form).** In characteristic `p`, with `P₁(x, s) = s^p + y^(2p-3) w^2 z^p + x y^(3p)` and `P_T(x, s, s') = s'^p + y^(2p-3) z^p s + x y^(3p)`,
`P_T(x, s, s + y^2 z) - P₁(x, s) = y^(2p-3) z^p (s - q)`. So `P_T(x, s, s + y^2 z) = P₁(x, s)` on `s = q`. -/
theorem PT_sub_P₁ (x y w z s : R) :
    ((s + y ^ 2 * z) ^ p + y ^ (2 * p - 3) * z ^ p * s + x * y ^ (3 * p)) -
        (s ^ p + y ^ (2 * p - 3) * w ^ 2 * z ^ p + x * y ^ (3 * p)) =
      y ^ (2 * p - 3) * z ^ p * (s - (w ^ 2 - y ^ 3)) := by
  obtain ⟨k, rfl⟩ := exists_eq_add_two hp.out
  rw [add_pow_char, show 2 * (k + 2) - 3 = 2 * k + 1 by omega]
  ring

/-- **Example 12.30.5, part 2 (the hidden `p`-th power).** In characteristic `p`, on `w^2 = y^3` the face `s^p + y^(2p-3) w^2 z^p` of `P₁` is the `p`-th power `(s + y^2 z)^p`. -/
theorem hiddenFace_eq_pow {y w z : R} (h : w ^ 2 = y ^ 3) (s : R) :
    s ^ p + y ^ (2 * p - 3) * w ^ 2 * z ^ p = (s + y ^ 2 * z) ^ p := by
  obtain ⟨k, rfl⟩ := exists_eq_add_two hp.out
  rw [add_pow_char, h, show 2 * (k + 2) - 3 = 2 * k + 1 by omega]
  ring

end TestPolynomial

section BetaChart

variable {R : Type*} [CommRing R]

/-- **Lemma 12.30.3, part 1 (the β-chart, Lemma 4.5 of the note).** In the coordinates `y = u^2 b₀`, `w = u^3 b₀^2`, `z = t u^2 b₀`, with `β = b₀ - 1`, `q = y^3 β` and `q' = q + y^2 z = y^3 (β + t)`. This holds in any characteristic. -/
theorem betaChart_q (u t b₀ : R) :
    (u ^ 3 * b₀ ^ 2) ^ 2 - (u ^ 2 * b₀) ^ 3 = (u ^ 2 * b₀) ^ 3 * (b₀ - 1) ∧
      (u ^ 3 * b₀ ^ 2) ^ 2 - (u ^ 2 * b₀) ^ 3 + (u ^ 2 * b₀) ^ 2 * (t * u ^ 2 * b₀) =
        (u ^ 2 * b₀) ^ 3 * (b₀ - 1 + t) :=
  ⟨by ring, by ring⟩

variable (p : ℕ) [hp : Fact p.Prime] [CharP R p]

/-- **Lemma 12.30.3, part 2 (the β-chart, Lemma 4.5 of the note).** In characteristic `p`, in the coordinates `y = u^2 b₀`, `w = u^3 b₀^2`, `z = t u^2 b₀`, with `r = β + t` and `β = b₀ - 1`,
`F = u^(6p) b₀^(3p) h_r` with `h_r = r^p + r t^p - t^(p+1) + x`, and in `β`, `h_r = β^p + (1 + β) t^p + x`. -/
theorem testF_betaChart (x u t b₀ : R) :
    testF p x (u ^ 2 * b₀) (u ^ 3 * b₀ ^ 2) (t * u ^ 2 * b₀) =
        u ^ (6 * p) * b₀ ^ (3 * p) *
          ((b₀ - 1 + t) ^ p + (b₀ - 1 + t) * t ^ p - t ^ (p + 1) + x) ∧
      (b₀ - 1 + t) ^ p + (b₀ - 1 + t) * t ^ p - t ^ (p + 1) + x =
        (b₀ - 1) ^ p + (1 + (b₀ - 1)) * t ^ p + x := by
  constructor
  · have hq : (u ^ 3 * b₀ ^ 2) ^ 2 - (u ^ 2 * b₀) ^ 3 + (u ^ 2 * b₀) ^ 2 * (t * u ^ 2 * b₀) =
        (u ^ 2 * b₀) ^ 3 * (b₀ - 1 + t) := by ring
    rw [testF_eq_P', hq, mul_pow ((u ^ 2 * b₀) ^ 3) (b₀ - 1 + t) p]
    obtain ⟨k, rfl⟩ := exists_eq_add_two hp.out
    rw [show 2 * (k + 2) - 3 = 2 * k + 1 by omega, show 2 * (k + 2) - 1 = 2 * k + 3 by omega]
    ring
  · rw [add_pow_char]
    ring

end BetaChart

section ArtinSchreier

open Polynomial

variable {R : Type*} [CommRing R] (p : ℕ) [hp : Fact p.Prime] [CharP R p]

/-- **The substitution `β = r - c` ((12.30.3), Theorem 12.30.33 and Lemma 12.30.36).** In characteristic `p`, for `h = β^p + a₁ β + a₀` with coefficients in `R`, the substitution `β = r - c` gives `h = r^p + a₁ r + a₀'` with `a₀' = a₀ - c^p - a₁ c`, since `(r - c)^p = r^p - c^p`. -/
theorem artinSchreier_comp (a₁ a₀ c : R) :
    (X ^ p + C a₁ * X + C a₀).comp (X - C c) = X ^ p + C a₁ * X + C (a₀ - c ^ p - a₁ * c) := by
  simp only [add_comp, mul_comp, pow_comp, X_comp, C_comp]
  rw [sub_pow_char, ← C_pow, C_sub, C_sub, C_mul]
  ring

/-- **The Artin-Schreier map is additive (Theorem 12.30.33, part 1, the rounds).** In characteristic `p`, `c ↦ c^p + a₁ c` is additive, so several cleaning steps can be done at once with the sum of their substitutions. -/
theorem artinSchreier_add (a₁ c₁ c₂ : R) :
    (c₁ + c₂) ^ p + a₁ * (c₁ + c₂) = (c₁ ^ p + a₁ * c₁) + (c₂ ^ p + a₁ * c₂) := by
  rw [add_pow_char]
  ring

/-- **Example 12.30.34 (the test).** For `h = β^p + t^p β + t^p + x`, the cleaning step `β = r - t` gives `h = r^p + t^p r + (x - t^(p+1))`: the term `t^p` of `a₀`, whose exponent is in `p M_P`, is gone. This is the substitution `c = t` of Theorem 12.30.28. -/
theorem testCleaning (x t : R) :
    (X ^ p + C (t ^ p) * X + C (t ^ p + x)).comp (X - C t) =
      X ^ p + C (t ^ p) * X + C (x - t ^ (p + 1)) := by
  rw [artinSchreier_comp]
  congr 2
  ring

/-- **The `p`-th power of a sum of terms (Lemma 12.30.36, step 2).** In characteristic `p`, `(∑_γ C_γ χ^γ)^p = ∑_γ C_γ^p χ^(pγ)`. So the exponents of `c^p` are the `p γ` with `γ` in the support of `c`, with coefficients `C_γ^p`. -/
theorem sum_monomial_pow_char {σ ι : Type*} (s : Finset ι) (n : ι → σ →₀ ℕ) (C : ι → R) :
    (∑ i ∈ s, MvPolynomial.monomial (n i) (C i)) ^ p =
      ∑ i ∈ s, MvPolynomial.monomial (p • n i) (C i ^ p) := by
  rw [sum_pow_char]
  simp only [MvPolynomial.monomial_pow]

end ArtinSchreier

section Cycles

/-- **Lemma 12.30.37 (cycles).** Let `γ_0, γ_1, …` and `α_0, α_1, …` be elements of an additive group (the lattice `M_P`) with `p γ_(j+1) = α_j + γ_j` for `j < l`. Then `p^l γ_l = γ_0 + ∑_(j<l) p^j α_j`. So if the chain closes, `γ_l = γ_0`, then `(p^l - 1) γ_0 = ∑_(j<l) p^j α_j`. This holds for every natural number `p`. -/
theorem cycle_smul {M : Type*} [AddCommMonoid M] (p : ℕ) (γ α : ℕ → M) (l : ℕ)
    (h : ∀ j < l, p • γ (j + 1) = α j + γ j) :
    p ^ l • γ l = γ 0 + ∑ j ∈ Finset.range l, p ^ j • α j := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [pow_succ, mul_smul, h l (Nat.lt_succ_self l), smul_add,
      ih fun j hj => h j (Nat.lt_succ_of_lt hj), Finset.sum_range_succ]
    abel

end Cycles

section MvPolynomial

open MvPolynomial

variable {K : Type*} [Field K] (p : ℕ) [hp : Fact p.Prime] [CharP K p]

/-- **Lemma 12.30.2, parts 1 and 2, in `K[x, y, w, z]`.** With `x, y, w, z = X 0, X 1, X 2, X 3` in `MvPolynomial (Fin 4) K`, `q = w^2 - y^3` and `q' = q + y^2 z`, in characteristic `p`:
`F = q'^p + y^(2p-3) z^p q + x y^(3p)` and `F = q'^p + y^(2p-3) z^p q' - y^(2p-1) z^(p+1) + x y^(3p)`. -/
theorem mvTestF_eq :
    let x : MvPolynomial (Fin 4) K := X 0
    let y : MvPolynomial (Fin 4) K := X 1
    let w : MvPolynomial (Fin 4) K := X 2
    let z : MvPolynomial (Fin 4) K := X 3
    testF p x y w z =
        (w ^ 2 - y ^ 3 + y ^ 2 * z) ^ p + y ^ (2 * p - 3) * z ^ p * (w ^ 2 - y ^ 3) +
          x * y ^ (3 * p) ∧
      testF p x y w z =
        (w ^ 2 - y ^ 3 + y ^ 2 * z) ^ p + y ^ (2 * p - 3) * z ^ p * (w ^ 2 - y ^ 3 + y ^ 2 * z) -
          y ^ (2 * p - 1) * z ^ (p + 1) + x * y ^ (3 * p) :=
  ⟨testF_eq_P₂ p _ _ _ _, testF_eq_P' p _ _ _ _⟩

/-- The β-chart of Lemma 12.30.3 as an algebra map of `K[x, u, t, b₀]` (the variables `X 0, X 1, X 2, X 3`) into itself: `x ↦ x`, `y ↦ u^2 b₀`, `w ↦ u^3 b₀^2`, `z ↦ t u^2 b₀`. -/
noncomputable def betaChart : MvPolynomial (Fin 4) K →ₐ[K] MvPolynomial (Fin 4) K :=
  aeval ![X 0, X 1 ^ 2 * X 3, X 1 ^ 3 * X 3 ^ 2, X 2 * X 1 ^ 2 * X 3]

/-- **Lemma 12.30.3, part 2, in `K[x, u, t, b₀]`.** The β-chart maps `F(x, y, w, z)` to `u^(6p) b₀^(3p) h_r` with `h_r = r^p + r t^p - t^(p+1) + x` and `r = b₀ - 1 + t`. -/
theorem betaChart_testF :
    betaChart (K := K) (testF p (X 0) (X 1) (X 2) (X 3)) =
      X 1 ^ (6 * p) * X 3 ^ (3 * p) *
        ((X 3 - 1 + X 2) ^ p + (X 3 - 1 + X 2) * X 2 ^ p - X 2 ^ (p + 1) + X 0) := by
  have h := (testF_betaChart p (X 0 : MvPolynomial (Fin 4) K) (X 1) (X 2) (X 3)).1
  rw [← h]
  simp [betaChart, testF]

end MvPolynomial

end Singularity.T8KernelOneHiddenPthPowers
