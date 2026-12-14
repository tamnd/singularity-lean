/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.CharP.Reduced
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Prime.Int
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum.Prime
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Cleaned faces of rank 1: the algebra of handbook Section 12.41

This file is a part of the Lean work on Target T8 of milestone S16 (issue #686). It proves the elementary and checkable algebra of handbook Section 12.41 (cleaned faces of rank 1 and the recursion of Theorem D).

**The pieces of a polynomial.** For a polynomial `G` in one variable and `p ≠ 0` we write `G = ∑_{i < p} X^i G_i(X^p)` (`sum_X_pow_mul_expand_piece`). The polynomial `G_i` is `piece p i G`, with coefficients `(G_i)_n = G_{n p + i}` (`coeff_piece`). So `G_0 = 0` means that no exponent of `G` is divisible by `p`.

**The order bound (Lemma 12.41.1).** Let `R` be a commutative ring of prime characteristic `p`, and put `c = G(x₀)`. The order `e` of `G - c` at `x₀` is the root multiplicity of `x₀` in `G - c`; it is the least `j ≥ 1` with a nonzero Hasse derivative `G^[j](x₀)`. Since `(X - x₀)^p = X^p - x₀^p` in characteristic `p`, the piece map turns divisibility by `(X - x₀)^p` into vanishing at `x₀^p`. So `(X - x₀)^p` divides `G - c` if and only if `G_i(x₀^p) = 0` for `1 ≤ i ≤ p - 1` (`X_sub_C_pow_dvd_iff`), and then `G_0(x₀^p) = c` (`eval_piece_of_dvd`). This is part 1 of the lemma (`le_rootMultiplicity_iff_eval_piece`). If `G'(x₀) = 0` then `e ≥ 2` (`two_le_rootMultiplicity`). If moreover `G_0 = 0` and `c ≠ 0`, then `e ≤ p - 1` (`rootMultiplicity_lt`, `rootMultiplicity_mem_Icc`). This is part 2.

**Corollary 12.41.3.** If `G_0 = 0` and `G(x₀) ≠ 0`, then `G_i(x₀^p) ≠ 0` for some `1 ≤ i ≤ p - 1` (`exists_eval_piece_ne_zero`, part 2). If the order is at least `p` at a point with `G(x₀) ≠ 0`, then some exponent of `G` divisible by `p` has a nonzero coefficient, so the face is not cleaned (`exists_coeff_ne_zero_of_le_rootMultiplicity`, part 3).

**The lattice step of Lemma 12.41.2.** If `m` is not in `p M`, then `p n_C + j m ∈ p M` if and only if `p ∣ j` (`exists_smul_eq_iff_dvd`). This is the first paragraph of the proof: the terms of `G_0(X^p)` are exactly the terms of `G` that give exponents of `B` in `p M_P`.

**Proposition 12.41.4.** For `f = A₂^p + G(A₁)` in characteristic `p`, `∂_{A₂} f = 0` and `∂_{A₁} f = G'(A₁)` (`pderiv_zero_fPoly`, `pderiv_one_fPoly`). So the singular zeros of `f` are the points with `G'(x) = 0` and `y^p = -G(x)` (`fPoly_singular_iff`). A `p`-th root is unique on a reduced ring (`eq_of_pow_char_eq`), so two singular zeros with the same critical value have the same second coordinate. At a singular zero, `f(x₀ + a, y₀ + m) = m^p + (G(x₀ + a) - G(x₀))` (`faceF_add_of_singular`). The derivative `e κ a^(e-1)` of `κ a^e` has no zero on the torus when `0 < e < p` (`eval_derivative_C_mul_X_pow_ne_zero`).

**The gap (Lemma 12.41.7, the arithmetic).** If `∑_{φ_j > 0} v_j ≤ 1`, `v_j ≥ 0` and `φ_j ≤ φ_max` with `φ_max ≥ 0`, then `∑ φ_j v_j - v_h ≤ φ_max - v_h` (`gap_le`, part 2), and with `v_h ≥ 1`, `max(0, φ(E)) ≤ max(0, φ_max - 1)` (`max_zero_le_of_gap_le`, the step of part 3).

**Example 12.41.8.** For `H₀ = m^p + a^2 + u^p a + u^(2p) a`, in characteristic `p` with `4 d = 1`, `H₀ = (m - u^2 (1 + u)^2 d)^p + (a + 2 d u^p (1 + u^p))^2` (`H0_eq`, part 1). The face at the weight `(1, p, 2)` is `m^p + a^2 + u^p a = (m - d u^2)^p + (a + 2 d u^p)^2` (`face8_eq`, part 4). Its partial derivatives in `u` and `m` are 0, and in `a` it is `2 a + u^p` (`pderiv_zero_face8Poly`, `pderiv_one_face8Poly`, `pderiv_two_face8Poly`). Over a field of characteristic `p ≠ 2` its singular zeros are the points with `2 a = -u^p` and `4 m = u^2` (`face8_singular_iff`), the orbit of `(1, -1/2, 1/4)` under `λ ↦ (λ, λ^p, λ^2)` (`face8_orbit`).

**Example 12.41.9.** For `H = m^7 + a^7 + 5 a^8 + 5 u^7 a^2` in characteristic 7, the face at `(1, 1, 1)` is `(m + a)^7` (`face9_eq`, part 1), and `m = m' - a` gives `H = m'^7 - 2 a^2 (a^6 + u^7)` (`H9_sub`, part 2). For `H' = m'^7 - 2 a^2 (a^6 + u^7)`, `∂_u H' = ∂_{m'} H' = 0` and `∂_a H' = -2 a (a^6 + 2 u^7)` (part 3, `pderiv_zero_H9Poly`, `pderiv_one_H9Poly`, `pderiv_two_H9Poly`). If `a^7 = -2 a u^7` then `H' = m'^7 + 2 a^2 u^7` (`H9'_eq_of`), the curve `u = s^6`, `a = c s^7`, `m' = c' s^8` lies in the singular locus (`H9'_param`), and so does the `u`-axis (`H9Poly_singular_u_axis`).

**Exercises 2 and 3.** For `G = X + X^2 + ... + X^(p-1)` over a domain of characteristic `p`, `G_0 = 0`, `G(1) = -1` and `G - G(1) = (X - 1)^(p-1)` (`sharpG_sub_eval_one`), so the bound `p - 1` of Lemma 12.41.1 is attained (`rootMultiplicity_sharpG`). For `G = X + X^(p+1)`, `G' = (X + 1)^p`, and for `p ≠ 2` every critical point is a zero of `G` (`ex3_eval_eq_zero_of_critical`).

## What is not here

The geometric statements of the section are not formalized: the identification of the order of the face `r^p + B` with `e` (Corollary 12.41.3, part 1, which uses Lemma 12.37.12), the weight argument of Lemma 12.41.2, Proposition 12.41.4 as a statement about Setting D, Theorem 12.41.5, the valuation statements of Lemma 12.41.7, and the open items of Problem 12.41.11. Nothing here says that the recursion of Theorem D terminates.

## References

* The handbook, Section 12.41 (Lemmas 12.41.1, 12.41.2, 12.41.7, Corollary 12.41.3, Proposition 12.41.4, Examples 12.41.8, 12.41.9 and the exercises), with Sections 12.30 and 12.37.
-/

namespace Singularity.T8CleanedFaces

open Polynomial

section Pieces

variable {R : Type*} [CommRing R] (p : ℕ)

/-- The `i`-th piece `G_i` of `G = ∑_{i < p} X^i G_i(X^p)`. Its coefficients are `(G_i)_n = G_{n p + i}` (`coeff_piece`). It is defined as `divX (contract p (X^(p-i) G))`. -/
noncomputable def piece (i : ℕ) (G : R[X]) : R[X] :=
  divX (contract p (X ^ (p - i) * G))

/-- The coefficients of the piece: `(G_i)_n = G_{n p + i}` for `i < p`. -/
theorem coeff_piece (hp : p ≠ 0) {i : ℕ} (hi : i < p) (G : R[X]) (n : ℕ) :
    (piece p i G).coeff n = G.coeff (n * p + i) := by
  have h1 : p - i ≤ (n + 1) * p := by
    rw [add_mul, one_mul]; generalize n * p = q; omega
  have h2 : (n + 1) * p - (p - i) = n * p + i := by
    rw [add_mul, one_mul]; generalize n * p = q; omega
  rw [piece, coeff_divX, coeff_contract hp, coeff_X_pow_mul', ite_eq_left h1, h2]

/-- The piece map is additive. -/
theorem piece_sub (hp : p ≠ 0) {i : ℕ} (hi : i < p) (F G : R[X]) :
    piece p i (F - G) = piece p i F - piece p i G := by
  ext n
  simp only [coeff_piece p hp hi, coeff_sub]

/-- The piece `G_0` of a constant `c` is `c`. -/
theorem piece_zero_C (hp : p ≠ 0) (c : R) : piece p 0 (C c) = C c := by
  ext n
  rw [coeff_piece p hp (Nat.pos_of_ne_zero hp), add_zero, coeff_C, coeff_C]
  rcases n with _ | n
  · simp
  · have : (n + 1) * p ≠ 0 := Nat.mul_ne_zero (Nat.succ_ne_zero n) hp
    simp [this]

/-- The piece `G_i` of a constant is 0 for `0 < i < p`. -/
theorem piece_C_of_pos (hp : p ≠ 0) {i : ℕ} (hi0 : 0 < i) (hi : i < p) (c : R) :
    piece p i (C c) = 0 := by
  ext n
  rw [coeff_piece p hp hi, coeff_C, coeff_zero, ite_eq_right (by omega)]

/-- If no exponent of `G` is divisible by `p`, then `G_0 = 0`. -/
theorem piece_zero_eq_zero (hp : p ≠ 0) {G : R[X]} (hG0 : ∀ n, p ∣ n → G.coeff n = 0) :
    piece p 0 G = 0 := by
  ext n
  rw [coeff_piece p hp (Nat.pos_of_ne_zero hp), add_zero, coeff_zero]
  exact hG0 _ (Dvd.intro_left n rfl)

/-- **The piece map and `expand`.** For `i < p`, `(H(X^p) Q)_i = H Q_i`. -/
theorem piece_expand_mul (hp : p ≠ 0) {i : ℕ} (hi : i < p) (H Q : R[X]) :
    piece p i (expand R p H * Q) = H * piece p i Q := by
  set A := contract p (X ^ (p - i) * Q) with hA
  have hA0 : A.coeff 0 = 0 := by
    rw [hA, coeff_contract hp, zero_mul, coeff_X_pow_mul', ite_eq_right (by omega)]
  have hXA : A = X * divX A := by
    have := X_mul_divX_add A
    rw [hA0, C_0, add_zero] at this
    exact this.symm
  have key : contract p (X ^ (p - i) * (expand R p H * Q)) = X * (divX A * H) := by
    rw [show X ^ (p - i) * (expand R p H * Q) = X ^ (p - i) * Q * expand R p H by ring,
      contract_mul_expand hp, ← hA]
    conv_lhs => rw [hXA]
    ring
  rw [piece, key, mul_comm H]
  ext n
  rw [coeff_divX, coeff_X_mul]
  rfl

/-- **The decomposition `G = ∑_{i < p} X^i G_i(X^p)`.** -/
theorem sum_X_pow_mul_expand_piece (hp : p ≠ 0) (G : R[X]) :
    ∑ i ∈ Finset.range p, X ^ i * expand R p (piece p i G) = G := by
  have hp0 : 0 < p := Nat.pos_of_ne_zero hp
  ext m
  rw [finsetSum_coeff, Finset.sum_eq_single (m % p)]
  · have hle : m % p ≤ m := Nat.mod_le m p
    have hsub : m - m % p = p * (m / p) := by
      have := Nat.mod_add_div m p; omega
    rw [coeff_X_pow_mul', ite_eq_left hle, coeff_expand hp0, ite_eq_left ⟨m / p, hsub⟩, hsub,
      Nat.mul_div_cancel_left _ hp0, coeff_piece p hp (Nat.mod_lt m hp0)]
    congr 1
    have := Nat.mod_add_div m p
    rw [mul_comm]; omega
  · intro i hi hne
    rw [Finset.mem_range] at hi
    rw [coeff_X_pow_mul', coeff_expand hp0]
    by_cases hle : i ≤ m
    · rw [ite_eq_left hle, ite_eq_right]
      intro hd
      apply hne
      have hmod : i ≡ m [MOD p] := (Nat.modEq_iff_dvd' hle).mpr hd
      rw [Nat.ModEq, Nat.mod_eq_of_lt hi] at hmod
      exact hmod
    · rw [ite_eq_right hle]
  · intro h
    exact absurd (Finset.mem_range.mpr (Nat.mod_lt m hp0)) h

/-- **The value of the decomposition:** `G(x) = ∑_{i < p} x^i G_i(x^p)`. -/
theorem eval_eq_sum_piece (hp : p ≠ 0) (G : R[X]) (x : R) :
    G.eval x = ∑ i ∈ Finset.range p, x ^ i * (piece p i G).eval (x ^ p) := by
  conv_lhs => rw [← sum_X_pow_mul_expand_piece p hp G]
  simp [eval_finsetSum, expand_eval]

end Pieces

section OrderBound

variable {R : Type*} [CommRing R] (p : ℕ) [hp : Fact p.Prime] [CharP R p]

/-- In characteristic `p`, `(X - x₀)^p = (X - x₀^p)(X^p)`, that is `X^p - x₀^p`. -/
theorem X_sub_C_pow_char (x₀ : R) : (X - C x₀) ^ p = expand R p (X - C (x₀ ^ p)) := by
  rw [sub_pow_char, map_sub, expand_X, expand_C, C_pow]

/-- **Lemma 12.41.1, part 1, the forward direction.** If `(X - x₀)^p` divides `G - G(x₀)`, then for `i < p`, `G_i(x₀^p) = G(x₀)` if `i = 0` and `G_i(x₀^p) = 0` otherwise. -/
theorem eval_piece_of_dvd {G : R[X]} {x₀ : R} (h : (X - C x₀) ^ p ∣ G - C (G.eval x₀))
    {i : ℕ} (hi : i < p) :
    (piece p i G).eval (x₀ ^ p) = if i = 0 then G.eval x₀ else 0 := by
  have hp0 : p ≠ 0 := hp.out.ne_zero
  obtain ⟨Q, hQ⟩ := h
  have h1 := congrArg (piece p i) hQ
  rw [X_sub_C_pow_char, piece_expand_mul p hp0 hi, piece_sub p hp0 hi] at h1
  have h2 := congrArg (eval (x₀ ^ p)) h1
  rw [eval_mul, eval_sub, eval_sub, eval_X, eval_C, sub_self, zero_mul] at h2
  split_ifs with h0
  · subst h0
    rw [piece_zero_C p hp0, eval_C] at h2
    exact sub_eq_zero.mp h2
  · rw [piece_C_of_pos p hp0 (Nat.pos_of_ne_zero h0) hi, eval_zero, sub_zero] at h2
    exact h2

/-- **Lemma 12.41.1, part 1, as a divisibility.** In characteristic `p`, `(X - x₀)^p` divides `G - G(x₀)` if and only if `G_i(x₀^p) = 0` for each `i` with `1 ≤ i ≤ p - 1`. -/
theorem X_sub_C_pow_dvd_iff (G : R[X]) (x₀ : R) :
    (X - C x₀) ^ p ∣ G - C (G.eval x₀) ↔
      ∀ i, 1 ≤ i → i < p → (piece p i G).eval (x₀ ^ p) = 0 := by
  have hp0 : p ≠ 0 := hp.out.ne_zero
  constructor
  · intro h i hi1 hi
    rw [eval_piece_of_dvd p h hi, ite_eq_right (by omega)]
  · intro h
    have hG := sum_X_pow_mul_expand_piece p hp0 G
    have hc := eval_eq_sum_piece p hp0 G x₀
    have key : ∀ i, X ^ i * expand R p (piece p i G - C ((piece p i G).eval (x₀ ^ p))) +
        C ((piece p i G).eval (x₀ ^ p)) * (X ^ i - C (x₀ ^ i))
        = X ^ i * expand R p (piece p i G) - C (x₀ ^ i * (piece p i G).eval (x₀ ^ p)) := by
      intro i
      rw [map_sub, expand_C, C_mul]
      ring
    have hsum : G - C (G.eval x₀) = ∑ i ∈ Finset.range p,
        (X ^ i * expand R p (piece p i G - C ((piece p i G).eval (x₀ ^ p))) +
          C ((piece p i G).eval (x₀ ^ p)) * (X ^ i - C (x₀ ^ i))) := by
      rw [Finset.sum_congr rfl (fun i _ => key i), Finset.sum_sub_distrib, ← map_sum]
      conv_rhs => rw [hG]
      rw [hc]
    rw [hsum]
    apply Finset.dvd_sum
    intro i hi
    rw [Finset.mem_range] at hi
    apply dvd_add
    · have hd : X - C (x₀ ^ p) ∣ piece p i G - C ((piece p i G).eval (x₀ ^ p)) :=
        X_sub_C_dvd_sub_C_eval
      have hd' := map_dvd (expand R p) hd
      rw [← X_sub_C_pow_char] at hd'
      exact Dvd.dvd.mul_left hd' _
    · rcases Nat.eq_zero_or_pos i with h0 | h0
      · subst h0
        simp
      · rw [h i h0 hi, C_0, zero_mul]
        exact dvd_zero _

/-- **Lemma 12.41.1, part 1.** For `G` with `G - G(x₀) ≠ 0`, the order `e` of `G - G(x₀)` at `x₀` satisfies `e ≥ p` if and only if `G_i(x₀^p) = 0` for `1 ≤ i ≤ p - 1`. -/
theorem le_rootMultiplicity_iff_eval_piece {G : R[X]} {x₀ : R} (hG : G - C (G.eval x₀) ≠ 0) :
    p ≤ rootMultiplicity x₀ (G - C (G.eval x₀)) ↔
      ∀ i, 1 ≤ i → i < p → (piece p i G).eval (x₀ ^ p) = 0 := by
  rw [le_rootMultiplicity_iff hG, X_sub_C_pow_dvd_iff]

/-- **Lemma 12.41.1, part 2, the upper bound.** If no exponent of `G` is divisible by `p` (that is, `G_0 = 0`) and `G(x₀) ≠ 0`, then `(X - x₀)^p` does not divide `G - G(x₀)`. -/
theorem not_X_sub_C_pow_dvd {G : R[X]} (hG0 : ∀ n, p ∣ n → G.coeff n = 0) {x₀ : R}
    (hx : G.eval x₀ ≠ 0) : ¬ (X - C x₀) ^ p ∣ G - C (G.eval x₀) := by
  intro h
  have h0 := eval_piece_of_dvd p h hp.out.pos
  rw [ite_eq_left rfl, piece_zero_eq_zero p hp.out.ne_zero hG0, eval_zero] at h0
  exact hx h0.symm

/-- **Lemma 12.41.1, part 2, the upper bound for the order.** If `G_0 = 0` and `G(x₀) ≠ 0`, then the order of `G - G(x₀)` at `x₀` is less than `p`. -/
theorem rootMultiplicity_lt {G : R[X]} (hG0 : ∀ n, p ∣ n → G.coeff n = 0) {x₀ : R}
    (hx : G.eval x₀ ≠ 0) : rootMultiplicity x₀ (G - C (G.eval x₀)) < p := by
  by_contra hle
  rw [not_lt] at hle
  by_cases hG : G - C (G.eval x₀) = 0
  · rw [hG, rootMultiplicity_zero] at hle
    exact absurd hle (by have := hp.out.pos; omega)
  · exact not_X_sub_C_pow_dvd p hG0 hx ((le_rootMultiplicity_iff hG).mp hle)

/-- **Lemma 12.41.1, part 1, the lower bound.** If `G` is not constant and `G'(x₀) = 0`, then the order of `G - G(x₀)` at `x₀` is at least 2. This holds in any characteristic. -/
theorem two_le_rootMultiplicity {S : Type*} [CommRing S] {G : S[X]} (hG : 0 < G.natDegree)
    {x₀ : S} (hd : (derivative G).eval x₀ = 0) :
    2 ≤ rootMultiplicity x₀ (G - C (G.eval x₀)) := by
  have hne : G - C (G.eval x₀) ≠ 0 := by
    intro h
    rw [sub_eq_zero] at h
    rw [h, natDegree_C] at hG
    exact lt_irrefl 0 hG
  exact (one_lt_rootMultiplicity_iff_isRoot hne).mpr
    ⟨by simp [IsRoot], by simpa [IsRoot] using hd⟩

/-- **Lemma 12.41.1, part 2.** Let `G` be a polynomial that is not constant, with no exponent divisible by `p`, and let `x₀` be a point with `G'(x₀) = 0` and `G(x₀) ≠ 0`. Then the order `e` of `G - G(x₀)` at `x₀` satisfies `2 ≤ e ≤ p - 1`. -/
theorem rootMultiplicity_mem_Icc {G : R[X]} (hG : 0 < G.natDegree)
    (hG0 : ∀ n, p ∣ n → G.coeff n = 0) {x₀ : R} (hd : (derivative G).eval x₀ = 0)
    (hx : G.eval x₀ ≠ 0) :
    2 ≤ rootMultiplicity x₀ (G - C (G.eval x₀)) ∧
      rootMultiplicity x₀ (G - C (G.eval x₀)) ≤ p - 1 := by
  refine ⟨two_le_rootMultiplicity hG hd, ?_⟩
  have := rootMultiplicity_lt p hG0 hx
  omega

/-- **Corollary 12.41.3, part 2.** If `G_0 = 0` and `G(x₀) ≠ 0`, then `G_i(x₀^p) ≠ 0` for some `i` with `1 ≤ i ≤ p - 1`. In the handbook's notation, not all `A_i(ζ)` with `i ≥ 1` vanish. -/
theorem exists_eval_piece_ne_zero {G : R[X]} (hG0 : ∀ n, p ∣ n → G.coeff n = 0) {x₀ : R}
    (hx : G.eval x₀ ≠ 0) :
    ∃ i, 1 ≤ i ∧ i < p ∧ (piece p i G).eval (x₀ ^ p) ≠ 0 := by
  by_contra h
  push Not at h
  exact not_X_sub_C_pow_dvd p hG0 hx ((X_sub_C_pow_dvd_iff p G x₀).mpr h)

/-- **Corollary 12.41.3, part 3, for the polynomial `G`.** If `G(x₀) ≠ 0` and the order of `G - G(x₀)` at `x₀` is at least `p`, then some exponent of `G` that is divisible by `p` has a nonzero coefficient, so `G_0 ≠ 0`. -/
theorem exists_coeff_ne_zero_of_le_rootMultiplicity {G : R[X]} {x₀ : R} (hx : G.eval x₀ ≠ 0)
    (he : p ≤ rootMultiplicity x₀ (G - C (G.eval x₀))) :
    ∃ n, p ∣ n ∧ G.coeff n ≠ 0 := by
  by_contra h
  push Not at h
  exact absurd he (not_le.mpr (rootMultiplicity_lt p h hx))

end OrderBound

section Lattice

/-- **The lattice step of Lemma 12.41.2.** Let `M` be an abelian group, `p` a prime and `m ∈ M` with `m ∉ p M` (for example `m` primitive in a lattice). Then for every `n` and every integer `j`, `p n + j m ∈ p M` if and only if `p ∣ j`. -/
theorem exists_smul_eq_iff_dvd {M : Type*} [AddCommGroup M] {p : ℕ} (hp : p.Prime) {m : M}
    (hm : ∀ y : M, (p : ℤ) • y ≠ m) (n : M) (j : ℤ) :
    (∃ y : M, (p : ℤ) • y = (p : ℤ) • n + j • m) ↔ (p : ℤ) ∣ j := by
  constructor
  · rintro ⟨y, hy⟩
    by_contra hj
    obtain ⟨u, v, huv⟩ :=
      ((Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd).mpr hj
    apply hm (u • m + v • y - v • n)
    have e1 : m = u • ((p : ℤ) • m) + v • (j • m) := by
      rw [smul_smul, smul_smul, ← add_smul, huv, one_smul]
    have e2 : j • m = (p : ℤ) • y - (p : ℤ) • n := by rw [hy]; abel
    rw [e2] at e1
    calc (p : ℤ) • (u • m + v • y - v • n)
        = u • ((p : ℤ) • m) + v • ((p : ℤ) • y - (p : ℤ) • n) := by
          simp only [smul_sub, smul_add, smul_comm (p : ℤ) u m, smul_comm (p : ℤ) v y,
            smul_comm (p : ℤ) v n]
          abel
      _ = m := e1.symm
  · rintro ⟨k, rfl⟩
    exact ⟨n + k • m, by rw [smul_add, smul_smul]⟩

end Lattice

section RankOneFace

variable {R : Type*} [CommRing R] (p : ℕ) [hp : Fact p.Prime] [CharP R p]

/-- The face `f(A₁, A₂) = A₂^p + G(A₁)` of Proposition 12.41.4, as a function. -/
def faceF (G : R[X]) (x y : R) : R :=
  y ^ p + G.eval x

/-- **The expansion at a singular zero (Proposition 12.41.4, part 4).** In characteristic `p`, if `y₀^p = -G(x₀)`, then `f(x₀ + a, y₀ + m) = m^p + (G(x₀ + a) - G(x₀))`. -/
theorem faceF_add_of_singular (G : R[X]) {x₀ y₀ : R} (hy : y₀ ^ p = -G.eval x₀) (a m : R) :
    faceF p G (x₀ + a) (y₀ + m) = m ^ p + (G.eval (x₀ + a) - G.eval x₀) := by
  rw [faceF, add_pow_char, hy]
  ring

/-- **A `p`-th root is unique (Proposition 12.41.4, part 4).** On a reduced ring of characteristic `p`, `y^p = y'^p` implies `y = y'`. So two singular zeros with the same critical value `G(x)` have the same second coordinate. -/
theorem eq_of_pow_char_eq [IsReduced R] {y y' : R} (h : y ^ p = y' ^ p) : y = y' :=
  frobenius_inj R p (by simpa [frobenius_def] using h)

end RankOneFace

section RankOneJacobian

open MvPolynomial

variable {R : Type*} [CommRing R] (p : ℕ)

/-- The face `f = A₂^p + G(A₁)` in `R[A₁, A₂]`, with `A₁, A₂ = X 0, X 1`. -/
noncomputable def fPoly (G : R[X]) : MvPolynomial (Fin 2) R :=
  X 1 ^ p + Polynomial.aeval (X 0) G

/-- The value of `G(X 0)` at a point `v` is `G(v 0)`. -/
theorem eval_aeval_X_zero (G : R[X]) (v : Fin 2 → R) :
    eval v (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) R) G) = G.eval (v 0) := by
  induction G using Polynomial.induction_on with
  | C a => simp
  | add f g hf hg => simp [hf, hg]
  | monomial n a _ => simp

/-- The value of `fPoly` at a point is the face `f`. -/
theorem eval_fPoly (G : R[X]) (v : Fin 2 → R) :
    eval v (fPoly p G) = v 1 ^ p + G.eval (v 0) := by
  simp [fPoly, eval_aeval_X_zero]

/-- **`∂_{A₁} f = G'(A₁)` (Proposition 12.41.4, part 1).** In characteristic `p` the term `A₂^p` contributes `p A₂^(p-1) ∂_{A₁} A₂ = 0`. -/
theorem pderiv_zero_fPoly [CharP R p] [Fact p.Prime] (G : R[X]) :
    pderiv 0 (fPoly p G) = Polynomial.aeval (X 0) (derivative G) := by
  simp [fPoly, Derivation.map_aeval, pderiv_X, Derivation.leibniz_pow]

/-- **`∂_{A₂} f = 0` (Proposition 12.41.4, part 1).** In characteristic `p`, `∂_{A₂} f = p A₂^(p-1) = 0`. -/
theorem pderiv_one_fPoly [CharP R p] [Fact p.Prime] (G : R[X]) : pderiv 1 (fPoly p G) = 0 := by
  simp [fPoly, Derivation.map_aeval, pderiv_X, Derivation.leibniz_pow]

/-- **The singular zeros of `f` (Proposition 12.41.4, part 1).** In characteristic `p`, `f` and its partial derivatives vanish at `v` if and only if `G'(v 0) = 0` and `(v 1)^p = -G(v 0)`. -/
theorem fPoly_singular_iff [CharP R p] [Fact p.Prime] (G : R[X]) (v : Fin 2 → R) :
    (eval v (fPoly p G) = 0 ∧ ∀ i, eval v (pderiv i (fPoly p G)) = 0) ↔
      (derivative G).eval (v 0) = 0 ∧ v 1 ^ p = -G.eval (v 0) := by
  rw [Fin.forall_fin_two, pderiv_zero_fPoly, pderiv_one_fPoly, eval_fPoly,
    eval_aeval_X_zero, map_zero, eq_neg_iff_add_eq_zero]
  tauto

end RankOneJacobian

section RankOneField

variable {K : Type*} [Field K] (p : ℕ) [CharP K p]

/-- **The non-degenerate face `κ a^e` (Proposition 12.41.4, part 4).** If `0 < e < p`, `κ ≠ 0` and `a ≠ 0`, then the derivative `e κ a^(e-1)` of `κ a^e` is not zero at `a`. -/
theorem eval_derivative_C_mul_X_pow_ne_zero {e : ℕ} (he0 : 0 < e) (he : e < p) {κ a : K}
    (hκ : κ ≠ 0) (ha : a ≠ 0) : (derivative (C κ * X ^ e)).eval a ≠ 0 := by
  have hcast : (e : K) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff K p]
    intro hd
    exact absurd (Nat.eq_zero_of_dvd_of_lt hd he) (by omega)
  rw [derivative_C_mul_X_pow, eval_mul, eval_C, eval_pow, eval_X]
  exact mul_ne_zero (mul_ne_zero hκ hcast) (pow_ne_zero _ ha)

end RankOneField

section Gap

/-- **Lemma 12.41.7, part 2, the arithmetic.** Let `φ_j ≤ φ_max` with `φ_max ≥ 0`, `v_j ≥ 0`, and assume that the sum of the `v_j` over the `j` with `φ_j > 0` is at most 1. Then `∑ φ_j v_j - v_h ≤ φ_max - v_h`. -/
theorem gap_le {ι : Type*} (s : Finset ι) (φ v : ι → ℤ) (vh M : ℤ) (hv : ∀ j ∈ s, 0 ≤ v j)
    (hφ : ∀ j ∈ s, φ j ≤ M) (hM : 0 ≤ M)
    (hsum : ∑ j ∈ s.filter (fun j => 0 < φ j), v j ≤ 1) :
    ∑ j ∈ s, φ j * v j - vh ≤ M - vh := by
  suffices h : ∑ j ∈ s, φ j * v j ≤ M by linarith
  rw [← Finset.sum_filter_add_sum_filter_not s (fun j => 0 < φ j)]
  have h1 : ∑ j ∈ s.filter (fun j => ¬ 0 < φ j), φ j * v j ≤ 0 := by
    apply Finset.sum_nonpos
    intro j hj
    rw [Finset.mem_filter] at hj
    exact mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hj.2) (hv j hj.1)
  have h2 : ∑ j ∈ s.filter (fun j => 0 < φ j), φ j * v j ≤
      ∑ j ∈ s.filter (fun j => 0 < φ j), M * v j := by
    apply Finset.sum_le_sum
    intro j hj
    rw [Finset.mem_filter] at hj
    exact mul_le_mul_of_nonneg_right (hφ j hj.1) (hv j hj.1)
  rw [← Finset.mul_sum] at h2
  have h3 : M * ∑ j ∈ s.filter (fun j => 0 < φ j), v j ≤ M := mul_le_of_le_one_right hM hsum
  linarith

/-- **Lemma 12.41.7, part 3, the step for an exceptional divisor.** If `φ(E) ≤ φ_max - v_h` and `v_h ≥ 1`, then the coefficient `max(0, φ(E))` of `E` in `G` is at most `max(0, φ_max - 1)`. -/
theorem max_zero_le_of_gap_le {φE M vh : ℤ} (h : φE ≤ M - vh) (hvh : 1 ≤ vh) :
    max 0 φE ≤ max 0 (M - 1) :=
  max_le (le_max_left _ _) (le_trans (by linarith) (le_max_right _ _))

end Gap

section ExampleEight

variable {R : Type*} [CommRing R] (p : ℕ) [hp : Fact p.Prime] [CharP R p]

/-- The germ `H₀ = m^p + a^2 + u^p a + u^(2p) a` of Example 12.41.8. -/
def H0 (u a m : R) : R :=
  m ^ p + a ^ 2 + u ^ p * a + u ^ (2 * p) * a

/-- The face `m^p + a^2 + u^p a` of `H₀` at the weight `(1, p, 2)` (Example 12.41.8, part 4). -/
def face8 (u a m : R) : R :=
  m ^ p + a ^ 2 + u ^ p * a

/-- In characteristic `p`, `4^p = 4`. -/
theorem four_pow_char : (4 : R) ^ p = 4 := by
  have h := map_natCast (frobenius R p) 4
  rw [frobenius_def] at h
  exact_mod_cast h

/-- In characteristic `p`, if `4 d = 1` then `d^p = d`. -/
theorem pow_char_eq_self_of_four_mul {d : R} (hd : 4 * d = 1) : d ^ p = d := by
  have h1 : 4 * d ^ p = 1 := by
    rw [← four_pow_char (R := R) p, ← mul_pow, hd, one_pow]
  linear_combination d * h1 - d ^ p * hd

/-- **Example 12.41.8, part 1.** In characteristic `p`, with `4 d = 1` (so `d = 1/4` and `2 d = 1/2`),
`H₀ = (m - u^2 (1 + u)^2 d)^p + (a + 2 d u^p (1 + u^p))^2`. -/
theorem H0_eq {d : R} (hd : 4 * d = 1) (u a m : R) :
    H0 p u a m = (m - u ^ 2 * (1 + u) ^ 2 * d) ^ p + (a + 2 * d * u ^ p * (1 + u ^ p)) ^ 2 := by
  have e1 : ((1 + u) ^ 2) ^ p = (1 + u ^ p) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul, add_pow_char, one_pow]
  have e2 : (u ^ 2) ^ p = u ^ (2 * p) := by rw [← pow_mul]
  rw [sub_pow_char, mul_pow, mul_pow, e1, e2, pow_char_eq_self_of_four_mul p hd, H0]
  linear_combination (-(a * u ^ p * (1 + u ^ p) + u ^ (2 * p) * (1 + u ^ p) ^ 2 * d)) * hd

/-- **Example 12.41.8, part 1, without `1/4`.** In characteristic `p`,
`4 H₀ = (4 m - u^2 (1 + u)^2)^p + (2 a + u^p (1 + u^p))^2`. -/
theorem four_mul_H0 (u a m : R) :
    4 * H0 p u a m = (4 * m - u ^ 2 * (1 + u) ^ 2) ^ p + (2 * a + u ^ p * (1 + u ^ p)) ^ 2 := by
  have e1 : ((1 + u) ^ 2) ^ p = (1 + u ^ p) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul, add_pow_char, one_pow]
  have e2 : (u ^ 2) ^ p = u ^ (2 * p) := by rw [← pow_mul]
  rw [sub_pow_char, mul_pow, mul_pow, e1, e2, four_pow_char, H0]
  ring

/-- **Example 12.41.8, part 4.** In characteristic `p`, with `4 d = 1`,
`m^p + a^2 + u^p a = (m - d u^2)^p + (a + 2 d u^p)^2`. -/
theorem face8_eq {d : R} (hd : 4 * d = 1) (u a m : R) :
    face8 p u a m = (m - d * u ^ 2) ^ p + (a + 2 * d * u ^ p) ^ 2 := by
  rw [sub_pow_char, mul_pow, pow_char_eq_self_of_four_mul p hd, ← pow_mul, face8]
  linear_combination (-(a * u ^ p + d * u ^ (2 * p))) * hd

/-- **Example 12.41.8, part 4, without `1/4`.** In characteristic `p`,
`4 (m^p + a^2 + u^p a) = (4 m - u^2)^p + (2 a + u^p)^2`. -/
theorem four_mul_face8 (u a m : R) :
    4 * face8 p u a m = (4 * m - u ^ 2) ^ p + (2 * a + u ^ p) ^ 2 := by
  rw [sub_pow_char, mul_pow, four_pow_char, ← pow_mul, face8]
  ring

end ExampleEight

section ExampleEightJacobian

open MvPolynomial

variable {R : Type*} [CommRing R] (p : ℕ)

/-- The face `m^p + a^2 + u^p a` in `R[u, a, m]`, with `u, a, m = X 0, X 1, X 2`. -/
noncomputable def face8Poly : MvPolynomial (Fin 3) R :=
  X 2 ^ p + X 1 ^ 2 + X 0 ^ p * X 1

/-- The value of `face8Poly` at a point is the face. -/
theorem eval_face8Poly (v : Fin 3 → R) : eval v (face8Poly p) = face8 p (v 0) (v 1) (v 2) := by
  simp [face8Poly, face8]

/-- **`∂_a` of the face (Example 12.41.8, part 4).** `∂_a (m^p + a^2 + u^p a) = 2 a + u^p`, in any characteristic. -/
theorem pderiv_one_face8Poly :
    pderiv 1 (face8Poly p : MvPolynomial (Fin 3) R) = 2 * X 1 + X 0 ^ p := by
  simp [face8Poly, pderiv_X, Derivation.leibniz_pow]

variable [CharP R p]

/-- **`∂_u` of the face is 0 (Example 12.41.8, part 4).** In characteristic `p`, `∂_u = p u^(p-1) a = 0`. -/
theorem pderiv_zero_face8Poly : pderiv 0 (face8Poly p : MvPolynomial (Fin 3) R) = 0 := by
  simp [face8Poly, pderiv_X, Derivation.leibniz_pow]

/-- **`∂_m` of the face is 0 (Example 12.41.8, part 4).** In characteristic `p`, `∂_m = p m^(p-1) = 0`. -/
theorem pderiv_two_face8Poly : pderiv 2 (face8Poly p : MvPolynomial (Fin 3) R) = 0 := by
  simp [face8Poly, pderiv_X, Derivation.leibniz_pow]

end ExampleEightJacobian

section ExampleEightField

open MvPolynomial

variable {K : Type*} [Field K] (p : ℕ) [hp : Fact p.Prime] [CharP K p]

/-- **The singular zeros of the face (Example 12.41.8, part 4).** Over a field of characteristic `p ≠ 2`, the face `m^p + a^2 + u^p a` and its partial derivatives vanish at `v = (u, a, m)` if and only if `2 a = -u^p` and `4 m = u^2`. -/
theorem face8_singular_iff (hp2 : p ≠ 2) (v : Fin 3 → K) :
    (eval v (face8Poly p) = 0 ∧ ∀ i, eval v (pderiv i (face8Poly p)) = 0) ↔
      2 * v 1 = -v 0 ^ p ∧ 4 * v 2 = v 0 ^ 2 := by
  have h4 : (4 : K) ≠ 0 := by
    have h2 : (2 : K) ≠ 0 := by
      intro h
      have := (CharP.cast_eq_zero_iff K p 2).mp (by exact_mod_cast h)
      exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp this)
    rw [show (4 : K) = 2 * 2 by norm_num]
    exact mul_ne_zero h2 h2
  have hid := four_mul_face8 p (v 0) (v 1) (v 2)
  have hall : (∀ i, eval v (pderiv i (face8Poly p)) = 0) ↔
      eval v (pderiv 1 (face8Poly p)) = 0 :=
    ⟨fun h => h 1, fun h i => by
      fin_cases i
      · simp [pderiv_zero_face8Poly]
      · exact h
      · simp [pderiv_two_face8Poly]⟩
  rw [hall, pderiv_one_face8Poly, eval_face8Poly]
  simp only [map_add, map_mul, map_pow, MvPolynomial.eval_X, map_ofNat]
  constructor
  · rintro ⟨hf, hd⟩
    have hd' : 2 * v 1 + v 0 ^ p = 0 := hd
    rw [hf, mul_zero, hd', zero_pow two_ne_zero, add_zero] at hid
    have := pow_eq_zero_iff (n := p) hp.out.ne_zero |>.mp hid.symm
    exact ⟨by linear_combination hd', by linear_combination this⟩
  · rintro ⟨ha, hm⟩
    have hd' : 2 * v 1 + v 0 ^ p = 0 := by linear_combination ha
    refine ⟨?_, hd'⟩
    rw [hd', show 4 * v 2 - v 0 ^ 2 = 0 by linear_combination hm, zero_pow hp.out.ne_zero,
      zero_pow two_ne_zero, add_zero] at hid
    exact (mul_eq_zero.mp hid).resolve_left h4

end ExampleEightField

section ExampleEightOrbit

variable {K : Type*} [Field K] (p : ℕ)

/-- **The orbit of singular zeros (Example 12.41.8, part 4).** If `2 a₁ = -1` and `4 m₁ = 1`, then every point `(λ, λ^p a₁, λ^2 m₁)` satisfies `2 a = -u^p` and `4 m = u^2`. These are the points of the orbit of `(1, -1/2, 1/4)` under `λ ↦ (λ, λ^p, λ^2)`. -/
theorem face8_orbit {a₁ m₁ : K} (ha : 2 * a₁ = -1) (hm : 4 * m₁ = 1) (l : K) :
    2 * (l ^ p * a₁) = -l ^ p ∧ 4 * (l ^ 2 * m₁) = l ^ 2 :=
  ⟨by linear_combination l ^ p * ha, by linear_combination l ^ 2 * hm⟩

end ExampleEightOrbit

/-- The number 7 is prime. -/
theorem fact_prime_seven : Fact (Nat.Prime 7) := ⟨by norm_num⟩

section ExampleNine

attribute [local instance] fact_prime_seven

variable {R : Type*} [CommRing R]

/-- The germ `H = m^7 + a^7 + 5 a^8 + 5 u^7 a^2` of Example 12.41.9. -/
def H9 (u a m : R) : R :=
  m ^ 7 + a ^ 7 + 5 * a ^ 8 + 5 * u ^ 7 * a ^ 2

/-- The germ after the substitution, `H' = m'^7 - 2 a^2 (a^6 + u^7)`. -/
def H9' (u a m' : R) : R :=
  m' ^ 7 - 2 * a ^ 2 * (a ^ 6 + u ^ 7)

/-- **Example 12.41.9, part 3, the reduction.** If `a^7 = -2 a u^7`, then `H' = m'^7 + 2 a^2 u^7`. -/
theorem H9'_eq_of {u a m' : R} (h : a ^ 7 = -2 * a * u ^ 7) :
    H9' u a m' = m' ^ 7 + 2 * a ^ 2 * u ^ 7 := by
  rw [H9']
  linear_combination (-2 * a) * h

/-- **Example 12.41.9, part 3, the second component.** If `c^6 = -2` and `c'^7 = -2 c^2`, then the point `u = s^6`, `a = c s^7`, `m' = c' s^8` satisfies `H' = 0` and `a (a^6 + 2 u^7) = 0`. -/
theorem H9'_param {c c' : R} (hc : c ^ 6 = -2) (hc' : c' ^ 7 = -2 * c ^ 2) (s : R) :
    H9' (s ^ 6) (c * s ^ 7) (c' * s ^ 8) = 0 ∧
      c * s ^ 7 * ((c * s ^ 7) ^ 6 + 2 * (s ^ 6) ^ 7) = 0 := by
  constructor
  · rw [H9']
    linear_combination s ^ 56 * hc' - 2 * c ^ 2 * s ^ 56 * hc
  · linear_combination c * s ^ 49 * hc

variable [CharP R 7]

/-- In characteristic 7, `7 = 0`. -/
theorem seven_eq_zero : (7 : R) = 0 := by
  exact_mod_cast CharP.cast_eq_zero R 7

/-- **Example 12.41.9, part 1.** In characteristic 7, the face `m^7 + a^7` at the weight `(1, 1, 1)` is `(m + a)^7`. -/
theorem face9_eq (a m : R) : m ^ 7 + a ^ 7 = (m + a) ^ 7 := by
  rw [add_pow_char]

/-- **Example 12.41.9, part 2.** In characteristic 7, the substitution `m = m' - a` gives `H = m'^7 - 2 a^2 (a^6 + u^7)`. -/
theorem H9_sub (u a m' : R) : H9 u a (m' - a) = H9' u a m' := by
  rw [H9, H9', sub_pow_char]
  linear_combination (a ^ 8 + u ^ 7 * a ^ 2) * (seven_eq_zero (R := R))

end ExampleNine

section ExampleNineJacobian

open MvPolynomial

attribute [local instance] fact_prime_seven

variable {R : Type*} [CommRing R]

/-- `∂_i 2 = 0`. -/
theorem pderiv_two_eq_zero (i : Fin 3) : pderiv i (2 : MvPolynomial (Fin 3) R) = 0 := by
  simpa using (pderiv (R := R) i).map_natCast 2

/-- The germ `H' = m'^7 - 2 a^2 (a^6 + u^7)` in `R[u, a, m']`, with `u, a, m' = X 0, X 1, X 2`. -/
noncomputable def H9Poly : MvPolynomial (Fin 3) R :=
  X 2 ^ 7 - 2 * X 1 ^ 2 * (X 1 ^ 6 + X 0 ^ 7)

/-- The value of `H9Poly` at a point is `H'`. -/
theorem eval_H9Poly (v : Fin 3 → R) : eval v H9Poly = H9' (v 0) (v 1) (v 2) := by
  simp [H9Poly, H9']

variable [CharP R 7]

/-- In characteristic 7, `7 = 0` in `R[u, a, m']`. -/
theorem seven_eq_zero_mv : (7 : MvPolynomial (Fin 3) R) = 0 := by
  exact_mod_cast CharP.cast_eq_zero (MvPolynomial (Fin 3) R) 7

/-- **Example 12.41.9, part 3.** In characteristic 7, `∂_u H' = -14 a^2 u^6 = 0`. -/
theorem pderiv_zero_H9Poly : pderiv 0 (H9Poly : MvPolynomial (Fin 3) R) = 0 := by
  have h : pderiv 0 (H9Poly : MvPolynomial (Fin 3) R) = -2 * X 1 ^ 2 * (7 * X 0 ^ 6) := by
    simp [H9Poly, pderiv_X, Derivation.leibniz_pow, pderiv_two_eq_zero]
  rw [h, seven_eq_zero_mv]
  ring

/-- **Example 12.41.9, part 3.** In characteristic 7, `∂_a H' = -2 a (a^6 + 2 u^7)`. -/
theorem pderiv_one_H9Poly :
    pderiv 1 (H9Poly : MvPolynomial (Fin 3) R) = -2 * X 1 * (X 1 ^ 6 + 2 * X 0 ^ 7) := by
  have h : pderiv 1 (H9Poly : MvPolynomial (Fin 3) R) =
      -2 * X 1 * (X 1 ^ 6 + 2 * X 0 ^ 7) - 2 * 7 * X 1 ^ 7 := by
    simp [H9Poly, pderiv_X, Derivation.leibniz_pow, pderiv_two_eq_zero]
    ring
  rw [h, seven_eq_zero_mv]
  ring

/-- **Example 12.41.9, part 3.** In characteristic 7, `∂_{m'} H' = 7 m'^6 = 0`. -/
theorem pderiv_two_H9Poly : pderiv 2 (H9Poly : MvPolynomial (Fin 3) R) = 0 := by
  have h : pderiv 2 (H9Poly : MvPolynomial (Fin 3) R) = 7 * X 2 ^ 6 := by
    simp [H9Poly, pderiv_X, Derivation.leibniz_pow, pderiv_two_eq_zero]
  rw [h, seven_eq_zero_mv, zero_mul]

/-- **Example 12.41.9, part 3, the `u`-axis.** In characteristic 7, `H'` and its three partial derivatives vanish on the `u`-axis `a = m' = 0`. -/
theorem H9Poly_singular_u_axis (u : R) :
    eval ![u, 0, 0] (H9Poly : MvPolynomial (Fin 3) R) = 0 ∧
      ∀ i, eval ![u, 0, 0] (pderiv i (H9Poly : MvPolynomial (Fin 3) R)) = 0 := by
  refine ⟨by simp [H9Poly], ?_⟩
  intro i
  fin_cases i
  · simp [pderiv_zero_H9Poly]
  · simp [pderiv_one_H9Poly]
  · simp [pderiv_two_H9Poly]

end ExampleNineJacobian

section Exercises

variable {k : Type*} [CommRing k] [IsDomain k] (p : ℕ) [hp : Fact p.Prime] [CharP k p]

/-- The polynomial `G = X + X^2 + ... + X^(p-1)` of Exercise 2. -/
noncomputable def sharpG : k[X] :=
  ∑ i ∈ Finset.Ico 1 p, X ^ i

omit [IsDomain k] hp [CharP k p] in
/-- **Exercise 2.** No exponent of `G = X + ... + X^(p-1)` is divisible by `p`. -/
theorem coeff_sharpG (n : ℕ) (hn : p ∣ n) : (sharpG p : k[X]).coeff n = 0 := by
  rw [sharpG, finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro i hi
  rw [Finset.mem_Ico] at hi
  rw [coeff_X_pow, ite_eq_right]
  rintro rfl
  have := Nat.eq_zero_of_dvd_of_lt hn hi.2
  omega

omit [IsDomain k] in
/-- **Exercise 2.** `G(1) = p - 1 = -1`. -/
theorem eval_one_sharpG : (sharpG p : k[X]).eval 1 = -1 := by
  rw [sharpG, eval_finsetSum]
  simp only [eval_pow, eval_X, one_pow, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
  rw [Nat.cast_sub hp.out.one_lt.le, CharP.cast_eq_zero, Nat.cast_one, zero_sub]

/-- **Exercise 2.** `G - G(1) = (X - 1)^(p-1)`. -/
theorem sharpG_sub_eval_one :
    (sharpG p : k[X]) - C ((sharpG p : k[X]).eval 1) = (X - C 1) ^ (p - 1) := by
  rw [eval_one_sharpG, map_neg, sub_neg_eq_add, C_1]
  have hsum : (sharpG p : k[X]) + 1 = ∑ i ∈ Finset.range p, X ^ i := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hp.out.pos, pow_zero, sharpG,
      add_comm]
  rw [hsum]
  apply mul_left_cancel₀ (X_sub_C_ne_zero (1 : k))
  rw [C_1, mul_geom_sum, ← pow_succ', Nat.sub_add_cancel hp.out.one_lt.le, sub_pow_char,
    one_pow]

/-- **Exercise 2, the bound is sharp.** The order of `G - G(1)` at `1` is `p - 1`, the bound of Lemma 12.41.1, part 2. -/
theorem rootMultiplicity_sharpG :
    rootMultiplicity 1 ((sharpG p : k[X]) - C ((sharpG p : k[X]).eval 1)) = p - 1 := by
  rw [sharpG_sub_eval_one, rootMultiplicity_X_sub_C_pow]

omit [IsDomain k] in
/-- **Exercise 3.** For `G = X + X^(p+1)`, `G'(x) = (x + 1)^p` in characteristic `p`. -/
theorem ex3_eval_derivative (x : k) :
    (derivative (X + X ^ (p + 1) : k[X])).eval x = (x + 1) ^ p := by
  rw [derivative_add, derivative_X, derivative_X_pow, eval_add, eval_one, eval_mul, eval_C,
    eval_pow, eval_X, Nat.add_sub_cancel, Nat.cast_add, CharP.cast_eq_zero, zero_add,
    Nat.cast_one, one_mul, add_pow_char, one_pow, add_comm]

/-- **Exercise 3.** For `G = X + X^(p+1)` and `p ≠ 2`, every critical point of `G` is a zero of `G`. So `s = 0` in Proposition 12.41.4. -/
theorem ex3_eval_eq_zero_of_critical (hp2 : p ≠ 2) {x : k}
    (hx : (derivative (X + X ^ (p + 1) : k[X])).eval x = 0) :
    (X + X ^ (p + 1) : k[X]).eval x = 0 := by
  rw [ex3_eval_derivative, pow_eq_zero_iff hp.out.ne_zero] at hx
  have hx' : x = -1 := by linear_combination hx
  have hodd : Even (p + 1) := (hp.out.odd_of_ne_two hp2).add_one
  rw [eval_add, eval_X, eval_pow, eval_X, hx', hodd.neg_one_pow]
  ring

end Exercises

end Singularity.T8CleanedFaces
