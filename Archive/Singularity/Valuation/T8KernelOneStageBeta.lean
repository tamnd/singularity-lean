/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T8KernelOneCharts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# The Stage β identities of case (R) of the kernel K1

This file is a part of the Lean work on Target T8 of milestone S16 (issue #686). It proves the algebraic identities behind Stage β of the toric principalization of Section 16.6 of the research note on small `b` for Core R of the kernel K1, for `F_R = z^p + (w^2 - y^3)^2 + x w^5` and every `p ≥ 6`, in the form of Section 6.2 of the research note on a bypass of small `b`. On the open set `U_P` where `b_0 = w^2 / y^3` is a unit, the coordinates are `x`, `β = b_0 - 1`, `u = y^2 / w` and `t = z / y`, and then `y = u^2 b_0`, `w = u^3 b_0^2` and `z = t u^2 b_0`. The identities are proved by `ring`, `linear_combination` and the formal partial derivatives `pderiv` of `MvPolynomial`. Nothing about blowups is stated as an axiom.

## Main definitions and results

* `hR`, `hRPoly`, `eval_hRPoly`: the local equation `h_R0^(p) = β^2 + u^{2p-12} t^p (1 + β)^{p-6} + x u^3 (1 + β)^4` of the β-structure, as a function on a commutative ring and as a polynomial in `K[x, β, u, t]`.
* `stageBeta_chars`, `stageBeta_inverse`: Lemma 16.10, part 3. The substitution inverts `u = y^2 / w`, `b_0 = w^2 / y^3` and `t = z / y`.
* `stageBeta_monomials`, `stageBeta_G`: Lemma 16.10, part 3. The monomials of `F_R` and the monomial `x^a y^b` after the substitution.
* `full_stageBeta_b0`, `full_stageBeta`, `hR_seven`: Lemma 16.10, part 3, for every `p ≥ 6`. `F_R = b_0^6 u^12 h_R0^(p)`, and for `p = 7` this is the `h_R0` of Lemma 14.4.
* `charValues_P`, `charValues_E2`, `partner_weights`: Lemma 16.10, parts 1 and 4. The values of the characters on `P_N` and on `E2`, and the weights of the partners of the generators of `J_b`.
* `pderiv_w_face_zw`, `pderiv_y_face_zy`, `pderiv_x_face`, `pderiv_w_caseRBase`, `pderiv_y_caseRBase`, `eval_caseRBase_of_pderiv_w`: Lemma 16.8, part 2. The partial derivatives `4 w^3`, `6 y^5`, `w^5`, `4 w (w^2 - y^3)` and `-6 y^2 (w^2 - y^3)` of the face polynomials of `F_R`.
* `face`, `X_mul_pderiv_face`, `X_mul_pderiv_face_charP`, `X_mul_pderiv_face_eq`, `pderiv_u_face_ne_zero`: Lemma 16.11, part 3, on the face of the groups `β^2` and `u^{2p-12} t^p (1 + β)^{p-6}`. In characteristic `p`, `u ∂_u f = -12 (1 + β)^{p-6} u^{2p-12} t^p = 12 β^2 - 12 f`.
* `pderiv_x_hRPoly`: Lemma 16.11, part 3, the faces that contain the group `x u^3 (1 + β)^4`.
* `cast_ne_zero_of_dvd_twelve`, `four_ne_zero_of_prime`, `six_ne_zero_of_prime`, `twelve_ne_zero_of_prime`, `isUnit_six`, `isUnit_twelve`: `4`, `6` and `12` are units in a field of prime characteristic `p ≥ 5`.

## References

* The research note on small `b` for Core R of the kernel K1, Section 16.6, Lemmas 16.8, 16.10 and 16.11.
* The research note on a bypass of small `b` in case (R) of the kernel K1, Section 6.2, Theorem 6.2, items 3, 5 and 6 of the proof.
-/

open MvPolynomial

namespace Singularity.T8KernelOneStageBeta

open Singularity.T8KernelOneCharts Singularity.T8KernelOneCaseR

section Substitution

variable {R : Type*} [CommRing R]

/-- The local equation `h_R0^(p) = β^2 + u^{2p-12} t^p (1 + β)^{p-6} + x u^3 (1 + β)^4` of the β-structure, on a commutative ring. For `p ≥ 6` it is a polynomial in `x, β, u, t`. -/
def hR (p : ℕ) (x β u t : R) : R :=
  β ^ 2 + u ^ (2 * p - 12) * t ^ p * (1 + β) ^ (p - 6) + x * u ^ 3 * (1 + β) ^ 4

/-- **Lemma 16.10 of the note, part 3, the characters.** With `y = u^2 b_0`, `w = u^3 b_0^2` and `z = t u^2 b_0`, we have `y^2 = u w`, `w^2 = b_0 y^3` and `z = t y`. So `u = y^2 / w`, `b_0 = w^2 / y^3` and `t = z / y` where `y` and `w` are units. -/
theorem stageBeta_chars (u t b₀ : R) :
    (u ^ 2 * b₀) ^ 2 = u * (u ^ 3 * b₀ ^ 2) ∧ (u ^ 3 * b₀ ^ 2) ^ 2 = b₀ * (u ^ 2 * b₀) ^ 3 ∧
      t * u ^ 2 * b₀ = t * (u ^ 2 * b₀) :=
  ⟨by ring, by ring, by ring⟩

/-- **Lemma 16.10 of the note, part 3, the inverse substitution.** In a field, if `y ≠ 0` and `w ≠ 0`, put `u = y^2 / w`, `b_0 = w^2 / y^3` and `t = z / y`. Then `y = u^2 b_0`, `w = u^3 b_0^2` and `z = t u^2 b_0`. -/
theorem stageBeta_inverse {K : Type*} [Field K] {y w : K} (hy : y ≠ 0) (hw : w ≠ 0) (z : K) :
    y = (y ^ 2 / w) ^ 2 * (w ^ 2 / y ^ 3) ∧ w = (y ^ 2 / w) ^ 3 * (w ^ 2 / y ^ 3) ^ 2 ∧
      z = z / y * (y ^ 2 / w) ^ 2 * (w ^ 2 / y ^ 3) := by
  refine ⟨?_, ?_, ?_⟩ <;> field_simp

/-- **Lemma 16.10 of the note, part 3, the monomials.** After the substitution, `z^p = t^p u^{2p} b_0^p`, `w^4 = u^12 b_0^8`, `w^2 y^3 = u^12 b_0^7`, `y^6 = u^12 b_0^6` and `x w^5 = x u^15 b_0^10`. -/
theorem stageBeta_monomials (p : ℕ) (x u t b₀ : R) :
    (t * u ^ 2 * b₀) ^ p = t ^ p * u ^ (2 * p) * b₀ ^ p ∧ (u ^ 3 * b₀ ^ 2) ^ 4 = u ^ 12 * b₀ ^ 8 ∧
      (u ^ 3 * b₀ ^ 2) ^ 2 * (u ^ 2 * b₀) ^ 3 = u ^ 12 * b₀ ^ 7 ∧
      (u ^ 2 * b₀) ^ 6 = u ^ 12 * b₀ ^ 6 ∧ x * (u ^ 3 * b₀ ^ 2) ^ 5 = x * u ^ 15 * b₀ ^ 10 :=
  ⟨by ring, by ring, by ring, by ring, by ring⟩

/-- **Lemma 16.10 of the note, part 3, the monomial `x^a y^b`.** After the substitution, `x^a y^b = b_0^b x^a u^{2b}`. -/
theorem stageBeta_G (a b : ℕ) (x u b₀ : R) :
    x ^ a * (u ^ 2 * b₀) ^ b = b₀ ^ b * (x ^ a * u ^ (2 * b)) := by
  ring

/-- **Lemma 16.10 of the note, part 3, in the coordinate `b_0`.** For `p ≥ 6`, after the substitution `y = u^2 b_0`, `w = u^3 b_0^2`, `z = t u^2 b_0`, `F_R = b_0^6 u^12 (t^p u^{2p-12} b_0^{p-6} + (b_0 - 1)^2 + x u^3 b_0^4)`. -/
theorem full_stageBeta_b0 {p : ℕ} (hp : 6 ≤ p) (x u t b₀ : R) :
    full p x (u ^ 2 * b₀) (u ^ 3 * b₀ ^ 2) (t * u ^ 2 * b₀) =
      b₀ ^ 6 * u ^ 12 *
        (t ^ p * u ^ (2 * p - 12) * b₀ ^ (p - 6) + (b₀ - 1) ^ 2 + x * u ^ 3 * b₀ ^ 4) := by
  obtain ⟨n, rfl⟩ : ∃ n, p = n + 6 := ⟨p - 6, by omega⟩
  rw [show 2 * (n + 6) - 12 = 2 * n by omega, show n + 6 - 6 = n by omega]
  unfold full base
  ring

/-- **Lemma 16.10 of the note, part 3, and Section 6.2 of the bypass note, item 5.** For `p ≥ 6`, with `b_0 = 1 + β`, `F_R = b_0^6 u^12 h_R0^(p)`, where `h_R0^(p) = β^2 + u^{2p-12} t^p (1 + β)^{p-6} + x u^3 (1 + β)^4`. -/
theorem full_stageBeta {p : ℕ} (hp : 6 ≤ p) (x β u t : R) :
    full p x (u ^ 2 * (1 + β)) (u ^ 3 * (1 + β) ^ 2) (t * u ^ 2 * (1 + β)) =
      (1 + β) ^ 6 * u ^ 12 * hR p x β u t := by
  rw [full_stageBeta_b0 hp, hR]
  ring

/-- **Lemma 16.10 of the note, part 3, for `p = 7`.** `h_R0^(7) = β^2 + u^2 t^7 (1 + β) + x u^3 (1 + β)^4`, the polynomial `h_R0` of Lemma 14.4 and of `hR0_eq`. -/
theorem hR_seven (x β u t : R) :
    hR 7 x β u t = β ^ 2 + u ^ 2 * t ^ 7 * (1 + β) + x * u ^ 3 * (1 + β) ^ 4 := by
  simp only [hR, Nat.reduceMul, Nat.reduceSub, pow_one]

/-- **Lemma 16.10 of the note, part 1, the characters on `P_N`.** The characters `u = y^2 / w`, `t = z / y` and `b_0 = w^2 / y^3` have the linear forms `2 v_y - v_w`, `v_z - v_y` and `2 v_w - 3 v_y`. On a weight `(v_x, 2k, 3k, v_z)` of `P_N` they take the values `k`, `v_z - 2k` and `0`. -/
theorem charValues_P (k v_z : ℤ) :
    2 * (2 * k) - 3 * k = k ∧ v_z - 2 * k = v_z - 2 * k ∧ 2 * (3 * k) - 3 * (2 * k) = 0 :=
  ⟨by ring, rfl, by ring⟩

/-- **Lemma 16.10 of the note, part 1, the ray `E2 = (0, 1, 2, 1)`.** The character `x` has the linear form `v_x`, which is `0` on `E2`. The characters `u` and `t` take the value `0` on `E2`, and `b_0` takes the value `1`, so `E2` completes a basis of `P_N` to a basis of `N`. -/
theorem charValues_E2 :
    2 * (1 : ℤ) - 2 = 0 ∧ (1 : ℤ) - 1 = 0 ∧ 2 * (2 : ℤ) - 3 * 1 = 1 := by
  norm_num

/-- **Lemma 16.10 of the note, part 4, the partners.** At a weight `(v_x, 2k, 3k, v_z)` of `P_N`, where `u` has weight `k` and `t` has weight `v_z - 2k`, the partner of each generator of `J_b` has the same weight: `u^12 β^2` has weight `12k = 6 v_y = 4 v_w = 3 v_y + 2 v_w`, `u^{2p} t^p` has weight `p v_z`, `x u^15` has weight `v_x + 5 v_w`, and `x^a u^{2b}` has weight `a v_x + b v_y`. -/
theorem partner_weights (p a b : ℤ) (v_x k v_z : ℤ) :
    12 * k = 6 * (2 * k) ∧ 12 * k = 4 * (3 * k) ∧ 12 * k = 3 * (2 * k) + 2 * (3 * k) ∧
      2 * p * k + p * (v_z - 2 * k) = p * v_z ∧ v_x + 15 * k = v_x + 5 * (3 * k) ∧
      a * v_x + 2 * b * k = a * v_x + b * (2 * k) :=
  ⟨by ring, by ring, by ring, by ring, by ring, by ring⟩

end Substitution

section Units

variable {R : Type*} [Ring R] (p : ℕ) [CharP R p]

/-- In a ring of prime characteristic `p ≥ 5`, a divisor `n` of `12` is not zero. -/
theorem cast_ne_zero_of_dvd_twelve (hp : p.Prime) (h5 : 5 ≤ p) {n : ℕ} (hn : n ∣ 12) :
    (n : R) ≠ 0 := by
  rw [Ne, CharP.cast_eq_zero_iff R p]
  intro h
  have h12 : p ∣ 2 * 2 * 3 := h.trans hn
  rcases (Nat.Prime.dvd_mul hp).mp h12 with h4 | h3
  · rcases (Nat.Prime.dvd_mul hp).mp h4 with h2 | h2 <;>
      exact absurd (Nat.le_of_dvd (by norm_num) h2) (by omega)
  · exact absurd (Nat.le_of_dvd (by norm_num) h3) (by omega)

/-- In a ring of prime characteristic `p ≥ 5`, the element `4` is not zero. -/
theorem four_ne_zero_of_prime (hp : p.Prime) (h5 : 5 ≤ p) : (4 : R) ≠ 0 := by
  exact_mod_cast cast_ne_zero_of_dvd_twelve (R := R) p hp h5 (n := 4) (by norm_num)

/-- In a ring of prime characteristic `p ≥ 5`, the element `6` is not zero. -/
theorem six_ne_zero_of_prime (hp : p.Prime) (h5 : 5 ≤ p) : (6 : R) ≠ 0 := by
  exact_mod_cast cast_ne_zero_of_dvd_twelve (R := R) p hp h5 (n := 6) (by norm_num)

/-- In a ring of prime characteristic `p ≥ 5`, the element `12` is not zero. -/
theorem twelve_ne_zero_of_prime (hp : p.Prime) (h5 : 5 ≤ p) : (12 : R) ≠ 0 := by
  exact_mod_cast cast_ne_zero_of_dvd_twelve (R := R) p hp h5 (n := 12) (dvd_refl 12)

/-- **Lemma 16.8 and Section 6.2 of the bypass note.** In a field of prime characteristic `p ≥ 5`, `6` is a unit. -/
theorem isUnit_six {K : Type*} [Field K] [CharP K p] (hp : p.Prime) (h5 : 5 ≤ p) :
    IsUnit (6 : K) :=
  (six_ne_zero_of_prime p hp h5).isUnit

/-- **Lemma 16.11 and Section 6.2 of the bypass note.** In a field of prime characteristic `p ≥ 5`, `12` is a unit. -/
theorem isUnit_twelve {K : Type*} [Field K] [CharP K p] (hp : p.Prime) (h5 : 5 ≤ p) :
    IsUnit (12 : K) :=
  (twelve_ne_zero_of_prime p hp h5).isUnit

end Units

section Lemma168

variable (K : Type*) [CommRing K] (p : ℕ)

/-- **Lemma 16.8 of the note, part 2, the face `{z^p, w^4}`.** In `K[x, y, w, z]`, `∂_w (z^p + w^4) = 4 w^3`. -/
theorem pderiv_w_face_zw : pderiv 2 (X 3 ^ p + X 2 ^ 4 : MvPolynomial (Fin 4) K) = 4 * X 2 ^ 3 := by
  have h3 : (3 : Fin 4) ≠ 2 := by decide
  simp only [map_add, pderiv_pow, pderiv_X_self, pderiv_X_of_ne h3]
  push_cast
  ring

/-- **Lemma 16.8 of the note, part 2, the face `{z^p, y^6}`.** In `K[x, y, w, z]`, `∂_y (z^p + y^6) = 6 y^5`. -/
theorem pderiv_y_face_zy : pderiv 1 (X 3 ^ p + X 1 ^ 6 : MvPolynomial (Fin 4) K) = 6 * X 1 ^ 5 := by
  have h3 : (3 : Fin 4) ≠ 1 := by decide
  simp only [map_add, pderiv_pow, pderiv_X_self, pderiv_X_of_ne h3]
  push_cast
  ring

/-- **Lemma 16.8 of the note, part 2, the faces that contain `x w^5`.** Every face polynomial of `F_R` is `c_1 z^p + c_2 w^4 + c_3 w^2 y^3 + c_4 y^6 + c_5 x w^5` with constants `c_i`, and if `c_5 = 1`, then its derivative in `x` is `w^5`. -/
theorem pderiv_x_face (c₁ c₂ c₃ c₄ : K) :
    pderiv 0 (C c₁ * X 3 ^ p + C c₂ * X 2 ^ 4 + C c₃ * X 2 ^ 2 * X 1 ^ 3 + C c₄ * X 1 ^ 6 +
      X 0 * X 2 ^ 5 : MvPolynomial (Fin 4) K) = X 2 ^ 5 := by
  have h1 : (1 : Fin 4) ≠ 0 := by decide
  have h2 : (2 : Fin 4) ≠ 0 := by decide
  have h3 : (3 : Fin 4) ≠ 0 := by decide
  simp only [map_add, pderiv_mul, pderiv_pow, pderiv_C, pderiv_X_self, pderiv_X_of_ne h1,
    pderiv_X_of_ne h2, pderiv_X_of_ne h3]
  ring

/-- **Lemma 16.8 of the note, part 2, the face `DEG ∪ {z^p}`, in `w`.** `∂_w (z^p + (w^2 - y^3)^2) = 4 w (w^2 - y^3)`. -/
theorem pderiv_w_caseRBase : pderiv 2 (caseRBase K p) = 4 * X 2 * (X 2 ^ 2 - X 1 ^ 3) := by
  have h1 : (1 : Fin 4) ≠ 2 := by decide
  have h3 : (3 : Fin 4) ≠ 2 := by decide
  simp only [caseRBase, map_add, map_sub, pderiv_pow, pderiv_X_self, pderiv_X_of_ne h1,
    pderiv_X_of_ne h3]
  push_cast
  ring

/-- **Lemma 16.8 of the note, part 2, the face `DEG ∪ {z^p}`, in `y`.** `∂_y (z^p + (w^2 - y^3)^2) = -6 y^2 (w^2 - y^3)`. -/
theorem pderiv_y_caseRBase : pderiv 1 (caseRBase K p) = -6 * X 1 ^ 2 * (X 2 ^ 2 - X 1 ^ 3) := by
  have h2 : (2 : Fin 4) ≠ 1 := by decide
  have h3 : (3 : Fin 4) ≠ 1 := by decide
  simp only [caseRBase, map_add, map_sub, pderiv_pow, pderiv_X_self, pderiv_X_of_ne h2,
    pderiv_X_of_ne h3]
  push_cast
  ring

/-- **Lemma 16.8 of the note, part 2, the face `DEG ∪ {z^p}`.** In a commutative ring without zero divisors where `4 ≠ 0`, if `w ≠ 0` and `∂_w f = 0` at a point, then `w^2 = y^3` there and `f = z^p`. So on the torus `f` has no singular zero. -/
theorem eval_caseRBase_of_pderiv_w [IsDomain K] (h4 : (4 : K) ≠ 0) (v : Fin 4 → K)
    (hw : v 2 ≠ 0) (h : eval v (pderiv 2 (caseRBase K p)) = 0) :
    eval v (caseRBase K p) = v 3 ^ p := by
  rw [pderiv_w_caseRBase] at h
  simp only [map_mul, map_sub, map_pow, eval_X, map_ofNat] at h
  have hd : v 2 ^ 2 - v 1 ^ 3 = 0 := by
    rcases mul_eq_zero.mp h with h' | h'
    · exact absurd h' (mul_ne_zero h4 hw)
    · exact h'
  simp only [caseRBase, map_add, map_sub, map_pow, eval_X, hd]
  ring

end Lemma168

section Lemma1611

variable (K : Type*) [CommRing K] (p : ℕ)

/-- The polynomial `h_R0^(p) = β^2 + u^{2p-12} t^p (1 + β)^{p-6} + x u^3 (1 + β)^4` in `K[x, β, u, t]`, with `x = X 0`, `β = X 1`, `u = X 2` and `t = X 3`. -/
noncomputable def hRPoly : MvPolynomial (Fin 4) K :=
  X 1 ^ 2 + X 2 ^ (2 * p - 12) * X 3 ^ p * (1 + X 1) ^ (p - 6) + X 0 * X 2 ^ 3 * (1 + X 1) ^ 4

/-- The polynomial `hRPoly` evaluates to `hR`. -/
theorem eval_hRPoly (v : Fin 4 → K) : eval v (hRPoly K p) = hR p (v 0) (v 1) (v 2) (v 3) := by
  simp [hRPoly, hR]

/-- The face polynomial `f = β^2 + u^{2p-12} t^p (1 + β)^{p-6}` of `h_R0^(p)` on a face with `w_β = 0` that contains the groups `P1 = β^2` and `(1 + β)^{p-6} P2`, `P2 = u^{2p-12} t^p`, and not the group of `P3 = x u^3`. -/
noncomputable def face : MvPolynomial (Fin 4) K :=
  X 1 ^ 2 + X 2 ^ (2 * p - 12) * X 3 ^ p * (1 + X 1) ^ (p - 6)

/-- The Euler identity for one power: `X_i ∂_i (X_i^m) = m X_i^m`. -/
theorem X_mul_pderiv_X_pow {σ : Type*} (i : σ) (m : ℕ) :
    X i * pderiv i (X i ^ m : MvPolynomial σ K) = (m : MvPolynomial σ K) * X i ^ m := by
  cases m with
  | zero => simp
  | succ m =>
    simp only [pderiv_pow, pderiv_X_self, Nat.add_sub_cancel]
    ring

/-- **Lemma 16.11 of the note, part 3, the Euler identity.** Over every commutative ring, `u ∂_u f = (2p - 12) u^{2p-12} t^p (1 + β)^{p-6}`. -/
theorem X_mul_pderiv_face :
    X 2 * pderiv 2 (face K p) =
      ((2 * p - 12 : ℕ) : MvPolynomial (Fin 4) K) *
        (X 2 ^ (2 * p - 12) * X 3 ^ p * (1 + X 1) ^ (p - 6)) := by
  have h1 : (1 : Fin 4) ≠ 2 := by decide
  have h3 : (3 : Fin 4) ≠ 2 := by decide
  have hβ : pderiv 2 ((1 + X 1 : MvPolynomial (Fin 4) K) ^ (p - 6)) = 0 := by
    simp only [pderiv_pow, map_add, pderiv_one, pderiv_X_of_ne h1, add_zero, mul_zero]
  have ht : pderiv 2 (X 3 ^ p : MvPolynomial (Fin 4) K) = 0 := by
    simp only [pderiv_pow, pderiv_X_of_ne h3, mul_zero]
  have hb : pderiv 2 (X 1 ^ 2 : MvPolynomial (Fin 4) K) = 0 := by
    simp only [pderiv_pow, pderiv_X_of_ne h1, mul_zero]
  have hu := X_mul_pderiv_X_pow K (2 : Fin 4) (2 * p - 12)
  simp only [face, map_add, pderiv_mul, hβ, ht, hb]
  linear_combination (X 3 ^ p * (1 + X 1) ^ (p - 6)) * hu

/-- **Lemma 16.11 of the note, part 3, and Section 6.2 of the bypass note, item 6.** In characteristic `p ≥ 6`, `2p - 12 = -12`, so `u ∂_u f = -12 (1 + β)^{p-6} u^{2p-12} t^p`. -/
theorem X_mul_pderiv_face_charP [CharP K p] (hp : 6 ≤ p) :
    X 2 * pderiv 2 (face K p) = -12 * (X 2 ^ (2 * p - 12) * X 3 ^ p * (1 + X 1) ^ (p - 6)) := by
  rw [X_mul_pderiv_face]
  have hp0 : (p : MvPolynomial (Fin 4) K) = 0 := by
    rw [← map_natCast (C : K →+* MvPolynomial (Fin 4) K), CharP.cast_eq_zero, map_zero]
  have hc : ((2 * p - 12 : ℕ) : MvPolynomial (Fin 4) K) = -12 := by
    rw [Nat.cast_sub (by omega), Nat.cast_mul, hp0]
    norm_num
  rw [hc]

/-- **Lemma 16.11 of the note, part 3, and Section 6.2 of the bypass note, item 6.** In characteristic `p ≥ 6`, `u ∂_u f = 12 β^2 - 12 f`. So `u ∂_u f = 12 β^2` on `f = 0`. -/
theorem X_mul_pderiv_face_eq [CharP K p] (hp : 6 ≤ p) :
    X 2 * pderiv 2 (face K p) = 12 * X 1 ^ 2 - 12 * face K p := by
  rw [X_mul_pderiv_face_charP K p hp, face]
  ring

/-- **Lemma 16.11 of the note, part 3, the face of `P1` and `P2`.** Let `K` be a field of prime characteristic `p ≥ 6`. At a zero of `f = β^2 + u^{2p-12} t^p (1 + β)^{p-6}` with `β ≠ 0`, `∂_u f ≠ 0`. So `f` has no singular zero on the torus. -/
theorem pderiv_u_face_ne_zero {K : Type*} [Field K] [CharP K p] (hp : p.Prime) (h6 : 6 ≤ p)
    (v : Fin 4 → K) (hβ : v 1 ≠ 0) (hf : eval v (face K p) = 0) :
    eval v (pderiv 2 (face K p)) ≠ 0 := by
  have h := congrArg (eval v) (X_mul_pderiv_face_eq K p h6)
  simp only [map_mul, map_sub, map_pow, eval_X, map_ofNat, hf, mul_zero, sub_zero] at h
  intro h0
  rw [h0, mul_zero] at h
  exact mul_ne_zero (twelve_ne_zero_of_prime p hp (by omega)) (pow_ne_zero 2 hβ) h.symm

/-- **Lemma 16.11 of the note, part 3, the faces that contain the group of `P3`.** `∂_x h_R0^(p) = u^3 (1 + β)^4`, which is not zero on the torus off `β = -1`. -/
theorem pderiv_x_hRPoly : pderiv 0 (hRPoly K p) = X 2 ^ 3 * (1 + X 1) ^ 4 := by
  have h1 : (1 : Fin 4) ≠ 0 := by decide
  have h2 : (2 : Fin 4) ≠ 0 := by decide
  have h3 : (3 : Fin 4) ≠ 0 := by decide
  simp only [hRPoly, map_add, pderiv_mul, pderiv_pow, pderiv_one, pderiv_X_self,
    pderiv_X_of_ne h1, pderiv_X_of_ne h2, pderiv_X_of_ne h3]
  ring

end Lemma1611

end Singularity.T8KernelOneStageBeta
