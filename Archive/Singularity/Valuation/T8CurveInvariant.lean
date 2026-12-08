/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Int
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Singularity.Valuation.T8CleanedFaces

/-!
# An invariant along curves: the finite algebra of handbook Section 12.45

This file is a part of the Lean work on Target T8 of milestone S16 (issue #686). It proves the
arithmetic and the polynomial identities of handbook Section 12.45 (an invariant along curves for
the recursion of Theorem D).

**Theorem 12.45.5, the arithmetic.** For a node with coefficients `φ`, a weight `w` and rays
`ρ_i` with `w = ∑ m_i ρ_i`, put `φ(ρ) = ⟨φ, ρ⟩ - val(ρ)`. If `val` is linear on the combination
(condition (R1)) and `φ(ρ_i) ≥ 0` (condition (R2)), then
`∑_{φ(ρ_i) > 0} φ(ρ_i) m_i = ⟨φ, w⟩ - val(w) ≤ Ψ - val(w)` with `Ψ = ∑_{φ_j > 0} φ_j w_j`, and
equality holds when `φ ≥ 0` (`psi_lift_eq`, `psi_lift_le`, `psi_lift_eq_of_nonneg`; part 2).
If every exponent of `H` has total degree at least `d` and every entry of `w` is at least `1`,
then `val(w) ≥ d` (`le_val_of_le_sum`; part 3), and `Ψ' ≥ 1` when some `φ(ρ_i) > 0` and
`m_i ≥ 1` (`one_le_psi_lift`; part 4). Together, `Ψ' ≤ Ψ - 2` when `d ≥ 2` (`psi_drop_two`).

**Corollary 12.45.6, the arithmetic.** A sequence of integers that drops by at least `2` at each of
`N` steps and ends at a value at least `1` has `2 N ≤ Ψ_0 - 1` (`chain_bound`). So no infinite
sequence of natural numbers drops by `2` at every step (`no_infinite_chain`), and no step is
possible when `Ψ_0 ≤ 2` (`three_le_of_chain`).

**Example 12.45.8.** In characteristic `3`, `(a - u₁)^2 + (u₁ - u₂)^3 = a^2 + a u₁ + u₁^2 + u₁^3 -
u₂^3` (`ex8_h_eq`), the partial derivatives (`ex8_pderiv`), the singular points
(`ex8_singular`), the matrix of the step and its inverse (`ex8_det`, `ex8_inverse`), the chart
(`ex8_chart`), the singular point of `h₁` on `{t = 0}` (`ex8_h1_pderiv`, `ex8_h1_singular`), the
child (`ex8_child`) and the numbers `val(ρ) = 2`, `φ(ρ) = 18`, `Ψ: 20 ↦ 18` (`ex8_numbers`).

**Proposition 12.45.9.** In characteristic `p` odd, for `H₀ = m^p + a^2 + u^p a + u^(2p) a` of
Example 12.41.8: the curve `C` lies on `{y = z = 0}` and has the orders `(1, p, 2)`
(`prop9_curve`, `prop9_curve_orders`); the weights `2p, 2p, 2p, 3p` at `(1, p, 2)` and
`val = 2p` (`prop9_weights`); the chart `H₀(t, t^p A, t^2 M) = t^(2p) (M^p + A^2 + A + t^p A)`
(`prop9_chart`); the unique singular point `(-1/2, 1/4)` on `{t = 0}` (`prop9_pderiv`,
`prop9_singular`); the child `H₁ = M₁^p + A₁^2 + t^p A₁ - t^p/2` (`prop9_child`); the lifted curve
(`prop9_lift`); the weights `p, 2p, 2p, p` at `(1, p, 1)` (`prop9_weights_two`); the face
`(M₁ - t/2)^p` at `(1, w, 1)` with `2w > p` (`prop9_face`, `prop9_face_weights`); and the drops
`b - 2p` and `b - 3p` of `Ψ` (`prop9_drops`). Exercise 2 is `exercise_two`.

## What is not here

The definitions of nodes, steps, formal curves, lifts and the orders `ord_s` are not formalized,
so Definitions 12.45.1, 12.45.3 and 12.45.4, part 1 of Theorem 12.45.5 (the orders of the lift)
and the statements about schemes (Remark 12.45.2, Remark 12.45.11, Proposition 12.45.10) are not
here. The theorems below are the arithmetic and the identities that these proofs use, with the
order of a curve coordinate recorded as a factorization `s^k · (unit)`. Remark 12.45.12 is
computer evidence, and Problem 12.45.13 is open; neither is stated.

## References

* The handbook, Section 12.45 (Theorem 12.45.5, Corollary 12.45.6, Example 12.45.8,
  Proposition 12.45.9 and the exercises), and Example 12.41.8.
-/

namespace Singularity.T8CurveInvariant

open MvPolynomial

section Drop

variable {n k : ℕ}

/-- The sum `∑_{a_j > 0} a_j x_j`. For the coefficients `φ` of a node and the orders `w_C` of a
curve with (H') this is `Ψ_C` (Definition 12.45.3). -/
def psi (a x : Fin n → ℤ) : ℤ := ∑ j, if 0 < a j then a j * x j else 0

/-- The coefficient `φ(ρ) = ⟨φ, ρ⟩ - val(ρ)` of the new divisor of a ray `ρ`. -/
def phiRay (φ : Fin n → ℤ) (val : (Fin n → ℤ) → ℤ) (ρ : Fin n → ℤ) : ℤ := φ ⬝ᵥ ρ - val ρ

/-- If all `a_j ≥ 0`, then `psi a x = ⟨a, x⟩`. -/
theorem psi_eq_dot_of_nonneg {a : Fin n → ℤ} (ha : ∀ j, 0 ≤ a j) (x : Fin n → ℤ) :
    psi a x = a ⬝ᵥ x := by
  unfold psi dotProduct
  refine Finset.sum_congr rfl (fun j _ => ?_)
  split_ifs with h
  · rfl
  · rw [le_antisymm (not_lt.mp h) (ha j), zero_mul]

/-- If all `x_j ≥ 0`, then `⟨a, x⟩ ≤ psi a x`. -/
theorem dot_le_psi (a : Fin n → ℤ) {x : Fin n → ℤ} (hx : ∀ j, 0 ≤ x j) : a ⬝ᵥ x ≤ psi a x := by
  unfold psi dotProduct
  refine Finset.sum_le_sum (fun j _ => ?_)
  split_ifs with h
  · exact le_rfl
  · exact mul_nonpos_of_nonpos_of_nonneg (not_lt.mp h) (hx j)

/-- **Theorem 12.45.5, part 2, the equality.** Let `w = ∑ m_i ρ_i`, and let `val` be linear on this
combination (condition (R1)). If `φ(ρ_i) ≥ 0` for every `i` (condition (R2)), then
`Ψ' = ∑_{φ(ρ_i) > 0} φ(ρ_i) m_i = ⟨φ, w⟩ - val(w)`. -/
theorem psi_lift_eq (φ : Fin n → ℤ) (val : (Fin n → ℤ) → ℤ) (ρ : Fin k → Fin n → ℤ)
    (m : Fin k → ℤ) (hR1 : val (∑ i, m i • ρ i) = ∑ i, m i * val (ρ i))
    (hR2 : ∀ i, 0 ≤ phiRay φ val (ρ i)) :
    psi (fun i => phiRay φ val (ρ i)) m = φ ⬝ᵥ (∑ i, m i • ρ i) - val (∑ i, m i • ρ i) := by
  rw [psi_eq_dot_of_nonneg hR2, hR1, dotProduct_sum]
  unfold phiRay dotProduct
  simp only [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_mul, sub_mul]
  congr 1
  · exact Finset.sum_congr rfl (fun j _ => by ring)
  · ring

/-- **Theorem 12.45.5, part 2, the inequality.** Under the hypotheses of `psi_lift_eq`, and if
the entries of `w` are not negative, `Ψ' ≤ Ψ - val(w)` with `Ψ = psi φ w`. -/
theorem psi_lift_le (φ : Fin n → ℤ) (val : (Fin n → ℤ) → ℤ) (ρ : Fin k → Fin n → ℤ)
    (m : Fin k → ℤ) (hR1 : val (∑ i, m i • ρ i) = ∑ i, m i * val (ρ i))
    (hR2 : ∀ i, 0 ≤ phiRay φ val (ρ i)) (hw : ∀ j, 0 ≤ (∑ i, m i • ρ i) j) :
    psi (fun i => phiRay φ val (ρ i)) m ≤ psi φ (∑ i, m i • ρ i) - val (∑ i, m i • ρ i) := by
  rw [psi_lift_eq φ val ρ m hR1 hR2]
  linarith [dot_le_psi φ hw]

/-- **Theorem 12.45.5, part 2, the case of equality.** If moreover `φ ≥ 0`, then
`Ψ' = Ψ - val(w)`. -/
theorem psi_lift_eq_of_nonneg {φ : Fin n → ℤ} (hφ : ∀ j, 0 ≤ φ j) (val : (Fin n → ℤ) → ℤ)
    (ρ : Fin k → Fin n → ℤ) (m : Fin k → ℤ)
    (hR1 : val (∑ i, m i • ρ i) = ∑ i, m i * val (ρ i))
    (hR2 : ∀ i, 0 ≤ phiRay φ val (ρ i)) :
    psi (fun i => phiRay φ val (ρ i)) m = psi φ (∑ i, m i • ρ i) - val (∑ i, m i • ρ i) := by
  rw [psi_lift_eq φ val ρ m hR1 hR2, psi_eq_dot_of_nonneg hφ]

/-- The function `val(w) = min_{e ∈ S} ⟨w, e⟩` of a nonempty finite set `S` of exponents. -/
def valOf (S : Finset (Fin n → ℕ)) (hS : S.Nonempty) (w : Fin n → ℤ) : ℤ :=
  S.inf' hS (fun e => ∑ j, w j * e j)

/-- **Theorem 12.45.5, part 3.** If every exponent `e` of `H` has `∑ e_j ≥ d` and every entry of `w`
is at least `1`, then `val(w) ≥ d`. -/
theorem le_val_of_le_sum {S : Finset (Fin n → ℕ)} (hS : S.Nonempty) {d : ℕ}
    (hd : ∀ e ∈ S, d ≤ ∑ j, e j) {w : Fin n → ℤ} (hw : ∀ j, 1 ≤ w j) :
    (d : ℤ) ≤ valOf S hS w := by
  unfold valOf
  rw [Finset.le_inf'_iff]
  intro e he
  calc (d : ℤ) ≤ ∑ j, ((e j : ℕ) : ℤ) := by exact_mod_cast hd e he
    _ ≤ ∑ j, w j * e j := by
      refine Finset.sum_le_sum (fun j _ => ?_)
      have : (0 : ℤ) ≤ e j := by positivity
      nlinarith [hw j]

/-- **Theorem 12.45.5, part 4.** If all `φ(ρ_i) ≥ 0` and `m_i ≥ 0`, and some `φ(ρ_i) > 0` has
`m_i ≥ 1`, then `Ψ' ≥ 1`. -/
theorem one_le_psi_lift {a m : Fin k → ℤ} (ha : ∀ i, 0 ≤ a i) (hm : ∀ i, 0 ≤ m i) {i₀ : Fin k}
    (hpos : 0 < a i₀) (hm₀ : 1 ≤ m i₀) : 1 ≤ psi a m := by
  rw [psi_eq_dot_of_nonneg ha]
  unfold dotProduct
  calc (1 : ℤ) ≤ a i₀ * m i₀ := by nlinarith
    _ ≤ ∑ i, a i * m i :=
      Finset.single_le_sum (fun i _ => mul_nonneg (ha i) (hm i)) (Finset.mem_univ i₀)

/-- **Theorem 12.45.5, part 3.** Under the hypotheses of `psi_lift_le`, if `val(w) ≥ 2`, then
`Ψ' ≤ Ψ - 2`. -/
theorem psi_drop_two (φ : Fin n → ℤ) (val : (Fin n → ℤ) → ℤ) (ρ : Fin k → Fin n → ℤ)
    (m : Fin k → ℤ) (hR1 : val (∑ i, m i • ρ i) = ∑ i, m i * val (ρ i))
    (hR2 : ∀ i, 0 ≤ phiRay φ val (ρ i)) (hw : ∀ j, 0 ≤ (∑ i, m i • ρ i) j)
    (hval : 2 ≤ val (∑ i, m i • ρ i)) :
    psi (fun i => phiRay φ val (ρ i)) m ≤ psi φ (∑ i, m i • ρ i) - 2 := by
  linarith [psi_lift_le φ val ρ m hR1 hR2 hw]

end Drop

section Chains

/-- A sequence that drops by at least `2` at each of the first `t` steps has dropped by `2 t`. -/
theorem le_sub_of_drop (Ψ : ℕ → ℤ) (N : ℕ) (hdrop : ∀ t < N, Ψ (t + 1) ≤ Ψ t - 2) :
    ∀ t ≤ N, Ψ t ≤ Ψ 0 - 2 * t := by
  intro t ht
  induction t with
  | zero => simp
  | succ t ih =>
    have h1 := ih (Nat.le_of_succ_le ht)
    have h2 := hdrop t (Nat.lt_of_succ_le ht)
    push_cast
    linarith

/-- **Corollary 12.45.6.** If `Ψ_{t+1} ≤ Ψ_t - 2` for `t < N` and `Ψ_N ≥ 1`, then
`2 N ≤ Ψ_0 - 1`, that is, `N ≤ (Ψ_0 - 1) / 2`. -/
theorem chain_bound (Ψ : ℕ → ℤ) (N : ℕ) (hdrop : ∀ t < N, Ψ (t + 1) ≤ Ψ t - 2)
    (hlast : 1 ≤ Ψ N) : 2 * (N : ℤ) ≤ Ψ 0 - 1 := by
  have := le_sub_of_drop Ψ N hdrop N le_rfl
  linarith

/-- **Corollary 12.45.6, for natural numbers.** If `Ψ_{t+1} + 2 ≤ Ψ_t` for `t < N` and `Ψ_N ≥ 1`,
then `2 N + 1 ≤ Ψ_0`. -/
theorem chain_bound_nat (Ψ : ℕ → ℕ) (N : ℕ) (hdrop : ∀ t < N, Ψ (t + 1) + 2 ≤ Ψ t)
    (hlast : 1 ≤ Ψ N) : 2 * N + 1 ≤ Ψ 0 := by
  have := chain_bound (fun t => (Ψ t : ℤ)) N
    (fun t ht => by
      have := hdrop t ht
      show (Ψ (t + 1) : ℤ) ≤ Ψ t - 2
      omega) (by exact_mod_cast hlast)
  omega

/-- **Corollary 12.45.6.** No sequence of natural numbers drops by at least `2` at every step. -/
theorem no_infinite_chain (Ψ : ℕ → ℕ) : ¬ ∀ t, Ψ (t + 1) + 2 ≤ Ψ t := by
  intro h
  have h1 : ∀ t, Ψ t + 2 * t ≤ Ψ 0 := by
    intro t
    induction t with
    | zero => simp
    | succ t ih => have := h t; omega
  have := h1 (Ψ 0 + 1)
  omega

/-- **Corollary 12.45.6.** If there is a step, `N ≥ 1`, then `Ψ_0 ≥ 3`. So no step follows the
curve when `Ψ_0 ≤ 2`. -/
theorem three_le_of_chain (Ψ : ℕ → ℤ) {N : ℕ} (hN : 1 ≤ N)
    (hdrop : ∀ t < N, Ψ (t + 1) ≤ Ψ t - 2) (hlast : 1 ≤ Ψ N) : 3 ≤ Ψ 0 := by
  have := chain_bound Ψ N hdrop hlast
  have : (1 : ℤ) ≤ N := by exact_mod_cast hN
  linarith

end Chains

section ExampleEight

variable {R : Type*} [CommRing R] [CharP R 3]

theorem charThree_three_eq_zero : (3 : R) = 0 := by exact_mod_cast CharP.cast_eq_zero R 3

/-- **Example 12.45.8, part 1.** In characteristic `3`,
`(a - u₁)^2 + (u₁ - u₂)^3 = a^2 + a u₁ + u₁^2 + u₁^3 - u₂^3`. -/
theorem ex8_h_eq (u₁ u₂ a : R) :
    (a - u₁) ^ 2 + (u₁ - u₂) ^ 3 = a ^ 2 + a * u₁ + u₁ ^ 2 + u₁ ^ 3 - u₂ ^ 3 := by
  linear_combination (-(a * u₁) - u₁ ^ 2 * u₂ + u₁ * u₂ ^ 2) * (charThree_three_eq_zero (R := R))

/-- The polynomial `h = (a - u₁)^2 + (u₁ - u₂)^3` in the variables `X 0 = u₁`, `X 1 = u₂`,
`X 2 = a`. -/
noncomputable def ex8H : MvPolynomial (Fin 3) R := (X 2 - X 0) ^ 2 + (X 0 - X 1) ^ 3

theorem charThree_three_eq_zero_mv : (3 : MvPolynomial (Fin 3) R) = 0 := by
  rw [← map_ofNat C 3, charThree_three_eq_zero, C_0]

omit [CharP R 3] in
/-- The partial derivatives of `h` in any characteristic. -/
theorem ex8_pderiv_general :
    pderiv 0 (ex8H : MvPolynomial (Fin 3) R) = -2 * (X 2 - X 0) + 3 * (X 0 - X 1) ^ 2 ∧
      pderiv 1 (ex8H : MvPolynomial (Fin 3) R) = -3 * (X 0 - X 1) ^ 2 ∧
      pderiv 2 (ex8H : MvPolynomial (Fin 3) R) = 2 * (X 2 - X 0) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [ex8H, pderiv_X, Derivation.leibniz_pow]
  ring

/-- **Example 12.45.8, part 1.** In characteristic `3`, `∂_{u₁} h = -2 (a - u₁)`, `∂_{u₂} h = 0`
and `∂_a h = 2 (a - u₁)`. -/
theorem ex8_pderiv :
    pderiv 0 (ex8H : MvPolynomial (Fin 3) R) = -2 * (X 2 - X 0) ∧
      pderiv 1 (ex8H : MvPolynomial (Fin 3) R) = 0 ∧
      pderiv 2 (ex8H : MvPolynomial (Fin 3) R) = 2 * (X 2 - X 0) := by
  have h := charThree_three_eq_zero_mv (R := R)
  obtain ⟨h0, h1, h2⟩ := ex8_pderiv_general (R := R)
  refine ⟨?_, ?_, h2⟩
  · rw [h0]; linear_combination (X 0 - X 1) ^ 2 * h
  · rw [h1]; linear_combination (-(X 0 - X 1) ^ 2) * h

/-- In a field of characteristic `3`, `2 ≠ 0`. -/
theorem two_ne_zero_three {K : Type*} [Field K] [CharP K 3] : (2 : K) ≠ 0 := by
  intro h
  have h3 := charThree_three_eq_zero (R := K)
  have : (1 : K) = 0 := by linear_combination h3 - h
  exact one_ne_zero this

/-- **Example 12.45.8, part 1.** Over a field of characteristic `3`, a point where `h` and its
partial derivatives vanish has `a = u₁ = u₂`. So `Sing V(h)` is the curve `{a = u₁ = u₂}`, and
the curve `s ↦ (s, s, s)` lies on it. -/
theorem ex8_singular {K : Type*} [Field K] [CharP K 3] (u₁ u₂ a : K)
    (hd : 2 * (a - u₁) = 0) (hh : (a - u₁) ^ 2 + (u₁ - u₂) ^ 3 = 0) : a = u₁ ∧ u₁ = u₂ := by
  have ha : a - u₁ = 0 := (mul_eq_zero.mp hd).resolve_left two_ne_zero_three
  rw [ha] at hh
  have : (u₁ - u₂) ^ 3 = 0 := by simpa using hh
  exact ⟨sub_eq_zero.mp ha, sub_eq_zero.mp (pow_eq_zero_iff (by norm_num) |>.mp this)⟩

omit [CharP R 3] in
/-- **Example 12.45.8, part 1.** The points `(s, s, s)` are zeros of `h` and of its partial
derivatives. -/
theorem ex8_curve (s : R) :
    (s - s) ^ 2 + (s - s) ^ 3 = 0 ∧ 2 * (s - s) = 0 := by
  constructor <;> ring

/-- The matrix of the step of Example 12.45.8, with the rows `(1, 1, 1)`, `(0, 1, 0)`,
`(0, 0, 1)`. -/
def ex8M : Matrix (Fin 3) (Fin 3) ℤ := !![1, 1, 1; 0, 1, 0; 0, 0, 1]

/-- The inverse `N = M⁻¹`, which gives the lift `t = u₁`, `U = u₂ / u₁`, `A = a / u₁`. -/
def ex8N : Matrix (Fin 3) (Fin 3) ℤ := !![1, -1, -1; 0, 1, 0; 0, 0, 1]

/-- **Example 12.45.8, part 3.** The matrix of the step has determinant `1`. -/
theorem ex8_det : ex8M.det = 1 := by
  rw [ex8M, Matrix.det_fin_three]
  rfl

/-- **Exercise 1.** `M N = N M = 1`. The columns of `N` are the exponents of the lift
`t = u₁`, `U = u₁⁻¹ u₂`, `A = u₁⁻¹ a`. -/
theorem ex8_inverse : ex8M * ex8N = 1 ∧ ex8N * ex8M = 1 := by
  constructor <;> decide

omit [CharP R 3] in
/-- **Example 12.45.8, part 3.** The chart `u₁ = t`, `u₂ = t U`, `a = t A` gives
`h = t^2 ((A - 1)^2 + t (1 - U)^3)`. -/
theorem ex8_chart (t U A : R) :
    (t * A - t) ^ 2 + (t - t * U) ^ 3 = t ^ 2 * ((A - 1) ^ 2 + t * (1 - U) ^ 3) := by
  ring

/-- The polynomial `h₁ = (A - 1)^2 + t (1 - U)^3` in the variables `X 0 = t`, `X 1 = U`,
`X 2 = A`. -/
noncomputable def ex8H1 : MvPolynomial (Fin 3) R := (X 2 - 1) ^ 2 + X 0 * (1 - X 1) ^ 3

omit [CharP R 3] in
/-- The partial derivatives of `h₁` in any characteristic. -/
theorem ex8_h1_pderiv_general :
    pderiv 0 (ex8H1 : MvPolynomial (Fin 3) R) = (1 - X 1) ^ 3 ∧
      pderiv 1 (ex8H1 : MvPolynomial (Fin 3) R) = -3 * X 0 * (1 - X 1) ^ 2 ∧
      pderiv 2 (ex8H1 : MvPolynomial (Fin 3) R) = 2 * (X 2 - 1) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [ex8H1, pderiv_X, Derivation.leibniz_pow, Derivation.leibniz]
  ring

/-- **Example 12.45.8, part 3.** In characteristic `3`, `∂_t h₁ = (1 - U)^3`, `∂_U h₁ = 0` and
`∂_A h₁ = 2 (A - 1)`. -/
theorem ex8_h1_pderiv :
    pderiv 0 (ex8H1 : MvPolynomial (Fin 3) R) = (1 - X 1) ^ 3 ∧
      pderiv 1 (ex8H1 : MvPolynomial (Fin 3) R) = 0 ∧
      pderiv 2 (ex8H1 : MvPolynomial (Fin 3) R) = 2 * (X 2 - 1) := by
  have h := charThree_three_eq_zero_mv (R := R)
  obtain ⟨h0, h1, h2⟩ := ex8_h1_pderiv_general (R := R)
  refine ⟨h0, ?_, h2⟩
  rw [h1]; linear_combination (-(X 0 * (1 - X 1) ^ 2)) * h

/-- **Example 12.45.8, part 3.** Over a field of characteristic `3`, the only singular point of
`V(h₁)` on `{t = 0}` is `(U, A) = (1, 1)`. -/
theorem ex8_h1_singular {K : Type*} [Field K] [CharP K 3] (U A : K)
    (hA : 2 * (A - 1) = 0) (ht : (1 - U) ^ 3 = 0) : U = 1 ∧ A = 1 := by
  have h1 : A - 1 = 0 := (mul_eq_zero.mp hA).resolve_left two_ne_zero_three
  have h2 : 1 - U = 0 := pow_eq_zero_iff (by norm_num) |>.mp ht
  exact ⟨(sub_eq_zero.mp h2).symm, sub_eq_zero.mp h1⟩

omit [CharP R 3] in
/-- **Example 12.45.8, part 3.** In the coordinates `U' = U - 1`, `A' = A - 1`, the child is
`A'^2 - t U'^3`, and the lift `(t, U, A) = (s, 1, 1)` of `C` becomes `(s, 0, 0)`. -/
theorem ex8_child (t U' A' : R) :
    ((A' + 1) - 1) ^ 2 + t * (1 - (U' + 1)) ^ 3 = A' ^ 2 - t * U' ^ 3 := by
  ring

/-- **Example 12.45.8, part 5.** The binomial face `A'^2 - t U'^3` has no singular zero on the
torus: its derivative in `A'` is `2 A' ≠ 0`. -/
theorem ex8_child_face {K : Type*} [Field K] [CharP K 3] {A' : K} (hA : A' ≠ 0) :
    2 * A' ≠ 0 :=
  mul_ne_zero two_ne_zero_three hA

/-- **Example 12.45.8, parts 3 and 4.** The numbers of the step: `val(ρ) = 2` for `ρ = (1, 1, 1)`
(the minimum of the weights `2, 2, 2, 3, 3` of the monomials `a^2, a u₁, u₁^2, u₁^3, u₂^3`),
`φ(ρ) = 10 + 10 - 2 = 18`, `Ψ_C = 10 + 10 = 20` and `Ψ_{C'} = 18`. -/
theorem ex8_numbers :
    min (min (min (min (2 : ℤ) 2) 2) 3) 3 = 2 ∧
      phiRay ![10, 10, 0] (fun _ => 2) ![1, 1, 1] = 18 ∧
      psi ![10, 10, 0] ![1, 1, 1] = 20 ∧ psi ![(18 : ℤ)] ![1] = 18 ∧ (18 : ℤ) = 20 - 2 := by
  refine ⟨by norm_num, ?_, ?_, ?_, by norm_num⟩ <;>
    simp [phiRay, psi, dotProduct, Fin.sum_univ_succ]

end ExampleEight

section PropNine

open Singularity.T8CleanedFaces

variable {K : Type*} [Field K] (p : ℕ) [hp : Fact p.Prime] [CharP K p]

/-- In characteristic `p ≠ 2`, `2 ≠ 0`. -/
theorem two_ne_zero_of_ne (hp2 : p ≠ 2) : (2 : K) ≠ 0 := by
  intro h
  have h2 : ((2 : ℕ) : K) = 0 := by exact_mod_cast h
  rw [CharP.cast_eq_zero_iff K p] at h2
  exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp h2)

/-- In characteristic `p`, `2^p = 2`. -/
theorem two_pow_char : (2 : K) ^ p = 2 := by
  have h := map_natCast (frobenius K p) 2
  rw [frobenius_def] at h
  exact_mod_cast h

/-- **Proposition 12.45.9, part 1.** The curve `C: s ↦ (s, -s^p (1 + s^p)/2, s^2 (1 + s)^2/4)`
lies on `{y = z = 0}`, where `y = a + u^p (1 + u^p)/2` and `z = m - u^2 (1 + u)^2/4`, and so on
`V(H₀)`, since `H₀ = y^2 + z^p` (`Singularity.T8CleanedFaces.H0_eq`). -/
theorem prop9_curve (hp2 : p ≠ 2) (s : K) :
    -(s ^ p * (1 + s ^ p)) / 2 + s ^ p * (1 + s ^ p) / 2 = 0 ∧
      s ^ 2 * (1 + s) ^ 2 / 4 - s ^ 2 * (1 + s) ^ 2 / 4 = 0 ∧
      H0 p s (-(s ^ p * (1 + s ^ p)) / 2) (s ^ 2 * (1 + s) ^ 2 / 4) = 0 := by
  have h2 := two_ne_zero_of_ne (K := K) p hp2
  have h4 : (4 : K) ≠ 0 := by
    rw [show (4 : K) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
  refine ⟨by ring, by ring, ?_⟩
  have hd : (4 : K) * (1 / 4) = 1 := by field_simp
  rw [H0_eq p hd]
  have e1 : s ^ 2 * (1 + s) ^ 2 / 4 - s ^ 2 * (1 + s) ^ 2 * (1 / 4) = 0 := by ring
  have e2 : -(s ^ p * (1 + s ^ p)) / 2 + 2 * (1 / 4) * s ^ p * (1 + s ^ p) = 0 := by
    field_simp; ring
  rw [e1, e2, zero_pow hp.out.ne_zero, zero_pow two_ne_zero, add_zero]

/-- **Proposition 12.45.9, part 1.** The coordinates of `C` have the orders `1, p, 2`:
`a(s) = s^p · (-(1 + s^p)/2)` and `m(s) = s^2 · ((1 + s)^2/4)`, where the second factors take the
nonzero values `-1/2` and `1/4` at `s = 0`. So `w_C = (1, p, 2)` and `Ψ_C = b`. -/
theorem prop9_curve_orders (hp2 : p ≠ 2) (s : K) :
    -(s ^ p * (1 + s ^ p)) / 2 = s ^ p * (-(1 + s ^ p) / 2) ∧
      s ^ 2 * (1 + s) ^ 2 / 4 = s ^ 2 * ((1 + s) ^ 2 / 4) ∧
      -(1 + (0 : K) ^ p) / 2 = -(1 / 2) ∧ -(1 / 2 : K) ≠ 0 ∧ (1 + (0 : K)) ^ 2 / 4 = 1 / 4 ∧
      (1 / 4 : K) ≠ 0 := by
  have h2 := two_ne_zero_of_ne (K := K) p hp2
  have h4 : (4 : K) ≠ 0 := by
    rw [show (4 : K) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
  refine ⟨by ring, by ring, ?_, ?_, by ring, ?_⟩
  · rw [zero_pow hp.out.ne_zero]; ring
  · exact neg_ne_zero.mpr (div_ne_zero one_ne_zero h2)
  · exact div_ne_zero one_ne_zero h4

/-- The weight `⟨w, e⟩` of an exponent `e = (e_u, e_a, e_m)`. -/
def wt (w e : Fin 3 → ℕ) : ℕ := ∑ j, w j * e j

omit hp in
/-- **Proposition 12.45.9, part 2.** At the weight `w_C = (1, p, 2)` the monomials `m^p`, `a^2`,
`u^p a` and `u^(2p) a` of `H₀` have the weights `2p, 2p, 2p, 3p`, so `val(w_C) = 2p`. -/
theorem prop9_weights :
    wt ![1, p, 2] ![0, 0, p] = 2 * p ∧ wt ![1, p, 2] ![0, 2, 0] = 2 * p ∧
      wt ![1, p, 2] ![p, 1, 0] = 2 * p ∧ wt ![1, p, 2] ![2 * p, 1, 0] = 3 * p ∧
      min (min (2 * p) (2 * p)) (min (2 * p) (3 * p)) = 2 * p := by
  simp only [wt, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  refine ⟨by ring, by ring, by ring, by ring, by omega⟩

omit hp [CharP K p] in
/-- **Proposition 12.45.9, part 3.** The chart `u = t`, `a = t^p A`, `m = t^2 M` gives
`H₀ = t^(2p) (M^p + A^2 + A + t^p A)`. -/
theorem prop9_chart (t A M : K) :
    H0 p t (t ^ p * A) (t ^ 2 * M) = t ^ (2 * p) * (M ^ p + A ^ 2 + A + t ^ p * A) := by
  simp only [H0]
  ring

/-- The polynomial `h' = M^p + A^2 + A + t^p A` in the variables `X 0 = t`, `X 1 = A`,
`X 2 = M`. -/
noncomputable def prop9H : MvPolynomial (Fin 3) K := X 2 ^ p + X 1 ^ 2 + X 1 + X 0 ^ p * X 1

omit hp in
/-- **Proposition 12.45.9, part 3.** In characteristic `p`, `∂_t h' = 0`, `∂_A h' = 2A + 1 + t^p`
and `∂_M h' = 0`. -/
theorem prop9_pderiv :
    pderiv 0 (prop9H p : MvPolynomial (Fin 3) K) = 0 ∧
      pderiv 1 (prop9H p : MvPolynomial (Fin 3) K) = 2 * X 1 + 1 + X 0 ^ p ∧
      pderiv 2 (prop9H p : MvPolynomial (Fin 3) K) = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [prop9H, pderiv_X, Derivation.leibniz_pow, Derivation.leibniz]

/-- **Proposition 12.45.9, part 3.** Over a field of characteristic `p ≠ 2`, the only singular point
of `V(h')` on `{t = 0}` is `(A, M) = (-1/2, 1/4)`: the conditions `2A + 1 = 0` and
`M^p + A^2 + A = 0` force it, and it satisfies them. -/
theorem prop9_singular (hp2 : p ≠ 2) (A M : K) :
    (2 * A + 1 = 0 ∧ M ^ p + A ^ 2 + A = 0) ↔ (A = -1 / 2 ∧ M = 1 / 4) := by
  have h2 := two_ne_zero_of_ne (K := K) p hp2
  have h4 : (4 : K) ≠ 0 := by
    rw [show (4 : K) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
  have hq : (1 / 4 : K) ^ p = 1 / 4 :=
    pow_char_eq_self_of_four_mul p (by field_simp : (4 : K) * (1 / 4) = 1)
  constructor
  · rintro ⟨hA, hM⟩
    have hA' : A = -1 / 2 := by field_simp; linear_combination hA
    refine ⟨hA', ?_⟩
    have : M ^ p = (1 / 4) ^ p := by
      rw [hq]; rw [hA'] at hM; field_simp at hM ⊢; linear_combination hM
    exact frobenius_inj K p this
  · rintro ⟨rfl, rfl⟩
    refine ⟨by field_simp; ring, ?_⟩
    rw [hq]; field_simp; ring

/-- **Proposition 12.45.9, part 3.** With `A = -1/2 + A₁` and `M = 1/4 + M₁`,
`h' = M₁^p + A₁^2 + t^p A₁ - t^p/2`, which is `H₁`. -/
theorem prop9_child (hp2 : p ≠ 2) (t A₁ M₁ : K) :
    (1 / 4 + M₁) ^ p + (A₁ - 1 / 2) ^ 2 + (A₁ - 1 / 2) + t ^ p * (A₁ - 1 / 2) =
      M₁ ^ p + A₁ ^ 2 + t ^ p * A₁ - t ^ p / 2 := by
  have h2 := two_ne_zero_of_ne (K := K) p hp2
  have h4 : (4 : K) ≠ 0 := by
    rw [show (4 : K) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
  have hq : (1 / 4 : K) ^ p = 1 / 4 :=
    pow_char_eq_self_of_four_mul p (by field_simp : (4 : K) * (1 / 4) = 1)
  rw [add_pow_char, hq]
  field_simp
  ring

/-- **Proposition 12.45.9, part 3.** The lift of `C` is `t = s`, `A = a(s)/s^p = -(1 + s^p)/2`,
`M = m(s)/s^2 = (1 + s)^2/4`, and in the coordinates `A₁ = A + 1/2`, `M₁ = M - 1/4` the lifted
curve is `(s, -s^p/2, s/2 + s^2/4)`. The orders `1, p, 1` of its coordinates are seen from
`-s^p/2 = s^p · (-1/2)` and `s/2 + s^2/4 = s · (1/2 + s/4)`. -/
theorem prop9_lift (hp2 : p ≠ 2) (s : K) :
    -(s ^ p * (1 + s ^ p)) / 2 = s ^ p * (-(1 + s ^ p) / 2) ∧
      s ^ 2 * (1 + s) ^ 2 / 4 = s ^ 2 * ((1 + s) ^ 2 / 4) ∧
      -(1 + s ^ p) / 2 + 1 / 2 = -s ^ p / 2 ∧ (1 + s) ^ 2 / 4 - 1 / 4 = s / 2 + s ^ 2 / 4 ∧
      -s ^ p / 2 = s ^ p * (-1 / 2) ∧ s / 2 + s ^ 2 / 4 = s * (1 / 2 + s / 4) := by
  have h2 := two_ne_zero_of_ne (K := K) p hp2
  have h4 : (4 : K) ≠ 0 := by
    rw [show (4 : K) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
  refine ⟨by ring, by ring, by ring, ?_, by ring, by ring⟩
  field_simp
  ring

omit hp in
/-- **Proposition 12.45.9, part 4.** At the weight `w_{C'} = (1, p, 1)`, in the coordinates
`(t, A₁, M₁)`, the monomials `M₁^p`, `A₁^2`, `t^p A₁` and `t^p` of `H₁` have the weights
`p, 2p, 2p, p`, so `val(w_{C'}) = p`. -/
theorem prop9_weights_two :
    wt ![1, p, 1] ![0, 0, p] = p ∧ wt ![1, p, 1] ![0, 2, 0] = 2 * p ∧
      wt ![1, p, 1] ![p, 1, 0] = 2 * p ∧ wt ![1, p, 1] ![p, 0, 0] = p ∧
      min (min p (2 * p)) (min (2 * p) p) = p := by
  simp only [wt, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  refine ⟨by ring, by ring, by ring, by ring, by omega⟩

omit hp in
/-- **Proposition 12.45.9, part 5.** At the weight `(1, w, 1)` the monomials `M₁^p`, `A₁^2`,
`t^p A₁` and `t^p` have the weights `p, 2w, p + w, p`. If `2w > p`, the minimum `p` is attained
only by `M₁^p` and `t^p`. -/
theorem prop9_face_weights (w : ℕ) (hw : p < 2 * w) :
    wt ![1, w, 1] ![0, 0, p] = p ∧ wt ![1, w, 1] ![0, 2, 0] = 2 * w ∧
      wt ![1, w, 1] ![p, 1, 0] = p + w ∧ wt ![1, w, 1] ![p, 0, 0] = p ∧
      p < 2 * w ∧ p < p + w := by
  simp only [wt, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  refine ⟨by ring, by ring, by ring, by ring, hw, by omega⟩

/-- **Proposition 12.45.9, part 5.** In characteristic `p`, the face `M₁^p - t^p/2` is
`(M₁ - t/2)^p`. -/
theorem prop9_face (t M₁ : K) : M₁ ^ p - t ^ p / 2 = (M₁ - t / 2) ^ p := by
  rw [sub_pow_char, div_pow, two_pow_char (K := K)]

/-- **Proposition 12.45.9, parts 2 and 4.** The drops of `Ψ` with `φ = (b)`: the first step has the
single ray with `m = 1` and `φ(ρ) = b - 2p`, so `Ψ` goes from `b` to `b - 2p`; the second has
`φ(ρ) = (b - 2p) - p`, so `Ψ` goes to `b - 3p`. -/
theorem prop9_drops (b : ℤ) (q : ℕ) (hb : 3 * (q : ℤ) < b) :
    psi ![b] ![1] = b ∧ psi ![b - 2 * q] ![1] = b - 2 * q ∧
      psi ![(b - 2 * q) - q] ![1] = b - 3 * q := by
  have h1 : 0 < b := by omega
  have h2 : 0 < b - 2 * q := by omega
  have h3 : 0 < b - 2 * q - q := by omega
  refine ⟨?_, ?_, ?_⟩ <;> simp only [psi, Fin.sum_univ_one, Matrix.cons_val_zero] <;> omega

/-- **Exercise 2.** For `p = 3`, `M = 1/4` solves `M^3 = 1/4` in `𝔽_3`, because `1/4 = 1`
there. -/
theorem exercise_two : (1 / 4 : ZMod 3) = 1 ∧ (1 / 4 : ZMod 3) ^ 3 = 1 / 4 := by
  have h4 : (4 : ZMod 3) = 1 := by decide
  have h : (1 / 4 : ZMod 3) = 1 := by rw [h4, div_one]
  exact ⟨h, by rw [h, one_pow]⟩

end PropNine

end Singularity.T8CurveInvariant
