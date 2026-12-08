/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Algebra.Order.Star.Rat
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.FieldSimp.Lemmas
import Mathlib.Tactic.LinearCombination.Lemmas

/-!
# A cusp family: the finite algebra of handbook Section 12.52

This file is a part of the Lean work on Target T8 of milestone S16 (issue #686). It proves the
arithmetic and the polynomial identities of handbook Section 12.52 (the preparation step), for
the cusp family `g = a^2 - u m - m^3`, `H = g^2 + u m^5` and the weight `w = (4, 3, 2)`. The
coordinates are `u, a, m`, in this order, as the variables `X 0, X 1, X 2`.

**Example 12.52.4, part 1 (the face).** The expansion of `g^2` (`g_sq`); the weights `6, 6, 6` of
`a^2, u m, m^3`, `14` of `u m^5` and `12` of the six exponents of `g^2` (`ex4_weights`); the
differences of the exponents and the plane `w^⊥` (`ex4_differences`, `ex4_normal_ray`); the
coefficient `φ(w) = 4b - 12`, positive if and only if `b ≥ 4` (`ex4_phi`); and the zeros of `g`
on the torus (`ex4_degenerate`).

**Example 12.52.4, part 2 (the singular locus).** The partial derivatives of `H`
(`ex4_pderiv`), the numbers at the candidate point `(16, 0, -4)` (`ex4_candidate`), and
`Sing V(H) = {a = m = 0}` when `2 ≠ 0` (`ex4_singular`).

**Example 12.52.4, part 5, and Exercise 1.** `det M = 1` (`ex4_det`), the chart
`H(t^4 y₂, t^3 y₂, t^2 y₃) = t^12 (g̃^2 + t^2 y₂ y₃^5)` (`ex4_chart`), the characters
`Y = y₂/y₃^2`, `X = y₂^2/y₃^3` and `g̃ = y₃^3 (X - Y - 1)` (`ex4_characters`), and the cross
product `(1, 0, -2) × (0, 2, -3) = (4, 3, 2)` (`ex4_cross`).

**Example 12.52.4, part 6 (not a coset).** The curve `S° = {X = Y + 1}` of `(K^*)^2` is not a
coset of any subgroup when `K` is infinite (`ex4_not_coset`, from `ex4_coset_test`).

**Proposition 12.52.5, part 3.** `H^τ = yt^2 + ε t^2` with `ε = (c₂ + y₂')(c₃ + y₃')^5`, and its
factorization when `ε = δ^2` and `i^2 = -1` (`prop5_germ`).

**Corollary 12.52.6, (H4).** The cases `q_v = -u m` (`cor6_case_um`, `cor6_case_um_ne`) and
`q_v = -m^3` (`cor6_case_m3`), and `(H1)` (`cor6_H1`).

**Remark 12.52.8 and Exercise 6.** `φ_{t+1} ≤ φ_t - 2` and `N ≤ (φ_0 - 1)/2 + 1`
(`rem8_drop`, `rem8_bound`), the equality case `φ_t = φ_0 - 2t` (`exercise_six`), the coefficient
`4b - 14` (`rem8_example`) and the two charts of the blowup (`rem8_chart`).

## What is not here

Nodes, steps, fans, toric varieties, strict transforms and the divisors `D_t, G_t` are not
formalized, so Remark 12.52.1, Propositions 12.52.2 and 12.52.3, parts 3 and 4 of
Example 12.52.4, parts 1 and 2 of Proposition 12.52.5, Remark 12.52.7 and the statements about
schemes are not here. The singular locus is proved for the affine space over a field, as a set of
points. The theorems below are the arithmetic and the identities that the proofs use.

## References

* The handbook, Section 12.52 (Example 12.52.4, Proposition 12.52.5, Corollary 12.52.6,
  Remark 12.52.8 and Exercises 1 and 6).
-/

namespace Singularity.T8PreparationCusp

open MvPolynomial

section Face

variable {R : Type*} [CommRing R]

/-- The polynomial `g = a^2 - u m - m^3`, in the variables `u, a, m`. -/
noncomputable def gPoly : MvPolynomial (Fin 3) R := X 1 ^ 2 - X 0 * X 2 - X 2 ^ 3

/-- The polynomial `H = g^2 + u m^5`. -/
noncomputable def HPoly : MvPolynomial (Fin 3) R := gPoly ^ 2 + X 0 * X 2 ^ 5

/-- **Example 12.52.4, part 1, the expansion.**
`g^2 = a^4 + u^2 m^2 + m^6 - 2 a^2 u m - 2 a^2 m^3 + 2 u m^4`. -/
theorem g_sq (u a m : R) :
    (a ^ 2 - u * m - m ^ 3) ^ 2 =
      a ^ 4 + u ^ 2 * m ^ 2 + m ^ 6 - 2 * a ^ 2 * u * m - 2 * a ^ 2 * m ^ 3 + 2 * u * m ^ 4 := by
  ring

/-- The `w`-weight `⟨w, e⟩` of an exponent `e`. -/
def wt (w e : Fin 3 → ℕ) : ℕ := ∑ j, w j * e j

/-- **Example 12.52.4, part 1, the weights.** At `w = (4, 3, 2)`, `a^2`, `u m` and `m^3` have the
weight `6`, `u m^5` has the weight `14`, and the six exponents `(0, 4, 0)`, `(2, 0, 2)`,
`(0, 0, 6)`, `(1, 2, 1)`, `(0, 2, 3)`, `(1, 0, 4)` of `g^2` have the weight `12`. -/
theorem ex4_weights :
    wt ![4, 3, 2] ![0, 2, 0] = 6 ∧ wt ![4, 3, 2] ![1, 0, 1] = 6 ∧ wt ![4, 3, 2] ![0, 0, 3] = 6 ∧
      wt ![4, 3, 2] ![1, 0, 5] = 14 ∧
      ∀ e ∈ ([![0, 4, 0], ![2, 0, 2], ![0, 0, 6], ![1, 2, 1], ![0, 2, 3], ![1, 0, 4]] :
        List (Fin 3 → ℕ)), wt ![4, 3, 2] e = 12 := by
  decide

/-- **Example 12.52.4, part 1, the plane.** The differences `(0, 4, -6)`, `(2, 0, -4)`,
`(1, 2, -5)`, `(0, 2, -3)`, `(1, 0, -2)` from `(0, 0, 6)` are integer combinations of
`(0, 2, -3)` and `(1, 0, -2)`, and these two are orthogonal to `w`. -/
theorem ex4_differences :
    (![0, 4, -6] : Fin 3 → ℤ) = 2 • ![0, 2, -3] ∧ (![2, 0, -4] : Fin 3 → ℤ) = 2 • ![1, 0, -2] ∧
      (![1, 2, -5] : Fin 3 → ℤ) = ![1, 0, -2] + ![0, 2, -3] ∧
      (![4, 3, 2] : Fin 3 → ℤ) ⬝ᵥ ![0, 2, -3] = 0 ∧ (![4, 3, 2] : Fin 3 → ℤ) ⬝ᵥ ![1, 0, -2] = 0 := by
  decide

/-- **Example 12.52.4, part 1, the normal cone.** A vector `v` on which the exponents of the face
have equal weights, that is, `⟨v, (0, 2, -3)⟩ = ⟨v, (1, 0, -2)⟩ = 0`, is a multiple of `w`. -/
theorem ex4_normal_ray (v : Fin 3 → ℚ) (h1 : v ⬝ᵥ ![0, 2, -3] = 0) (h2 : v ⬝ᵥ ![1, 0, -2] = 0) :
    v = (v 2 / 2) • ![4, 3, 2] := by
  simp [dotProduct, Fin.sum_univ_three] at h1 h2
  funext i
  fin_cases i <;> simp <;> linarith

/-- **Example 12.52.4, part 1, the coefficient.** `φ(w) = b w_u - val(w) = 4b - 12`, and it is
positive if and only if `b ≥ 4`. -/
theorem ex4_phi (b : ℤ) : b * 4 - 12 = 4 * b - 12 ∧ (0 < 4 * b - 12 ↔ 4 ≤ b) := by
  constructor <;> omega

/-- **Example 12.52.4, part 1, degeneracy.** For `a, m` with `m ≠ 0` and `a^2 ≠ m^3`, the point
`u = (a^2 - m^3)/m` is a zero of `g` with `u ≠ 0`, and `d(g^2) = 2 g dg` vanishes there. -/
theorem ex4_degenerate {K : Type*} [Field K] (a m : K) (hm : m ≠ 0) (ham : a ^ 2 ≠ m ^ 3) :
    a ^ 2 - (a ^ 2 - m ^ 3) / m * m - m ^ 3 = 0 ∧ (a ^ 2 - m ^ 3) / m ≠ 0 := by
  refine ⟨?_, div_ne_zero (sub_ne_zero.2 ham) hm⟩
  field_simp
  ring

end Face

section Singular

variable {R : Type*} [CommRing R]

/-- **Example 12.52.4, part 2, the partial derivatives.** `∂_u H = -2 m g + m^5`,
`∂_a H = 4 a g` and `∂_m H = -2 g (u + 3 m^2) + 5 u m^4`. -/
theorem ex4_pderiv :
    pderiv 0 (HPoly : MvPolynomial (Fin 3) R) = -2 * X 2 * gPoly + X 2 ^ 5 ∧
      pderiv 1 (HPoly : MvPolynomial (Fin 3) R) = 4 * X 1 * gPoly ∧
      pderiv 2 (HPoly : MvPolynomial (Fin 3) R) =
        -2 * gPoly * (X 0 + 3 * X 2 ^ 2) + 5 * X 0 * X 2 ^ 4 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [HPoly, gPoly, pderiv_X, Derivation.leibniz_pow] <;> ring

/-- **Example 12.52.4, part 2, the candidate point.** At `u = 16`, `a = 0`, `m = -4`:
`g = 128`, `u + m^2 = 32`, `u + 3 m^2 = 64`, and `∂_m H = -16384 + 20480 = 4096 = 2^12`. -/
theorem ex4_candidate :
    let u : ℤ := 16
    let a : ℤ := 0
    let m : ℤ := -4
    a ^ 2 - u * m - m ^ 3 = 128 ∧ u + m ^ 2 = 32 ∧ u + 3 * m ^ 2 = 64 ∧
      -2 * (a ^ 2 - u * m - m ^ 3) * (u + 3 * m ^ 2) = -16384 ∧ 5 * u * m ^ 4 = 20480 ∧
      -2 * (a ^ 2 - u * m - m ^ 3) * (u + 3 * m ^ 2) + 5 * u * m ^ 4 = 2 ^ 12 := by
  decide

/-- **Example 12.52.4, part 2, the computation.** Over a field with `2 ≠ 0`, the singular points
of `V(H)` are the points of the `u`-axis: `H` and its three partial derivatives vanish at
`(u, a, m)` if and only if `a = m = 0`. -/
theorem ex4_singular_eqs {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (u a m : K) :
    ((a ^ 2 - u * m - m ^ 3) ^ 2 + u * m ^ 5 = 0 ∧
      -2 * m * (a ^ 2 - u * m - m ^ 3) + m ^ 5 = 0 ∧ 4 * a * (a ^ 2 - u * m - m ^ 3) = 0 ∧
      -2 * (a ^ 2 - u * m - m ^ 3) * (u + 3 * m ^ 2) + 5 * u * m ^ 4 = 0) ↔ a = 0 ∧ m = 0 := by
  constructor
  · rintro ⟨hH, hu, ha, hm⟩
    set g := a ^ 2 - u * m - m ^ 3 with hg
    by_cases hg0 : g = 0
    · -- then `H = u m^5` and `∂_u H = m^5`
      rw [hg0] at hu
      have hm5 : m ^ 5 = 0 := by linear_combination hu
      have hm0 : m = 0 := pow_eq_zero_iff (by norm_num) |>.1 hm5
      refine ⟨?_, hm0⟩
      have : a ^ 2 = 0 := by rw [hg0.symm.trans (by rw [hg])]; subst hm0; ring
      exact pow_eq_zero_iff (by norm_num) |>.1 this
    · exfalso
      have h4 : (4 : K) ≠ 0 := by
        have : (4 : K) = 2 * 2 := by norm_num
        rw [this]; exact mul_ne_zero h2 h2
      have ha0 : a = 0 := by
        have : (4 * a) * g = 0 := ha
        rcases mul_eq_zero.1 this with h | h
        · exact (mul_eq_zero.1 h).resolve_left h4
        · exact absurd h hg0
      subst ha0
      have hgm : g = -m * (u + m ^ 2) := by rw [hg]; ring
      have hm0 : m ≠ 0 := by intro h; apply hg0; rw [hgm, h]; ring
      set s := u + m ^ 2 with hs
      -- `∂_u H = m^2 (2 s + m^3)`
      have e1 : 2 * s + m ^ 3 = 0 := by
        have : m ^ 2 * (2 * s + m ^ 3) = 0 := by rw [hgm] at hu; linear_combination hu
        exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero 2 hm0)
      -- `H = m^2 (s^2 + u m^3)`
      have e2 : s ^ 2 + u * m ^ 3 = 0 := by
        have : m ^ 2 * (s ^ 2 + u * m ^ 3) = 0 := by rw [hgm] at hH; linear_combination hH
        exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero 2 hm0)
      -- so `m^3 (m^3 + 4 u) = 0`
      have e3 : m ^ 3 + 4 * u = 0 := by
        have : m ^ 3 * (m ^ 3 + 4 * u) = 0 := by
          linear_combination 4 * e2 + (m ^ 3 - 2 * s) * e1
        exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero 3 hm0)
      have e4 : u = m ^ 2 := by
        have : 2 * (m ^ 2 - u) = 0 := by rw [hs] at e1; linear_combination e1 - e3
        have := (mul_eq_zero.1 this).resolve_left h2
        linear_combination -this
      have hu0 : u ≠ 0 := by rw [e4]; exact pow_ne_zero 2 hm0
      have e5 : m = -4 := by
        have : u * (m + 4) = 0 := by rw [e4] at e3 ⊢; linear_combination e3
        linear_combination (mul_eq_zero.1 this).resolve_left hu0
      have e6 : u = 16 := by rw [e4, e5]; norm_num
      -- `∂_m H = 2^12` at `(16, 0, -4)`
      rw [hg, e5, e6] at hm
      have h12 : (2 : K) ^ 12 = 0 := by linear_combination hm
      exact h2 (pow_eq_zero_iff (by norm_num) |>.1 h12)
  · rintro ⟨rfl, rfl⟩
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

/-- **Example 12.52.4, part 2.** Over a field with `2 ≠ 0`, `Sing V(H)` is the `u`-axis
`{a = m = 0}`: a point `x = (u, a, m)` has `H(x) = 0` and `∂_i H(x) = 0` for each `i` if and only
if `a = m = 0`. -/
theorem ex4_singular {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (x : Fin 3 → K) :
    (eval x (HPoly : MvPolynomial (Fin 3) K) = 0 ∧
      ∀ i, eval x (pderiv i (HPoly : MvPolynomial (Fin 3) K)) = 0) ↔ x 1 = 0 ∧ x 2 = 0 := by
  obtain ⟨d0, d1, d2⟩ := ex4_pderiv (R := K)
  have eH : eval x (HPoly : MvPolynomial (Fin 3) K) =
      (x 1 ^ 2 - x 0 * x 2 - x 2 ^ 3) ^ 2 + x 0 * x 2 ^ 5 := by
    simp only [HPoly, gPoly, map_add, map_mul, map_sub, map_pow, eval_X]
  have e0 : eval x (pderiv 0 (HPoly : MvPolynomial (Fin 3) K)) =
      -2 * x 2 * (x 1 ^ 2 - x 0 * x 2 - x 2 ^ 3) + x 2 ^ 5 := by
    rw [d0]
    simp only [gPoly, map_add, map_mul, map_sub, map_neg, map_pow, eval_X, map_ofNat]
  have e1 : eval x (pderiv 1 (HPoly : MvPolynomial (Fin 3) K)) =
      4 * x 1 * (x 1 ^ 2 - x 0 * x 2 - x 2 ^ 3) := by
    rw [d1]
    simp only [gPoly, map_mul, map_sub, map_pow, eval_X, map_ofNat]
  have e2 : eval x (pderiv 2 (HPoly : MvPolynomial (Fin 3) K)) =
      -2 * (x 1 ^ 2 - x 0 * x 2 - x 2 ^ 3) * (x 0 + 3 * x 2 ^ 2) + 5 * x 0 * x 2 ^ 4 := by
    rw [d2]
    simp only [gPoly, map_add, map_mul, map_sub, map_neg, map_pow, eval_X, map_ofNat]
  rw [← ex4_singular_eqs h2 (x 0) (x 1) (x 2), eH]
  constructor
  · rintro ⟨hH, hd⟩
    exact ⟨hH, e0 ▸ hd 0, e1 ▸ hd 1, e2 ▸ hd 2⟩
  · rintro ⟨hH, h0, h1, h2'⟩
    refine ⟨hH, ?_⟩
    intro i
    fin_cases i
    · show eval x (pderiv 0 (HPoly : MvPolynomial (Fin 3) K)) = 0
      rw [e0]; exact h0
    · show eval x (pderiv 1 (HPoly : MvPolynomial (Fin 3) K)) = 0
      rw [e1]; exact h1
    · show eval x (pderiv 2 (HPoly : MvPolynomial (Fin 3) K)) = 0
      rw [e2]; exact h2'

end Singular

section Chart

variable {R : Type*} [CommRing R]

/-- The matrix `M` of Example 12.52.4, part 5, with the rows `(4, 3, 2)`, `(1, 1, 0)`,
`(0, 0, 1)`. -/
def exM : Matrix (Fin 3) (Fin 3) ℤ := !![4, 3, 2; 1, 1, 0; 0, 0, 1]

/-- **Example 12.52.4, part 5.** `det M = 4 · 1 - 3 · 1 = 1`. -/
theorem ex4_det : exM.det = 1 := by
  rw [exM, Matrix.det_fin_three]
  rfl

/-- **Example 12.52.4, part 5, and Exercise 1.** The columns of `M` give `u = t^4 y₂`,
`a = t^3 y₂`, `m = t^2 y₃`, and `H = t^12 (g̃^2 + t^2 y₂ y₃^5)` with
`g̃ = y₂^2 - y₂ y₃ - y₃^3`. -/
theorem ex4_chart (t y₂ y₃ : R) :
    let u := t ^ 4 * y₂
    let a := t ^ 3 * y₂
    let m := t ^ 2 * y₃
    (a ^ 2 - u * m - m ^ 3) ^ 2 + u * m ^ 5 =
      t ^ 12 * ((y₂ ^ 2 - y₂ * y₃ - y₃ ^ 3) ^ 2 + t ^ 2 * y₂ * y₃ ^ 5) := by
  intro u a m
  simp only [u, a, m]
  ring

/-- **Example 12.52.4, part 5, the characters.** In the chart, `Y = u/m^2 = y₂/y₃^2`,
`X = a^2/m^3 = y₂^2/y₃^3`, and `g̃ = y₃^3 (X - Y - 1)`. -/
theorem ex4_characters {K : Type*} [Field K] (t y₂ y₃ : K) (ht : t ≠ 0) (hy : y₃ ≠ 0) :
    (t ^ 4 * y₂) / (t ^ 2 * y₃) ^ 2 = y₂ / y₃ ^ 2 ∧
      (t ^ 3 * y₂) ^ 2 / (t ^ 2 * y₃) ^ 3 = y₂ ^ 2 / y₃ ^ 3 ∧
      y₂ ^ 2 - y₂ * y₃ - y₃ ^ 3 = y₃ ^ 3 * (y₂ ^ 2 / y₃ ^ 3 - y₂ / y₃ ^ 2 - 1) := by
  refine ⟨?_, ?_, ?_⟩ <;> field_simp

/-- **Example 12.52.4, part 5, the cross product.** The exponents `(1, 0, -2)` of `Y` and
`(0, 2, -3)` of `X` have the cross product `(4, 3, 2) = w`. -/
theorem ex4_cross : crossProduct ![1, 0, -2] ![0, 2, -3] = (![4, 3, 2] : Fin 3 → ℤ) := by
  decide

end Chart

section Coset

variable {K : Type*} [Field K]

/-- The curve `S° = {X = Y + 1}` in the orbit `O_w ≅ (K^*)^2`, with the coordinates `(X, Y)`. -/
def Scirc (K : Type*) [Field K] : Set (Kˣ × Kˣ) := {s | (s.1 : K) = s.2 + 1}

/-- **Example 12.52.4, part 6, the test.** For three points `(y_i + 1, y_i)` of `S°`, the point
`s₁ s₂⁻¹ s₃` has `X - Y - 1 = (y₂ - y₁)(y₃ - y₂)/(y₂(y₂ + 1))`. -/
theorem ex4_coset_test (y₁ y₂ y₃ : K) (h₂ : y₂ ≠ 0) (h₂' : y₂ + 1 ≠ 0) :
    (y₁ + 1) * (y₃ + 1) / (y₂ + 1) - y₁ * y₃ / y₂ - 1 =
      (y₂ - y₁) * (y₃ - y₂) / (y₂ * (y₂ + 1)) := by
  field_simp
  ring

/-- **Example 12.52.4, part 6.** For an infinite field `K`, `S°` is not a coset `g H` of a
subgroup `H` of `(K^*)^2`. A coset is closed under `(s₁, s₂, s₃) ↦ s₁ s₂⁻¹ s₃`, and `S°` is not. -/
theorem ex4_not_coset [Infinite K] (H : Subgroup (Kˣ × Kˣ)) (g : Kˣ × Kˣ) :
    Scirc K ≠ {s | g⁻¹ * s ∈ H} := by
  classical
  intro hS
  -- choose `y₁ ≠ y₂` outside `{0, -1}`
  obtain ⟨y₂, hy₂⟩ := Infinite.exists_notMem_finset ({0, -1} : Finset K)
  obtain ⟨y₁, hy₁⟩ := Infinite.exists_notMem_finset ({0, -1, y₂} : Finset K)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy₁ hy₂
  have hne : ∀ y : K, y ≠ 0 → y ≠ -1 → y + 1 ≠ 0 := fun y _ h h' => h (by linear_combination h')
  let pt : ∀ y : K, y ≠ 0 → y ≠ -1 → Kˣ × Kˣ := fun y h h' =>
    (Units.mk0 (y + 1) (hne y h h'), Units.mk0 y h)
  have hpt : ∀ y h h', pt y h h' ∈ Scirc K := fun y h h' => by simp [Scirc, pt]
  let s₁ := pt y₁ hy₁.1 hy₁.2.1
  let s₂ := pt y₂ hy₂.1 hy₂.2
  have hs : ∀ s, s ∈ Scirc K ↔ g⁻¹ * s ∈ H := fun s => by rw [hS]; rfl
  have h₁ := (hs s₁).1 (hpt y₁ hy₁.1 hy₁.2.1)
  have h₂ := (hs s₂).1 (hpt y₂ hy₂.1 hy₂.2)
  -- `g⁻¹ (s₁ s₂⁻¹ s₁) = (g⁻¹ s₁) (g⁻¹ s₂)⁻¹ (g⁻¹ s₁)`
  have hmem : g⁻¹ * (s₁ * s₂⁻¹ * s₁) ∈ H := by
    have := H.mul_mem (H.mul_mem h₁ (H.inv_mem h₂)) h₁
    convert this using 1
    group
  have hin := (hs _).2 hmem
  simp only [Scirc, Set.mem_ofPred_eq, Prod.fst_mul, Prod.snd_mul, Prod.fst_inv, Prod.snd_inv,
    Units.val_mul, Units.val_inv_eq_inv_val, s₁, s₂, pt, Units.val_mk0] at hin
  have key := ex4_coset_test y₁ y₂ y₁ hy₂.1 (hne y₂ hy₂.1 hy₂.2)
  have hzero : (y₂ - y₁) * (y₁ - y₂) / (y₂ * (y₂ + 1)) = 0 := by
    rw [← key]
    linear_combination hin
  have hd : y₂ * (y₂ + 1) ≠ 0 := mul_ne_zero hy₂.1 (hne y₂ hy₂.1 hy₂.2)
  rw [div_eq_zero_iff] at hzero
  rcases hzero with h | h
  · rcases mul_eq_zero.1 h with h | h
    · exact hy₁.2.2 (by linear_combination -h)
    · exact hy₁.2.2 (by linear_combination h)
  · exact hd h

end Coset

section Germ

variable {R : Type*} [CommRing R]

/-- **Proposition 12.52.5, part 3.** With `h̃ = g̃^2 + t^2 y₂ y₃^5` and `yt = g̃(c + y')`,
`H^τ = h̃(t, c + y') = yt^2 + ε t^2` with `ε = (c₂ + y₂')(c₃ + y₃')^5`. If `ε = δ^2` and `i^2 = -1`,
then `H^τ = (yt + i δ t)(yt - i δ t)`. -/
theorem prop5_germ (t c₂ c₃ y₂ y₃ δ i : R) :
    let yt := (c₂ + y₂) ^ 2 - (c₂ + y₂) * (c₃ + y₃) - (c₃ + y₃) ^ 3
    let ε := (c₂ + y₂) * (c₃ + y₃) ^ 5
    (yt ^ 2 + t ^ 2 * (c₂ + y₂) * (c₃ + y₃) ^ 5 = yt ^ 2 + ε * t ^ 2) ∧
      (ε = δ ^ 2 → i ^ 2 = -1 → yt ^ 2 + ε * t ^ 2 = (yt + i * δ * t) * (yt - i * δ * t)) := by
  intro yt ε
  refine ⟨by ring, fun hε hi => ?_⟩
  rw [hε]
  linear_combination (δ ^ 2 * t ^ 2) * hi

/-- **Corollary 12.52.6, (H1).** `P(x, q) = q^2 + u m^5 = F`. -/
theorem cor6_H1 (u a m : R) :
    (fun s => s ^ 2 + u * m ^ 5) (a ^ 2 - u * m - m ^ 3) = (a ^ 2 - u * m - m ^ 3) ^ 2 + u * m ^ 5 :=
  rfl

/-- `Φ = (-u m)^2 + u m^5`, in the variables `u, m`. -/
noncomputable def phiUM : MvPolynomial (Fin 2) R := (-(X 0 * X 1)) ^ 2 + X 0 * X 1 ^ 5

/-- `Φ = (-m^3)^2 + u m^5`, in the variables `u, m`. -/
noncomputable def phiM3 : MvPolynomial (Fin 2) R := (-(X 1 ^ 3)) ^ 2 + X 0 * X 1 ^ 5

/-- **Corollary 12.52.6, (H4), the case `q_v = -u m`.** `∂_u Φ = m^2 (2u + m^3)` and
`∂_m Φ = u m (2u + 5 m^3)`. -/
theorem cor6_case_um :
    pderiv 0 (phiUM : MvPolynomial (Fin 2) R) = X 1 ^ 2 * (2 * X 0 + X 1 ^ 3) ∧
      pderiv 1 (phiUM : MvPolynomial (Fin 2) R) = X 0 * X 1 * (2 * X 0 + 5 * X 1 ^ 3) := by
  refine ⟨?_, ?_⟩ <;> simp [phiUM, pderiv_X, Derivation.leibniz_pow] <;> ring

/-- **Corollary 12.52.6, (H4), the case `q_v = -u m`, the value.** If `m^3 = -2u`, then
`∂_m Φ = u m (2u + 5 m^3) = -8 u^2 m`, which is not `0` on the torus when `2 ≠ 0`. -/
theorem cor6_case_um_ne {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (u m : K) (hu : u ≠ 0)
    (hm : m ≠ 0) (h : m ^ 3 = -2 * u) :
    u * m * (2 * u + 5 * m ^ 3) = -8 * u ^ 2 * m ∧ -8 * u ^ 2 * m ≠ 0 := by
  refine ⟨by rw [h]; ring, ?_⟩
  have h8 : (-8 : K) ≠ 0 := by
    have : (-8 : K) = -(2 * 2 * 2) := by norm_num
    rw [this, neg_ne_zero]
    exact mul_ne_zero (mul_ne_zero h2 h2) h2
  exact mul_ne_zero (mul_ne_zero h8 (pow_ne_zero 2 hu)) hm

/-- **Corollary 12.52.6, (H4), the case `q_v = -m^3`.** `∂_u Φ = m^5`, which is not `0` on the
torus. -/
theorem cor6_case_m3 : pderiv 0 (phiM3 : MvPolynomial (Fin 2) R) = X 1 ^ 5 := by
  simp [phiM3, pderiv_X]

end Germ

section Chain

/-- **Remark 12.52.8, the drop.** If `φ_{t+1} = φ_t - min(ord, φ_t)` with `ord ≥ 2` and
`φ_{t+1} ≥ 1`, then `min(ord, φ_t) = ord` and `φ_{t+1} ≤ φ_t - 2`. -/
theorem rem8_drop (φ φ' ord : ℤ) (hord : 2 ≤ ord) (h : φ' = φ - min ord φ) (h1 : 1 ≤ φ') :
    min ord φ = ord ∧ φ' ≤ φ - 2 := by
  rcases le_total ord φ with hle | hle
  · rw [min_eq_left hle] at h ⊢
    exact ⟨rfl, by omega⟩
  · rw [min_eq_right hle] at h
    omega

/-- **Remark 12.52.8, the bound.** Let `φ_{t+1} = φ_t - min(ord_t, φ_t)` with `ord_t ≥ 2` for
`t + 1 < N`, and `φ_t ≥ 1` for `t < N` (`S_t` lies in `E_t ⊆ Supp G_t`). Then
`1 ≤ φ_{N-1} ≤ φ_0 - 2(N - 1)`, that is, `N ≤ (φ_0 - 1)/2 + 1`. -/
theorem rem8_bound (φ : ℕ → ℤ) (ord : ℕ → ℤ) (N : ℕ) (hN : 1 ≤ N)
    (hord : ∀ t, t + 1 < N → 2 ≤ ord t)
    (hstep : ∀ t, t + 1 < N → φ (t + 1) = φ t - min (ord t) (φ t))
    (hpos : ∀ t, t < N → 1 ≤ φ t) :
    φ (N - 1) ≤ φ 0 - 2 * (N - 1 : ℕ) ∧ 2 * ((N : ℤ) - 1) ≤ φ 0 - 1 := by
  have key : ∀ t, t < N → φ t ≤ φ 0 - 2 * t := by
    intro t
    induction t with
    | zero => intro _; simp
    | succ t ih =>
      intro ht
      have := (rem8_drop (φ t) (φ (t + 1)) (ord t) (hord t ht) (hstep t ht) (hpos _ ht)).2
      have := ih (by omega)
      push_cast
      linarith
  have h1 := key (N - 1) (by omega)
  refine ⟨h1, ?_⟩
  have h2 := hpos (N - 1) (by omega)
  have : ((N - 1 : ℕ) : ℤ) = (N : ℤ) - 1 := by omega
  rw [this] at h1
  linarith

/-- **Exercise 6 of Section 12.52.** If `ord = 2` at every step and `φ_0` is odd, then
`φ_t = φ_0 - 2t` for `t < N = (φ_0 + 1)/2`, and `φ_{N-1} = 1`: the bound of `rem8_bound` is an
equality. -/
theorem exercise_six (φ : ℕ → ℤ) (N : ℕ) (hodd : φ 0 = 2 * N - 1) (hN : 1 ≤ N)
    (hstep : ∀ t, t + 1 < N → φ (t + 1) = φ t - min 2 (φ t)) :
    (∀ t, t < N → φ t = φ 0 - 2 * t) ∧ φ (N - 1) = 1 := by
  have key : ∀ t, t < N → φ t = φ 0 - 2 * t := by
    intro t
    induction t with
    | zero => intro _; simp
    | succ t ih =>
      intro ht
      have h := ih (by omega)
      rw [hstep t ht, h]
      have : (2 : ℤ) ≤ φ 0 - 2 * t := by rw [hodd]; omega
      rw [min_eq_left this]
      push_cast
      ring
  refine ⟨key, ?_⟩
  rw [key (N - 1) (by omega), hodd]
  have : ((N - 1 : ℕ) : ℤ) = (N : ℤ) - 1 := by omega
  rw [this]
  ring

/-- **Remark 12.52.8, the example.** With `ord = 2` and `φ_0 = 4b - 12 ≥ 4`, one blowup gives
the coefficient `4b - 12 - 2 = 4b - 14`. -/
theorem rem8_example (b : ℤ) (hb : 4 ≤ b) : (4 * b - 12) - min 2 (4 * b - 12) = 4 * b - 14 := by
  rw [min_eq_left (by omega)]
  ring

/-- **Remark 12.52.8, the two charts.** In the chart `yt = t yt₁`, `H^τ = t^2 (yt₁^2 + ε)`; in the
chart `t = yt t₁`, `H^τ = yt^2 (1 + ε t₁^2)`. If `ε ≠ 0` and `2 ≠ 0`, at a zero of `yt₁^2 + ε` the
derivative `2 yt₁` is not `0`, so the strict transform is regular. -/
theorem rem8_chart {K : Type*} [Field K] (t yt yt₁ t₁ ε : K) :
    ((t * yt₁) ^ 2 + ε * t ^ 2 = t ^ 2 * (yt₁ ^ 2 + ε)) ∧
      (yt ^ 2 + ε * (yt * t₁) ^ 2 = yt ^ 2 * (1 + ε * t₁ ^ 2)) ∧
      ((2 : K) ≠ 0 → ε ≠ 0 → yt₁ ^ 2 + ε = 0 → 2 * yt₁ ≠ 0) := by
  refine ⟨by ring, by ring, fun h2 hε h => ?_⟩
  refine mul_ne_zero h2 ?_
  rintro rfl
  apply hε
  linear_combination h

end Chain

end Singularity.T8PreparationCusp
