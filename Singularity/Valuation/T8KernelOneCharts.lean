/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T8KernelOneCaseR
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.ZMod.Basic

/-!
# The chart identities of case (R) of the kernel K1

This file is a part of the Lean work on Target T8 of milestone S16 (issue #686). It proves the polynomial identities of the charts that the research note on Core R of the kernel K1 uses in Sections 11 to 14. Each identity is a substitution into `f_0 = z^p + (w^2 - y^3)^2` or into `F_R = f_0 + x w^5`, and is proved by `ring`. The file does not state anything about blowups as an axiom: it only gives the algebra that the charts of the note use.

## Main definitions and results

* `base`, `full`, `aeval_caseRBase`, `aeval_caseRPoly`: `f_0` and `F_R` as functions on a commutative ring, and their relation to `caseRBase` and `caseRPoly` of `T8KernelOneCaseR`.
* `chart_ell3`, `chart_ell3_square`, `chart_ell3_blowup`, `chart_ell3_blowup_two`: Lemma 11.4 of the note. The chart `y = e^2 t`, `w = e^3 t^2`, `z = e^2 t z_1` near `ℓ3`, and the blowup of `V(e, S)` with `S = (t - 1) t^3`.
* `chart_Q`, `chart_Q_ell2`: Lemma 11.4b. The chart `y = z' w_1 y_1`, `w = z' w_1^2`, `z = z' w_1`, and the chart `w_1 = e T`, `z' = e` of the blowup of `ℓ2`.
* `chart_PW`: the `w`-chart `y = z y_1`, `w = z^2 w_2` at the point `P_W`.
* `chart_corner`: Lemma 11.6, the corner recursion `p ↦ p - 12`.
* `local_form_cusp`: Lemma 12.3. If `w^2 = χ y^3`, then `f_0 = z^p + y^6 (χ - 1)^2`.
* `chart_mtwo_A`, `chart_mtwo_B`: Lemma 12.5. The chart `t = u_1 u_2`, `t' = u_3`, `s = u_1^i u_2^{i+1}` of the `m = 2` steps.
* `chart_B1_t`, `chart_B1_s`: Lemma 12.7, state `B1`. The two charts of the `m = 1` step.
* `chart_bad_point`: Lemma 13.1. The chart `t = t_1`, `s = t_1 s_1` of the `m = 1` step, with the transforms `t_1^2 (v t_1^{a-2} t_2^{a2} + s_1^2)` and `t_1 t_2^{b2}`.
* `trinomial_det`: Lemma 13.2. The three exponent vectors of `h = v t^a t'^{a2} + s^2 + x' t t'^{b2}` are linearly independent: a `3 × 3` minor has determinant `2a`.
* `cuspPoly`, `cusp_singular_iff`: Lemma 11.5, part 2, with the fix of the referee. The curve `s^2 + t^α` with `α ≥ 1` is singular at the origin if and only if `α ≥ 2`.
* `one_add_pow_four`, `coeff_ne_zero_seven`, `pderiv_X_pow_seven`: Lemma 14.4. The coefficients `4, 6, 4, 1` of `(1 + β)^4` are not `0` mod 7, and the derivative of `t^7` is `0` in characteristic 7.
* `chart_W0`, `hR0_eq`, `chart_W`, `chart_W'`: Lemma 14.5. The charts `W0` and `W'` at `R0` and `R'`, with the local equations `h_R0` and `h_R'`.

## The corrections of the referees

* Lemma 11.5, part 2: the referee of Section 11 (item H6) shows that the curve on `E_ν` is bad if and only if `α ≥ 2`, not `α ≥ 1`. Here `cusp_singular_iff` is the local computation: for `α = 1` the curve `s^2 + t` is smooth at the origin.
* Lemma 14.4: the referee of Section 14 (fix F2.1) restricts the statement to the cones `τ` with `M(τ)` not empty, where the face polynomial is the initial form `in_w(h)`. The identities here do not depend on this fix. The note remarks that the proof never uses the derivative in `t`, and `pderiv_X_pow_seven` records why: `∂(t^7)/∂t = 0` in characteristic 7.

## References

* The research note on Core R of the kernel K1, Lemmas 11.4, 11.4b, 11.5, 11.6, 12.3, 12.5, 12.7, 13.1 and 13.2.
* The research note on small `b` for Core R, Lemmas 14.4 and 14.5.
* The referee reports on Sections 11, 12 and 13 of the first note and on Section 14 of the second note.
* The handbook, Volume 9, Section 12.16, items 12.16.68 to 12.16.81, and Section 12.22.
-/

open MvPolynomial

namespace Singularity.T8KernelOneCharts

open Singularity.T8KernelOneCaseR

section Functions

variable {R : Type*} [CommRing R]

/-- The function `f_0 = z^p + (w^2 - y^3)^2` on a commutative ring. -/
def base (p : ℕ) (y w z : R) : R := z ^ p + (w ^ 2 - y ^ 3) ^ 2

/-- The function `F_R = z^p + (w^2 - y^3)^2 + x w^5` on a commutative ring. -/
def full (p : ℕ) (x y w z : R) : R := base p y w z + x * w ^ 5

/-- The polynomial `caseRBase` evaluates to `base`. -/
theorem aeval_caseRBase (K : Type*) [CommRing K] [Algebra K R] (p : ℕ) (x y w z : R) :
    aeval ![x, y, w, z] (caseRBase K p) = base p y w z := by
  simp [caseRBase, base]

/-- The polynomial `caseRPoly` evaluates to `full`. -/
theorem aeval_caseRPoly (K : Type*) [CommRing K] [Algebra K R] (p : ℕ) (x y w z : R) :
    aeval ![x, y, w, z] (caseRPoly K p) = full p x y w z := by
  simp [caseRPoly, full, base]

end Functions

section Section11

variable {R : Type*} [CommRing R]

/-- **Lemma 11.4 of the note, the chart near `ℓ3`.** For `p ≥ 6`, in the chart `y = e^2 t`, `w = e^3 t^2`, `z = e^2 t z_1`, `f_0 = e^12 t^6 A_3` with `A_3 = e^{2p-12} t^{p-6} z_1^p + (t - 1)^2`, and `w^5 = e^12 t^6 · e^3 t^4`. -/
theorem chart_ell3 {p : ℕ} (hp : 6 ≤ p) (e t z₁ : R) :
    base p (e ^ 2 * t) (e ^ 3 * t ^ 2) (e ^ 2 * t * z₁) =
        e ^ 12 * t ^ 6 * (e ^ (2 * p - 12) * t ^ (p - 6) * z₁ ^ p + (t - 1) ^ 2) ∧
      (e ^ 3 * t ^ 2) ^ 5 = e ^ 12 * t ^ 6 * (e ^ 3 * t ^ 4) := by
  obtain ⟨n, rfl⟩ : ∃ n, p = n + 6 := ⟨p - 6, by omega⟩
  rw [show 2 * (n + 6) - 12 = 2 * n by omega, show n + 6 - 6 = n by omega]
  refine ⟨?_, by ring⟩
  unfold base
  ring

/-- **Lemma 11.4 of the note, the form with `S` and `Z`.** With `S = (t - 1) t^3` and `Z = t z_1`, `t^6 A_3 = e^{2p-12} Z^p + S^2`. -/
theorem chart_ell3_square {p : ℕ} (hp : 6 ≤ p) (e t z₁ : R) :
    t ^ 6 * (e ^ (2 * p - 12) * t ^ (p - 6) * z₁ ^ p + (t - 1) ^ 2) =
      e ^ (2 * p - 12) * (t * z₁) ^ p + ((t - 1) * t ^ 3) ^ 2 := by
  obtain ⟨n, rfl⟩ : ∃ n, p = n + 6 := ⟨p - 6, by omega⟩
  rw [show 2 * (n + 6) - 12 = 2 * n by omega, show n + 6 - 6 = n by omega]
  ring

/-- **Lemma 11.4 of the note, the blowup of `V(e, S)`, the chart `S = e S_1`.** For `p ≥ 7`, `e^{2p-12} Z^p + (e S_1)^2 = e^2 (e^{2p-14} Z^p + S_1^2)`. -/
theorem chart_ell3_blowup {p : ℕ} (hp : 7 ≤ p) (e Z S₁ : R) :
    e ^ (2 * p - 12) * Z ^ p + (e * S₁) ^ 2 = e ^ 2 * (e ^ (2 * p - 14) * Z ^ p + S₁ ^ 2) := by
  obtain ⟨n, rfl⟩ : ∃ n, p = n + 7 := ⟨p - 7, by omega⟩
  rw [show 2 * (n + 7) - 12 = 2 * n + 2 by omega, show 2 * (n + 7) - 14 = 2 * n by omega]
  ring

/-- **Lemma 11.4 of the note, the blowup of `V(e, S)`, the chart `e = S_1 e_2`.** For `p ≥ 8`, `(S_1 e_2)^{2p-14} Z^p + S_1^2 = S_1^2 (1 + S_1^{2p-16} e_2^{2p-14} Z^p)`. -/
theorem chart_ell3_blowup_two {p : ℕ} (hp : 8 ≤ p) (e₂ Z S₁ : R) :
    (S₁ * e₂) ^ (2 * p - 14) * Z ^ p + S₁ ^ 2 =
      S₁ ^ 2 * (1 + S₁ ^ (2 * p - 16) * e₂ ^ (2 * p - 14) * Z ^ p) := by
  obtain ⟨n, rfl⟩ : ∃ n, p = n + 8 := ⟨p - 8, by omega⟩
  rw [show 2 * (n + 8) - 14 = 2 * n + 2 by omega, show 2 * (n + 8) - 16 = 2 * n by omega]
  ring

/-- **Lemma 11.4b of the note, the chart at `Q`.** For `p ≥ 6`, in the chart `y = z' w_1 y_1`, `w = z' w_1^2`, `z = z' w_1`, `f_0 = z'^4 w_1^6 A_2` with `A_2 = w_1^{p-6} z'^{p-4} + (w_1 - z' y_1^3)^2`, and `w^5 = z'^4 w_1^6 · z' w_1^4`. -/
theorem chart_Q {p : ℕ} (hp : 6 ≤ p) (z' w₁ y₁ : R) :
    base p (z' * w₁ * y₁) (z' * w₁ ^ 2) (z' * w₁) =
        z' ^ 4 * w₁ ^ 6 * (w₁ ^ (p - 6) * z' ^ (p - 4) + (w₁ - z' * y₁ ^ 3) ^ 2) ∧
      (z' * w₁ ^ 2) ^ 5 = z' ^ 4 * w₁ ^ 6 * (z' * w₁ ^ 4) := by
  obtain ⟨n, rfl⟩ : ∃ n, p = n + 6 := ⟨p - 6, by omega⟩
  rw [show n + 6 - 6 = n by omega, show n + 6 - 4 = n + 2 by omega]
  refine ⟨?_, by ring⟩
  unfold base
  ring

/-- **Lemma 11.4b of the note, the blowup of `ℓ2`.** For `p ≥ 6`, in the chart `w_1 = e T`, `z' = e`, `A_2 = e^2 (e^{2p-12} T^{p-6} + (T - Y^3)^2)` and `B_2 = z' w_1^4 = e^2 · e^3 T^4`. -/
theorem chart_Q_ell2 {p : ℕ} (hp : 6 ≤ p) (e T Y : R) :
    (e * T) ^ (p - 6) * e ^ (p - 4) + (e * T - e * Y ^ 3) ^ 2 =
        e ^ 2 * (e ^ (2 * p - 12) * T ^ (p - 6) + (T - Y ^ 3) ^ 2) ∧
      e * (e * T) ^ 4 = e ^ 2 * (e ^ 3 * T ^ 4) := by
  obtain ⟨n, rfl⟩ : ∃ n, p = n + 6 := ⟨p - 6, by omega⟩
  rw [show n + 6 - 6 = n by omega, show n + 6 - 4 = n + 2 by omega,
    show 2 * (n + 6) - 12 = 2 * n by omega]
  constructor <;> ring

/-- **Section 11.4 of the note, the point `P_W`.** For `p ≥ 6`, in the chart `y = z y_1`, `w = z^2 w_2`, `f_0 = z^6 (z^{p-6} + (z w_2^2 - y_1^3)^2)` and `w^5 = z^6 · z^4 w_2^5`. -/
theorem chart_PW {p : ℕ} (hp : 6 ≤ p) (z y₁ w₂ : R) :
    base p (z * y₁) (z ^ 2 * w₂) z = z ^ 6 * (z ^ (p - 6) + (z * w₂ ^ 2 - y₁ ^ 3) ^ 2) ∧
      (z ^ 2 * w₂) ^ 5 = z ^ 6 * (z ^ 4 * w₂ ^ 5) := by
  obtain ⟨n, rfl⟩ : ∃ n, p = n + 6 := ⟨p - 6, by omega⟩
  rw [show n + 6 - 6 = n by omega]
  refine ⟨?_, by ring⟩
  unfold base
  ring

/-- **Lemma 11.6 of the note, the corner recursion `p ↦ p - 12`.** For `p ≥ 12`, in the corner chart `y = Z^2 Y`, `w = Z^3 W`, `z = Z`, `f_0 = Z^12 (Z^{p-12} + (W^2 - Y^3)^2)` and `w^5 = Z^12 · Z^3 W^5`. So the chart is the same problem with `p - 12` in place of `p`, and an extra factor `Z^3` in `B`. -/
theorem chart_corner {p : ℕ} (hp : 12 ≤ p) (Z Y W : R) :
    base p (Z ^ 2 * Y) (Z ^ 3 * W) Z = Z ^ 12 * base (p - 12) Y W Z ∧
      (Z ^ 3 * W) ^ 5 = Z ^ 12 * (Z ^ 3 * W ^ 5) := by
  obtain ⟨n, rfl⟩ : ∃ n, p = n + 12 := ⟨p - 12, by omega⟩
  rw [show n + 12 - 12 = n by omega]
  refine ⟨?_, by ring⟩
  unfold base
  ring

end Section11

section Section12

variable {R : Type*} [CommRing R]

/-- **Lemma 12.3 of the note, the character `χ = w^2 / y^3`.** If `w^2 = χ y^3`, then `f_0 = z^p + y^6 (χ - 1)^2`. -/
theorem local_form_cusp (p : ℕ) {y w z χ : R} (h : w ^ 2 = χ * y ^ 3) :
    base p y w z = z ^ p + y ^ 6 * (χ - 1) ^ 2 := by
  unfold base
  rw [h]
  ring

/-- **Lemma 12.5 of the note, the `m = 2` steps, the `A` side.** In the chart `t = u_1 u_2`, `t' = u_3`, `s = u_1^i u_2^{i+1}`, with `α ≥ 2i + 2`, `v t^α t'^α' + s^2 = u_1^{2i} u_2^{2i+2} (v u_1^{α-2i} u_2^{α-2i-2} u_3^α' + 1)`. -/
theorem chart_mtwo_A {α α' i : ℕ} (h : 2 * i + 2 ≤ α) (v u₁ u₂ u₃ : R) :
    v * (u₁ * u₂) ^ α * u₃ ^ α' + (u₁ ^ i * u₂ ^ (i + 1)) ^ 2 =
      u₁ ^ (2 * i) * u₂ ^ (2 * i + 2) *
        (v * u₁ ^ (α - 2 * i) * u₂ ^ (α - 2 * i - 2) * u₃ ^ α' + 1) := by
  obtain ⟨n, rfl⟩ : ∃ n, α = n + 2 * i + 2 := ⟨α - 2 * i - 2, by omega⟩
  rw [show n + 2 * i + 2 - 2 * i - 2 = n by omega, show n + 2 * i + 2 - 2 * i = n + 2 by omega]
  ring

/-- **Lemma 12.5 of the note, the `m = 2` steps, the `B` side.** In the same chart, with `β ≥ 2i + 2`, `t^β t'^β' = u_1^{2i} u_2^{2i+2} · u_1^{β-2i} u_2^{β-2i-2} u_3^β'`. -/
theorem chart_mtwo_B {β β' i : ℕ} (h : 2 * i + 2 ≤ β) (u₁ u₂ u₃ : R) :
    (u₁ * u₂) ^ β * u₃ ^ β' =
      u₁ ^ (2 * i) * u₂ ^ (2 * i + 2) * (u₁ ^ (β - 2 * i) * u₂ ^ (β - 2 * i - 2) * u₃ ^ β') := by
  obtain ⟨n, rfl⟩ : ∃ n, β = n + 2 * i + 2 := ⟨β - 2 * i - 2, by omega⟩
  rw [show n + 2 * i + 2 - 2 * i - 2 = n by omega, show n + 2 * i + 2 - 2 * i = n + 2 by omega]
  ring

/-- **Lemma 12.7 of the note, state `B1`, the chart `t = t_2 s`.** For `x ≥ 1`, `A = v t^x + s^2` and `B = t` become `s (v t_2^x s^{x-1} + s)` and `s · t_2`. After the common factor `s` is removed, the pair is `(v t_2^x s^{x-1} + s, t_2)`, and `A` restricted to `{t_2 = 0}` is `s`. -/
theorem chart_B1_t {x : ℕ} (hx : 1 ≤ x) (v t₂ s : R) :
    v * (t₂ * s) ^ x + s ^ 2 = s * (v * t₂ ^ x * s ^ (x - 1) + s) ∧ t₂ * s = s * t₂ := by
  obtain ⟨n, rfl⟩ : ∃ n, x = n + 1 := ⟨x - 1, by omega⟩
  rw [show n + 1 - 1 = n by omega]
  constructor <;> ring

/-- **Lemma 12.7 of the note, state `B1`, the chart `s = t s'`.** For `x ≥ 1`, `A = v t^x + s^2` and `B = t` become `t (v t^{x-1} + t s'^2)` and `t · 1`. After the common factor `t` is removed, the new `B` is a unit. -/
theorem chart_B1_s {x : ℕ} (hx : 1 ≤ x) (v t s' : R) :
    v * t ^ x + (t * s') ^ 2 = t * (v * t ^ (x - 1) + t * s' ^ 2) := by
  obtain ⟨n, rfl⟩ : ∃ n, x = n + 1 := ⟨x - 1, by omega⟩
  rw [show n + 1 - 1 = n by omega]
  ring

end Section12

section Section13

variable {R : Type*} [CommRing R]

/-- **Lemma 13.1 of the note, the bad point after `std`.** For `a ≥ 2`, in the chart `t = t_1`, `t' = t_2`, `s = t_1 s_1`, `A = v t^a t'^{a2} + s^2` becomes `t_1^2 (v t_1^{a-2} t_2^{a2} + s_1^2)`, and `B = t t'^{b2}` becomes `t_1 t_2^{b2}`. After the common factor `t_1` is removed, `A_1` has order at least `2` at the origin. -/
theorem chart_bad_point {a a₂ : ℕ} (ha : 2 ≤ a) (v t₁ t₂ s₁ : R) :
    v * t₁ ^ a * t₂ ^ a₂ + (t₁ * s₁) ^ 2 = t₁ ^ 2 * (v * t₁ ^ (a - 2) * t₂ ^ a₂ + s₁ ^ 2) := by
  obtain ⟨n, rfl⟩ : ∃ n, a = n + 2 := ⟨a - 2, by omega⟩
  rw [show n + 2 - 2 = n by omega]
  ring

/-- **Lemma 13.2 of the note, the trinomial is non-degenerate.** The exponent vectors `(0, a, a2, 0)`, `(0, 0, 0, 2)` and `(1, 1, b2, 0)` of the three monomials of `h = v t^a t'^{a2} + s^2 + x' t t'^{b2}` in `(x', t, t', s)` are linearly independent: the minor on the coordinates `(x', t, s)` has determinant `2a`, which is not `0` for `a ≥ 1`. -/
theorem trinomial_det (a : ℚ) :
    Matrix.det !![0, a, 0; 0, 0, 2; 1, 1, 0] = 2 * a := by
  rw [Matrix.det_fin_three]
  simp
  ring

end Section13

section Cusp

variable (K : Type*) [CommRing K]

/-- The curve `s^2 + t^α` in `K[s, t]`, with `s = X 0` and `t = X 1`. On the cusp plane the curve on `E_ν` has this local form, with `α = pc - 12k` (Lemma 11.5, part 2). -/
noncomputable def cuspPoly (α : ℕ) : MvPolynomial (Fin 2) K := X 0 ^ 2 + X 1 ^ α

/-- The value of `∂/∂t (s^2 + t^α)` at the origin is `α · 0^(α-1)`. -/
theorem eval_pderiv_cuspPoly (α : ℕ) :
    eval 0 (pderiv 1 (cuspPoly K α)) = (α : K) * 0 ^ (α - 1) := by
  simp [cuspPoly, Derivation.leibniz_pow, pderiv_X]

/-- **Lemma 11.5 of the note, part 2, with the fix of the referee.** Let `α ≥ 1`. The curve `s^2 + t^α` passes through the origin, its derivative in `s` is `0` there, and its derivative in `t` is `0` there if and only if `α ≥ 2`. So it is singular at the origin if and only if `α ≥ 2`, that is `pc ≥ 12k + 2`. -/
theorem cusp_singular_iff [Nontrivial K] {α : ℕ} (hα : 1 ≤ α) :
    eval 0 (cuspPoly K α) = 0 ∧ eval 0 (pderiv 0 (cuspPoly K α)) = 0 ∧
      (eval 0 (pderiv 1 (cuspPoly K α)) = 0 ↔ 2 ≤ α) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [cuspPoly, map_add, map_pow, eval_X, Pi.zero_apply]
    rw [zero_pow two_ne_zero, zero_pow (by omega), add_zero]
  · simp [cuspPoly, Derivation.leibniz_pow, pderiv_X]
  · rw [eval_pderiv_cuspPoly]
    rcases Nat.lt_or_ge α 2 with h2 | h2
    · obtain rfl : α = 1 := by omega
      simp
    · rw [zero_pow (by omega), mul_zero]
      simp [h2]

end Cusp

section Section14

variable {R : Type*} [CommRing R]

/-- **Lemma 14.4 of the note, the binomial.** `(1 + β)^4 = 1 + 4β + 6β^2 + 4β^3 + β^4`. -/
theorem one_add_pow_four (β : R) : (1 + β) ^ 4 = 1 + 4 * β + 6 * β ^ 2 + 4 * β ^ 3 + β ^ 4 := by
  ring

/-- **Lemma 14.4 of the note, the coefficients.** The coefficients `4, 6, 4, 1` of the monomials `P3 β^k` are not `0` mod 7. -/
theorem coeff_ne_zero_seven : (4 : ZMod 7) ≠ 0 ∧ (6 : ZMod 7) ≠ 0 ∧ (1 : ZMod 7) ≠ 0 := by
  decide

/-- **Lemma 14.4 of the note, why the derivative in `t` is not used.** In characteristic 7, `∂(t^7)/∂t = 0`. -/
theorem pderiv_X_pow_seven {σ : Type*} (i : σ) :
    pderiv i (X i ^ 7 : MvPolynomial σ (ZMod 7)) = 0 := by
  have h7 : ((7 : ℕ) : MvPolynomial σ (ZMod 7)) = 0 := by
    rw [← map_natCast (C : ZMod 7 →+* MvPolynomial σ (ZMod 7)) 7, ZMod.natCast_self, map_zero]
  rw [Derivation.leibniz_pow, pderiv_X_self, nsmul_eq_mul, h7, zero_mul]

/-- **Lemma 14.5 of the note, the chart `W0` at `R0`.** For `p = 7`, in the chart `y = a^2 b`, `w = a^3 b^2`, `z = a^2 b c`, `F_R = a^12 b^6 (a^2 b c^7 + (b - 1)^2 + x a^3 b^4)`. -/
theorem chart_W0 (x a b c : R) :
    full 7 x (a ^ 2 * b) (a ^ 3 * b ^ 2) (a ^ 2 * b * c) =
      a ^ 12 * b ^ 6 * (a ^ 2 * b * c ^ 7 + (b - 1) ^ 2 + x * (a ^ 3 * b ^ 4)) := by
  unfold full base
  ring

/-- **Lemma 14.5 of the note, part 1.** With `b = 1 + β`, `u = a` and `t = c`, the chart `W0` gives `F_R = u^12 (1 + β)^6 h_R0` with `h_R0 = β^2 + u^2 t^7 (1 + β) + x u^3 (1 + β)^4`, and `y = u^2 (1 + β)`. -/
theorem hR0_eq (x β u t : R) :
    full 7 x (u ^ 2 * (1 + β)) (u ^ 3 * (1 + β) ^ 2) (u ^ 2 * (1 + β) * t) =
      u ^ 12 * (1 + β) ^ 6 *
        (β ^ 2 + u ^ 2 * t ^ 7 * (1 + β) + x * u ^ 3 * (1 + β) ^ 4) := by
  unfold full base
  ring

/-- **Lemma 14.5 of the note, the chart `W`.** For `p = 7`, in the chart `y = a^6 b c^2`, `w = a^9 b^2 c^3`, `z = a^5 b c^2`, `F_R = a^35 b^6 c^12 (a (b - 1)^2 + b c^2 + x a^10 b^4 c^3)`. -/
theorem chart_W (x a b c : R) :
    full 7 x (a ^ 6 * b * c ^ 2) (a ^ 9 * b ^ 2 * c ^ 3) (a ^ 5 * b * c ^ 2) =
      a ^ 35 * b ^ 6 * c ^ 12 * (a * (b - 1) ^ 2 + b * c ^ 2 + x * (a ^ 10 * b ^ 4 * c ^ 3)) := by
  unfold full base
  ring

/-- **Lemma 14.5 of the note, part 2, the chart `W'` at `R'`.** With `c = t u`, `b = 1 + β` and `a = u`, `F_R = u^48 t^12 (1 + β)^6 h_R'` with `h_R' = β^2 + u t^2 (1 + β) + x u^12 t^3 (1 + β)^4`, and `y = u^8 t^2 (1 + β)`. -/
theorem chart_W' (x β u t : R) :
    full 7 x (u ^ 6 * (1 + β) * (t * u) ^ 2) (u ^ 9 * (1 + β) ^ 2 * (t * u) ^ 3)
        (u ^ 5 * (1 + β) * (t * u) ^ 2) =
      u ^ 48 * t ^ 12 * (1 + β) ^ 6 *
        (β ^ 2 + u * t ^ 2 * (1 + β) + x * u ^ 12 * t ^ 3 * (1 + β) ^ 4) ∧
      u ^ 6 * (1 + β) * (t * u) ^ 2 = u ^ 8 * t ^ 2 * (1 + β) := by
  unfold full base
  constructor <;> ring

end Section14

end Singularity.T8KernelOneCharts
