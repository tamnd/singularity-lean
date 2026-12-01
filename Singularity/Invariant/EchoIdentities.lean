/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.Ring

/-!
# The echo identities: the algebra of Sections 3.62 to 3.66

This file proves the parts with the tag [P] of Sections 3.62, 3.64, 3.65 and 3.66 of Volume 9 of
the handbook (research notes 118, 120, 121 and 122) that are algebra, and Lemma 3.51.3 (Lemma 114.1
of research note 114). The sections follow the route
`ξ_0 → N_1 → 2 → 3 → ξ_1 → N_2 → 6 → 7 → ξ_2` of a germ `z^6 + ∑ a_i z^(6-i)` for `p = 3`.

## The model of the coefficients

A monomial `y_0^e_0 y_1^e_1 y_2^e_2` is an exponent `Expo`. The coefficients of all `a_i` at a
point are a function `Coeffs k = ℕ → Expo → k`: `a i e` is the coefficient of `y^e` in `a_i`.
The file models three maps of the route on the coefficients.

* The `λ`-point (the formula (G1), (F2)): `lamPoint l a` gives the `b_i` at the `λ`-point, before
  the translation. The monomial `x^m` of `a_i` gives the pieces
  `binom(m_2, r) λ^(m_2 - r) y^(|m| - i, m_1, r)` in `b_i`.
* The translation (65.1): `translate s b` gives
  `a_j = ∑_r binom(6 - j + r, r) b_(j-r) (s y_0 y_1)^r`, with `b_0 = 1` (`withOne`, `shiftBy`).
* The cycle (F1), (3.51.1): the hypothesis `HCycle a aX` says that `aX` at `ξ_1` is the image of
  `a` at `N_1` under the injective map `f ↦ (|f| - 2i, f_1, |f| + f_1 + f_2 - 3i)`.

The hypotheses on the supports are `HypA` (the bound (A) at `ξ_0`: `e_0 ≥ i/5` and `e_2 ≥ i/2`),
`SlopeGe` (`δ(N_1) ≥ 7/3`: `3|f| ≥ 7i`) and `MuZeroGe` (`f_0 ≥ i` at `N_1`, part of (H)).

## What is proved

1. **Lemma 3.51.3 (Lemma 114.1).** The exponent map `T` is the cycle map at `(n - i, b, r)`
   (`expT_eq_cyc`), with the inverse `expTInv` (`expTInv_expT`, `expT_expTInv`), so it is injective
   (`expT_injective`). The map of `x_0^a x_1^b t^r` (`expCoord`) is the cycle map at
   `(a + b + r - i, b, r)` (`expCoord_eq_cyc`), with the inverse `expCoordInv`
   (`expCoordInv_expCoord`, `expCoord_expCoordInv`, `expCoord_injective`), and the sum of its
   entries is `2a + 6b + 5r - 7i` (`expCoord_sum`). The sum of the entries of `T` and the difference
   of its last and first entry are `expT_sum` and `expT_last_sub_first`. The slope formula
   `s' = 2s + 4u_1 + 3ρ - 7` is `slope_expT`, with `slope_expT_sub_fix` and `u_diff_expT`. The
   fixed points are `expT_eq_self_iff`, with the example `expT_F`. The cycle map has the inverse
   `cycInv` (`cycInv_cyc`, `cyc_cycInv`).
2. **The translation in characteristic `3` (65.1), (G2).** The sextic identity `sextic_translate`
   and its form over each commutative ring `sextic_translate_general`. The coefficient form for
   each `j` is `translate_one`, ..., `translate_six`. The identity (64.1) is `a6_sub_t_a5`.
3. **Lemma 3.62.2.** The six coefficients `[b_i]_(i+1, i+1, 0)` at `N_2` (`b_220`, `b_330`,
   `b_440`, `b_550`, `b_660`, `b_770`), and the images at `ξ_1` (`xi1_142`, `xi1_263`,
   `xi1_274`).
4. **Lemma 3.62.3.** `[a_3]_340(N_1) = 0` (`n1_340`), `[a_4]_450(N_1) = λ^2 [a_4]_152`
   (`n1_450`), `[a_6]_671(N_1) = 2 λ s^2 [a_4]_152` (`n1_671`), and `[a_6]_671(N_1) = 0` when
   `δ(N_1) ≥ 7/3` and `λ ≠ 0` (`n1_671_eq_zero`).
5. **Theorem 3.62.4 and Remark 3.62.5.** The three-term formula `gamma_three_terms`, the echo
   identity `γ_2 = s' λ'^3 π` (`gamma_echo`), and the polynomial `π` (`pi_formula`).
6. **Lemma 3.62.10 and Proposition 3.62.11 (`p = 5`).** The chart map and its order
   (`chartY0_order`, `chartY0_injective`), the image at `N_5` and its `(1, 2, 2)`-value
   (`n5_image`, `v122_n5_image`, `v122_test_iff`), and the three parts of the breaker squeeze
   (`squeeze_a10`, `crossTerm_S`, `crossTerm_breaker`, `squeeze_cases`).
7. **Section 3.64.** Definition 3.64.3 (`cyc_850`, `cyc_960`, `cyc_660`, `pieceZero_353`,
   `pieceZero_363`). Proposition 3.64.4: (E1) `echo_E1`, (E2) `n2_650`, (E3) `n2_660`, and the
   formula for `ρ` (`rho_formula`). Lemma 3.64.5 (`rise_bound_N2`, `rise_ineq_iff`), Lemma 3.64.6
   (1) (`small_e2_cases`), and Corollary 3.64.7 (`delta_pairs`, `delta_N2_cases`,
   `delta_eta_bound`).
8. **Section 3.65.** Lemma 3.65.2 (2) (`f4_order`, `two_L_sub_one_eq`), Lemma 3.65.3 (1) and (2)
   (`psi_piece`, `psi_pure`, `phi_bound`), Lemma 3.65.3 (3) (`a3_330`, `b_110`,
   `phi_witness`), and Proposition 3.65.4 (1) to (4) (`psi_650`, `psi_760`, `echo_N2`, `echo_X`,
   `n2_650_n1`, `echo_rho`).
9. **Section 3.66.** Lemma 3.66.2 (`n1_220`, `n1_221`, `n1_441`, `n1_552`, `xi0_121_eq_zero`,
   `xi0_242_eq_zero`, `n1_221_eq_zero`, `n1_552_eq_zero`), Proposition 3.66.3 (`M_formula`,
   `n2_650_eq_rho_M`), Theorem 3.66.4 (`cancelled_subcase`, `cancelled_subcase_M`,
   `slope_witnesses`, `psi_540`, `delta_N2_bounds`, `delta_N2_three_fifths`, `two_L_sub_one_le`),
   and Proposition 3.66.7 (3) and (5) (`climb_bound`, `climb_depth_three_halves`,
   `climb_depth_four_thirds`, `climb_depth_seven_fifths`, `climb_depth_seven_sixths`,
   `climb_one_step`).

## What is not proved

* The geometric parts: that the points are on a branch of Rule 61.9', the preparation (T) and the
  hypothesis (H), the values of `δ`, `μ` and `ω` as invariants, and the choice of the centers. The
  file takes the maps (G1), (65.1) and (F1) as models of the steps and the support conditions as
  hypotheses. The bounds on `δ` are stated for numbers with the relations of the proofs.
* Corollary 3.62.7, Corollary 3.64.2, Proposition 3.64.1, Theorem 3.65.5, Proposition 3.65.6,
  Corollary 3.66.6 and Proposition 3.66.7 (1), (2) and (4), whose proofs use the rule and the
  geometry of the steps. Lemma 3.66.8 and Lemma 3.66.9 are about the search programs.
* The parts with the tag [C]: Propositions 3.62.6, 3.62.8, 3.62.9 and 3.62.13, Propositions 3.64.8
  and 3.64.9, Propositions 3.65.7 to 3.65.9, and Propositions 3.66.5, 3.66.10 and 3.66.11.

## References

* The handbook, Volume 9, Section 3.51 (Lemma 3.51.3), Section 3.62, Section 3.64, Section 3.65 and
  Section 3.66.
* Research notes 114, 118, 120, 121 and 122, and their checks.
-/

namespace Singularity.EchoIdentities

/-! ### Part A: the exponent maps -/

section ExponentMaps

/-- The cycle map (3.51.1), (F1): `f ↦ (|f| - 2i, f_1, |f| + f_1 + f_2 - 3i)`. -/
def cyc (i f₀ f₁ f₂ : ℤ) : ℤ × ℤ × ℤ :=
  (f₀ + f₁ + f₂ - 2 * i, f₁, f₀ + 2 * f₁ + 2 * f₂ - 3 * i)

/-- The inverse of the cycle map: `(A, B, C) ↦ (2A - C + i, B, C - A - B + i)`. -/
def cycInv (i A B C : ℤ) : ℤ × ℤ × ℤ :=
  (2 * A - C + i, B, C - A - B + i)

theorem cycInv_cyc (i f₀ f₁ f₂ : ℤ) :
    cycInv i (cyc i f₀ f₁ f₂).1 (cyc i f₀ f₁ f₂).2.1 (cyc i f₀ f₁ f₂).2.2 = (f₀, f₁, f₂) := by
  ext <;> simp only [cyc, cycInv] <;> ring

theorem cyc_cycInv (i A B C : ℤ) :
    cyc i (cycInv i A B C).1 (cycInv i A B C).2.1 (cycInv i A B C).2.2 = (A, B, C) := by
  ext <;> simp only [cyc, cycInv] <;> ring

/-- The exponent map `T(n, b, r) = (n + b + r - 3i, b, n + 2b + 2r - 4i)` of Lemma 3.51.3 (1). -/
def expT (i n b r : ℤ) : ℤ × ℤ × ℤ :=
  (n + b + r - 3 * i, b, n + 2 * b + 2 * r - 4 * i)

/-- The inverse of `T`: `b = B`, `r = C - A - b + i` and `n = A - b - r + 3i`. -/
def expTInv (i A B C : ℤ) : ℤ × ℤ × ℤ :=
  (A - B - (C - A - B + i) + 3 * i, B, C - A - B + i)

/-- Lemma 3.51.3 (1): `T` is the cycle map at `(n - i, b, r)`. -/
theorem expT_eq_cyc (i n b r : ℤ) : expT i n b r = cyc i (n - i) b r := by
  ext <;> simp only [expT, cyc] <;> ring

theorem expTInv_expT (i n b r : ℤ) :
    expTInv i (expT i n b r).1 (expT i n b r).2.1 (expT i n b r).2.2 = (n, b, r) := by
  ext <;> simp only [expT, expTInv] <;> ring

theorem expT_expTInv (i A B C : ℤ) :
    expT i (expTInv i A B C).1 (expTInv i A B C).2.1 (expTInv i A B C).2.2 = (A, B, C) := by
  ext <;> simp only [expT, expTInv] <;> ring

/-- Lemma 3.51.3 (1): `T` is injective, so the images of different pieces do not cancel. -/
theorem expT_injective (i n b r n' b' r' : ℤ) (h : expT i n b r = expT i n' b' r') :
    n = n' ∧ b = b' ∧ r = r' := by
  simp only [expT, Prod.mk.injEq] at h
  omega

/-- The map of Lemma 3.51.3 (2) on `x_0^a x_1^b t^r`:
`(a + 2b + 2r - 3i, b, a + 3b + 3r - 4i)`. -/
def expCoord (i a b r : ℤ) : ℤ × ℤ × ℤ :=
  (a + 2 * b + 2 * r - 3 * i, b, a + 3 * b + 3 * r - 4 * i)

/-- The inverse of `expCoord`: `r = C - A - B + i` and `a = A - 2B - 2r + 3i`. -/
def expCoordInv (i A B C : ℤ) : ℤ × ℤ × ℤ :=
  (A - 2 * B - 2 * (C - A - B + i) + 3 * i, B, C - A - B + i)

/-- Lemma 3.51.3 (2): the map is the cycle map at `(a + b + r - i, b, r)`. -/
theorem expCoord_eq_cyc (i a b r : ℤ) : expCoord i a b r = cyc i (a + b + r - i) b r := by
  ext <;> simp only [expCoord, cyc] <;> ring

theorem expCoordInv_expCoord (i a b r : ℤ) :
    expCoordInv i (expCoord i a b r).1 (expCoord i a b r).2.1 (expCoord i a b r).2.2 =
      (a, b, r) := by
  ext <;> simp only [expCoord, expCoordInv] <;> ring

theorem expCoord_expCoordInv (i A B C : ℤ) :
    expCoord i (expCoordInv i A B C).1 (expCoordInv i A B C).2.1 (expCoordInv i A B C).2.2 =
      (A, B, C) := by
  ext <;> simp only [expCoord, expCoordInv] <;> ring

theorem expCoord_injective (i a b r a' b' r' : ℤ) (h : expCoord i a b r = expCoord i a' b' r') :
    a = a' ∧ b = b' ∧ r = r' := by
  simp only [expCoord, Prod.mk.injEq] at h
  omega

/-- Lemma 3.51.3 (2): the total degree of the image is `2a + 6b + 5r - 7i`. -/
theorem expCoord_sum (i a b r : ℤ) :
    (expCoord i a b r).1 + (expCoord i a b r).2.1 + (expCoord i a b r).2.2 =
      2 * a + 6 * b + 5 * r - 7 * i := by
  simp only [expCoord]
  ring

/-- Lemma 3.51.3 (3): the total degree of `T(n, b, r)` is `2n + 4b + 3r - 7i`. -/
theorem expT_sum (i n b r : ℤ) :
    (expT i n b r).1 + (expT i n b r).2.1 + (expT i n b r).2.2 = 2 * n + 4 * b + 3 * r - 7 * i := by
  simp only [expT]
  ring

/-- Lemma 3.51.3 (3): the last entry minus the first entry of `T(n, b, r)` is `b + r - i`. -/
theorem expT_last_sub_first (i n b r : ℤ) : (expT i n b r).2.2 - (expT i n b r).1 = b + r - i := by
  simp only [expT]
  ring

/-- Lemma 3.51.3 (3): the slope of the image is `s' = 2s + 4u_1 + 3ρ - 7`, with `s = n/i`,
`u_1 = b/i` and `ρ = r/i`. -/
theorem slope_expT (i n b r : ℚ) (hi : i ≠ 0) :
    (2 * n + 4 * b + 3 * r - 7 * i) / i = 2 * (n / i) + 4 * (b / i) + 3 * (r / i) - 7 := by
  field_simp

/-- Lemma 3.51.3 (3): `s' - s^* = 2(s - s^*)` with `s^* = 7 - 4u_1 - 3ρ`. -/
theorem slope_expT_sub_fix (s u₁ ρ : ℚ) :
    (2 * s + 4 * u₁ + 3 * ρ - 7) - (7 - 4 * u₁ - 3 * ρ) = 2 * (s - (7 - 4 * u₁ - 3 * ρ)) := by
  ring

/-- Lemma 3.51.3 (3): `u_2' - u_0' = u_1 + ρ - 1`. -/
theorem u_diff_expT (i n b r : ℚ) (hi : i ≠ 0) :
    (n + 2 * b + 2 * r - 4 * i) / i - (n + b + r - 3 * i) / i = b / i + r / i - 1 := by
  have h : (n + 2 * b + 2 * r - 4 * i) / i - (n + b + r - 3 * i) / i = (b + r - i) / i := by
    ring
  rw [h, sub_div, add_div, div_self hi]

/-- Lemma 3.51.3 (4): the fixed points of `T`. -/
theorem expT_eq_self_iff (i e₀ e₁ e₂ r : ℤ) :
    expT i (e₀ + e₁ + e₂) e₁ r = (e₀, e₁, e₂) ↔
      e₀ + e₁ + e₂ = 7 * i - 4 * e₁ - 3 * r ∧ e₀ = 4 * i - 3 * e₁ - 2 * r ∧
        e₂ = 3 * i - 2 * e₁ - r := by
  constructor
  · intro h
    have h₁ := congrArg Prod.fst h
    have h₃ := congrArg (fun p => p.2.2) h
    simp only [expT] at h₁ h₃
    refine ⟨?_, ?_, ?_⟩ <;> omega
  · rintro ⟨h₁, h₂, h₃⟩
    ext <;> simp only [expT] <;> omega

/-- Lemma 3.51.3 (4): `F = x_0 x_1^3 x_2^2` in `a_3` with the piece `r = 1` is fixed. -/
theorem expT_F : expT 3 (1 + 3 + 2) 3 1 = (1, 3, 2) := by
  norm_num [expT]

/-- Definition 3.64.3: the cycle map sends `(8, 5, 0)` to `(3, 5, 3)` in `a_5`. -/
theorem cyc_850 : cyc 5 8 5 0 = (3, 5, 3) := by norm_num [cyc]

/-- Definition 3.64.3: the cycle map sends `(9, 6, 0)` to `(3, 6, 3)` in `a_6`. -/
theorem cyc_960 : cyc 6 9 6 0 = (3, 6, 3) := by norm_num [cyc]

/-- Lemma 3.64.6: the cycle map sends `(6, 6, 0)` to `(2, 6, 3)` in `a_5`. -/
theorem cyc_660 : cyc 5 6 6 0 = (2, 6, 3) := by norm_num [cyc]

/-- The piece `0` at the `λ`-point: `e ↦ (|e| - i, e_1, 0)`. -/
def pieceZero (i e₀ e₁ e₂ : ℤ) : ℤ × ℤ × ℤ :=
  (e₀ + e₁ + e₂ - i, e₁, 0)

/-- Definition 3.64.3: the piece `0` of `(3, 5, 3)` is `(6, 5, 0)`, of the slope `11/5`. -/
theorem pieceZero_353 :
    pieceZero 5 3 5 3 = (6, 5, 0) ∧ ((6 + 5 + 0 : ℚ) / 5 = 11 / 5) := by
  refine ⟨by norm_num [pieceZero], by norm_num⟩

/-- Definition 3.64.3: the piece `0` of `(3, 6, 3)` is `(6, 6, 0)`, of the slope `2`. -/
theorem pieceZero_363 :
    pieceZero 6 3 6 3 = (6, 6, 0) ∧ ((6 + 6 + 0 : ℚ) / 6 = 2) := by
  refine ⟨by norm_num [pieceZero], by norm_num⟩

/-- The map (G3) from `N_2` to the point `7`: `ψ_i(f) = (|f| - 2i, f_1, f_2)`. -/
def psi (i f₀ f₁ f₂ : ℤ) : ℤ × ℤ × ℤ :=
  (f₀ + f₁ + f₂ - 2 * i, f₁, f₂)

/-- The ratio `φ(e) = e_0 + 3e_1 + e_2 - 3i` at `ξ_1` (Definition 3.65.1). -/
def phi (i e₀ e₁ e₂ : ℤ) : ℤ :=
  e₀ + 3 * e₁ + e₂ - 3 * i

/-- Lemma 3.65.3 (1): the piece `r'` of `x^e` in `a_(i')`, moved by the translation term with
`r`, has `e_0 + e_1 = φ(e) + r + r'` and `e_2 = r'` after `ψ_(i' + r)`. -/
theorem psi_piece (i' r r' e₀ e₁ e₂ : ℤ) :
    (psi (i' + r) (e₀ + e₁ + e₂ - i' + r) (e₁ + r) r').1 +
        (psi (i' + r) (e₀ + e₁ + e₂ - i' + r) (e₁ + r) r').2.1 = phi i' e₀ e₁ e₂ + r + r' ∧
      (psi (i' + r) (e₀ + e₁ + e₂ - i' + r) (e₁ + r) r').2.2 = r' := by
  refine ⟨?_, rfl⟩
  simp only [psi, phi]
  ring

/-- Lemma 3.65.3 (1): the pure translation term gives `ψ_i(i, i, 0) = (0, i, 0)`. -/
theorem psi_pure (i : ℤ) : psi i i i 0 = (0, i, 0) := by
  ext <;> simp only [psi] <;> ring

/-- Lemma 3.65.3 (2): if `m ≤ 1`, `φ ≥ m i'` and `r ≥ 0`, then `φ + r + r' ≥ m (i' + r) + r'`. -/
theorem phi_bound (m φ i' r r' : ℚ) (hm : m ≤ 1) (hφ : m * i' ≤ φ) (hr : 0 ≤ r) :
    m * (i' + r) + r' ≤ φ + r + r' := by
  nlinarith [mul_nonneg (sub_nonneg.2 hm) hr]

/-- Proposition 3.65.4 (1): `ψ_5(6, 5, 0) = (1, 5, 0)`, with `|e|/i = 6/5`. -/
theorem psi_650 : psi 5 6 5 0 = (1, 5, 0) ∧ ((1 + 5 + 0 : ℚ) / 5 = 6 / 5) :=
  ⟨by norm_num [psi], by norm_num⟩

/-- Proposition 3.65.4 (1): `ψ_6(7, 6, 0) = (1, 6, 0)`, with `|e|/i = 7/6`. -/
theorem psi_760 : psi 6 7 6 0 = (1, 6, 0) ∧ ((1 + 6 + 0 : ℚ) / 6 = 7 / 6) :=
  ⟨by norm_num [psi], by norm_num⟩

/-- Theorem 3.66.4 (2): `ψ_4(5, 4, 0) = (1, 4, 0)`, with `|e|/i = 5/4`. -/
theorem psi_540 : psi 4 5 4 0 = (1, 4, 0) ∧ ((1 + 4 + 0 : ℚ) / 4 = 5 / 4) :=
  ⟨by norm_num [psi], by norm_num⟩

/-- The map (F4) from the point `7` to `ξ_2`: `e ↦ (e_0, e_1, |e| - i)`. -/
def f4 (i e₀ e₁ e₂ : ℤ) : ℤ × ℤ × ℤ :=
  (e₀, e₁, e₀ + e₁ + e₂ - i)

/-- (F4): the image of `e` has the order `2(e_0 + e_1) + e_2 - i`, so `2|e| - i` if `e_2 = 0`
(Lemma 3.65.2 (2)). -/
theorem f4_order (i e₀ e₁ e₂ : ℤ) :
    (f4 i e₀ e₁ e₂).1 + (f4 i e₀ e₁ e₂).2.1 + (f4 i e₀ e₁ e₂).2.2 = 2 * (e₀ + e₁) + e₂ - i := by
  simp only [f4]
  ring

/-- Lemma 3.65.2 (2): if `|e| = L i`, then `(2|e| - i)/i = 2L - 1`. -/
theorem two_L_sub_one_eq (L i : ℚ) (hi : i ≠ 0) : (2 * (L * i) - i) / i = 2 * L - 1 := by
  field_simp

end ExponentMaps

/-! ### Part B: the numeric bounds -/

section Bounds

/-- Lemma 3.64.5 (1): a rise needs `δ(N_2) - 1 > 5/3 - μ_2(ξ_1)`, so `δ(N_2) > 8/3 - μ_2 ≥ 2`. -/
theorem rise_bound_N2 (δ μ : ℚ) (h : 5 / 3 - μ < δ - 1) (hμ : μ ≤ 2 / 3) :
    8 / 3 - μ < δ ∧ 2 ≤ 8 / 3 - μ := by
  constructor <;> linarith

/-- Lemma 3.64.5 (2): `8/3 - e_2/i < (n - i + e_1)/i` if and only if `11i < 3(n + e_1 + e_2)`. -/
theorem rise_ineq_iff (n e₁ e₂ i : ℚ) (hi : 0 < i) :
    8 / 3 - e₂ / i < (n - i + e₁) / i ↔ 11 * i < 3 * (n + e₁ + e₂) := by
  rw [lt_div_iff₀ hi, sub_mul, div_mul_cancel₀ _ hi.ne']
  constructor <;> intro h <;> linarith

/-- Lemma 3.64.6 (1): the monomials `f` at `N_1` with `f_0 ≥ i`, `3|f| ≥ 7i` whose image `e` at
`ξ_1` has `3e_2 < 2i` and `3(|e| + e_1 + e_2) > 11i` are `(8, 5, 0)` and `(6, 6, 0)` in `a_5`. -/
theorem small_e2_cases (i f₀ f₁ f₂ : ℤ) (hi₁ : 1 ≤ i) (hi₆ : i ≤ 6) (hf₁ : 0 ≤ f₁) (hf₂ : 0 ≤ f₂)
    (h₀ : i ≤ f₀) (hd : 7 * i ≤ 3 * (f₀ + f₁ + f₂))
    (hb : 3 * (cyc i f₀ f₁ f₂).2.2 < 2 * i)
    (hc : 11 * i <
      3 * ((cyc i f₀ f₁ f₂).1 + 2 * (cyc i f₀ f₁ f₂).2.1 + 2 * (cyc i f₀ f₁ f₂).2.2)) :
    i = 5 ∧ ((f₀ = 8 ∧ f₁ = 5 ∧ f₂ = 0) ∨ (f₀ = 6 ∧ f₁ = 6 ∧ f₂ = 0)) := by
  simp only [cyc] at hb hc
  interval_cases i <;> omega

/-- Corollary 3.64.7 (1): the fractions `m/i` with `1 ≤ i ≤ 6` in `(31/15, 11/5]`. -/
theorem delta_pairs (i m : ℤ) (hi₁ : 1 ≤ i) (hi₆ : i ≤ 6) (ha : 31 * i < 15 * m)
    (hb : 5 * m ≤ 11 * i) : (i = 5 ∧ m = 11) ∨ (i = 6 ∧ m = 13) := by
  interval_cases i <;> omega

/-- Corollary 3.64.7 (1): `δ(N_2) = m/i` with `1 ≤ i ≤ 6` and `31/15 < δ(N_2) ≤ 11/5` is `13/6`
or `11/5`. -/
theorem delta_N2_cases (δ : ℚ) (i : ℕ) (m : ℤ) (hδ : δ = m / i) (hi₁ : 1 ≤ i) (hi₆ : i ≤ 6)
    (h₁ : 31 / 15 < δ) (h₂ : δ ≤ 11 / 5) : δ = 13 / 6 ∨ δ = 11 / 5 := by
  have hi0 : (0 : ℚ) < i := by exact_mod_cast (by omega : 0 < i)
  subst hδ
  rw [lt_div_iff₀ hi0] at h₁
  rw [div_le_iff₀ hi0] at h₂
  have ha : 31 * (i : ℤ) < 15 * m := by
    have : (31 : ℚ) * i < 15 * m := by linarith
    exact_mod_cast this
  have hb : 5 * m ≤ 11 * (i : ℤ) := by
    have : (5 : ℚ) * m ≤ 11 * i := by linarith
    exact_mod_cast this
  rcases delta_pairs i m (by exact_mod_cast hi₁) (by exact_mod_cast hi₆) ha hb with
    ⟨hi, hm⟩ | ⟨hi, hm⟩
  · right
    have hi' : (i : ℚ) = 5 := by exact_mod_cast hi
    rw [hi', hm]
    norm_num
  · left
    have hi' : (i : ℚ) = 6 := by exact_mod_cast hi
    rw [hi', hm]
    norm_num

/-- Corollary 3.64.7 (2): `δ(η) > 9 - 3δ(N_2)` and `δ(N_2) ≤ 11/5` give `δ(η) > 12/5 > 7/3`. -/
theorem delta_eta_bound (δ' δη : ℚ) (h : 9 - 3 * δ' < δη) (h₂ : δ' ≤ 11 / 5) :
    12 / 5 < δη ∧ (7 / 3 : ℚ) < 12 / 5 := by
  constructor
  · linarith
  · norm_num

/-- Theorem 3.66.4 (1): the monomials `(5, 4, 0)` of `a_4` and `(6, 5, 0)` of `a_5` have
`|f|/i = 9/4` and `11/5`, and `δ(6) = δ(N_2) - 1 ≤ 5/4` if `δ(N_2) ≤ 9/4`. -/
theorem slope_witnesses (δ : ℚ) (h : δ ≤ 9 / 4) :
    (5 + 4 + 0 : ℚ) / 4 = 9 / 4 ∧ (6 + 5 + 0 : ℚ) / 5 = 11 / 5 ∧ δ - 1 ≤ 5 / 4 := by
  refine ⟨by norm_num, by norm_num, by linarith⟩

/-- Theorem 3.66.4 (1): if `8/3 - μ < δ ≤ 9/4` and `μ ≤ 2/3`, then `2 < δ` and `δ` is not an
integer. -/
theorem delta_N2_bounds (δ μ : ℚ) (h₁ : 8 / 3 - μ < δ) (hμ : μ ≤ 2 / 3) (h₂ : δ ≤ 9 / 4) :
    2 < δ ∧ ∀ n : ℤ, δ ≠ n := by
  refine ⟨by linarith, fun n hn => ?_⟩
  subst hn
  have h3 : (2 : ℤ) < n := by
    have : (2 : ℚ) < n := by linarith
    exact_mod_cast this
  have h4 : n < (3 : ℤ) := by
    have : (n : ℚ) < 3 := by linarith
    exact_mod_cast this
  omega

/-- Theorem 3.66.4 (1): for `μ_2(ξ_1) = 3/5` the bound reads `31/15 < δ(N_2)`. -/
theorem delta_N2_three_fifths (δ : ℚ) (h : 8 / 3 - 3 / 5 < δ) : 31 / 15 < δ := by
  linarith

/-- Theorem 3.66.4 (3): `L ≤ 5/4` gives `2L - 1 ≤ 3/2`. -/
theorem two_L_sub_one_le (L : ℚ) (h : L ≤ 5 / 4) : 2 * L - 1 ≤ 3 / 2 := by
  linarith

/-- Proposition 3.66.7 (3): `δ(ζ_(t+1)) - 1 ≤ 2(δ(ζ_t) - 1)` for `t < n` gives
`δ(ζ_n) - 1 ≤ 2^n (δ(ζ_0) - 1)`. -/
theorem climb_bound (d : ℕ → ℚ) (n : ℕ) (h : ∀ t < n, d (t + 1) - 1 ≤ 2 * (d t - 1)) :
    d n - 1 ≤ 2 ^ n * (d 0 - 1) := by
  induction n with
  | zero => simp
  | succ m ih =>
    have h₁ := h m (Nat.lt_succ_self m)
    have h₂ := ih (fun t ht => h t (Nat.lt_succ_of_lt ht))
    calc d (m + 1) - 1 ≤ 2 * (d m - 1) := h₁
      _ ≤ 2 * (2 ^ m * (d 0 - 1)) := by linarith
      _ = 2 ^ (m + 1) * (d 0 - 1) := by ring

/-- Proposition 3.66.7 (3): `2^n (δ - 1) ≥ 1` with `δ = 3/2` needs `n ≥ 1`. -/
theorem climb_depth_three_halves (n : ℕ) (h : 1 ≤ (2 : ℚ) ^ n * (3 / 2 - 1)) : 1 ≤ n := by
  by_contra hn
  rw [not_le] at hn
  interval_cases n
  norm_num at h

/-- Proposition 3.66.7 (3): `2^n (δ - 1) ≥ 1` with `δ = 4/3` needs `n ≥ 2`. -/
theorem climb_depth_four_thirds (n : ℕ) (h : 1 ≤ (2 : ℚ) ^ n * (4 / 3 - 1)) : 2 ≤ n := by
  by_contra hn
  rw [not_le] at hn
  interval_cases n <;> norm_num at h

/-- Proposition 3.66.7 (3): `2^n (δ - 1) ≥ 1` with `δ = 7/5` needs `n ≥ 2`. -/
theorem climb_depth_seven_fifths (n : ℕ) (h : 1 ≤ (2 : ℚ) ^ n * (7 / 5 - 1)) : 2 ≤ n := by
  by_contra hn
  rw [not_le] at hn
  interval_cases n <;> norm_num at h

/-- Proposition 3.66.7 (3): `2^n (δ - 1) ≥ 1` with `δ = 7/6` needs `n ≥ 3`. -/
theorem climb_depth_seven_sixths (n : ℕ) (h : 1 ≤ (2 : ℚ) ^ n * (7 / 6 - 1)) : 3 ≤ n := by
  by_contra hn
  rw [not_le] at hn
  interval_cases n <;> norm_num at h

/-- Proposition 3.66.7 (5): `2δ - 3 ≥ μ ≥ 0` gives `δ ≥ 3/2`, and `δ = 3/2` gives `μ = 0`. -/
theorem climb_one_step (δ μ : ℚ) (h : μ ≤ 2 * δ - 3) (hμ : 0 ≤ μ) :
    3 / 2 ≤ δ ∧ (δ = 3 / 2 → μ = 0) := by
  refine ⟨by linarith, fun hδ => ?_⟩
  subst hδ
  linarith

end Bounds

/-! ### Part C: the breaker squeeze for `p = 5` -/

section Squeeze

/-- The chart of `y_0` over the blowup of a point (Lemma 3.62.10 (1)): `y^e` of `a_i` goes to
`(|e| - i, e_1, e_2)`. -/
def chartY0 (i e₀ e₁ e₂ : ℤ) : ℤ × ℤ × ℤ :=
  (e₀ + e₁ + e₂ - i, e₁, e₂)

/-- Lemma 3.62.10 (1): the image has the order `e_0 + 2e_1 + 2e_2 - i`. -/
theorem chartY0_order (i e₀ e₁ e₂ : ℤ) :
    (chartY0 i e₀ e₁ e₂).1 + (chartY0 i e₀ e₁ e₂).2.1 + (chartY0 i e₀ e₁ e₂).2.2 =
      e₀ + 2 * e₁ + 2 * e₂ - i := by
  simp only [chartY0]
  ring

/-- Lemma 3.62.10 (1): the map on monomials is injective, so there is no cancellation. -/
theorem chartY0_injective (i e₀ e₁ e₂ e₀' e₁' e₂' : ℤ)
    (h : chartY0 i e₀ e₁ e₂ = chartY0 i e₀' e₁' e₂') : e₀ = e₀' ∧ e₁ = e₁' ∧ e₂ = e₂' := by
  simp only [chartY0, Prod.mk.injEq] at h
  omega

/-- Lemma 3.62.10 (2): the image of `y^f` of `a_i` at `N_3`. -/
def n3Image (i f₀ f₁ f₂ : ℤ) : ℤ × ℤ × ℤ :=
  (2 * (f₀ + f₁ + f₂) + 2 * f₁ + f₂ - 6 * i, f₁, (f₀ + f₁ + f₂) + f₁ + f₂ - 3 * i)

/-- The divisorial step from `N_4` to `N_5` subtracts `i` from the first entry. -/
def divStep (i : ℤ) (e : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  (e.1 - i, e.2.1, e.2.2)

/-- Lemma 3.62.10 (2): the piece `0` at `N_4` of the image at `N_3` is
`(3|f| + 4f_1 + 2f_2 - 10i, f_1, 0)`, and at `N_5` it is `(3|f| + 4f_1 + 2f_2 - 11i, f_1, 0)`. -/
theorem n5_image (i f₀ f₁ f₂ : ℤ) :
    pieceZero i (n3Image i f₀ f₁ f₂).1 (n3Image i f₀ f₁ f₂).2.1 (n3Image i f₀ f₁ f₂).2.2 =
        (3 * (f₀ + f₁ + f₂) + 4 * f₁ + 2 * f₂ - 10 * i, f₁, 0) ∧
      divStep i (pieceZero i (n3Image i f₀ f₁ f₂).1 (n3Image i f₀ f₁ f₂).2.1
        (n3Image i f₀ f₁ f₂).2.2) = (3 * (f₀ + f₁ + f₂) + 4 * f₁ + 2 * f₂ - 11 * i, f₁, 0) := by
  constructor <;> ext <;> simp only [n3Image, pieceZero, divStep] <;> ring

/-- The `(1, 2, 2)`-value `e_0 + 2e_1 + 2e_2`. -/
def v122 (e : ℤ × ℤ × ℤ) : ℤ :=
  e.1 + 2 * e.2.1 + 2 * e.2.2

/-- Lemma 3.62.10 (2): the `(1, 2, 2)`-value at `N_5` is `3S - f_2 - 11i`, with
`S = |f| + 2f_1 + f_2`. -/
theorem v122_n5_image (i f₀ f₁ f₂ : ℤ) :
    v122 (3 * (f₀ + f₁ + f₂) + 4 * f₁ + 2 * f₂ - 11 * i, f₁, 0) =
      3 * ((f₀ + f₁ + f₂) + 2 * f₁ + f₂) - f₂ - 11 * i := by
  simp only [v122]
  ring

/-- Lemma 3.62.10 (2): the condition `v_(1,2,2) ≥ 2i` of (1) holds if and only if
`3S - f_2 ≥ 13i`. -/
theorem v122_test_iff (i S f₂ : ℤ) : 2 * i ≤ 3 * S - f₂ - 11 * i ↔ 13 * i ≤ 3 * S - f₂ := by
  omega

/-- Proposition 3.62.11 (1): a breaker of `a_10`, with `S < 44`, has the value
`3S - f_2 - 110 ≤ 19` at `N_5`. -/
theorem squeeze_a10 (S f₂ : ℤ) (hS : S < 44) (hf : 0 ≤ f₂) : 3 * S - f₂ - 11 * 10 ≤ 19 := by
  omega

/-- Proposition 3.62.11 (2): the cross term `f' = f + (10 - i)(1, 1, 0)` has
`S' = S + 4(10 - i)`. -/
theorem crossTerm_S (i f₀ f₁ f₂ : ℤ) :
    ((f₀ + (10 - i)) + (f₁ + (10 - i)) + f₂) + 2 * (f₁ + (10 - i)) + f₂ =
      ((f₀ + f₁ + f₂) + 2 * f₁ + f₂) + 4 * (10 - i) := by
  ring

/-- Proposition 3.62.11 (2): if `5S < 22i` and `i ≤ 10`, then `S + 4(10 - i) < 44`, so the cross
term is a breaker of `a_10`. -/
theorem crossTerm_breaker (i S : ℤ) (hS : 5 * S < 22 * i) (hi : i ≤ 10) :
    S + 4 * (10 - i) < 44 := by
  omega

/-- Proposition 3.62.11 (3): a breaker of `a_i`, `1 ≤ i < 10`, that passes the test
`3S - f_2 ≥ 13i` is one of five cases. -/
theorem squeeze_cases (i S f₂ : ℤ) (hi₁ : 1 ≤ i) (hi : i < 10) (hf : 0 ≤ f₂) (hS : 5 * S < 22 * i)
    (ht : 13 * i ≤ 3 * S - f₂) :
    (i = 3 ∧ S = 13 ∧ f₂ = 0) ∨ (i = 6 ∧ S = 26 ∧ f₂ = 0) ∨ (i = 8 ∧ S = 35 ∧ f₂ = 0) ∨
      (i = 8 ∧ S = 35 ∧ f₂ = 1) ∨ (i = 9 ∧ S = 39 ∧ f₂ = 0) := by
  interval_cases i <;> omega

end Squeeze

/-! ### Part D: the translation as a polynomial identity -/

section Sextic

variable {R : Type*} [CommRing R]

/-- The equation `3 = 0` in a ring of characteristic `3`. -/
theorem three_eq_zero [CharP R 3] : (3 : R) = 0 := by
  exact_mod_cast CharP.cast_eq_zero R 3

/-- (65.1) over each commutative ring: the translation `z = Z + t` of
`z^6 + ∑ b_i z^(6-i)` has the coefficients `a_j = ∑_r binom(6 - j + r, r) b_(j-r) t^r`. -/
theorem sextic_translate_general (Z t b₁ b₂ b₃ b₄ b₅ b₆ : R) :
    (Z + t) ^ 6 + b₁ * (Z + t) ^ 5 + b₂ * (Z + t) ^ 4 + b₃ * (Z + t) ^ 3 + b₄ * (Z + t) ^ 2 +
        b₅ * (Z + t) + b₆ =
      Z ^ 6 + (b₁ + 6 * t) * Z ^ 5 + (b₂ + 5 * t * b₁ + 15 * t ^ 2) * Z ^ 4 +
        (b₃ + 4 * t * b₂ + 10 * t ^ 2 * b₁ + 20 * t ^ 3) * Z ^ 3 +
        (b₄ + 3 * t * b₃ + 6 * t ^ 2 * b₂ + 10 * t ^ 3 * b₁ + 15 * t ^ 4) * Z ^ 2 +
        (b₅ + 2 * t * b₄ + 3 * t ^ 2 * b₃ + 4 * t ^ 3 * b₂ + 5 * t ^ 4 * b₁ + 6 * t ^ 5) * Z +
        (b₆ + t * b₅ + t ^ 2 * b₄ + t ^ 3 * b₃ + t ^ 4 * b₂ + t ^ 5 * b₁ + t ^ 6) := by
  ring

/-- (65.1) in characteristic `3`: `a_1 = b_1`, `a_2 = b_2 + 2t b_1`,
`a_3 = b_3 + t b_2 + t^2 b_1 + 2t^3`, `a_4 = b_4 + t^3 b_1`,
`a_5 = b_5 + 2t b_4 + t^3 b_2 + 2t^4 b_1` and `a_6 = ∑_r t^r b_(6-r)`. -/
theorem sextic_translate [CharP R 3] (Z t b₁ b₂ b₃ b₄ b₅ b₆ : R) :
    (Z + t) ^ 6 + b₁ * (Z + t) ^ 5 + b₂ * (Z + t) ^ 4 + b₃ * (Z + t) ^ 3 + b₄ * (Z + t) ^ 2 +
        b₅ * (Z + t) + b₆ =
      Z ^ 6 + b₁ * Z ^ 5 + (b₂ + 2 * t * b₁) * Z ^ 4 +
        (b₃ + t * b₂ + t ^ 2 * b₁ + 2 * t ^ 3) * Z ^ 3 + (b₄ + t ^ 3 * b₁) * Z ^ 2 +
        (b₅ + 2 * t * b₄ + t ^ 3 * b₂ + 2 * t ^ 4 * b₁) * Z +
        (b₆ + t * b₅ + t ^ 2 * b₄ + t ^ 3 * b₃ + t ^ 4 * b₂ + t ^ 5 * b₁ + t ^ 6) := by
  linear_combination
    (2 * Z ^ 5 * t + Z ^ 4 * b₁ * t + 5 * Z ^ 4 * t ^ 2 + 3 * Z ^ 3 * b₁ * t ^ 2 + Z ^ 3 * b₂ * t +
      6 * Z ^ 3 * t ^ 3 + 3 * Z ^ 2 * b₁ * t ^ 3 + 2 * Z ^ 2 * b₂ * t ^ 2 + Z ^ 2 * b₃ * t +
      5 * Z ^ 2 * t ^ 4 + Z * b₁ * t ^ 4 + Z * b₂ * t ^ 3 + Z * b₃ * t ^ 2 + 2 * Z * t ^ 5) *
      (three_eq_zero : (3 : R) = 0)

/-- (64.1): with the coefficients of (65.1) in characteristic `3`,
`a_6 - t a_5 = b_6 - t^2 b_4 + t^3 b_3 - t^5 b_1 + t^6`. -/
theorem a6_sub_t_a5 (t b₁ b₂ b₃ b₄ b₅ b₆ : R) :
    (b₆ + t * b₅ + t ^ 2 * b₄ + t ^ 3 * b₃ + t ^ 4 * b₂ + t ^ 5 * b₁ + t ^ 6) -
        t * (b₅ + 2 * t * b₄ + t ^ 3 * b₂ + 2 * t ^ 4 * b₁) =
      b₆ - t ^ 2 * b₄ + t ^ 3 * b₃ - t ^ 5 * b₁ + t ^ 6 := by
  ring

end Sextic

/-! ### Part E: the coefficients -/

/-- An exponent `(e_0, e_1, e_2)` of a monomial `y_0^e_0 y_1^e_1 y_2^e_2`. -/
@[ext] structure Expo where
  /-- The exponent of `y_0`. -/
  e₀ : ℕ
  /-- The exponent of `y_1`. -/
  e₁ : ℕ
  /-- The exponent of `y_2`. -/
  e₂ : ℕ
  deriving DecidableEq

/-- The coefficients of all `a_i` at a point: `a i e` is the coefficient of `y^e` in `a_i`. -/
abbrev Coeffs (k : Type*) := ℕ → Expo → k

section Maps

variable {k : Type*} [CommRing k]

/-- The `λ`-point (G1), (F2): the coefficient of `y^f` in `b_i` is
`∑ binom(m_2, f_2) λ^(m_2 - f_2) [a_i]_m` over the `m` with `|m| - i = f_0` and `m_1 = f_1`. -/
def lamPoint (l : k) (a : Coeffs k) (i : ℕ) (f : Expo) : k :=
  if f.e₁ ≤ f.e₀ + i then
    ∑ q ∈ Finset.antidiagonal (f.e₀ + i - f.e₁),
      ((q.2.choose f.e₂ : ℕ) : k) * l ^ (q.2 - f.e₂) * a i ⟨q.1, f.e₁, q.2⟩
  else 0

/-- The coefficients with `b_0 = 1`. -/
def withOne (b : Coeffs k) (n : ℕ) (e : Expo) : k :=
  if n = 0 then (if e = ⟨0, 0, 0⟩ then 1 else 0) else b n e

/-- The coefficient of `y^f` in `b_j (y_0 y_1)^r`. -/
def shiftBy (b : Coeffs k) (j r : ℕ) (f : Expo) : k :=
  if r ≤ f.e₀ ∧ r ≤ f.e₁ then withOne b j ⟨f.e₀ - r, f.e₁ - r, f.e₂⟩ else 0

/-- The translation (65.1): `a_j = ∑_r binom(6 - j + r, r) b_(j-r) (s y_0 y_1)^r`. -/
def translate (s : k) (b : Coeffs k) (j : ℕ) (f : Expo) : k :=
  ∑ r ∈ Finset.range (j + 1), (((6 - j + r).choose r : ℕ) : k) * s ^ r * shiftBy b (j - r) r f

/-- The hypothesis that `aX` at `ξ_1` is the image of `a` at `N_1` under the cycle map (F1). -/
def HCycle (a aX : Coeffs k) : Prop :=
  ∀ i e, aX i e = if e.e₂ ≤ 2 * e.e₀ + i ∧ e.e₀ + e.e₁ ≤ e.e₂ + i then
    a i ⟨2 * e.e₀ + i - e.e₂, e.e₁, e.e₂ + i - e.e₀ - e.e₁⟩ else 0

/-- The hypothesis `δ ≥ 7/3`: each monomial `y^f` of `a_i` has `3|f| ≥ 7i`. -/
def SlopeGe (a : Coeffs k) : Prop :=
  ∀ i (f : Expo), a i f ≠ 0 → 7 * i ≤ 3 * (f.e₀ + f.e₁ + f.e₂)

/-- The hypothesis (A) at `ξ_0`: each monomial `x^e` of `a_i` has `5e_0 ≥ i` and `2e_2 ≥ i`. -/
def HypA (a : Coeffs k) : Prop :=
  ∀ i (e : Expo), a i e ≠ 0 → i ≤ 5 * e.e₀ ∧ i ≤ 2 * e.e₂

/-- The hypothesis `f_0 ≥ i` at `N_1`, a part of (H). -/
def MuZeroGe (a : Coeffs k) : Prop :=
  ∀ i (f : Expo), a i f ≠ 0 → i ≤ f.e₀

theorem hcyc_apply {a aX : Coeffs k} (h : HCycle a aX) (i e₀ e₁ e₂ : ℕ) :
    aX i ⟨e₀, e₁, e₂⟩ = if e₂ ≤ 2 * e₀ + i ∧ e₀ + e₁ ≤ e₂ + i then
      a i ⟨2 * e₀ + i - e₂, e₁, e₂ + i - e₀ - e₁⟩ else 0 :=
  h i _

theorem slope_zero {a : Coeffs k} (h : SlopeGe a) (i e₀ e₁ e₂ : ℕ)
    (hlt : 3 * (e₀ + e₁ + e₂) < 7 * i) : a i ⟨e₀, e₁, e₂⟩ = 0 := by
  by_contra hne
  have := h i _ hne
  simp only at this
  omega

theorem hypA_zero {a : Coeffs k} (h : HypA a) (i e₀ e₁ e₂ : ℕ) (hlt : 5 * e₀ < i ∨ 2 * e₂ < i) :
    a i ⟨e₀, e₁, e₂⟩ = 0 := by
  by_contra hne
  have := h i _ hne
  simp only at this
  omega

theorem muZero_zero {a : Coeffs k} (h : MuZeroGe a) (i e₀ e₁ e₂ : ℕ) (hlt : e₀ < i) :
    a i ⟨e₀, e₁, e₂⟩ = 0 := by
  by_contra hne
  have := h i _ hne
  simp only at this
  omega

end Maps

/-! The binomial coefficients that occur. -/

private theorem choose_3_2 : Nat.choose 3 2 = 3 := rfl
private theorem choose_4_2 : Nat.choose 4 2 = 6 := rfl
private theorem choose_4_3 : Nat.choose 4 3 = 4 := rfl
private theorem choose_5_2 : Nat.choose 5 2 = 10 := rfl
private theorem choose_5_3 : Nat.choose 5 3 = 10 := rfl
private theorem choose_5_4 : Nat.choose 5 4 = 5 := rfl
private theorem choose_6_2 : Nat.choose 6 2 = 15 := rfl
private theorem choose_6_3 : Nat.choose 6 3 = 20 := rfl
private theorem choose_6_4 : Nat.choose 6 4 = 15 := rfl
private theorem choose_6_5 : Nat.choose 6 5 = 6 := rfl
private theorem choose_7_2 : Nat.choose 7 2 = 21 := rfl
private theorem choose_7_3 : Nat.choose 7 3 = 35 := rfl
private theorem choose_7_4 : Nat.choose 7 4 = 35 := rfl
private theorem choose_7_5 : Nat.choose 7 5 = 21 := rfl
private theorem choose_7_6 : Nat.choose 7 6 = 7 := rfl
private theorem choose_8_2 : Nat.choose 8 2 = 28 := rfl
private theorem choose_8_3 : Nat.choose 8 3 = 56 := rfl
private theorem choose_8_4 : Nat.choose 8 4 = 70 := rfl
private theorem choose_8_5 : Nat.choose 8 5 = 56 := rfl
private theorem choose_8_6 : Nat.choose 8 6 = 28 := rfl
private theorem choose_8_7 : Nat.choose 8 7 = 8 := rfl
private theorem choose_9_2 : Nat.choose 9 2 = 36 := rfl
private theorem choose_9_3 : Nat.choose 9 3 = 84 := rfl
private theorem choose_9_4 : Nat.choose 9 4 = 126 := rfl
private theorem choose_9_5 : Nat.choose 9 5 = 126 := rfl
private theorem choose_9_6 : Nat.choose 9 6 = 84 := rfl
private theorem choose_9_7 : Nat.choose 9 7 = 36 := rfl
private theorem choose_9_8 : Nat.choose 9 8 = 9 := rfl
private theorem choose_10_2 : Nat.choose 10 2 = 45 := rfl
private theorem choose_10_3 : Nat.choose 10 3 = 120 := rfl
private theorem choose_10_4 : Nat.choose 10 4 = 210 := rfl
private theorem choose_10_5 : Nat.choose 10 5 = 252 := rfl
private theorem choose_10_6 : Nat.choose 10 6 = 210 := rfl
private theorem choose_10_7 : Nat.choose 10 7 = 120 := rfl
private theorem choose_10_8 : Nat.choose 10 8 = 45 := rfl
private theorem choose_10_9 : Nat.choose 10 9 = 10 := rfl

/-- Unfold the maps at a literal exponent and evaluate the sums, the conditions and the binomial
coefficients. The hypotheses in the context are used as rewrite rules. -/
macro "echo_simp" : tactic => `(tactic| simp only [translate, lamPoint, shiftBy, withOne,
      Expo.mk.injEq, Finset.sum_range_succ, Finset.sum_range_zero,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Nat.reduceAdd, Nat.reduceSub,
      Nat.reduceMul, Nat.reduceSucc, Nat.reduceLT, Nat.reduceLeDiff, Nat.reduceEqDiff,
      Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_self, Nat.choose_eq_zero_of_lt,
      choose_3_2, choose_4_2, choose_4_3, choose_5_2, choose_5_3, choose_5_4, choose_6_2,
      choose_6_3, choose_6_4, choose_6_5, choose_7_2, choose_7_3, choose_7_4, choose_7_5,
      choose_7_6, choose_8_2, choose_8_3, choose_8_4, choose_8_5, choose_8_6, choose_8_7,
      choose_9_2, choose_9_3, choose_9_4, choose_9_5, choose_9_6, choose_9_7, choose_9_8,
      choose_10_2, choose_10_3, choose_10_4, choose_10_5, choose_10_6, choose_10_7, choose_10_8,
      choose_10_9, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero, pow_zero, pow_one, mul_zero,
      zero_mul, mul_one, one_mul, add_zero, zero_add, ↓reduceIte, ite_true, ite_false, and_self,
      and_true, true_and, and_false, false_and, or_true, true_or, or_false, false_or, *])

/-- Close an equation of polynomials, in a commutative ring or in characteristic `3`. -/
macro "echo_close" : tactic =>
  `(tactic| first
    | done
    | ring1
    | (ring_nf; reduce_mod_char!; done)
    | (ring_nf; reduce_mod_char!; ring_nf; done)
    | (rw [← sub_eq_zero]; ring_nf; reduce_mod_char!; done)
    | (rw [← sub_eq_zero]; ring_nf; reduce_mod_char!; ring_nf; done))

/-- Unfold the translation at a literal `j` and evaluate the binomial coefficients. -/
macro "translate_simp" : tactic =>
  `(tactic| simp only [translate, Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd,
      Nat.reduceSub, Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_self, choose_3_2,
      choose_4_2, choose_4_3, choose_5_2, choose_5_3, choose_5_4, choose_6_2, choose_6_3,
      choose_6_4, choose_6_5, Nat.cast_ofNat, Nat.cast_one, pow_zero, pow_one, mul_one, one_mul,
      zero_add])

section Generic

variable {k : Type*} [CommRing k]

/-- (G2) for `j = 6`, in each commutative ring: `a_6 = ∑_r s^r b_(6-r) (y_0 y_1)^r`. -/
theorem translate_six (s : k) (b : Coeffs k) (f : Expo) :
    translate s b 6 f = shiftBy b 6 0 f + s * shiftBy b 5 1 f + s ^ 2 * shiftBy b 4 2 f +
      s ^ 3 * shiftBy b 3 3 f + s ^ 4 * shiftBy b 2 4 f + s ^ 5 * shiftBy b 1 5 f +
      s ^ 6 * shiftBy b 0 6 f := by
  translate_simp
  echo_close

/-- Lemma 3.62.2 for `i = 1`: `[b_1]_220(N_2) = 0`. -/
theorem b_220 {a₁ aX : Coeffs k} (hX : HCycle a₁ aX) (hS : SlopeGe a₁) (l' : k) :
    lamPoint l' aX 1 ⟨2, 2, 0⟩ = 0 := by
  have e0 := hcyc_apply hX
  have e1 := slope_zero hS
  echo_simp
  echo_close

/-- Lemma 3.62.2 for `i = 2`: `[b_2]_330(N_2) = 0`. -/
theorem b_330 {a₁ aX : Coeffs k} (hX : HCycle a₁ aX) (hS : SlopeGe a₁) (l' : k) :
    lamPoint l' aX 2 ⟨3, 3, 0⟩ = 0 := by
  have e0 := hcyc_apply hX
  have e1 := slope_zero hS
  echo_simp
  echo_close

/-- Lemma 3.62.2 for `i = 3`: `[b_3]_440(N_2) = λ'^2 [a_3]_340(N_1)`. -/
theorem b_440 {a₁ aX : Coeffs k} (hX : HCycle a₁ aX) (hS : SlopeGe a₁) (l' : k) :
    lamPoint l' aX 3 ⟨4, 4, 0⟩ = l' ^ 2 * a₁ 3 ⟨3, 4, 0⟩ := by
  have e0 := hcyc_apply hX
  have e1 := slope_zero hS
  echo_simp
  echo_close

/-- Lemma 3.62.2 for `i = 4`: `[b_4]_550(N_2) = 0`. -/
theorem b_550 {a₁ aX : Coeffs k} (hX : HCycle a₁ aX) (hS : SlopeGe a₁) (l' : k) :
    lamPoint l' aX 4 ⟨5, 5, 0⟩ = 0 := by
  have e0 := hcyc_apply hX
  have e1 := slope_zero hS
  echo_simp
  echo_close

/-- Lemma 3.62.2 for `i = 5`: `[b_5]_660(N_2) = λ'^3 [a_5]_660(N_1)`. -/
theorem b_660 {a₁ aX : Coeffs k} (hX : HCycle a₁ aX) (hS : SlopeGe a₁) (l' : k) :
    lamPoint l' aX 5 ⟨6, 6, 0⟩ = l' ^ 3 * a₁ 5 ⟨6, 6, 0⟩ := by
  have e0 := hcyc_apply hX
  have e1 := slope_zero hS
  echo_simp
  echo_close

/-- Lemma 3.62.2 for `i = 6`: `[b_6]_770(N_2) = λ'^4 [a_6]_671(N_1)`. -/
theorem b_770 {a₁ aX : Coeffs k} (hX : HCycle a₁ aX) (hS : SlopeGe a₁) (l' : k) :
    lamPoint l' aX 6 ⟨7, 7, 0⟩ = l' ^ 4 * a₁ 6 ⟨6, 7, 1⟩ := by
  have e0 := hcyc_apply hX
  have e1 := slope_zero hS
  echo_simp
  echo_close

/-- Lemma 3.62.2: `[a_3]_142(ξ_1) = [a_3]_340(N_1)`. -/
theorem xi1_142 {a₁ aX : Coeffs k} (hX : HCycle a₁ aX) : aX 3 ⟨1, 4, 2⟩ = a₁ 3 ⟨3, 4, 0⟩ := by
  simp [hcyc_apply hX]

/-- Lemma 3.62.2: `[a_5]_263(ξ_1) = [a_5]_660(N_1)`. -/
theorem xi1_263 {a₁ aX : Coeffs k} (hX : HCycle a₁ aX) : aX 5 ⟨2, 6, 3⟩ = a₁ 5 ⟨6, 6, 0⟩ := by
  simp [hcyc_apply hX]

/-- Lemma 3.62.2: `[a_6]_274(ξ_1) = [a_6]_671(N_1)`. -/
theorem xi1_274 {a₁ aX : Coeffs k} (hX : HCycle a₁ aX) : aX 6 ⟨2, 7, 4⟩ = a₁ 6 ⟨6, 7, 1⟩ := by
  simp [hcyc_apply hX]

/-- Theorem 3.62.4 (1), the three-term formula: with `a_2 = translate s' (lamPoint λ' aX)` at
`N_2`, `γ_2 = [a_6]_770(N_2) = λ'^4 [a_6]_671 + s' λ'^3 [a_5]_660 + s'^3 λ'^2 [a_3]_340`, with the
coefficients at `N_1`. -/
theorem gamma_three_terms {a₁ aX : Coeffs k} (hX : HCycle a₁ aX) (hS : SlopeGe a₁) (l' s' : k) :
    translate s' (lamPoint l' aX) 6 ⟨7, 7, 0⟩ =
      l' ^ 4 * a₁ 6 ⟨6, 7, 1⟩ + s' * l' ^ 3 * a₁ 5 ⟨6, 6, 0⟩ +
        s' ^ 3 * l' ^ 2 * a₁ 3 ⟨3, 4, 0⟩ := by
  have e0 := hcyc_apply hX
  have e1 := slope_zero hS
  echo_simp
  echo_close

/-- Lemma 3.65.3 (3): `[b_1]_110(N_2) = 0`. -/
theorem b_110 {a₁ aX : Coeffs k} (hX : HCycle a₁ aX) (hS : SlopeGe a₁) (l' : k) :
    lamPoint l' aX 1 ⟨1, 1, 0⟩ = 0 := by
  have e0 := hcyc_apply hX
  have e1 := slope_zero hS
  echo_simp
  echo_close

end Generic

section CharThree

variable {k : Type*} [Field k] [CharP k 3]

/-- The equation `2 ≠ 0` in a field of characteristic `3`. -/
theorem two_ne_zero_three : (2 : k) ≠ 0 := by
  intro h
  have h1 : (1 : k) = 0 := by linear_combination (three_eq_zero : (3 : k) = 0) - h
  exact one_ne_zero h1

/-- (G2) for `j = 1` in characteristic `3`. -/
theorem translate_one (s : k) (b : Coeffs k) (f : Expo) :
    translate s b 1 f = shiftBy b 1 0 f + 6 * s * shiftBy b 0 1 f := by
  translate_simp
  echo_close

/-- (G2) for `j = 2` in characteristic `3`: `a_2 = b_2 + 2s b_1 (y_0 y_1)`. -/
theorem translate_two (s : k) (b : Coeffs k) (f : Expo) :
    translate s b 2 f = shiftBy b 2 0 f + 2 * s * shiftBy b 1 1 f := by
  translate_simp
  echo_close

/-- (G2) for `j = 3` in characteristic `3`. -/
theorem translate_three (s : k) (b : Coeffs k) (f : Expo) :
    translate s b 3 f = shiftBy b 3 0 f + s * shiftBy b 2 1 f + s ^ 2 * shiftBy b 1 2 f +
      2 * s ^ 3 * shiftBy b 0 3 f := by
  translate_simp
  echo_close

/-- (G2) for `j = 4` in characteristic `3`: `a_4 = b_4 + s^3 b_1 (y_0 y_1)^3`. -/
theorem translate_four (s : k) (b : Coeffs k) (f : Expo) :
    translate s b 4 f = shiftBy b 4 0 f + s ^ 3 * shiftBy b 1 3 f := by
  translate_simp
  echo_close

/-- (G2) for `j = 5` in characteristic `3`. -/
theorem translate_five (s : k) (b : Coeffs k) (f : Expo) :
    translate s b 5 f = shiftBy b 5 0 f + 2 * s * shiftBy b 4 1 f + s ^ 3 * shiftBy b 2 3 f +
      2 * s ^ 4 * shiftBy b 1 4 f := by
  translate_simp
  echo_close

/-! #### The coefficients at `N_1` from `ξ_0` -/

/-- Lemma 3.62.3: under (A), `[a_3]_340(N_1) = 0`. -/
theorem n1_340 {a₀ : Coeffs k} (hA : HypA a₀) (l s : k) :
    translate s (lamPoint l a₀) 3 ⟨3, 4, 0⟩ = 0 := by
  have e0 := hypA_zero hA
  echo_simp
  echo_close

/-- Lemma 3.62.3: under (A), `[a_4]_450(N_1) = λ^2 [a_4]_152(ξ_0)`. -/
theorem n1_450 {a₀ : Coeffs k} (hA : HypA a₀) (l s : k) :
    translate s (lamPoint l a₀) 4 ⟨4, 5, 0⟩ = l ^ 2 * a₀ 4 ⟨1, 5, 2⟩ := by
  have e0 := hypA_zero hA
  echo_simp
  echo_close

/-- Lemma 3.62.3: under (A), `[a_6]_671(N_1) = 2λ s^2 [a_4]_152(ξ_0)`. -/
theorem n1_671 {a₀ : Coeffs k} (hA : HypA a₀) (l s : k) :
    translate s (lamPoint l a₀) 6 ⟨6, 7, 1⟩ = 2 * l * s ^ 2 * a₀ 4 ⟨1, 5, 2⟩ := by
  have e0 := hypA_zero hA
  echo_simp
  echo_close

/-- Lemma 3.62.3: under (A), `δ(N_1) ≥ 7/3` and `λ ≠ 0`, `[a_4]_152(ξ_0) = 0`. -/
theorem xi0_152_eq_zero {a₀ : Coeffs k} (hA : HypA a₀) {l s : k} (hl : l ≠ 0)
    (hS : SlopeGe (translate s (lamPoint l a₀))) : a₀ 4 ⟨1, 5, 2⟩ = 0 := by
  have h := slope_zero hS 4 4 5 0 (by norm_num)
  rw [n1_450 hA] at h
  simpa [hl] using h

/-- Lemma 3.62.3: under (A), `δ(N_1) ≥ 7/3` and `λ ≠ 0`, `[a_6]_671(N_1) = 0`. -/
theorem n1_671_eq_zero {a₀ : Coeffs k} (hA : HypA a₀) {l s : k} (hl : l ≠ 0)
    (hS : SlopeGe (translate s (lamPoint l a₀))) :
    translate s (lamPoint l a₀) 6 ⟨6, 7, 1⟩ = 0 := by
  rw [n1_671 hA, xi0_152_eq_zero hA hl hS]
  ring

/-- Remark 3.62.5: under (A), the polynomial
`π = λ^4 [a_5]_164 + λ^3 [a_5]_263 + 2sλ^2 (λ [a_4]_153 + [a_4]_252) + s^3 λ [a_2]_131`. -/
theorem pi_formula {a₀ : Coeffs k} (hA : HypA a₀) (l s : k) :
    translate s (lamPoint l a₀) 5 ⟨6, 6, 0⟩ =
      l ^ 4 * a₀ 5 ⟨1, 6, 4⟩ + l ^ 3 * a₀ 5 ⟨2, 6, 3⟩ +
        2 * s * l ^ 2 * (l * a₀ 4 ⟨1, 5, 3⟩ + a₀ 4 ⟨2, 5, 2⟩) + s ^ 3 * l * a₀ 2 ⟨1, 3, 1⟩ := by
  have e0 := hypA_zero hA
  echo_simp
  echo_close

/-- Proposition 3.64.4 (4): under (A), the second image
`ρ = [a_5]_850(N_1) = ∑ λ^(8-A) [a_5]_(A,5,8-A) + 2s ∑ λ^(7-A) [a_4]_(A,4,7-A)
+ s^3 ∑ λ^(5-A) [a_2]_(A,2,5-A) + 2s^4 ∑ λ^(4-A) [a_1]_(A,1,4-A)`. -/
theorem rho_formula {a₀ : Coeffs k} (hA : HypA a₀) (l s : k) :
    translate s (lamPoint l a₀) 5 ⟨8, 5, 0⟩ =
      ∑ A ∈ Finset.range 5, l ^ (7 - A) * a₀ 5 ⟨A + 1, 5, 7 - A⟩ +
        2 * s * ∑ A ∈ Finset.range 5, l ^ (6 - A) * a₀ 4 ⟨A + 1, 4, 6 - A⟩ +
        s ^ 3 * ∑ A ∈ Finset.range 4, l ^ (4 - A) * a₀ 2 ⟨A + 1, 2, 4 - A⟩ +
        2 * s ^ 4 * ∑ A ∈ Finset.range 3, l ^ (3 - A) * a₀ 1 ⟨A + 1, 1, 3 - A⟩ := by
  have e0 := hypA_zero hA
  echo_simp
  echo_close

/-- Lemma 3.66.2: `[a_2]_220(N_1) = λ [a_2]_121(ξ_0)`. -/
theorem n1_220 {a₀ : Coeffs k} (hA : HypA a₀) (l s : k) :
    translate s (lamPoint l a₀) 2 ⟨2, 2, 0⟩ = l * a₀ 2 ⟨1, 2, 1⟩ := by
  have e0 := hypA_zero hA
  echo_simp
  echo_close

/-- Lemma 3.66.2: `A_2 = [a_2]_221(N_1) = [a_2]_121(ξ_0)`. -/
theorem n1_221 {a₀ : Coeffs k} (hA : HypA a₀) (l s : k) :
    translate s (lamPoint l a₀) 2 ⟨2, 2, 1⟩ = a₀ 2 ⟨1, 2, 1⟩ := by
  have e0 := hypA_zero hA
  echo_simp
  echo_close

/-- Lemma 3.66.2: `[a_4]_441(N_1) = 2λ [a_4]_242(ξ_0)`. -/
theorem n1_441 {a₀ : Coeffs k} (hA : HypA a₀) (l s : k) :
    translate s (lamPoint l a₀) 4 ⟨4, 4, 1⟩ = 2 * l * a₀ 4 ⟨2, 4, 2⟩ := by
  have e0 := hypA_zero hA
  echo_simp
  echo_close

/-- Lemma 3.66.2: `A_5 = [a_5]_552(N_1) = 2s [a_4]_242(ξ_0)`. -/
theorem n1_552 {a₀ : Coeffs k} (hA : HypA a₀) (l s : k) :
    translate s (lamPoint l a₀) 5 ⟨5, 5, 2⟩ = 2 * s * a₀ 4 ⟨2, 4, 2⟩ := by
  have e0 := hypA_zero hA
  echo_simp
  echo_close

/-- Lemma 3.66.2 (1): `[a_2]_121(ξ_0) = 0`. -/
theorem xi0_121_eq_zero {a₀ : Coeffs k} (hA : HypA a₀) {l s : k} (hl : l ≠ 0)
    (hS : SlopeGe (translate s (lamPoint l a₀))) : a₀ 2 ⟨1, 2, 1⟩ = 0 := by
  have h := slope_zero hS 2 2 2 0 (by norm_num)
  rw [n1_220 hA] at h
  simpa [hl] using h

/-- Lemma 3.66.2 (1): `[a_4]_242(ξ_0) = 0`. -/
theorem xi0_242_eq_zero {a₀ : Coeffs k} (hA : HypA a₀) {l s : k} (hl : l ≠ 0)
    (hS : SlopeGe (translate s (lamPoint l a₀))) : a₀ 4 ⟨2, 4, 2⟩ = 0 := by
  have h := slope_zero hS 4 4 4 1 (by norm_num)
  rw [n1_441 hA] at h
  simpa [hl, two_ne_zero_three] using h

/-- Lemma 3.66.2 (2): `A_2 = [a_2]_221(N_1) = 0`. -/
theorem n1_221_eq_zero {a₀ : Coeffs k} (hA : HypA a₀) {l s : k} (hl : l ≠ 0)
    (hS : SlopeGe (translate s (lamPoint l a₀))) :
    translate s (lamPoint l a₀) 2 ⟨2, 2, 1⟩ = 0 := by
  rw [n1_221 hA, xi0_121_eq_zero hA hl hS]

/-- Lemma 3.66.2 (2): `A_5 = [a_5]_552(N_1) = 0`. -/
theorem n1_552_eq_zero {a₀ : Coeffs k} (hA : HypA a₀) {l s : k} (hl : l ≠ 0)
    (hS : SlopeGe (translate s (lamPoint l a₀))) :
    translate s (lamPoint l a₀) 5 ⟨5, 5, 2⟩ = 0 := by
  rw [n1_552 hA, xi0_242_eq_zero hA hl hS]
  ring

/-! #### The coefficients at `N_2` -/

/-- Theorem 3.62.4 (2), the echo identity: under (A), `δ(N_1) ≥ 7/3`, `λ ≠ 0` and the cycle,
`γ_2 = [a_6]_770(N_2) = s' λ'^3 π` with `π = [a_5]_660(N_1)`. -/
theorem gamma_echo {a₀ aX : Coeffs k} (hA : HypA a₀) {l s : k} (hl : l ≠ 0)
    (hS : SlopeGe (translate s (lamPoint l a₀))) (hX : HCycle (translate s (lamPoint l a₀)) aX)
    (l' s' : k) :
    translate s' (lamPoint l' aX) 6 ⟨7, 7, 0⟩ =
      s' * l' ^ 3 * translate s (lamPoint l a₀) 5 ⟨6, 6, 0⟩ := by
  rw [gamma_three_terms hX hS, n1_671_eq_zero hA hl hS, n1_340 hA]
  ring

/-- The echo identity at `N_2` (Proposition 3.65.4 (2)), for each `b` at the `λ'`-point:
`[a_6]_760 - s' [a_5]_650 = [b_6]_760 - s'^2 [b_4]_540 + s'^3 [b_3]_430 - s'^5 [b_1]_210`. -/
theorem echo_N2 (s' : k) (b : Coeffs k) :
    translate s' b 6 ⟨7, 6, 0⟩ - s' * translate s' b 5 ⟨6, 5, 0⟩ =
      b 6 ⟨7, 6, 0⟩ - s' ^ 2 * b 4 ⟨5, 4, 0⟩ + s' ^ 3 * b 3 ⟨4, 3, 0⟩ - s' ^ 5 * b 1 ⟨2, 1, 0⟩ := by
  echo_simp
  echo_close

/-- Proposition 3.64.4 (1), (E1), for each `b` at the `λ`-point:
`[a_6]_960 - s [a_5]_850 = [b_6]_960 - s^2 [b_4]_740 + s^3 [b_3]_630 - s^5 [b_1]_410`. -/
theorem echo_E1 (s : k) (b : Coeffs k) :
    translate s b 6 ⟨9, 6, 0⟩ - s * translate s b 5 ⟨8, 5, 0⟩ =
      b 6 ⟨9, 6, 0⟩ - s ^ 2 * b 4 ⟨7, 4, 0⟩ + s ^ 3 * b 3 ⟨6, 3, 0⟩ - s ^ 5 * b 1 ⟨4, 1, 0⟩ := by
  echo_simp
  echo_close

/-- Lemma 3.65.3 (3): `[a_3]_330 = [b_3]_330 + s' [b_2]_220 + s'^2 [b_1]_110 + 2s'^3`. -/
theorem a3_330 (s' : k) (b : Coeffs k) :
    translate s' b 3 ⟨3, 3, 0⟩ =
      b 3 ⟨3, 3, 0⟩ + s' * b 2 ⟨2, 2, 0⟩ + s' ^ 2 * b 1 ⟨1, 1, 0⟩ + 2 * s' ^ 3 := by
  echo_simp
  echo_close

/-- Lemma 3.65.3 (3): if `[a_3]_330(N_2) = 0`, `s' ≠ 0` and `[b_1]_110 = 0`, then `[b_3]_330` or
`[b_2]_220` is not `0`. -/
theorem phi_witness {s' : k} (hs : s' ≠ 0) (b : Coeffs k) (h₀ : translate s' b 3 ⟨3, 3, 0⟩ = 0)
    (h₁ : b 1 ⟨1, 1, 0⟩ = 0) : b 3 ⟨3, 3, 0⟩ ≠ 0 ∨ b 2 ⟨2, 2, 0⟩ ≠ 0 := by
  by_contra hc
  simp only [not_or, ne_eq, not_not] at hc
  rw [a3_330, hc.1, hc.2, h₁] at h₀
  have : (2 : k) * s' ^ 3 = 0 := by linear_combination h₀
  rcases mul_eq_zero.1 this with h | h
  · exact two_ne_zero_three h
  · exact hs (pow_eq_zero_iff (by norm_num) |>.1 h)

/-- Proposition 3.64.4 (2), (E2): with the coefficients at `ξ_1`,
`[a_5]_650(N_2) = λ'^3 ρ + λ'^4 [a_5]_254 + 2s' λ'^3 [a_4]_243 + s'^3 λ'^2 [a_2]_122
+ 2s'^4 λ' [a_1]_111`, with `ρ = [a_5]_353(ξ_1)`. -/
theorem n2_650 {a₁ aX : Coeffs k} (hX : HCycle a₁ aX) (hS : SlopeGe a₁) (l' s' : k) :
    translate s' (lamPoint l' aX) 5 ⟨6, 5, 0⟩ =
      l' ^ 3 * aX 5 ⟨3, 5, 3⟩ + l' ^ 4 * aX 5 ⟨2, 5, 4⟩ + 2 * s' * l' ^ 3 * aX 4 ⟨2, 4, 3⟩ +
        s' ^ 3 * l' ^ 2 * aX 2 ⟨1, 2, 2⟩ + 2 * s' ^ 4 * l' * aX 1 ⟨1, 1, 1⟩ := by
  have e0 := hcyc_apply hX
  have e1 := slope_zero hS
  echo_simp
  echo_close

/-- Proposition 3.65.4 (3), (G5): with the coefficients at `N_1`,
`[a_5]_650(N_2) = λ'^3 ρ + λ'^4 A_5 + 2s' λ'^3 A_4 + s'^3 λ'^2 A_2 + 2s'^4 λ' A_1`, with
`ρ = [a_5]_850`, `A_5 = [a_5]_552`, `A_4 = [a_4]_541`, `A_2 = [a_2]_221` and `A_1 = [a_1]_210`. -/
theorem n2_650_n1 {a₁ aX : Coeffs k} (hX : HCycle a₁ aX) (hS : SlopeGe a₁) (l' s' : k) :
    translate s' (lamPoint l' aX) 5 ⟨6, 5, 0⟩ =
      l' ^ 3 * a₁ 5 ⟨8, 5, 0⟩ + l' ^ 4 * a₁ 5 ⟨5, 5, 2⟩ + 2 * s' * l' ^ 3 * a₁ 4 ⟨5, 4, 1⟩ +
        s' ^ 3 * l' ^ 2 * a₁ 2 ⟨2, 2, 1⟩ + 2 * s' ^ 4 * l' * a₁ 1 ⟨2, 1, 0⟩ := by
  have e0 := hcyc_apply hX
  have e1 := slope_zero hS
  echo_simp
  echo_close

/-- Proposition 3.64.4 (3), (E3): with the coefficients at `ξ_1`, `[a_6]_660(N_2)` is
`λ'^3 [a_6]_363 + λ'^4 [a_6]_264 + s' λ'^3 [a_5]_253 + s'^2 λ'^2 [a_4]_242 + s'^3 λ'^2 [a_3]_132
+ s'^4 λ' [a_2]_121 + s'^6`. -/
theorem n2_660 {a₁ aX : Coeffs k} (hX : HCycle a₁ aX) (hS : SlopeGe a₁) (l' s' : k) :
    translate s' (lamPoint l' aX) 6 ⟨6, 6, 0⟩ =
      l' ^ 3 * aX 6 ⟨3, 6, 3⟩ + l' ^ 4 * aX 6 ⟨2, 6, 4⟩ + s' * l' ^ 3 * aX 5 ⟨2, 5, 3⟩ +
        s' ^ 2 * l' ^ 2 * aX 4 ⟨2, 4, 2⟩ + s' ^ 3 * l' ^ 2 * aX 3 ⟨1, 3, 2⟩ +
        s' ^ 4 * l' * aX 2 ⟨1, 2, 1⟩ + s' ^ 6 := by
  have e0 := hcyc_apply hX
  have e1 := slope_zero hS
  echo_simp
  echo_close

/-- Proposition 3.65.4 (3): with `f_0 ≥ i` at `N_1`, the echo `X` of Proposition 3.65.4 (2) is
`λ'^4 [a_6]_861 - s'^2 λ'^3 [a_4]_541 + s'^3 λ'^2 [a_3]_530 - s'^5 λ' [a_1]_210`. -/
theorem echo_X {a₁ aX : Coeffs k} (hX : HCycle a₁ aX) (hS : SlopeGe a₁) (hM : MuZeroGe a₁)
    (l' s' : k) :
    translate s' (lamPoint l' aX) 6 ⟨7, 6, 0⟩ - s' * translate s' (lamPoint l' aX) 5 ⟨6, 5, 0⟩ =
      l' ^ 4 * a₁ 6 ⟨8, 6, 1⟩ - s' ^ 2 * l' ^ 3 * a₁ 4 ⟨5, 4, 1⟩ +
        s' ^ 3 * l' ^ 2 * a₁ 3 ⟨5, 3, 0⟩ - s' ^ 5 * l' * a₁ 1 ⟨2, 1, 0⟩ := by
  rw [echo_N2]
  have e0 := hcyc_apply hX
  have e1 := slope_zero hS
  have e2 := muZero_zero hM
  echo_simp
  echo_close

/-- Proposition 3.65.4 (4): if `[a_6]_861`, `[a_5]_552`, `[a_4]_541`, `[a_3]_530`, `[a_2]_221` and
`[a_1]_210` at `N_1` are `0`, then `[a_5]_650(N_2) = λ'^3 ρ` and `[a_6]_760(N_2) = s' λ'^3 ρ`. -/
theorem echo_rho {a₁ aX : Coeffs k} (hX : HCycle a₁ aX) (hS : SlopeGe a₁) (hM : MuZeroGe a₁)
    (l' s' : k) (h₆ : a₁ 6 ⟨8, 6, 1⟩ = 0) (h₅ : a₁ 5 ⟨5, 5, 2⟩ = 0) (h₄ : a₁ 4 ⟨5, 4, 1⟩ = 0)
    (h₃ : a₁ 3 ⟨5, 3, 0⟩ = 0) (h₂ : a₁ 2 ⟨2, 2, 1⟩ = 0) (h₁ : a₁ 1 ⟨2, 1, 0⟩ = 0) :
    translate s' (lamPoint l' aX) 5 ⟨6, 5, 0⟩ = l' ^ 3 * a₁ 5 ⟨8, 5, 0⟩ ∧
      translate s' (lamPoint l' aX) 6 ⟨7, 6, 0⟩ = s' * l' ^ 3 * a₁ 5 ⟨8, 5, 0⟩ := by
  have h5 := n2_650_n1 hX hS l' s'
  have hX6 := echo_X hX hS hM l' s'
  rw [h₅, h₄, h₂, h₁] at h5
  rw [h₆, h₄, h₃, h₁] at hX6
  constructor
  · rw [h5]
    ring
  · linear_combination hX6 + s' * h5

/-- Proposition 3.66.3: `M = [a_4]_540(N_2) = λ'^3 A_4 + s'^3 λ' A_1`, with `A_4 = [a_4]_541` and
`A_1 = [a_1]_210` at `N_1`. -/
theorem M_formula {a₁ aX : Coeffs k} (hX : HCycle a₁ aX) (hS : SlopeGe a₁) (l' s' : k) :
    translate s' (lamPoint l' aX) 4 ⟨5, 4, 0⟩ =
      l' ^ 3 * a₁ 4 ⟨5, 4, 1⟩ + s' ^ 3 * l' * a₁ 1 ⟨2, 1, 0⟩ := by
  have e0 := hcyc_apply hX
  have e1 := slope_zero hS
  echo_simp
  echo_close

/-- Proposition 3.66.3: under (A), the cycle, `δ(N_1) ≥ 7/3` and `λ ≠ 0`,
`[a_5]_650(N_2) = λ'^3 ρ + 2s' M`. -/
theorem n2_650_eq_rho_M {a₀ aX : Coeffs k} (hA : HypA a₀) {l s : k} (hl : l ≠ 0)
    (hS : SlopeGe (translate s (lamPoint l a₀))) (hX : HCycle (translate s (lamPoint l a₀)) aX)
    (l' s' : k) :
    translate s' (lamPoint l' aX) 5 ⟨6, 5, 0⟩ =
      l' ^ 3 * translate s (lamPoint l a₀) 5 ⟨8, 5, 0⟩ +
        2 * s' * translate s' (lamPoint l' aX) 4 ⟨5, 4, 0⟩ := by
  rw [n2_650_n1 hX hS, M_formula hX hS, n1_552_eq_zero hA hl hS, n1_221_eq_zero hA hl hS]
  ring

/-- Theorem 3.66.4 (1): if `a = λ'^3 ρ + 2s' M` with `ρ ≠ 0` and `λ' ≠ 0`, then `M` and `a` are
not both `0`. -/
theorem cancelled_subcase {a M ρ l' s' : k} (h : a = l' ^ 3 * ρ + 2 * s' * M) (hρ : ρ ≠ 0)
    (hl : l' ≠ 0) : ¬(M = 0 ∧ a = 0) := by
  rintro ⟨hM, ha⟩
  rw [hM, ha] at h
  have : l' ^ 3 * ρ = 0 := by linear_combination -h
  rcases mul_eq_zero.1 this with h1 | h1
  · exact hl (pow_eq_zero_iff (by norm_num) |>.1 h1)
  · exact hρ h1

/-- Theorem 3.66.4 (1): in the cancelled sub-case `a = 0`, `s' ≠ 0`, `M ≠ 0` and
`M = λ'^3 ρ / s'`. -/
theorem cancelled_subcase_M {a M ρ l' s' : k} (h : a = l' ^ 3 * ρ + 2 * s' * M) (hρ : ρ ≠ 0)
    (hl : l' ≠ 0) (ha : a = 0) : s' ≠ 0 ∧ M ≠ 0 ∧ M = l' ^ 3 * ρ / s' := by
  have hne : l' ^ 3 * ρ ≠ 0 := mul_ne_zero (pow_ne_zero 3 hl) hρ
  have h0 : l' ^ 3 * ρ + 2 * s' * M = 0 := by rw [← h, ha]
  have hs : s' ≠ 0 := by
    rintro rfl
    apply hne
    linear_combination h0
  have hM : M ≠ 0 := by
    rintro rfl
    apply hne
    linear_combination h0
  refine ⟨hs, hM, ?_⟩
  rw [eq_div_iff hs]
  linear_combination (-1 : k) * h0 + s' * M * (three_eq_zero : (3 : k) = 0)

end CharThree

end Singularity.EchoIdentities
