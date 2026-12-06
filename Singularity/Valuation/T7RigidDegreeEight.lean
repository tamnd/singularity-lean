/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T7RigidDegreeFour
import Mathlib.Tactic.ComputeDegree

/-!
# Rigid processes up to degree eight (Target T7)

This module is part of the work on Target T7 (issue #685), Level 7, box B7, case D. It formalizes the algebraic core of Section 11.52 of Volume 9 of the handbook, "Rigid processes up to degree eight". The section works in characteristic `2` with a Hahn field, admissible series, a bounded arc `ψ` with the bound `Λ` and formal toric processes. These objects are not in Lean. So this module proves the parts of the proofs that do not need them: the combinatorics of the supports in Lemma 11.52.1, the identities of characteristic `2` in a commutative ring and in a polynomial ring, and the inequalities between the values as statements on real numbers. It uses the classes `σ ⊕ ρ` and `σ \ ρ`, the monomials `x ^ ρ` and the results of `T7RigidShape` (Section 11.47) and `T7RigidDegreeFour` (Section 11.50), and the arcs of `T7BoundedArcs`.

## Main results

* `finite_of_contraction_square`, `not_injective_of_contraction_square`, `fourth_class_zero` and `fourth_class_zero_bounds` (Lemma 11.52.1): the contraction of supports for `ψ ^ 2 + A ψ + ∑_σ ν_σ ψ_σ + α`, and `e_0(ψ ^ 4 + A ψ ^ 2 + α) = (ψ ^ 2 + A_0 ψ + α_0) ^ 2` with the bounds of part 2.
* `hasseDeriv_degree_eight`, `add_pow_le_eight` and `taylor_degree_eight` (the setting and Exercise 1): the Hasse derivatives of a polynomial of degree at most `8` in characteristic `2`, and the seven Taylor identities.
* `rho_formula` (the setting): the formula `R = D_j + Y_j ε + ∑_σ λ_(j, σ) ε_σ + W_j ε ^ 2 + Z'_j + a_(8, ρ) ε ^ 4`.
* `value_V`, `deep_bound`, `exists_deep_index`, `ge_sub_of_deep`, `deepTriples`, `exercise5_triples` and `deep_bound_of_mem` (the setting and Exercise 5): the bounds (V), the statement (M) on deep indices, and the twelve triples.
* `boundary_bounds`, `div_two_terms` and `square_tie` (Theorem 11.52.2): the bounds and the division of the proof.
* `shift_bound`, `add_mul_le_of_forall_lt`, `exponent_const_smul`, `step_three_bounds`, `step_five_bounds_eight`, `step_six_eight` and `div_quadratic` (Theorem 11.52.3): the bounds of Steps 1 to 5, `B_{j+1} = B_j`, and the identity and the division of Step 6.
* `height_two_bounds` and `step_four_two` (Theorem 11.52.4): the bounds of Step 3 and the identity of Step 4.
* `pow_five_char_two`, `pow_six_char_two`, `pow_seven_char_two`, `row_seven_step`, `quartic_tie`, `height_six_tie`, `height_six_theta` and `odd_heights_bounds` (Theorem 11.52.5): the polynomials `u (ζ + c) ^ h`, the step of the row `7`, the identities with `C_j` and `G ψ ^ 2 + H ψ + C`, the formula for `e_ρ(G ψ ^ 2 + H ψ + C)`, and the bounds.
* `pow_eight_char_two` (Corollary 11.52.6): `u (ζ + c) ^ 8 = u (ζ ^ 8 + c ^ 8)`.
* `exercise2_five`, `exercise2_seven` and `exercise2_parity` (Exercise 2): the conditions on the lines of the second kind of the heights `5` and `7`, and the parities of `C(5, l)`, `C(7, l)` and of all `C(l, i)` with `l ≤ 8`.
* `example_eight_derivative_five`, `example_eight_derivative_seven` and `example_eight_hasse` (Example 11.52.8), and `exercise3_exponents` and `exercise3_values` (Exercise 3).
* `example_boundary_coeffs`, `example_boundary_psi` and `example_boundary_hasse` (Example 11.52.9), and `thetaVec`, `thetaVec_val`, `boundaryM`, `exercise4_vectors` and `exercise4_arc_values` (Exercise 4).
* `height_eight_bounds` (the height eight and Exercise 6).

No hypothesis is a claim of the handbook. The facts on the supports of Hahn series and on the values are hypotheses of the lemmas, and each docstring says which step of the handbook gives them.

## What is not proved

* The Hahn field, the admissible series, the components `e_ρ` as maps on series, and the formal toric processes with their leading lines, kinds and heights are not in Lean. So Lemma 11.52.1 is in Lean only as the contraction of the sets of exponents and the identities of its proof, and Theorems 11.52.2, 11.52.3, 11.52.4 and 11.52.5 and Corollary 11.52.6 are not in Lean as whole statements. Only their algebraic and numerical steps above are in Lean.
* Corollary 11.52.7 is a claim through Lemma 11.42.11, and it is not in Lean.
* The claims of Examples 11.52.8 and 11.52.9 on the leading lines and on the pairs that stop are not in Lean. Only the polynomial identities, the exponents and the values are in Lean.
* Problem 11.52.10 is open.

## References

* The handbook, Volume 9, Section 11.52 (Lemma 11.52.1, Theorems 11.52.2, 11.52.3, 11.52.4 and 11.52.5, Corollary 11.52.6, Examples 11.52.8 and 11.52.9, Exercises 1 to 6).
-/

open Finset

namespace Singularity

namespace T7RigidDegreeEight

open T7BoundedArcs T7RigidShape T7RigidDegreeFour

/-! ### Lemma 11.52.1: the contraction for squares and fourth powers -/

section Contraction

variable {κ : Type*}

/-- **Lemma 11.52.1, part 1, the contraction of supports** (Volume 9 of the handbook). Let `Ex ⊆ ℤ ^ m` be a set of exponents with values in `[γ₀, Λ)`. Let `LA σ` be finite sets of exponents with `2 w(L) + w(σ) ≥ Λ` for `L ∈ LA σ`, and `LN σ τ` finite sets of exponents with `2 w(L) + w(τ) ≥ (3 Λ + w(σ)) / 2` for `L ∈ LN σ τ`. Let each `A ∈ Ex` lie in the finite set `T₀`, or be `A = (σ + L) + (A' - σ) / 2` with `L ∈ LA σ` and `A' ∈ Ex`, or be `A = (τ + L) + (A' - σ - 2 τ) / 4` with `L ∈ LN σ τ` and `A' ∈ Ex`. Then `Ex` is finite. In the proof of the lemma `Ex` is the set of the exponents of `ψ`, `T₀` the exponents of `ψ` that are exponents of `α_0`, `LA σ` the exponents of `A_σ` and `LN σ τ` the exponents of `ν_(σ, τ)`. The bounds on `LA σ` and `LN σ τ` come from `w(A) ≥ Λ` and `w(ν_σ) ≥ (3 Λ + w(σ)) / 2`, and the two forms of the exponents come from `θ = ψ + α_0 + ∑_σ x ^ σ A_σ ψ_σ + ∑_(σ, τ) x ^ τ ν_(σ, τ) ψ_(σ, τ)` with `w(θ) ≥ Λ`. These facts on the supports of Hahn series are the hypotheses. The proof applies `T7RigidDegreeFour.finite_of_contraction_two` (Lemma 11.50.1, part 2) to the exponents of `x ^ σ A_σ` and `x ^ τ ν_(σ, τ)`, with the bounds of `T7RigidDegreeFour.step_six_bounds`. -/
theorem finite_of_contraction_square [Fintype κ] [DecidableEq κ] (w : (κ → ℤ) →+ ℝ) {Λ γ₀ : ℝ}
    (Ex : Set (κ → ℤ)) (T₀ : Finset (κ → ℤ)) (LA : (κ → Fin 2) → Finset (κ → ℤ))
    (LN : (κ → Fin 2) → (κ → Fin 2) → Finset (κ → ℤ))
    (hLA : ∀ σ, ∀ L ∈ LA σ, Λ ≤ 2 * w L + w (cls σ))
    (hLN : ∀ σ τ, ∀ L ∈ LN σ τ, (3 * Λ + w (cls σ)) / 2 ≤ 2 * w L + w (cls τ))
    (hlow : ∀ A ∈ Ex, γ₀ ≤ w A) (hup : ∀ A ∈ Ex, w A < Λ)
    (hstep : ∀ A ∈ Ex, A ∈ T₀ ∨
      (∃ σ : κ → Fin 2, ∃ L ∈ LA σ, ∃ A' ∈ Ex,
        (2 : ℤ) • A = (2 : ℤ) • (cls σ + L) + A' - cls σ) ∨
      (∃ σ τ : κ → Fin 2, ∃ L ∈ LN σ τ, ∃ A' ∈ Ex,
        (4 : ℤ) • A = (4 : ℤ) • (cls τ + L) + A' - cls σ - (2 : ℤ) • cls τ)) :
    Ex.Finite := by
  classical
  refine finite_of_contraction_two w Ex T₀ (Finset.univ.biUnion fun σ => (LA σ).image (cls σ + ·))
    (Finset.univ.biUnion fun σ => Finset.univ.biUnion fun τ => (LN σ τ).image (cls τ + ·))
    hlow hup fun A hA => ?_
  rcases hstep A hA with h | ⟨σ, L, hL, A', hA', hEq⟩ | ⟨σ, τ, L, hL, A', hA', hEq⟩
  · exact Or.inl h
  · refine Or.inr (Or.inl ⟨σ, cls σ + L, ?_, A', hA', hEq, ?_⟩)
    · exact Finset.mem_biUnion.2 ⟨σ, Finset.mem_univ _, Finset.mem_image.2 ⟨L, hL, rfl⟩⟩
    · have := hLA σ L hL
      rw [map_add]
      linarith
  · refine Or.inr (Or.inr ⟨σ, τ, cls τ + L, ?_, A', hA', hEq, ?_⟩)
    · exact Finset.mem_biUnion.2 ⟨σ, Finset.mem_univ _, Finset.mem_biUnion.2
        ⟨τ, Finset.mem_univ _, Finset.mem_image.2 ⟨L, hL, rfl⟩⟩⟩
    · have := hLN σ τ L hL
      rw [map_add]
      linarith

/-- **Lemma 11.52.1, part 1, the contradiction** (Volume 9 of the handbook). The exponents `M_{i+1}` of an arc are infinitely many and distinct, so they cannot satisfy the closure of `finite_of_contraction_square`. -/
theorem not_injective_of_contraction_square [Fintype κ] [DecidableEq κ] (w : (κ → ℤ) →+ ℝ)
    {Λ γ₀ : ℝ} (M : ℕ → κ → ℤ) (hM : Function.Injective M) (T₀ : Finset (κ → ℤ))
    (LA : (κ → Fin 2) → Finset (κ → ℤ)) (LN : (κ → Fin 2) → (κ → Fin 2) → Finset (κ → ℤ))
    (hLA : ∀ σ, ∀ L ∈ LA σ, Λ ≤ 2 * w L + w (cls σ))
    (hLN : ∀ σ τ, ∀ L ∈ LN σ τ, (3 * Λ + w (cls σ)) / 2 ≤ 2 * w L + w (cls τ))
    (hlow : ∀ i, γ₀ ≤ w (M i)) (hup : ∀ i, w (M i) < Λ)
    (hstep : ∀ i, M i ∈ T₀ ∨
      (∃ σ : κ → Fin 2, ∃ L ∈ LA σ, ∃ i',
        (2 : ℤ) • M i = (2 : ℤ) • (cls σ + L) + M i' - cls σ) ∨
      (∃ σ τ : κ → Fin 2, ∃ L ∈ LN σ τ, ∃ i',
        (4 : ℤ) • M i = (4 : ℤ) • (cls τ + L) + M i' - cls σ - (2 : ℤ) • cls τ)) : False := by
  have hfin := finite_of_contraction_square w (Set.range M) T₀ LA LN hLA hLN
    (by rintro _ ⟨i, rfl⟩; exact hlow i) (by rintro _ ⟨i, rfl⟩; exact hup i) (by
      rintro _ ⟨i, rfl⟩
      rcases hstep i with h | ⟨σ, L, hL, i', h1⟩ | ⟨σ, τ, L, hL, i', h1⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨σ, L, hL, M i', ⟨i', rfl⟩, h1⟩)
      · exact Or.inr (Or.inr ⟨σ, τ, L, hL, M i', ⟨i', rfl⟩, h1⟩))
  exact Set.infinite_range_of_injective hM hfin

variable [Fintype κ] [DecidableEq κ] {S : Type*} [CommRing S] [CharP S 2]

/-- **Lemma 11.52.1, part 2, the class `0`** (Volume 9 of the handbook). In characteristic `2`, write `A = ∑_σ x ^ σ A_σ ^ 2` and `α = ∑_ρ x ^ ρ α_ρ ^ 2`. Then `ψ ^ 4 + A ψ ^ 2 + α = ∑_ρ x ^ ρ T_ρ ^ 2` with `T_ρ = [ρ = 0] ψ ^ 2 + A_ρ ψ + α_ρ`. So `e_0(ψ ^ 4 + A ψ ^ 2 + α) = (ψ ^ 2 + A_0 ψ + α_0) ^ 2`. -/
theorem fourth_class_zero (X : Multiplicative (κ → ℤ) →* S) {ψ A α : S} {Ac αc : (κ → Fin 2) → S}
    (hA : A = ∑ σ, xc X σ * Ac σ ^ 2) (hα : α = ∑ ρ, xc X ρ * αc ρ ^ 2) :
    ψ ^ 4 + A * ψ ^ 2 + α =
      ∑ ρ, xc X ρ * ((if ρ = 0 then ψ ^ 2 else 0) + Ac ρ * ψ + αc ρ) ^ 2 := by
  have h3 : ψ ^ 4 = ∑ ρ : κ → Fin 2, xc X ρ * (if ρ = 0 then ψ ^ 2 else 0) ^ 2 := by
    rw [Finset.sum_eq_single (0 : κ → Fin 2) (fun ρ _ hρ => by simp [hρ])
      (fun h => absurd (Finset.mem_univ _) h)]
    simp only [↓reduceIte, xc_zero, one_mul]
    ring
  have h4 : A * ψ ^ 2 = ∑ ρ, xc X ρ * (Ac ρ * ψ) ^ 2 := by
    rw [hA, Finset.sum_mul]
    exact Finset.sum_congr rfl fun ρ _ => by ring
  rw [h3, h4, hα, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [add_pow_char, add_pow_char]
  ring

/-- **Lemma 11.52.1, part 2, the bounds** (Volume 9 of the handbook). If `w(A) ≥ 2 Λ` and `2 w(A_0) ≥ w(A)`, then `w(A_0) ≥ Λ`. If `2 v ≥ 4 Λ` for `v = w(ψ ^ 2 + A_0 ψ + α_0)`, then `v ≥ 2 Λ`. So part 1 with `ν_σ = 0` applies. -/
theorem fourth_class_zero_bounds {Λ a a₀ v : ℝ} (ha : 2 * Λ ≤ a) (ha₀ : a ≤ 2 * a₀)
    (hv : 4 * Λ ≤ 2 * v) : Λ ≤ a₀ ∧ 2 * Λ ≤ v := by
  constructor <;> linarith

end Contraction

/-! ### Hasse derivatives and Taylor identities in characteristic `2` -/

section Hasse

open Polynomial

variable {R : Type*} [CommRing R] [CharP R 2]

/-- **The Hasse derivatives of a polynomial of degree eight** (Volume 9, Section 11.52, the setting and Exercise 1, of the handbook). In characteristic `2`, for `F₀ = ∑_{l ≤ 8} a_l t ^ l`, `F₀^[1] = a_1 + a_3 t ^ 2 + a_5 t ^ 4 + a_7 t ^ 6`, `F₀^[2] = a_2 + a_3 t + a_6 t ^ 4 + a_7 t ^ 5`, `F₀^[3] = a_3 + a_7 t ^ 4`, `F₀^[4] = a_4 + a_5 t + a_6 t ^ 2 + a_7 t ^ 3`, `F₀^[5] = a_5 + a_7 t ^ 2`, `F₀^[6] = a_6 + a_7 t`, `F₀^[7] = a_7` and `F₀^[8] = a_8`. The proof uses the parity of the binomial coefficients `C(l, i)` for `l ≤ 8`. -/
theorem hasseDeriv_degree_eight {F : R[X]} (a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ : R)
    (hF : F = C a₀ + C a₁ * X + C a₂ * X ^ 2 + C a₃ * X ^ 3 + C a₄ * X ^ 4 + C a₅ * X ^ 5 +
      C a₆ * X ^ 6 + C a₇ * X ^ 7 + C a₈ * X ^ 8) :
    hasseDeriv 1 F = C a₁ + C a₃ * X ^ 2 + C a₅ * X ^ 4 + C a₇ * X ^ 6 ∧
      hasseDeriv 2 F = C a₂ + C a₃ * X + C a₆ * X ^ 4 + C a₇ * X ^ 5 ∧
      hasseDeriv 3 F = C a₃ + C a₇ * X ^ 4 ∧
      hasseDeriv 4 F = C a₄ + C a₅ * X + C a₆ * X ^ 2 + C a₇ * X ^ 3 ∧
      hasseDeriv 5 F = C a₅ + C a₇ * X ^ 2 ∧ hasseDeriv 6 F = C a₆ + C a₇ * X ∧
      hasseDeriv 7 F = C a₇ ∧ hasseDeriv 8 F = C a₈ := by
  have h2 : (2 : R) = 0 := CharTwo.two_eq_zero
  have h3 : (3 : R) = 1 := by linear_combination h2
  have h4 : (4 : R) = 0 := by linear_combination 2 * h2
  have h5 : (5 : R) = 1 := by linear_combination 2 * h2
  have h6 : (6 : R) = 0 := by linear_combination 3 * h2
  have h7 : (7 : R) = 1 := by linear_combination 3 * h2
  have h8 : (8 : R) = 0 := by linear_combination 4 * h2
  have h10 : (10 : R) = 0 := by linear_combination 5 * h2
  have h15 : (15 : R) = 1 := by linear_combination 7 * h2
  have h20 : (20 : R) = 0 := by linear_combination 10 * h2
  have h21 : (21 : R) = 1 := by linear_combination 10 * h2
  have h28 : (28 : R) = 0 := by linear_combination 14 * h2
  have h35 : (35 : R) = 1 := by linear_combination 17 * h2
  have h56 : (56 : R) = 0 := by linear_combination 28 * h2
  have h70 : (70 : R) = 0 := by linear_combination 35 * h2
  have e : F = monomial 0 a₀ + monomial 1 a₁ + monomial 2 a₂ + monomial 3 a₃ + monomial 4 a₄ +
      monomial 5 a₅ + monomial 6 a₆ + monomial 7 a₇ + monomial 8 a₈ := by
    simp only [hF, ← C_mul_X_pow_eq_monomial, pow_zero, mul_one, pow_one]
  rw [e]
  simp only [map_add, hasseDeriv_monomial]
  norm_num [Nat.choose, ← C_mul_X_pow_eq_monomial]
  simp only [h2, h3, h4, h5, h6, h7, h8, h10, h15, h20, h21, h28, h35, h56, h70, map_zero,
    map_one, zero_mul, one_mul, add_zero, and_self]

/-- **The powers of a sum in characteristic `2`, up to the exponent eight** (Volume 9, Section 11.52, of the handbook). `(s + e) ^ 3 = s ^ 3 + s ^ 2 e + s e ^ 2 + e ^ 3`, `(s + e) ^ 4 = s ^ 4 + e ^ 4`, `(s + e) ^ 5 = s ^ 5 + s ^ 4 e + s e ^ 4 + e ^ 5`, `(s + e) ^ 6 = s ^ 6 + s ^ 4 e ^ 2 + s ^ 2 e ^ 4 + e ^ 6`, `(s + e) ^ 7 = ∑_{i ≤ 7} s ^ i e ^ (7 - i)` and `(s + e) ^ 8 = s ^ 8 + e ^ 8`. These are the parities of `C(h, l)` for `h ≤ 8`. -/
theorem add_pow_le_eight (s e : R) :
    (s + e) ^ 3 = s ^ 3 + s ^ 2 * e + s * e ^ 2 + e ^ 3 ∧ (s + e) ^ 4 = s ^ 4 + e ^ 4 ∧
      (s + e) ^ 5 = s ^ 5 + s ^ 4 * e + s * e ^ 4 + e ^ 5 ∧
      (s + e) ^ 6 = s ^ 6 + s ^ 4 * e ^ 2 + s ^ 2 * e ^ 4 + e ^ 6 ∧
      (s + e) ^ 7 = s ^ 7 + s ^ 6 * e + s ^ 5 * e ^ 2 + s ^ 4 * e ^ 3 + s ^ 3 * e ^ 4 +
        s ^ 2 * e ^ 5 + s * e ^ 6 + e ^ 7 ∧
      (s + e) ^ 8 = s ^ 8 + e ^ 8 := by
  have e2 : (s + e) ^ 2 = s ^ 2 + e ^ 2 := add_pow_char _ _ _
  have e3 : (s + e) ^ 3 = s ^ 3 + s ^ 2 * e + s * e ^ 2 + e ^ 3 := by
    rw [show (s + e) ^ 3 = (s + e) * (s + e) ^ 2 by ring, e2]
    ring
  have e4 : (s + e) ^ 4 = s ^ 4 + e ^ 4 := by
    rw [show (s + e) ^ 4 = ((s + e) ^ 2) ^ 2 by ring, e2, add_pow_char]
    ring
  have e8 : (s + e) ^ 8 = s ^ 8 + e ^ 8 := by
    rw [show (s + e) ^ 8 = ((s + e) ^ 4) ^ 2 by ring, e4, add_pow_char]
    ring
  refine ⟨e3, e4, ?_, ?_, ?_, e8⟩
  · rw [show (s + e) ^ 5 = (s + e) * (s + e) ^ 4 by ring, e4]
    ring
  · rw [show (s + e) ^ 6 = (s + e) ^ 2 * (s + e) ^ 4 by ring, e2, e4]
    ring
  · rw [show (s + e) ^ 7 = (s + e) ^ 3 * (s + e) ^ 4 by ring, e3, e4]
    ring

/-- **The Taylor identities of the setting** (Volume 9, Section 11.52, Exercise 1, of the handbook). In characteristic `2`, let `F₀ = ∑_{l ≤ 8} a_l t ^ l` and let `F₀^[l]` be the Hasse derivatives of `hasseDeriv_degree_eight`. Then for `φ = s` and `η = e`: `F₀^[1](s + e) = F₀^[1](s) + F₀^[3](s) e ^ 2 + F₀^[5](s) e ^ 4 + a_7 e ^ 6`, `F₀^[2](s + e) = F₀^[2](s) + F₀^[3](s) e + F₀^[6](s) e ^ 4 + a_7 e ^ 5`, `F₀^[3](s + e) = F₀^[3](s) + a_7 e ^ 4`, `F₀^[4](s + e) = F₀^[4](s) + F₀^[5](s) e + F₀^[6](s) e ^ 2 + a_7 e ^ 3`, `F₀^[5](s + e) = F₀^[5](s) + a_7 e ^ 2`, `F₀^[6](s + e) = F₀^[6](s) + a_7 e`, and `F₀(s + e) = F₀(s) + e F₀^[1](s + e) + F₀^[2](s) e ^ 2 + F₀^[4](s) e ^ 4 + F₀^[6](s) e ^ 6 + a_8 e ^ 8`. -/
theorem taylor_degree_eight (a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ s e : R) :
    a₁ + a₃ * (s + e) ^ 2 + a₅ * (s + e) ^ 4 + a₇ * (s + e) ^ 6 =
        (a₁ + a₃ * s ^ 2 + a₅ * s ^ 4 + a₇ * s ^ 6) + (a₃ + a₇ * s ^ 4) * e ^ 2 +
          (a₅ + a₇ * s ^ 2) * e ^ 4 + a₇ * e ^ 6 ∧
      a₂ + a₃ * (s + e) + a₆ * (s + e) ^ 4 + a₇ * (s + e) ^ 5 =
        (a₂ + a₃ * s + a₆ * s ^ 4 + a₇ * s ^ 5) + (a₃ + a₇ * s ^ 4) * e +
          (a₆ + a₇ * s) * e ^ 4 + a₇ * e ^ 5 ∧
      a₃ + a₇ * (s + e) ^ 4 = (a₃ + a₇ * s ^ 4) + a₇ * e ^ 4 ∧
      a₄ + a₅ * (s + e) + a₆ * (s + e) ^ 2 + a₇ * (s + e) ^ 3 =
        (a₄ + a₅ * s + a₆ * s ^ 2 + a₇ * s ^ 3) + (a₅ + a₇ * s ^ 2) * e +
          (a₆ + a₇ * s) * e ^ 2 + a₇ * e ^ 3 ∧
      a₅ + a₇ * (s + e) ^ 2 = (a₅ + a₇ * s ^ 2) + a₇ * e ^ 2 ∧
      a₆ + a₇ * (s + e) = (a₆ + a₇ * s) + a₇ * e ∧
      a₀ + a₁ * (s + e) + a₂ * (s + e) ^ 2 + a₃ * (s + e) ^ 3 + a₄ * (s + e) ^ 4 +
          a₅ * (s + e) ^ 5 + a₆ * (s + e) ^ 6 + a₇ * (s + e) ^ 7 + a₈ * (s + e) ^ 8 =
        (a₀ + a₁ * s + a₂ * s ^ 2 + a₃ * s ^ 3 + a₄ * s ^ 4 + a₅ * s ^ 5 + a₆ * s ^ 6 +
            a₇ * s ^ 7 + a₈ * s ^ 8) +
          e * (a₁ + a₃ * (s + e) ^ 2 + a₅ * (s + e) ^ 4 + a₇ * (s + e) ^ 6) +
          (a₂ + a₃ * s + a₆ * s ^ 4 + a₇ * s ^ 5) * e ^ 2 +
          (a₄ + a₅ * s + a₆ * s ^ 2 + a₇ * s ^ 3) * e ^ 4 + (a₆ + a₇ * s) * e ^ 6 +
          a₈ * e ^ 8 := by
  obtain ⟨e3, e4, e5, e6, e7, e8⟩ := add_pow_le_eight s e
  have e2 : (s + e) ^ 2 = s ^ 2 + e ^ 2 := add_pow_char _ _ _
  simp only [e2, e3, e4, e5, e6, e7, e8]
  exact ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩

end Hasse

/-! ### The element `R` of the setting -/

section Rho

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {S : Type*} [CommRing S] [CharP S 2]

/-- **The element `R` of the setting** (Volume 9, Section 11.52, of the handbook). In characteristic `2`, let `ε = ∑_σ x ^ σ ε_σ ^ 2`, `F₀(ψ_{<j}) = ∑_ρ x ^ ρ D_ρ ^ 2`, `F₀^[2](ψ_{<j}) = ∑_ρ x ^ ρ Y_ρ ^ 2`, `F₀^[4](ψ_{<j}) = ∑_ρ x ^ ρ W_ρ ^ 2`, `F₀^[6](ψ_{<j}) = ∑_ρ x ^ ρ V_ρ ^ 2`, `a_8 = ∑_ρ x ^ ρ a_(8, ρ) ^ 2`, and let `H = F₀^[1](ψ) = ∑_τ x ^ τ H_τ ^ 2` with `H_τ = Q_τ + S_(3, τ) ε + S_(5, τ) ε ^ 2 + a_(7, τ) ε ^ 3`. Then the last Taylor identity `f̂ = F₀(ψ_{<j}) + ε H + F₀^[2](ψ_{<j}) ε ^ 2 + F₀^[4](ψ_{<j}) ε ^ 4 + F₀^[6](ψ_{<j}) ε ^ 6 + a_8 ε ^ 8` gives `f̂ = ∑_ρ x ^ ρ R_ρ ^ 2` with `R_ρ = D_ρ + Y_ρ ε + ∑_σ λ_σ ε_σ + W_ρ ε ^ 2 + Z'_ρ + a_(8, ρ) ε ^ 4`, where `λ_σ = x ^ (σ \ ρ) Q_(σ ⊕ ρ)` and `Z'_ρ = V_ρ ε ^ 3 + ∑_σ x ^ (σ \ ρ) ε_σ (S_(3, τ) ε + S_(5, τ) ε ^ 2 + a_(7, τ) ε ^ 3)` with `τ = σ ⊕ ρ`. The component of the class `ρ` is the element `R` of the handbook. -/
theorem rho_formula (X : Multiplicative (κ → ℤ) →* S) {ε : S}
    (Dc Yc Wc Vc a₈c Qc S₃c S₅c a₇c εc : (κ → Fin 2) → S) (hε : ε = ∑ σ, xc X σ * εc σ ^ 2) :
    (∑ ρ, xc X ρ * Dc ρ ^ 2) +
        ε * ∑ τ, xc X τ * (Qc τ + S₃c τ * ε + S₅c τ * ε ^ 2 + a₇c τ * ε ^ 3) ^ 2 +
        (∑ ρ, xc X ρ * Yc ρ ^ 2) * ε ^ 2 + (∑ ρ, xc X ρ * Wc ρ ^ 2) * ε ^ 4 +
        (∑ ρ, xc X ρ * Vc ρ ^ 2) * ε ^ 6 + (∑ ρ, xc X ρ * a₈c ρ ^ 2) * ε ^ 8 =
      ∑ ρ, xc X ρ * (Dc ρ + Yc ρ * ε +
        ∑ σ, xc X (classDiff σ ρ) * Qc (classXor σ ρ) * εc σ + Wc ρ * ε ^ 2 +
        (Vc ρ * ε ^ 3 + ∑ σ, xc X (classDiff σ ρ) * εc σ *
          (S₃c (classXor σ ρ) * ε + S₅c (classXor σ ρ) * ε ^ 2 + a₇c (classXor σ ρ) * ε ^ 3)) +
        a₈c ρ * ε ^ 4) ^ 2 := by
  have h1 := mul_sum_sq X εc (fun τ => Qc τ + S₃c τ * ε + S₅c τ * ε ^ 2 + a₇c τ * ε ^ 3)
  rw [← hε] at h1
  have hsplit : ∀ ρ, ∑ σ, xc X (classDiff σ ρ) * εc σ * (Qc (classXor σ ρ) +
      S₃c (classXor σ ρ) * ε + S₅c (classXor σ ρ) * ε ^ 2 + a₇c (classXor σ ρ) * ε ^ 3) =
        ∑ σ, xc X (classDiff σ ρ) * Qc (classXor σ ρ) * εc σ +
          ∑ σ, xc X (classDiff σ ρ) * εc σ * (S₃c (classXor σ ρ) * ε +
            S₅c (classXor σ ρ) * ε ^ 2 + a₇c (classXor σ ρ) * ε ^ 3) := by
    intro ρ
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun σ _ => by ring
  rw [h1]
  simp only [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [hsplit ρ]
  simp only [add_pow_char, mul_pow]
  ring

end Rho

/-! ### Values and deep indices -/

section Bounds

open Filter Topology

variable {κ : Type*}

/-- **The bounds (V) of the setting** (Volume 9, Section 11.52, of the handbook). Let `τ = σ ⊕ ρ` and `β' = (β - w(ρ)) / 2`. If `w(X_τ) ≥ (w(X) - w(τ)) / 2` and `w(ε_σ) ≥ (γ_j - w(σ)) / 2`, then `w(x ^ (σ \ ρ) X_τ ε ^ a) ≥ β' + (w(X) - β + w(σ)) / 2 + a γ_j` and `w(x ^ (σ \ ρ) ε_σ X_τ ε ^ a) ≥ β' + (w(X) - β + (2 a + 1) γ_j) / 2`. The values of the products are the sums on the right. -/
theorem value_V (w : (κ → ℤ) →+ ℝ) (σ ρ : κ → Fin 2) {β wX vX vε γ a : ℝ}
    (hX : (wX - w (cls (classXor σ ρ))) / 2 ≤ vX) (hε : (γ - w (cls σ)) / 2 ≤ vε) :
    (β - w (cls ρ)) / 2 + (wX - β + w (cls σ)) / 2 + a * γ ≤
        w (cls (classDiff σ ρ)) + vX + a * γ ∧
      (β - w (cls ρ)) / 2 + (wX - β + (2 * a + 1) * γ) / 2 ≤
        w (cls (classDiff σ ρ)) + vε + vX + a * γ := by
  have e := congrArg w (two_smul_cls_classDiff σ ρ)
  rw [map_sub, map_add, map_nsmul, nsmul_eq_mul] at e
  push_cast at e
  constructor <;> linarith

/-- **The statement (M) of the setting** (Volume 9, Section 11.52, Exercise 5, of the handbook). Let `γ_j ≤ Λ`, `γ_J ≤ Λ` and let `j` be deep, that is `8 (Λ - γ_j) ≤ Λ - γ_J`. Then `a γ_j ≥ b Λ + c γ_J` for all natural numbers `a`, `b` and `c` with `a = b + c`, `c ≥ 1` and `a ≤ 8`. -/
theorem deep_bound {Λ γ γJ : ℝ} {a b c : ℕ} (hγ : γ ≤ Λ) (hJ : γJ ≤ Λ)
    (hdeep : 8 * (Λ - γ) ≤ Λ - γJ) (habc : a = b + c) (hc : 1 ≤ c) (ha : a ≤ 8) :
    b * Λ + c * γJ ≤ a * γ := by
  have hab : (a : ℝ) = b + c := by exact_mod_cast habc
  have hc' : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have ha' : (a : ℝ) ≤ 8 := by exact_mod_cast ha
  have h1 : (a : ℝ) * (Λ - γ) ≤ 8 * (Λ - γ) := mul_le_mul_of_nonneg_right ha' (by linarith)
  have h2 : (1 : ℝ) * (Λ - γJ) ≤ c * (Λ - γJ) := mul_le_mul_of_nonneg_right hc' (by linarith)
  rw [hab] at h1 ⊢
  nlinarith

/-- **Deep indices exist** (Volume 9, Section 11.52, the setting, of the handbook). If `γ_j → Λ`, `γ_J < Λ` and `δ > 0`, then there is `j ≥ J` with `8 (Λ - γ_j) ≤ Λ - γ_J` and `3 (Λ - γ_j) ≤ δ`. -/
theorem exists_deep_index {γ : ℕ → ℝ} {Λ δ : ℝ} (J : ℕ) (hγ : Tendsto γ atTop (𝓝 Λ))
    (hJ : γ J < Λ) (hδ : 0 < δ) :
    ∃ j ≥ J, 8 * (Λ - γ j) ≤ Λ - γ J ∧ 3 * (Λ - γ j) ≤ δ := by
  have hm : max (Λ - (Λ - γ J) / 8) (Λ - δ / 3) < Λ := by
    simp only [max_lt_iff]
    constructor <;> linarith
  obtain ⟨j, h1, h2⟩ := ((hγ.eventually (lt_mem_nhds hm)).and (eventually_ge_atTop J)).exists
  simp only [max_lt_iff] at h1
  exact ⟨j, h2, by linarith [h1.1], by linarith [h1.2]⟩

/-- **The last remark of the setting** (Volume 9, Section 11.52, of the handbook). If `δ > 0` and `3 (Λ - γ_j) ≤ δ`, then `γ_j ≥ Λ - δ / r` for `r = 1, 2, 3`. -/
theorem ge_sub_of_deep {Λ γ δ : ℝ} (hδ : 0 < δ) (h : 3 * (Λ - γ) ≤ δ) :
    Λ - δ ≤ γ ∧ Λ - δ / 2 ≤ γ ∧ Λ - δ / 3 ≤ γ := by
  refine ⟨by linarith, by linarith, by linarith⟩

/-- The twelve triples `(a, b, c)` of the instances of (M) in the proofs of Theorems 11.52.3, 11.52.4 and 11.52.5 (Volume 9 of the handbook). -/
def deepTriples : List (ℕ × ℕ × ℕ) :=
  [(2, 1, 1), (3, 1, 2), (3, 2, 1), (4, 1, 3), (4, 2, 2), (4, 3, 1), (5, 2, 3), (5, 4, 1),
    (6, 1, 5), (6, 3, 3), (7, 2, 5), (7, 4, 3)]

/-- **Exercise 5, the check of the triples** (Volume 9, Section 11.52, of the handbook). Each triple `(a, b, c)` of `deepTriples` has `a = b + c`, `c ≥ 1` and `a ≤ 7`. The triples `(6, 4, 2)` and `(6, 2, 4)` of the proof of Theorem 11.52.5 are twice `(3, 2, 1)` and `(3, 1, 2)`. -/
theorem exercise5_triples :
    ∀ t ∈ deepTriples, t.1 = t.2.1 + t.2.2 ∧ 1 ≤ t.2.2 ∧ t.1 ≤ 7 := by
  decide

/-- **Exercise 5, the instances of (M)** (Volume 9, Section 11.52, of the handbook). For a deep `j` each triple `(a, b, c)` of `deepTriples` gives `a γ_j ≥ b Λ + c γ_J`. -/
theorem deep_bound_of_mem {Λ γ γJ : ℝ} (hγ : γ ≤ Λ) (hJ : γJ ≤ Λ)
    (hdeep : 8 * (Λ - γ) ≤ Λ - γJ) {t : ℕ × ℕ × ℕ} (ht : t ∈ deepTriples) :
    t.2.1 * Λ + t.2.2 * γJ ≤ t.1 * γ := by
  obtain ⟨h1, h2, h3⟩ := exercise5_triples t ht
  exact deep_bound hγ hJ hdeep h1 h2 (by omega)

/-- **The passage to the limit** (Volume 9, Section 11.52, of the handbook). If `β + l γ_j < v` for each `j ≥ J` and `γ_j → Λ`, then `β + l Λ ≤ v`. This gives each bound "for each `j ≥ J`, so at least `β + l Λ`" of the proofs, for example `κ ≥ β + Λ` and `w(F₀^[1](ψ)) ≥ β + 3 Λ` in Step 2 of the proof of Theorem 11.52.3. -/
theorem add_mul_le_of_forall_lt {γ : ℕ → ℝ} {β v Λ : ℝ} (l : ℝ) (J : ℕ)
    (hγ : Tendsto γ atTop (𝓝 Λ)) (h : ∀ j ≥ J, β + l * γ j < v) : β + l * Λ ≤ v :=
  le_of_tendsto (tendsto_const_nhds.add (hγ.const_mul l))
    (eventually_atTop.2 ⟨J, fun j hj => (h j hj).le⟩)

/-- **The transport of the bounds from the pair `J`** (Volume 9, Section 11.52, of the handbook). If `γ_J ≤ γ_j` and `c ≥ 0`, then `a γ_j - c γ_J ≥ (a - c) γ_j`. This gives the bounds for each `j ≥ J` in Steps 1, 2 and 4 of the proofs of Theorems 11.52.3 and 11.52.4 and in the proof of Theorem 11.52.5, for example `β - 3 γ_J + 4 γ_j ≥ β + γ_j` and `β - 4 γ_J + 8 γ_j ≥ β + 4 γ_j`. -/
theorem shift_bound {γ γJ : ℝ} (hJ : γJ ≤ γ) (a : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    (a - c) * γ ≤ a * γ - c * γJ := by
  nlinarith

/-- **Theorem 11.52.2, the bounds** (Volume 9 of the handbook). Let `κ = β + Λ` and `γ_j < Λ`. Then the term `a_3 ε_j ^ 2` has the value `κ + 2 γ_j > β + 3 γ_j`, and `β + 3 Λ = κ + 2 Λ`. If `w(a_1 + a_3 ψ ^ 2) ≥ β + 3 Λ`, then `w(ψ ^ 2 + a_1 / a_3) ≥ 2 Λ`. -/
theorem boundary_bounds {β κ' Λ γ v : ℝ} (hκ : κ' = β + Λ) (hγ : γ < Λ) (hv : β + 3 * Λ ≤ v) :
    β + 3 * γ < κ' + 2 * γ ∧ β + 3 * Λ = κ' + 2 * Λ ∧ 2 * Λ ≤ v - κ' := by
  refine ⟨by linarith, by linarith, by linarith⟩

/-- **Theorem 11.52.3, the bounds for a deep index** (Volume 9 of the handbook). Let `γ_J ≤ Λ`, `8 (Λ - γ_j) ≤ Λ - γ_J`, `δ > 0` and `3 (Λ - γ_j) ≤ δ`. Then Step 3 uses `4 γ_j - 3 γ_J ≥ Λ`, `4 γ_j - γ_J ≥ 3 Λ` and `6 γ_j - 3 γ_J ≥ 3 Λ`, the triples `(4, 1, 3)`, `(4, 3, 1)` and `(6, 3, 3)`. Step 5 (ii) uses `Λ + δ + γ_j ≥ 2 Λ`, `5 γ_j - 3 γ_J ≥ 2 Λ` and `4 γ_j - 2 γ_J ≥ 2 Λ`. Step 5 (iii) uses `Λ + δ + 2 γ_j ≥ 3 Λ`. Step 5 (iv) uses `3 γ_j - γ_J ≥ 2 Λ`, `Λ + δ + 3 γ_j ≥ 4 Λ`, `7 γ_j - 3 γ_J ≥ 4 Λ` and `5 γ_j - γ_J ≥ 4 Λ`. -/
theorem step_three_bounds {Λ γ γJ δ : ℝ} (hJ : γJ ≤ Λ)
    (hdeep : 8 * (Λ - γ) ≤ Λ - γJ) (hδ : 0 < δ) (h3 : 3 * (Λ - γ) ≤ δ) :
    Λ ≤ 4 * γ - 3 * γJ ∧ 3 * Λ ≤ 4 * γ - γJ ∧ 3 * Λ ≤ 6 * γ - 3 * γJ ∧
      2 * Λ ≤ Λ + δ + γ ∧ 2 * Λ ≤ 5 * γ - 3 * γJ ∧ 2 * Λ ≤ 4 * γ - 2 * γJ ∧
      3 * Λ ≤ Λ + δ + 2 * γ ∧
      2 * Λ ≤ 3 * γ - γJ ∧ 4 * Λ ≤ Λ + δ + 3 * γ ∧ 4 * Λ ≤ 7 * γ - 3 * γJ ∧
      4 * Λ ≤ 5 * γ - γJ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- **Theorem 11.52.3, Step 5, the bounds of the terms** (Volume 9 of the handbook). With `β' = (β - w(ρ)) / 2`: (iii) if `w(X) - β + 2 a γ_j ≥ 3 Λ`, then the bound `β' + (w(X) - β + w(σ)) / 2 + a γ_j` of (V) is at least `β' + (3 Λ + w(σ)) / 2`; (iv) if `w(X) - β + (2 a + 1) γ_j ≥ 4 Λ`, then the bound `β' + (w(X) - β + (2 a + 1) γ_j) / 2` is at least `β' + 2 Λ`. -/
theorem step_five_bounds_eight {Λ β β' wX s γ a : ℝ} :
    (3 * Λ ≤ wX - β + 2 * a * γ → β' + (3 * Λ + s) / 2 ≤ β' + (wX - β + s) / 2 + a * γ) ∧
      (4 * Λ ≤ wX - β + (2 * a + 1) * γ →
        β' + 2 * Λ ≤ β' + (wX - β + (2 * a + 1) * γ) / 2) := by
  constructor <;> intro h <;> linarith

/-- **Theorem 11.52.4, the bounds for a deep index** (Volume 9 of the handbook). Step 3 uses the triples `(2, 1, 1)`, `(4, 1, 3)`, `(6, 1, 5)`, `(3, 1, 2)`, `(3, 2, 1)`, `(5, 2, 3)` and `(7, 2, 5)`. -/
theorem height_two_bounds {Λ γ γJ : ℝ} (hJ : γJ ≤ Λ)
    (hdeep : 8 * (Λ - γ) ≤ Λ - γJ) :
    Λ ≤ 2 * γ - γJ ∧ Λ ≤ 4 * γ - 3 * γJ ∧ Λ ≤ 6 * γ - 5 * γJ ∧ Λ ≤ 3 * γ - 2 * γJ ∧
      2 * Λ ≤ 3 * γ - γJ ∧ 2 * Λ ≤ 5 * γ - 3 * γJ ∧ 2 * Λ ≤ 7 * γ - 5 * γJ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- **Theorem 11.52.5, the step of the row `7`** (Volume 9 of the handbook). If the row `7` has no point on the line of the height `h`, then `κ_7 + 7 γ_j > w(K) + h γ_j`, so `κ_7 + (7 - h) γ_j > w(K)`. For `h = 5`, `3` and `6` the term `a_7 c_j ^ (7 - h) x ^ ((7 - h) M_{j+1})` has a value larger than `w(K)`, and the initial term of the row `h` does not change. -/
theorem row_seven_step {κ₇ K γ : ℝ} (h : ℝ) (hrow : K + h * γ < κ₇ + 7 * γ) :
    K < κ₇ + (7 - h) * γ := by
  linarith

/-- **Theorem 11.52.5, the bounds for a deep index** (Volume 9 of the handbook). The heights `3`, `5` and `6` use `4 γ_j - 2 γ_J ≥ 2 Λ`, `6 γ_j - 4 γ_J ≥ 2 Λ`, `6 γ_j - 2 γ_J ≥ 4 Λ`, `3 γ_j - γ_J ≥ 2 Λ` and `2 γ_j - γ_J ≥ Λ`, the triples `(4, 2, 2)`, `(6, 2, 4)`, `(6, 4, 2)`, `(3, 2, 1)` and `(2, 1, 1)`. -/
theorem odd_heights_bounds {Λ γ γJ : ℝ} (hJ : γJ ≤ Λ)
    (hdeep : 8 * (Λ - γ) ≤ Λ - γJ) :
    2 * Λ ≤ 4 * γ - 2 * γJ ∧ 2 * Λ ≤ 6 * γ - 4 * γJ ∧ 4 * Λ ≤ 6 * γ - 2 * γJ ∧
      2 * Λ ≤ 3 * γ - γJ ∧ Λ ≤ 2 * γ - γJ := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- **The height eight and Exercise 6** (Volume 9, Section 11.52, of the handbook). Let `κ_7 = β + Λ` and `γ_j < Λ`. Then the term `a_7 ε_j ^ 4` has the value `κ_7 + 4 γ_j > β + 5 γ_j`, and `β + 5 Λ = κ_7 + 4 Λ`. For the second part of Exercise 6: if `w(V_j) ≥ β' + Λ` is the best bound, then `β' + Λ + 3 γ_j < β' + 4 Λ`. -/
theorem height_eight_bounds {β β' κ₇ Λ γ : ℝ} (hκ : κ₇ = β + Λ) (hγ : γ < Λ) :
    β + 5 * γ < κ₇ + 4 * γ ∧ β + 5 * Λ = κ₇ + 4 * Λ ∧ β' + Λ + 3 * γ < β' + 4 * Λ := by
  refine ⟨by linarith, by linarith, by linarith⟩

end Bounds

/-! ### The identities of the proofs -/

section Identities

variable {S : Type*} [CommRing S] [CharP S 2]

/-- **Step 3 of the proof of Theorem 11.52.3, and the height `3` in the proof of Theorem 11.52.5** (Volume 9 of the handbook). In characteristic `2`, let `ψ = s + ε` and `F₀^[1](ψ) = F₀^[1](s) + G ε ^ 2 + F₀^[5](s) ε ^ 4 + a_7 ε ^ 6` with `G = F₀^[3](s)`. Then `G ψ ^ 2 + C_j = F₀^[1](ψ) + F₀^[5](s) ε ^ 4 + a_7 ε ^ 6` with `C_j = F₀^[1](s) + G s ^ 2`. For `F₀^[5] = a_7 = 0` and `G = a_3` this is the proof of Theorem 11.52.2. -/
theorem square_tie {ψ s ε G F₁s F₁ψ F₅s a₇ : S} (hψ : ψ = s + ε)
    (hF₁ : F₁ψ = F₁s + G * ε ^ 2 + F₅s * ε ^ 4 + a₇ * ε ^ 6) :
    G * ψ ^ 2 + (F₁s + G * s ^ 2) = F₁ψ + F₅s * ε ^ 4 + a₇ * ε ^ 6 := by
  have h2 : (2 : S) = 0 := CharTwo.two_eq_zero
  rw [hψ, hF₁, add_pow_char]
  linear_combination (G * s ^ 2 - F₅s * ε ^ 4 - a₇ * ε ^ 6) * h2

/-- **The height `5` in the proof of Theorem 11.52.5** (Volume 9 of the handbook). In characteristic `2`, let `ψ = s + ε` and `F₀^[1](ψ) = F₀^[1](s) + H ε ^ 2 + G ε ^ 4 + a_7 ε ^ 6` with `G = F₀^[5](s)` and `H = F₀^[3](s)`. Then `G ψ ^ 4 + H ψ ^ 2 + C_j = F₀^[1](ψ) + a_7 ε ^ 6` with `C_j = F₀^[1](s) + H s ^ 2 + G s ^ 4`. -/
theorem quartic_tie {ψ s ε G H F₁s F₁ψ a₇ : S} (hψ : ψ = s + ε)
    (hF₁ : F₁ψ = F₁s + H * ε ^ 2 + G * ε ^ 4 + a₇ * ε ^ 6) :
    G * ψ ^ 4 + H * ψ ^ 2 + (F₁s + H * s ^ 2 + G * s ^ 4) = F₁ψ + a₇ * ε ^ 6 := by
  have h2 : (2 : S) = 0 := CharTwo.two_eq_zero
  rw [hψ, hF₁, (add_pow_le_eight s ε).2.1, add_pow_char]
  linear_combination (G * s ^ 4 + H * s ^ 2 - a₇ * ε ^ 6) * h2

/-- **The height `6` in the proof of Theorem 11.52.5** (Volume 9 of the handbook). In characteristic `2`, let `ψ = s + ε` and `F₀^[4](ψ) = F₀^[4](s) + H ε + G ε ^ 2 + a_7 ε ^ 3` with `G = F₀^[6](s)` and `H = F₀^[5](s)`. Then `G ψ ^ 2 + H ψ + C = F₀^[4](ψ) + a_7 ε ^ 3` with `C = F₀^[4](s) + H s + G s ^ 2`. -/
theorem height_six_tie {ψ s ε G H F₄s F₄ψ a₇ : S} (hψ : ψ = s + ε)
    (hF₄ : F₄ψ = F₄s + H * ε + G * ε ^ 2 + a₇ * ε ^ 3) :
    G * ψ ^ 2 + H * ψ + (F₄s + H * s + G * s ^ 2) = F₄ψ + a₇ * ε ^ 3 := by
  have h2 : (2 : S) = 0 := CharTwo.two_eq_zero
  rw [hψ, hF₄, add_pow_char]
  linear_combination (G * s ^ 2 + H * s - a₇ * ε ^ 3) * h2

/-- **The height `6` in the proof of Theorem 11.52.5, the components** (Volume 9 of the handbook). In characteristic `2`, write `ψ = ∑_σ x ^ σ ψ_σ ^ 2`, `G = ∑_ρ x ^ ρ G_ρ ^ 2`, `H = ∑_τ x ^ τ H_τ ^ 2` and `C = ∑_ρ x ^ ρ C_ρ ^ 2`. Then `G ψ ^ 2 + H ψ + C = ∑_ρ x ^ ρ θ_ρ ^ 2` with `θ_ρ = G_ρ ψ + ∑_σ x ^ (σ \ ρ) ψ_σ H_(σ ⊕ ρ) + C_ρ`. So `e_ρ(G ψ ^ 2 + H ψ + C) = x ^ ρ θ_ρ ^ 2`. -/
theorem height_six_theta {κ : Type*} [Fintype κ] [DecidableEq κ]
    (X : Multiplicative (κ → ℤ) →* S) {ψ G H C : S} {pc Gc Hc Cc : (κ → Fin 2) → S}
    (hψ : ψ = ∑ σ, xc X σ * pc σ ^ 2) (hG : G = ∑ ρ, xc X ρ * Gc ρ ^ 2)
    (hH : H = ∑ τ, xc X τ * Hc τ ^ 2) (hC : C = ∑ ρ, xc X ρ * Cc ρ ^ 2) :
    G * ψ ^ 2 + H * ψ + C =
      ∑ ρ, xc X ρ * (Gc ρ * ψ + ∑ σ, xc X (classDiff σ ρ) * pc σ * Hc (classXor σ ρ) +
        Cc ρ) ^ 2 := by
  have h1 : H * ψ = ∑ ρ, xc X ρ *
      (∑ σ, xc X (classDiff σ ρ) * pc σ * Hc (classXor σ ρ)) ^ 2 := by
    rw [mul_comm, hH, hψ]
    exact mul_sum_sq X pc Hc
  have h2 : G * ψ ^ 2 = ∑ ρ, xc X ρ * (Gc ρ * ψ) ^ 2 := by
    rw [hG, Finset.sum_mul]
    exact Finset.sum_congr rfl fun ρ _ => by ring
  rw [h1, h2, hC, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [add_pow_char, add_pow_char]
  ring

/-- **Step 6 of the proof of Theorem 11.52.3** (Volume 9 of the handbook). In characteristic `2`, let `R = D + Y ε + ∑_σ λ_σ ε_σ + W ε ^ 2 + Z' + a_(8, ρ) ε ^ 4` and `N = D + Y s + ∑_σ λ_σ s_σ + W s ^ 2`. Then `W (s + ε) ^ 2 + Y (s + ε) + ∑_σ λ_σ (s_σ + ε_σ) + N = R + (Z' + a_(8, ρ) ε ^ 4)`. With `ψ = s + ε` this is `W_j ψ ^ 2 + Y_j ψ + ∑_σ λ_(j, σ) ψ_σ + N_j = R + Z'_j + a_(8, ρ) ε ^ 4`. The proof is `T7RigidDegreeFour.step_five_quadratic`. -/
theorem step_six_eight {ι : Type*} [Fintype ι] {D Y R Z W a₈ s ε : S} {lam sc εc : ι → S}
    (hR : R = D + Y * ε + ∑ σ, lam σ * εc σ + W * ε ^ 2 + Z + a₈ * ε ^ 4) :
    W * (s + ε) ^ 2 + Y * (s + ε) + ∑ σ, lam σ * (sc σ + εc σ) +
        (D + Y * s + ∑ σ, lam σ * sc σ + W * s ^ 2) = R + (Z + a₈ * ε ^ 4) :=
  step_five_quadratic (by rw [hR]; ring)

/-- **Step 4 of the proof of Theorem 11.52.4** (Volume 9 of the handbook). In a field of characteristic `2`, let `R = D + Y ε + ∑_σ λ_σ ε_σ + W ε ^ 2 + Z' + a_(8, ρ) ε ^ 4` with `Y ≠ 0`. Put `Z = W ε ^ 2 + Z' + a_(8, ρ) ε ^ 4` and `N = D + Y s + ∑_σ λ_σ s_σ`. Then `(s + ε) + N / Y + ∑_σ λ_σ / Y (s_σ + ε_σ) = (R + Z) / Y`. The proof is `T7RigidDegreeFour.step_six_identity`. -/
theorem step_four_two {K ι : Type*} [Field K] [CharP K 2] [Fintype ι] {D Y R Z W a₈ s ε : K}
    {lam sc εc : ι → K} (hY : Y ≠ 0)
    (hR : R = D + Y * ε + ∑ σ, lam σ * εc σ + W * ε ^ 2 + Z + a₈ * ε ^ 4) :
    (s + ε) + (D + Y * s + ∑ σ, lam σ * sc σ) / Y + ∑ σ, lam σ / Y * (sc σ + εc σ) =
      (R + (W * ε ^ 2 + Z + a₈ * ε ^ 4)) / Y :=
  step_six_identity hY (by rw [hR]; ring)

/-- **The divisions of the proofs** (Volume 9, Section 11.52, of the handbook). In a field, if `G ≠ 0`, then `(G u + H v + C) / G = u + (H / G) v + C / G`. With `u = ψ ^ 2`, `H = 0` and `C = C_j` this is the division in Theorem 11.52.2 and in Step 3 of the proof of Theorem 11.52.3. With `u = ψ ^ 4` and `v = ψ ^ 2` it is the division at the heights `5` and `7` in the proof of Theorem 11.52.5. -/
theorem div_two_terms {K : Type*} [Field K] {G : K} (hG : G ≠ 0) (u v H C : K) :
    (G * u + H * v + C) / G = u + H / G * v + C / G := by
  field_simp

/-- **Step 6 of the proof of Theorem 11.52.3, the division** (Volume 9 of the handbook). In a field, if `W ≠ 0`, then `(W ψ ^ 2 + Y ψ + ∑_σ λ_σ ψ_σ + N) / W = ψ ^ 2 + (Y / W) ψ + ∑_σ (λ_σ / W) ψ_σ + N / W`. So `A = Y_j / W_j`, `ν_σ = λ_(j, σ) / W_j` and `α = N_j / W_j`. -/
theorem div_quadratic {K ι : Type*} [Field K] [Fintype ι] {W : K} (hW : W ≠ 0) (Y N ψ : K)
    (lam ψc : ι → K) :
    (W * ψ ^ 2 + Y * ψ + ∑ σ, lam σ * ψc σ + N) / W =
      ψ ^ 2 + Y / W * ψ + ∑ σ, lam σ / W * ψc σ + N / W := by
  have hs : ∑ σ, lam σ / W * ψc σ = (∑ σ, lam σ * ψc σ) / W := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun σ _ => by ring
  rw [hs]
  field_simp

end Identities

/-! ### The lines of the proofs -/

section Lines

variable {R : Type*} [CommRing R] [CharP R 2]

/-- **The height `5` in the proof of Theorem 11.52.5** (Volume 9 of the handbook). In characteristic `2`, `u (ζ + c) ^ 5 = u (ζ ^ 5 + c ζ ^ 4 + c ^ 4 ζ + c ^ 5)`, because `C(5, l)` is odd exactly for `l = 0, 1, 4, 5`. So `u_1 = c ^ 4 u_5` and `u_3 = 0`. -/
theorem pow_five_char_two (u c z : R) :
    u * (z + c) ^ 5 = u * (z ^ 5 + c * z ^ 4 + c ^ 4 * z + c ^ 5) := by
  rw [(add_pow_le_eight z c).2.2.1]
  ring

/-- **The height `6` in the proof of Theorem 11.52.5** (Volume 9 of the handbook). In characteristic `2`, `u (ζ + c) ^ 6 = u (ζ ^ 6 + c ^ 2 ζ ^ 4 + c ^ 4 ζ ^ 2 + c ^ 6)`. -/
theorem pow_six_char_two (u c z : R) :
    u * (z + c) ^ 6 = u * (z ^ 6 + c ^ 2 * z ^ 4 + c ^ 4 * z ^ 2 + c ^ 6) := by
  rw [(add_pow_le_eight z c).2.2.2.1]
  ring

/-- **The height `7` in the proof of Theorem 11.52.5** (Volume 9 of the handbook). In characteristic `2`, `u (ζ + c) ^ 7 = u ∑_{l ≤ 7} c ^ (7 - l) ζ ^ l`, because `C(7, l)` is odd for each `l ≤ 7`. So `u_3 = c ^ 4 u`. -/
theorem pow_seven_char_two (u c z : R) :
    u * (z + c) ^ 7 = u * (z ^ 7 + c * z ^ 6 + c ^ 2 * z ^ 5 + c ^ 3 * z ^ 4 + c ^ 4 * z ^ 3 +
      c ^ 5 * z ^ 2 + c ^ 6 * z + c ^ 7) := by
  rw [(add_pow_le_eight z c).2.2.2.2.1]
  ring

/-- **Corollary 11.52.6, part 2** (Volume 9 of the handbook). In characteristic `2`, `u (ζ + c) ^ 8 = u (ζ ^ 8 + c ^ 8)`. The exponent `E_j = B_8 + 8 M_{j+1}` is `T7RigidDegreeFour.exponent_row` with `l = 8`. -/
theorem pow_eight_char_two (u c z : R) : u * (z + c) ^ 8 = u * (z ^ 8 + c ^ 8) := by
  rw [(add_pow_le_eight z c).2.2.2.2.2]

/-- **Step 1 of the proof of Theorem 11.52.3, the constant exponent** (Volume 9 of the handbook). If `E_j = B_j + l M_{j+1}`, `E_{j+1} = B_{j+1} + l M_{j+2}` and `E_{j+1} = E_j + l n_{j+1}`, then `B_{j+1} = B_j`. Step 1 uses `l = 4`, and Step 1 of the proof of Theorem 11.52.4 uses `l = 2`. -/
theorem exponent_const_smul {κ : Type*} (n : ℕ → κ → ℤ) {E E' B B' : κ → ℤ} (l : ℤ) (j : ℕ)
    (hj : E = B + l • arcM n (j + 1)) (hj' : E' = B' + l • arcM n (j + 1 + 1))
    (hE : E' = E + l • n (j + 1)) : B' = B := by
  rw [arcM_succ n (j + 1), hE, hj, smul_add, ← add_assoc] at hj'
  exact (add_right_cancel (add_right_cancel hj')).symm

end Lines

/-! ### Exercise 2: the lines of the second kind of the heights five and seven -/

section SecondKind

open Polynomial

variable {k : Type*} [Field k] [CharP k 2]

omit [CharP k 2] in
/-- The coefficients of `C u_0 + C u_2 X ^ 2 + C u_4 X ^ 4 + C u_6 X ^ 6`. -/
theorem coeff_even_poly (u₀ u₂ u₄ u₆ : k) (n : ℕ) :
    (C u₀ + C u₂ * X ^ 2 + C u₄ * X ^ 4 + C u₆ * X ^ 6 : k[X]).coeff n =
      (if n = 0 then u₀ else 0) + (if n = 2 then u₂ else 0) + (if n = 4 then u₄ else 0) +
        (if n = 6 then u₆ else 0) := by
  simp only [coeff_add, coeff_C, coeff_C_mul, coeff_X_pow]
  split_ifs <;> simp_all

/-- **Exercise 2, the height `5`** (Volume 9, Section 11.52, of the handbook). In characteristic `2`, let `Q = u_1 ζ + u_3 ζ ^ 3 + u_5 ζ ^ 5` with `u_5 ≠ 0`. Then `Q' = u_1 + u_3 ζ ^ 2 + u_5 ζ ^ 4` is a square, and `ord_c Q' ≥ 4` if and only if `u_1 = u_5 c ^ 4` and `u_3 = 0`, that is `Q' = u_5 (ζ + c) ^ 4`. -/
theorem exercise2_five (u₁ u₃ u₅ c : k) (hu₅ : u₅ ≠ 0) :
    derivative (C u₁ * X + C u₃ * X ^ 3 + C u₅ * X ^ 5) = C u₁ + C u₃ * X ^ 2 + C u₅ * X ^ 4 ∧
      (4 ≤ rootMultiplicity c (derivative (C u₁ * X + C u₃ * X ^ 3 + C u₅ * X ^ 5)) ↔
        u₁ = u₅ * c ^ 4 ∧ u₃ = 0) := by
  have h2 : (2 : k) = 0 := CharTwo.two_eq_zero
  have h3 : (3 : k) = 1 := by linear_combination h2
  have h5 : (5 : k) = 1 := by linear_combination 2 * h2
  have hd : derivative (C u₁ * X + C u₃ * X ^ 3 + C u₅ * X ^ 5) =
      C u₁ + C u₃ * X ^ 2 + C u₅ * X ^ 4 := by
    simp only [derivative_add, derivative_C_mul_X, derivative_C_mul_X_pow]
    norm_num [h3, h5]
    rw [show (C (3 : k)) = 1 by rw [h3, C_1], show (C (5 : k)) = 1 by rw [h5, C_1], mul_one,
      mul_one]
  have hX : ((X : k[X]) - C c) ^ 4 = X ^ 4 + C (c ^ 4) := by
    rw [sub_eq_add_neg, CharTwo.neg_eq, (add_pow_le_eight (X : k[X]) (C c)).2.1, C_pow]
  have hc : ∀ n, (C u₁ + C u₃ * X ^ 2 + C u₅ * X ^ 4 : k[X]).coeff n =
      (C u₁ + C u₃ * X ^ 2 + C u₅ * X ^ 4 + C 0 * X ^ 6 : k[X]).coeff n := by
    intro n
    simp
  refine ⟨hd, ?_⟩
  rw [hd]
  constructor
  · intro h4
    have hP0 : (C u₁ + C u₃ * X ^ 2 + C u₅ * X ^ 4 : k[X]) ≠ 0 := by
      intro h0
      have := congrArg (coeff · 4) h0
      simp only [hc, coeff_even_poly, coeff_zero] at this
      norm_num at this
      exact hu₅ this
    have hdeg : (C u₁ + C u₃ * X ^ 2 + C u₅ * X ^ 4 : k[X]).natDegree ≤ 4 := by
      compute_degree
    obtain ⟨-, hq⟩ := eq_C_mul_pow_of_le_rootMultiplicity hP0 hdeg h4
    rw [hX] at hq
    set l := (C u₁ + C u₃ * X ^ 2 + C u₅ * X ^ 4 : k[X]).leadingCoeff
    have hq' : (C u₁ + C u₃ * X ^ 2 + C u₅ * X ^ 4 + C 0 * X ^ 6 : k[X]) =
        C (l * c ^ 4) + C 0 * X ^ 2 + C l * X ^ 4 + C 0 * X ^ 6 := by
      rw [hq, C_mul]
      simp only [C_0, zero_mul, add_zero]
      ring
    have e0 := congrArg (coeff · 0) hq'
    have e2 := congrArg (coeff · 2) hq'
    have e4 := congrArg (coeff · 4) hq'
    simp only [coeff_even_poly] at e0 e2 e4
    norm_num at e0 e2 e4
    rw [e4]
    exact ⟨e0, e2⟩
  · rintro ⟨h1, h3'⟩
    have hq : (C u₁ + C u₃ * X ^ 2 + C u₅ * X ^ 4 : k[X]) = C u₅ * (X - C c) ^ 4 := by
      rw [hX, h1, h3', C_mul, C_0, zero_mul, add_zero, C_pow]
      ring
    rw [hq, rootMultiplicity_mul (mul_ne_zero (C_ne_zero.2 hu₅) (pow_ne_zero _ (X_sub_C_ne_zero c))),
      rootMultiplicity_C, rootMultiplicity_X_sub_C_pow, zero_add]

/-- **Exercise 2, the height `7`** (Volume 9, Section 11.52, of the handbook). In characteristic `2`, let `Q = u_1 ζ + u_3 ζ ^ 3 + u_5 ζ ^ 5 + u_7 ζ ^ 7` with `u_7 ≠ 0`. Then `Q' = u_1 + u_3 ζ ^ 2 + u_5 ζ ^ 4 + u_7 ζ ^ 6` is a square, and `ord_c Q' ≥ 6` if and only if `u_1 = u_7 c ^ 6`, `u_3 = u_7 c ^ 4` and `u_5 = u_7 c ^ 2`, that is `Q' = u_7 (ζ + c) ^ 6`. -/
theorem exercise2_seven (u₁ u₃ u₅ u₇ c : k) (hu₇ : u₇ ≠ 0) :
    derivative (C u₁ * X + C u₃ * X ^ 3 + C u₅ * X ^ 5 + C u₇ * X ^ 7) =
        C u₁ + C u₃ * X ^ 2 + C u₅ * X ^ 4 + C u₇ * X ^ 6 ∧
      (6 ≤ rootMultiplicity c
          (derivative (C u₁ * X + C u₃ * X ^ 3 + C u₅ * X ^ 5 + C u₇ * X ^ 7)) ↔
        u₁ = u₇ * c ^ 6 ∧ u₃ = u₇ * c ^ 4 ∧ u₅ = u₇ * c ^ 2) := by
  have h2 : (2 : k) = 0 := CharTwo.two_eq_zero
  have h3 : (3 : k) = 1 := by linear_combination h2
  have h5 : (5 : k) = 1 := by linear_combination 2 * h2
  have h7 : (7 : k) = 1 := by linear_combination 3 * h2
  have hd : derivative (C u₁ * X + C u₃ * X ^ 3 + C u₅ * X ^ 5 + C u₇ * X ^ 7) =
      C u₁ + C u₃ * X ^ 2 + C u₅ * X ^ 4 + C u₇ * X ^ 6 := by
    simp only [derivative_add, derivative_C_mul_X, derivative_C_mul_X_pow]
    norm_num [h3, h5, h7]
    rw [show (C (3 : k)) = 1 by rw [h3, C_1], show (C (5 : k)) = 1 by rw [h5, C_1],
      show (C (7 : k)) = 1 by rw [h7, C_1], mul_one, mul_one, mul_one]
  have hX : ((X : k[X]) - C c) ^ 6 =
      X ^ 6 + C (c ^ 2) * X ^ 4 + C (c ^ 4) * X ^ 2 + C (c ^ 6) := by
    rw [sub_eq_add_neg, CharTwo.neg_eq, (add_pow_le_eight (X : k[X]) (C c)).2.2.2.1, C_pow,
      C_pow, C_pow]
    ring
  refine ⟨hd, ?_⟩
  rw [hd]
  constructor
  · intro h6
    have hP0 : (C u₁ + C u₃ * X ^ 2 + C u₅ * X ^ 4 + C u₇ * X ^ 6 : k[X]) ≠ 0 := by
      intro h0
      have := congrArg (coeff · 6) h0
      simp only [coeff_even_poly, coeff_zero] at this
      norm_num at this
      exact hu₇ this
    have hdeg : (C u₁ + C u₃ * X ^ 2 + C u₅ * X ^ 4 + C u₇ * X ^ 6 : k[X]).natDegree ≤ 6 := by
      compute_degree
    obtain ⟨-, hq⟩ := eq_C_mul_pow_of_le_rootMultiplicity hP0 hdeg h6
    rw [hX] at hq
    set l := (C u₁ + C u₃ * X ^ 2 + C u₅ * X ^ 4 + C u₇ * X ^ 6 : k[X]).leadingCoeff
    have hq' : (C u₁ + C u₃ * X ^ 2 + C u₅ * X ^ 4 + C u₇ * X ^ 6 : k[X]) =
        C (l * c ^ 6) + C (l * c ^ 4) * X ^ 2 + C (l * c ^ 2) * X ^ 4 + C l * X ^ 6 := by
      rw [hq, C_mul, C_mul, C_mul]
      ring
    have e0 := congrArg (coeff · 0) hq'
    have e2 := congrArg (coeff · 2) hq'
    have e4 := congrArg (coeff · 4) hq'
    have e6 := congrArg (coeff · 6) hq'
    simp only [coeff_even_poly] at e0 e2 e4 e6
    norm_num at e0 e2 e4 e6
    rw [e6]
    exact ⟨e0, e2, e4⟩
  · rintro ⟨h1, h3', h5'⟩
    have hq : (C u₁ + C u₃ * X ^ 2 + C u₅ * X ^ 4 + C u₇ * X ^ 6 : k[X]) =
        C u₇ * (X - C c) ^ 6 := by
      rw [hX, h1, h3', h5', C_mul, C_mul, C_mul]
      ring
    rw [hq, rootMultiplicity_mul (mul_ne_zero (C_ne_zero.2 hu₇) (pow_ne_zero _ (X_sub_C_ne_zero c))),
      rootMultiplicity_C, rootMultiplicity_X_sub_C_pow, zero_add]

/-- **Exercise 2, the parities** (Volume 9, Section 11.52, of the handbook). `C(5, l)` is odd exactly for `l = 0, 1, 4, 5`, and `C(7, l)` is odd for each `l ≤ 7`. For `i ≤ l ≤ 8`, `C(l, i)` is odd if and only if each binary digit of `i` is at most the digit of `l` at the same place, that is `i &&& l = i`. -/
theorem exercise2_parity :
    (List.range 6).map (fun l => Nat.choose 5 l % 2) = [1, 1, 0, 0, 1, 1] ∧
      (List.range 8).map (fun l => Nat.choose 7 l % 2) = [1, 1, 1, 1, 1, 1, 1, 1] ∧
      ∀ l < 9, ∀ i < 9, i ≤ l → (Nat.choose l i % 2 = 1 ↔ i &&& l = i) := by
  decide

end SecondKind

/-! ### Examples 11.52.8 and 11.52.9 and Exercises 3 and 4 -/

section Examples

open Polynomial

variable {k : Type*} [Field k] [CharP k 2]

/-- **Example 11.52.8, the height `5`** (Volume 9 of the handbook). In characteristic `2`, for `Q = c ^ 4 ζ + ζ ^ 5`, `Q' = (ζ + c) ^ 4`, so `Q'` vanishes at `c` to the order `4`. -/
theorem example_eight_derivative_five (c : k) :
    derivative (C (c ^ 4) * X + X ^ 5) = (X + C c) ^ 4 := by
  have h := (exercise2_five (c ^ 4) 0 1 c one_ne_zero).1
  simp only [C_0, C_1, zero_mul, one_mul, add_zero] at h
  rw [h, (add_pow_le_eight (X : k[X]) (C c)).2.1, C_pow]
  ring

/-- **Example 11.52.8, the height `7`** (Volume 9 of the handbook). In characteristic `2`, for `Q = c ^ 6 ζ + c ^ 4 ζ ^ 3 + c ^ 2 ζ ^ 5 + ζ ^ 7`, `Q' = (ζ + c) ^ 6`. -/
theorem example_eight_derivative_seven (c : k) :
    derivative (C (c ^ 6) * X + C (c ^ 4) * X ^ 3 + C (c ^ 2) * X ^ 5 + X ^ 7) = (X + C c) ^ 6 := by
  have h := (exercise2_seven (c ^ 6) (c ^ 4) (c ^ 2) 1 c one_ne_zero).1
  rw [C_1, one_mul, one_mul] at h
  rw [h, (add_pow_le_eight (X : k[X]) (C c)).2.2.2.1, C_pow, C_pow, C_pow]
  ring

/-- **Example 11.52.8, the Hasse derivatives** (Volume 9 of the handbook). In characteristic `2`, for `x = x ^ D` and `s = ψ_{<J}`: `(x (t + s) ^ 5)^[1] = x (t + s) ^ 4`, `(x (t + s) ^ 7)^[3] = x (t + s) ^ 4` and `(x (t + s) ^ 6)^[4] = x (t + s) ^ 2`, because `C(5, 1)`, `C(7, 3)` and `C(6, 4)` are odd. -/
theorem example_eight_hasse (x s : k) :
    hasseDeriv 1 (C x * (X + C s) ^ 5) = C x * (X + C s) ^ 4 ∧
      hasseDeriv 3 (C x * (X + C s) ^ 7) = C x * (X + C s) ^ 4 ∧
      hasseDeriv 4 (C x * (X + C s) ^ 6) = C x * (X + C s) ^ 2 := by
  obtain ⟨-, e4, e5, e6, e7, -⟩ := add_pow_le_eight (X : k[X]) (C s)
  have e2 : ((X : k[X]) + C s) ^ 2 = X ^ 2 + C s ^ 2 := add_pow_char _ _ _
  refine ⟨?_, ?_, ?_⟩
  · rw [(hasseDeriv_degree_eight (x * s ^ 5) (x * s ^ 4) 0 0 (x * s) x 0 0 0
      (by rw [e5]; simp only [C_mul, C_pow, C_0]; ring)).1, e4]
    simp only [C_mul, C_pow, C_0]
    ring
  · rw [(hasseDeriv_degree_eight (x * s ^ 7) (x * s ^ 6) (x * s ^ 5) (x * s ^ 4) (x * s ^ 3)
      (x * s ^ 2) (x * s) x 0 (by rw [e7]; simp only [C_mul, C_pow, C_0]; ring)).2.2.1, e4]
    simp only [C_mul, C_pow]
    ring
  · rw [(hasseDeriv_degree_eight (x * s ^ 6) 0 (x * s ^ 4) 0 (x * s ^ 2) 0 x 0 0
      (by rw [e6]; simp only [C_mul, C_pow, C_0]; ring)).2.2.2.1, e2]
    simp only [C_mul, C_pow, C_0]
    ring

/-- **Example 11.52.9, the coefficients** (Volume 9 of the handbook). In characteristic `2`, `x (t + s) ^ 4 + y (t + s) ^ 3 = (x s ^ 4 + y s ^ 3) + y s ^ 2 t + y s t ^ 2 + y t ^ 3 + x t ^ 4`. So `a_4 = x ^ D`, `a_3 = x ^ (D + e_1)`, and `w(a_3) = w(a_4) + 1`. -/
theorem example_boundary_coeffs {S : Type*} [CommRing S] [CharP S 2] (x y s t : S) :
    x * (t + s) ^ 4 + y * (t + s) ^ 3 =
      (x * s ^ 4 + y * s ^ 3) + y * s ^ 2 * t + y * s * t ^ 2 + y * t ^ 3 + x * t ^ 4 := by
  obtain ⟨e3, e4, -⟩ := add_pow_le_eight t s
  rw [e3, e4]
  ring

/-- **Example 11.52.9, the polynomial `Ψ_j`** (Volume 9 of the handbook). In characteristic `2`, with `r = ψ_{<j}`, `s = ψ_{<J}`, `ε' = s + r` and `U = x ^ (M_j) T`, `x (r + U + s) ^ 4 + y (r + U + s) ^ 3 = x (ε' ^ 4 + U ^ 4) + y (ε' + U) ^ 3`. -/
theorem example_boundary_psi {S : Type*} [CommRing S] [CharP S 2] (x y r s U : S) :
    x * (r + U + s) ^ 4 + y * (r + U + s) ^ 3 = x * ((s + r) ^ 4 + U ^ 4) + y * ((s + r) + U) ^ 3 := by
  rw [show r + U + s = (s + r) + U by ring, (add_pow_le_eight (s + r) U).2.1]

/-- **Example 11.52.9, the first Hasse derivative** (Volume 9 of the handbook). In characteristic `2`, `(x (t + s) ^ 4 + y (t + s) ^ 3)^[1] = y (t + s) ^ 2`, because `C(3, 1) = 3` is odd and `C(4, 1) = 4` is even. -/
theorem example_boundary_hasse (x y s : k) :
    hasseDeriv 1 (C x * (X + C s) ^ 4 + C y * (X + C s) ^ 3) = C y * (X + C s) ^ 2 := by
  obtain ⟨e3, e4, -⟩ := add_pow_le_eight (X : k[X]) (C s)
  have e2 : ((X : k[X]) + C s) ^ 2 = X ^ 2 + C s ^ 2 := add_pow_char _ _ _
  rw [(hasseDeriv_degree_eight (x * s ^ 4 + y * s ^ 3) (y * s ^ 2) (y * s) y x 0 0 0 0
    (by rw [e3, e4]; simp only [C_add, C_mul, C_pow, C_0]; ring)).1, e2]
  simp only [C_mul, C_pow, C_0]
  ring

/-- **Exercise 3, the exponents** (Volume 9, Section 11.52, of the handbook). For `h = 5`, `D = (1, 1)` and the Pell arc, `M_1 = (-1, 1)`, `M_2 = (2, -1)`, `M_3 = (-5, 4)`, `E_0 = D + 5 M_1 = (-4, 6)` and `E_1 = D + 5 M_2 = (11, -4)`. Also `D + M_1 = (0, 2)` lies in `2 ℤ ^ 2`, so the pair `0` is of the second kind, and `D + M_2 = (3, 0)` does not, so the pair `1` is of the first kind. -/
theorem exercise3_exponents :
    pellM 1 = (-1, 1) ∧ pellM 2 = (2, -1) ∧ pellM 3 = (-5, 4) ∧
      (1 + 5 * (pellM 1).1, 1 + 5 * (pellM 1).2) = (-4, 6) ∧
      (1 + 5 * (pellM 2).1, 1 + 5 * (pellM 2).2) = (11, -4) ∧
      (1 + (pellM 1).1) % 2 = 0 ∧ (1 + (pellM 1).2) % 2 = 0 ∧ (1 + (pellM 2).1) % 2 = 1 := by
  decide

/-- **Exercise 3, the values** (Volume 9, Section 11.52, of the handbook). With `w(e_1) = 1` and `w(e_2) = √2`, `g_0 = w(D) + 5 w(M_1) = -4 + 6 √2` and `g_1 = w(D) + 5 w(M_2) = 11 - 4 √2`. The value `w(D) + 4 w(M_3) = -19 + 17 √2` of `F₀^[1](ψ)` misses `κ + 4 Λ = (1 + √2) + 4 / √2 = 1 + 3 √2` by `20 - 14 √2 > 0`. -/
theorem exercise3_values :
    (1 + Real.sqrt 2) + 5 * (-1 + Real.sqrt 2) = -4 + 6 * Real.sqrt 2 ∧
      (1 + Real.sqrt 2) + 5 * (2 - Real.sqrt 2) = 11 - 4 * Real.sqrt 2 ∧
      (1 + Real.sqrt 2) + 4 * (-5 + 4 * Real.sqrt 2) = -19 + 17 * Real.sqrt 2 ∧
      (1 + Real.sqrt 2) + 4 * (1 / Real.sqrt 2) = 1 + 3 * Real.sqrt 2 ∧
      (1 + 3 * Real.sqrt 2) - (-19 + 17 * Real.sqrt 2) = 20 - 14 * Real.sqrt 2 ∧
      0 < 20 - 14 * Real.sqrt 2 := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h0 : 0 < Real.sqrt 2 := by positivity
  have hl : 4 * (1 / Real.sqrt 2) = 2 * Real.sqrt 2 := by
    rw [mul_one_div, div_eq_iff h0.ne']
    nlinarith
  refine ⟨by ring, by ring, by ring, by rw [hl]; ring, by ring, by nlinarith⟩

/-- The vectors `θ ^ i = p_i + q_i √2` of Example 11.52.9 (Volume 9 of the handbook), with `θ = √2 - 1`: `θ ^ 0 = 1` and `θ ^ (i + 1)` is `T7BoundedArcs.pellVec i`. -/
def thetaVec : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | i + 1 => pellVec i

/-- **Exercise 4, the powers of `θ`** (Volume 9, Section 11.52, of the handbook). `p_i + q_i √2 = (√2 - 1) ^ i`. -/
theorem thetaVec_val (i : ℕ) :
    ((thetaVec i).1 : ℝ) + (thetaVec i).2 * Real.sqrt 2 = (Real.sqrt 2 - 1) ^ i := by
  cases i with
  | zero => simp [thetaVec]
  | succ i => exact pellVec_val i

/-- The exponents `M_i = (1 - p_i, -q_i)` of the arc of Example 11.52.9 (Volume 9 of the handbook). -/
def boundaryM (i : ℕ) : ℤ × ℤ :=
  (1 - (thetaVec i).1, -(thetaVec i).2)

/-- **Exercise 4, the vectors** (Volume 9, Section 11.52, of the handbook). `θ ^ 2 = 3 - 2 √2`, `θ ^ 3 = -7 + 5 √2` and `θ ^ 4 = 17 - 12 √2`. So `M_0 = 0`, `M_1 = (2, -1)`, `M_2 = (-2, 2)`, `M_3 = (8, -5)` and `M_4 = (-16, 12)`, and `n_i = M_{i+1} - M_i` gives `n_0 = (2, -1)`, `n_1 = (-4, 3)`, `n_2 = (10, -7)` and `n_3 = (-24, 17)`. -/
theorem exercise4_vectors :
    thetaVec 2 = (3, -2) ∧ thetaVec 3 = (-7, 5) ∧ thetaVec 4 = (17, -12) ∧
      (List.range 5).map boundaryM = [(0, 0), (2, -1), (-2, 2), (8, -5), (-16, 12)] ∧
      (List.range 4).map (fun i => boundaryM (i + 1) - boundaryM i) =
        [(2, -1), (-4, 3), (10, -7), (-24, 17)] := by
  decide

/-- **Exercise 4, the values** (Volume 9, Section 11.52, of the handbook). With `w(e_1) = 1` and `w(e_2) = √2`, `w(M_i) = 1 - θ ^ i`, `w(n_i) = w(M_{i+1}) - w(M_i) = θ ^ i (2 - √2) > 0`, and `w(M_i) → 1`. So the arc has the bound `Λ = 1 = w(e_1)`. The bound `1 / √2` of the Pell arc is not a value of `w`, by `T7RigidDegreeFour.pell_bound_ne`. -/
theorem exercise4_arc_values (i : ℕ) :
    ((boundaryM i).1 : ℝ) + (boundaryM i).2 * Real.sqrt 2 = 1 - (Real.sqrt 2 - 1) ^ i ∧
      (((boundaryM (i + 1)).1 : ℝ) + (boundaryM (i + 1)).2 * Real.sqrt 2) -
          (((boundaryM i).1 : ℝ) + (boundaryM i).2 * Real.sqrt 2) =
        (Real.sqrt 2 - 1) ^ i * (2 - Real.sqrt 2) ∧
      0 < (Real.sqrt 2 - 1) ^ i * (2 - Real.sqrt 2) ∧
      Filter.Tendsto (fun i => ((boundaryM i).1 : ℝ) + (boundaryM i).2 * Real.sqrt 2)
        Filter.atTop (nhds 1) := by
  have hval : ∀ i, ((boundaryM i).1 : ℝ) + (boundaryM i).2 * Real.sqrt 2 =
      1 - (Real.sqrt 2 - 1) ^ i := by
    intro i
    have := thetaVec_val i
    simp only [boundaryM, Int.cast_sub, Int.cast_one, Int.cast_neg]
    linarith
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h1 : 1 < Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h2 : Real.sqrt 2 < 2 := by nlinarith
  refine ⟨hval i, ?_, ?_, ?_⟩
  · rw [hval, hval, pow_succ]
    ring
  · exact mul_pos (pow_pos (by linarith) _) (by linarith)
  · simp only [hval]
    have ht : Filter.Tendsto (fun i => (Real.sqrt 2 - 1) ^ i) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub ht

end Examples

end T7RigidDegreeEight

end Singularity
