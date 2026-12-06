/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T7RigidShape
import Mathlib.NumberTheory.Real.Irrational

/-!
# Rigid processes of degree three and four (Target T7)

This module is part of the work on Target T7 (issue #685), Level 7, box B7, case D. It formalizes the algebraic core of Section 11.50 of Volume 9 of the handbook, "Rigid processes of degree three and four". The section works in characteristic `2` with a Hahn field, admissible series, a bounded arc `ψ` with the bound `Λ` and formal toric processes. These objects are not in Lean. So this module proves the parts of the proofs that do not need them: the combinatorics of the supports in Lemma 11.50.1, the identities of characteristic `2` in a commutative ring, and the inequalities between the values as statements on real numbers. It uses the classes `σ ⊕ ρ` and `σ \ ρ`, the monomials `x ^ ρ` and the results of `T7RigidShape` (Section 11.47), and the arcs of `T7BoundedArcs`.

## Main results

* `finite_of_contraction_two` and `not_injective_of_contraction_two` (Lemma 11.50.1, part 2): a set of exponents in `[γ₀, Λ)` closed under the two steps `A = L + (A' - σ) / 2` and `A = L + (A' - σ - 2 τ) / 4`, with the bounds `w(L) ≥ (Λ + w(σ)) / 2` and `w(L) ≥ (3 Λ + w(σ) + 2 w(τ)) / 4`, is finite, so it does not contain the exponents of an arc. The steps are `T7RigidShape.step_six` and `step_six_two`, and `lt_of_step` and `lt_of_step_two` bound the exponents `L`. Part 1 is `T7RigidShape.finite_of_contraction`.
* `hasseDeriv_degree_four` (the setting) and `hasseDeriv_degree_six` (Exercise 2): the Hasse derivatives in characteristic `2`.
* `taylor_degree_four` (the setting): `F₀^[1](s + ε) = F₀^[1](s) + a_3 ε ^ 2` and `F₀(s + ε) = F₀(s) + y(s) ε ^ 2 + ε F₀^[1](s + ε) + a_4 ε ^ 4`.
* `exercise1_tschirnhaus` (Exercise 1): `a_3 ^ 2 F₀ = Y ^ 3 + A_1 Y + A_0` and `Y ^ 2 + A_1 = a_3 F₀^[1]`.
* `step_one_cube`, `exercise3_derivative`, `step_four_sq` and `exponent_row` (Steps 1, 2 and 4 of the proof of Theorem 11.50.2, and Exercise 3): `u (ζ + c) ^ 3 = u (ζ ^ 3 + c ζ ^ 2 + c ^ 2 ζ + c ^ 3)`, the order of `Q'` at `c` is `2` if `u_1 = u_3 c ^ 2` and `0` if not, `ψ ^ 2 + φ_0 ^ 2 = (ψ + φ_0) ^ 2`, and `E_j = B + l M_{j+1}`.
* `exponent_const`, `y_components`, `recenter`, `lambda_bound`, `quadratic_value`, `exists_index_height_two`, `step_five_bounds` and `step_six_identity` (Steps 2, 5 and 6 of the proof of Theorem 11.50.3): `B_{j+1} = B_j`, the components `Y_j` of `y_{<j}`, the recentering `R = D_j + Y_j ε + ∑_σ λ_(j, σ) ε_σ + Z_j`, the bounds of (ii) and (iii), the choice of `j`, and `ψ + α + ∑_σ μ_σ ψ_σ = (R + Z_j) / Y_j`.
* `fourth_power_char_two` (Corollary 11.50.4): `u (ζ + c) ^ 4 = u (ζ ^ 4 + c ^ 4)`.
* `exercise5` (Exercise 5): for `a_3 = a_4 = 0`, `Y_j = a_(2, ρ*)` and `α = a_(0, ρ*) / a_(2, ρ*)`.
* `delta_pos`, `exists_index_height_four`, `step_four_bounds`, `step_five_quadratic`, `theta_class_zero`, `sum_classZero`, `step_six_bounds`, `ne_add_of_forall_ne` and `pell_bound_ne` (Theorem 11.50.7): `δ > 0`, the choice of `j`, the three bounds of Step 4, the quadratic expression of Step 5, `e_0(Θ) = θ ^ 2`, the bounds of `x ^ σ A_σ` and `x ^ τ ν_(σ, τ)`, and the assumption `w(a_3) ≠ w(π(a_4)) + Λ` when `Λ` is not a value of `w`, for example `Λ = 1 / √2` for the Pell arc.
* `example_part1_coeffs`, `example_part1_psi`, `example_part2_psi` and `example_pellM_four` (Example 11.50.6), `exercise4_G₃`, `exercise4_G` and `exercise4_values` (Exercise 4), and `exercise6` (Exercise 6).

No hypothesis is a claim of the handbook. The facts on the supports of Hahn series and on the values are hypotheses of the lemmas, and each docstring says which step of the handbook gives them.

## What is not proved

* The Hahn field, the admissible series, the components `e_ρ` as maps on series, and the formal toric processes with their leading lines, kinds and heights are not in Lean. So Theorems 11.50.2, 11.50.3 and 11.50.7 and Corollary 11.50.4 are not in Lean as whole statements. Only their algebraic and numerical steps above are in Lean.
* Corollary 11.50.5 is a claim through Lemma 11.42.11, and it is not in Lean.
* The claims of Example 11.50.6 on the leading lines and on the pairs that stop, and the same claims of Exercises 4 and 6, are not in Lean. Only the polynomial identities and the values are in Lean.
* The failure of Exercise 2 in degree `7` and the deduction of Theorem 11.47.8 in Exercise 5 are not in Lean.
* Problem 11.50.8 is open.

## References

* The handbook, Volume 9, Section 11.50 (Lemma 11.50.1, Theorems 11.50.2, 11.50.3 and 11.50.7, Corollary 11.50.4, Example 11.50.6, Exercises 1 to 6).
-/

open Finset

namespace Singularity

namespace T7RigidDegreeFour

open T7BoundedArcs T7RigidShape

/-! ### Classes -/

section Classes

variable {κ : Type*}

/-- `σ \ 0 = σ`. -/
theorem classDiff_zero (σ : κ → Fin 2) : classDiff σ 0 = σ := by
  funext i
  simp only [classDiff, Pi.zero_apply, and_true]
  split_ifs with h
  · exact h.symm
  · have hlt := (σ i).isLt
    apply Fin.ext
    have h1 : (σ i : ℕ) ≠ 1 := fun h' => h (Fin.ext h')
    simp only [Fin.val_zero]
    omega

/-- `σ ⊕ 0 = σ`. -/
theorem classXor_zero (σ : κ → Fin 2) : classXor σ 0 = σ := by
  simp [classXor]

/-- The monomial of the class `0` is `x ^ 0 = 1`. -/
theorem xc_zero {S : Type*} [CommRing S] (X : Multiplicative (κ → ℤ) →* S) :
    xc X (0 : κ → Fin 2) = 1 := by
  simp [xc, cls_zero]

end Classes

/-! ### Lemma 11.50.1: the contraction of supports -/

section Contraction

variable {κ : Type*}

/-- **Lemma 11.50.1, part 2, the step of the third case** (Volume 9 of the handbook). If `A = L + (A' - σ - 2 τ) / 4` and `w(L) ≥ (3 Λ + w(σ) + 2 w(τ)) / 4`, then `Λ - w(A') ≥ 4 (Λ - w(A))`. -/
theorem step_six_two (w : (κ → ℤ) →+ ℝ) {Λ : ℝ} {A A' L : κ → ℤ} {σ τ : κ → Fin 2}
    (hA : (4 : ℤ) • A = (4 : ℤ) • L + A' - cls σ - (2 : ℤ) • cls τ)
    (hL : (3 * Λ + w (cls σ) + 2 * w (cls τ)) / 4 ≤ w L) :
    4 * (Λ - w A) ≤ Λ - w A' := by
  have e := congrArg w hA
  simp only [map_sub, map_add, map_zsmul] at e
  simp only [zsmul_eq_mul] at e
  push_cast at e
  linarith

/-- **Lemma 11.50.1, the coefficient exponents of the second case** (Volume 9 of the handbook). If `A = L + (A' - σ) / 2` with `w(A) < Λ` and `w(A') > 0`, then `w(L) < Λ + w(σ) / 2`. So, for an admissible `μ_σ`, the exponents `L` that occur form a finite set. -/
theorem lt_of_step (w : (κ → ℤ) →+ ℝ) {Λ : ℝ} {A A' L : κ → ℤ} {σ : κ → Fin 2}
    (hA : (2 : ℤ) • A = (2 : ℤ) • L + A' - cls σ) (hup : w A < Λ) (hpos : 0 < w A') :
    w L < Λ + w (cls σ) / 2 := by
  have e := congrArg w hA
  simp only [map_sub, map_add, map_zsmul] at e
  simp only [zsmul_eq_mul] at e
  push_cast at e
  linarith

/-- **Lemma 11.50.1, the coefficient exponents of the third case** (Volume 9 of the handbook). If `A = L + (A' - σ - 2 τ) / 4` with `w(A) < Λ` and `w(A') > 0`, then `w(L) < Λ + (w(σ) + 2 w(τ)) / 4`. -/
theorem lt_of_step_two (w : (κ → ℤ) →+ ℝ) {Λ : ℝ} {A A' L : κ → ℤ} {σ τ : κ → Fin 2}
    (hA : (4 : ℤ) • A = (4 : ℤ) • L + A' - cls σ - (2 : ℤ) • cls τ) (hup : w A < Λ)
    (hpos : 0 < w A') : w L < Λ + (w (cls σ) + 2 * w (cls τ)) / 4 := by
  have e := congrArg w hA
  simp only [map_sub, map_add, map_zsmul] at e
  simp only [zsmul_eq_mul] at e
  push_cast at e
  linarith

/-- A common bound for the coordinates of the elements of a finite set of exponents. -/
theorem exists_bound (S : Finset (κ → ℤ)) [Fintype κ] : ∃ C : ℤ, 0 ≤ C ∧ ∀ L ∈ S, ∀ i, |L i| ≤ C :=
  ⟨∑ L ∈ S, ∑ i, |L i|, Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _,
    fun L hL i =>
      (Finset.single_le_sum (f := fun i => |L i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)).trans
        (Finset.single_le_sum (f := fun L => ∑ i, |L i|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) hL)⟩

/-- **Lemma 11.50.1, part 2, the contraction of supports** (Volume 9 of the handbook). Let `Ex ⊆ ℤ ^ m` be a set of exponents with values in `[γ₀, Λ)`. Let each `A ∈ Ex` lie in the finite set `T₀`, or be `A = L + (A' - σ) / 2` with `L ∈ Ls`, `w(L) ≥ (Λ + w(σ)) / 2` and `A' ∈ Ex`, or be `A = L + (A' - σ - 2 τ) / 4` with `L ∈ Ls'`, `w(L) ≥ (3 Λ + w(σ) + 2 w(τ)) / 4` and `A' ∈ Ex`. Then `Ex` is finite. In the proof of the lemma `Ex` is the set of the exponents of `ψ`, `T₀` the exponents of `ψ` that are exponents of `α`, and `Ls` and `Ls'` the exponents of the admissible `μ_σ` and `χ_(σ, τ)` with the bounds of `lt_of_step` and `lt_of_step_two`. The exponents of `μ_σ ψ_σ` and `χ_(σ, τ) ψ_(σ, τ)` have the two forms because the exponents of `ψ_σ` are the `(A' - σ) / 2` and those of `ψ_(σ, τ)` are the `(A' - σ - 2 τ) / 4`. These facts on the supports of Hahn series are the hypotheses. Part 1 is `T7RigidShape.finite_of_contraction`. -/
theorem finite_of_contraction_two [Fintype κ] [DecidableEq κ] (w : (κ → ℤ) →+ ℝ) {Λ γ₀ : ℝ}
    (Ex : Set (κ → ℤ)) (T₀ Ls Ls' : Finset (κ → ℤ)) (hlow : ∀ A ∈ Ex, γ₀ ≤ w A)
    (hup : ∀ A ∈ Ex, w A < Λ)
    (hstep : ∀ A ∈ Ex, A ∈ T₀ ∨
      (∃ σ : κ → Fin 2, ∃ L ∈ Ls, ∃ A' ∈ Ex,
        (2 : ℤ) • A = (2 : ℤ) • L + A' - cls σ ∧ (Λ + w (cls σ)) / 2 ≤ w L) ∨
      (∃ σ τ : κ → Fin 2, ∃ L ∈ Ls', ∃ A' ∈ Ex,
        (4 : ℤ) • A = (4 : ℤ) • L + A' - cls σ - (2 : ℤ) • cls τ ∧
          (3 * Λ + w (cls σ) + 2 * w (cls τ)) / 4 ≤ w L)) :
    Ex.Finite := by
  obtain ⟨C, hC0, hC⟩ := exists_bound (Ls ∪ Ls')
  obtain ⟨C₀, -, hC₀⟩ := exists_bound T₀
  obtain ⟨K, hK₀, hK₁⟩ : ∃ K : ℤ, C₀ ≤ K ∧ 2 * C + 3 ≤ K :=
    ⟨max C₀ (2 * C + 3), le_max_left _ _, le_max_right _ _⟩
  have key : ∀ N : ℕ, ∀ A ∈ Ex, Λ - γ₀ < 2 ^ N * (Λ - w A) → ∀ i, |A i| ≤ K := by
    intro N
    induction N with
    | zero =>
      intro A hA h
      have := hlow A hA
      simp only [pow_zero, one_mul] at h
      linarith
    | succ N ih =>
      intro A hA h i
      have hpos : 0 < Λ - w A := by linarith [hup A hA]
      rcases hstep A hA with hT | ⟨σ, L, hL, A', hA', hEq, hw⟩ | ⟨σ, τ, L, hL, A', hA', hEq, hw⟩
      · exact (hC₀ A hT i).trans hK₀
      · have h6 := step_six w hEq hw
        have h' : Λ - γ₀ < 2 ^ N * (Λ - w A') := by
          calc Λ - γ₀ < 2 ^ (N + 1) * (Λ - w A) := h
            _ = 2 ^ N * (2 * (Λ - w A)) := by ring
            _ ≤ 2 ^ N * (Λ - w A') := mul_le_mul_of_nonneg_left h6 (by positivity)
        have hA'i := ih A' hA' h' i
        have hi := congrFun hEq i
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, cls_apply] at hi
        have hLi := hC L (Finset.mem_union_left _ hL) i
        have hs0 : (0 : ℤ) ≤ ((σ i : ℕ) : ℤ) := Int.natCast_nonneg _
        have hs1 : ((σ i : ℕ) : ℤ) ≤ 1 := by
          have := (σ i).isLt
          omega
        generalize ((σ i : ℕ) : ℤ) = s at hi hs0 hs1
        rw [abs_le] at hA'i hLi ⊢
        constructor <;> omega
      · have h6 := step_six_two w hEq hw
        have h' : Λ - γ₀ < 2 ^ N * (Λ - w A') := by
          calc Λ - γ₀ < 2 ^ (N + 1) * (Λ - w A) := h
            _ = 2 ^ N * (2 * (Λ - w A)) := by ring
            _ ≤ 2 ^ N * (Λ - w A') :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        have hA'i := ih A' hA' h' i
        have hi := congrFun hEq i
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, cls_apply] at hi
        have hLi := hC L (Finset.mem_union_right _ hL) i
        have hs0 : (0 : ℤ) ≤ ((σ i : ℕ) : ℤ) := Int.natCast_nonneg _
        have hs1 : ((σ i : ℕ) : ℤ) ≤ 1 := by
          have := (σ i).isLt
          omega
        have ht0 : (0 : ℤ) ≤ ((τ i : ℕ) : ℤ) := Int.natCast_nonneg _
        have ht1 : ((τ i : ℕ) : ℤ) ≤ 1 := by
          have := (τ i).isLt
          omega
        generalize ((σ i : ℕ) : ℤ) = s at hi hs0 hs1
        generalize ((τ i : ℕ) : ℤ) = t at hi ht0 ht1
        rw [abs_le] at hA'i hLi ⊢
        constructor <;> omega
  have hsub : Ex ⊆ Set.Icc (fun _ => -K) (fun _ => K) := by
    intro A hA
    have hpos : 0 < Λ - w A := by linarith [hup A hA]
    obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt ((Λ - γ₀) / (Λ - w A)) (by norm_num : (1 : ℝ) < 2)
    rw [div_lt_iff₀ hpos] at hN
    have hb := key N A hA hN
    exact ⟨fun i => (abs_le.1 (hb i)).1, fun i => (abs_le.1 (hb i)).2⟩
  exact (Set.finite_Icc _ _).subset hsub

/-- **Lemma 11.50.1, part 2, the contradiction** (Volume 9 of the handbook). The exponents `M_{i+1}` of an arc are infinitely many and distinct, so they cannot satisfy the closure of `finite_of_contraction_two`. -/
theorem not_injective_of_contraction_two [Fintype κ] [DecidableEq κ] (w : (κ → ℤ) →+ ℝ)
    {Λ γ₀ : ℝ} (M : ℕ → κ → ℤ) (hM : Function.Injective M) (T₀ Ls Ls' : Finset (κ → ℤ))
    (hlow : ∀ i, γ₀ ≤ w (M i)) (hup : ∀ i, w (M i) < Λ)
    (hstep : ∀ i, M i ∈ T₀ ∨
      (∃ σ : κ → Fin 2, ∃ L ∈ Ls, ∃ i',
        (2 : ℤ) • M i = (2 : ℤ) • L + M i' - cls σ ∧ (Λ + w (cls σ)) / 2 ≤ w L) ∨
      (∃ σ τ : κ → Fin 2, ∃ L ∈ Ls', ∃ i',
        (4 : ℤ) • M i = (4 : ℤ) • L + M i' - cls σ - (2 : ℤ) • cls τ ∧
          (3 * Λ + w (cls σ) + 2 * w (cls τ)) / 4 ≤ w L)) : False := by
  have hfin := finite_of_contraction_two w (Set.range M) T₀ Ls Ls'
    (by rintro _ ⟨i, rfl⟩; exact hlow i) (by rintro _ ⟨i, rfl⟩; exact hup i) (by
      rintro _ ⟨i, rfl⟩
      rcases hstep i with h | ⟨σ, L, hL, i', h1, h2⟩ | ⟨σ, τ, L, hL, i', h1, h2⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨σ, L, hL, M i', ⟨i', rfl⟩, h1, h2⟩)
      · exact Or.inr (Or.inr ⟨σ, τ, L, hL, M i', ⟨i', rfl⟩, h1, h2⟩))
  exact Set.infinite_range_of_injective hM hfin

end Contraction

/-! ### Hasse derivatives in characteristic `2` -/

section Hasse

open Polynomial

variable {R : Type*} [CommRing R] [CharP R 2]

/-- **The Hasse derivatives of a polynomial of degree four** (Volume 9, Section 11.50, the setting, of the handbook). In characteristic `2`, for `F₀ = a_0 + a_1 t + a_2 t ^ 2 + a_3 t ^ 3 + a_4 t ^ 4`, `F₀^[1] = a_1 + a_3 t ^ 2`, `F₀^[2] = a_2 + a_3 t`, `F₀^[3] = a_3` and `F₀^[4] = a_4`, because `C(3, 2) = 3`, `C(4, 2) = 6` and `C(4, 3) = 4`. -/
theorem hasseDeriv_degree_four (a₀ a₁ a₂ a₃ a₄ : R) :
    let F : R[X] := C a₀ + C a₁ * X + C a₂ * X ^ 2 + C a₃ * X ^ 3 + C a₄ * X ^ 4
    hasseDeriv 1 F = C a₁ + C a₃ * X ^ 2 ∧ hasseDeriv 2 F = C a₂ + C a₃ * X ∧
      hasseDeriv 3 F = C a₃ ∧ hasseDeriv 4 F = C a₄ := by
  intro F
  have h2 : (2 : R) = 0 := CharTwo.two_eq_zero
  have h3 : (3 : R) = 1 := by linear_combination h2
  have h4 : (4 : R) = 0 := by linear_combination 2 * h2
  have h6 : (6 : R) = 0 := by linear_combination 3 * h2
  have e : F = monomial 0 a₀ + monomial 1 a₁ + monomial 2 a₂ + monomial 3 a₃ + monomial 4 a₄ := by
    simp only [F, ← C_mul_X_pow_eq_monomial, pow_zero, mul_one, pow_one]
  rw [e]
  simp only [map_add, hasseDeriv_monomial]
  norm_num [Nat.choose, ← C_mul_X_pow_eq_monomial]
  simp only [h2, h3, h4, h6, map_zero, map_one, zero_mul, one_mul, add_zero, and_self]

/-- **Exercise 2, the Hasse derivatives of a polynomial of degree six** (Volume 9 of the handbook). In characteristic `2`, for `F₀ = ∑_{l ≤ 6} a_l t ^ l`, `F₀^[1] = a_1 + a_3 t ^ 2 + a_5 t ^ 4`, `F₀^[3] = a_3` and `F₀^[5] = a_5`. -/
theorem hasseDeriv_degree_six (a₀ a₁ a₂ a₃ a₄ a₅ a₆ : R) :
    let F : R[X] := C a₀ + C a₁ * X + C a₂ * X ^ 2 + C a₃ * X ^ 3 + C a₄ * X ^ 4 + C a₅ * X ^ 5 +
      C a₆ * X ^ 6
    hasseDeriv 1 F = C a₁ + C a₃ * X ^ 2 + C a₅ * X ^ 4 ∧ hasseDeriv 3 F = C a₃ ∧
      hasseDeriv 5 F = C a₅ := by
  intro F
  have h2 : (2 : R) = 0 := CharTwo.two_eq_zero
  have h3 : (3 : R) = 1 := by linear_combination h2
  have h4 : (4 : R) = 0 := by linear_combination 2 * h2
  have h5 : (5 : R) = 1 := by linear_combination 2 * h2
  have h6 : (6 : R) = 0 := by linear_combination 3 * h2
  have h10 : (10 : R) = 0 := by linear_combination 5 * h2
  have h20 : (20 : R) = 0 := by linear_combination 10 * h2
  have e : F = monomial 0 a₀ + monomial 1 a₁ + monomial 2 a₂ + monomial 3 a₃ + monomial 4 a₄ +
      monomial 5 a₅ + monomial 6 a₆ := by
    simp only [F, ← C_mul_X_pow_eq_monomial, pow_zero, mul_one, pow_one]
  rw [e]
  simp only [map_add, hasseDeriv_monomial]
  norm_num [Nat.choose, ← C_mul_X_pow_eq_monomial]
  simp only [h2, h3, h4, h5, h6, h10, h20, map_zero, map_one, zero_mul, one_mul, add_zero,
    and_self]

/-- **The two Taylor identities of the setting** (Volume 9, Section 11.50, of the handbook). In characteristic `2`, let `F₀ = a_0 + a_1 t + a_2 t ^ 2 + a_3 t ^ 3 + a_4 t ^ 4`, `F₀^[1] = a_1 + a_3 t ^ 2` and `y = a_2 + a_3 t`. Then `F₀^[1](s + ε) = F₀^[1](s) + a_3 ε ^ 2` and `F₀(s + ε) = F₀(s) + y(s) ε ^ 2 + ε F₀^[1](s + ε) + a_4 ε ^ 4`. With `s = ψ_{<j}` and `ε = ε_j` these are the identities for `F₀^[1](ψ)` and `f̂`. -/
theorem taylor_degree_four (a₀ a₁ a₂ a₃ a₄ s ε : R) :
    a₁ + a₃ * (s + ε) ^ 2 = (a₁ + a₃ * s ^ 2) + a₃ * ε ^ 2 ∧
      a₀ + a₁ * (s + ε) + a₂ * (s + ε) ^ 2 + a₃ * (s + ε) ^ 3 + a₄ * (s + ε) ^ 4 =
        (a₀ + a₁ * s + a₂ * s ^ 2 + a₃ * s ^ 3 + a₄ * s ^ 4) + (a₂ + a₃ * s) * ε ^ 2 +
          ε * (a₁ + a₃ * (s + ε) ^ 2) + a₄ * ε ^ 4 := by
  have h2 : (2 : R) = 0 := CharTwo.two_eq_zero
  constructor
  · linear_combination a₃ * ε * s * h2
  · linear_combination (a₂ * ε * s + a₃ * ε * s ^ 2 + 2 * a₄ * ε * s ^ 3 + 3 * a₄ * ε ^ 2 * s ^ 2 +
      2 * a₄ * ε ^ 3 * s) * h2

/-- **Exercise 1, the Tschirnhaus shift** (Volume 9, Section 11.50, of the handbook). In characteristic `2`, let `F₀ = a_0 + a_1 t + a_2 t ^ 2 + a_3 t ^ 3`, `Y = a_3 t + a_2`, `A_1 = a_1 a_3 + a_2 ^ 2` and `A_0 = a_0 a_3 ^ 2 + a_1 a_2 a_3`. Then `a_3 ^ 2 F₀ = Y ^ 3 + A_1 Y + A_0` and `Y ^ 2 + A_1 = a_3 F₀^[1]`, with `F₀^[1] = a_1 + a_3 t ^ 2`. The identity `Y = F₀^[2]` is `hasseDeriv_degree_four` with `a_4 = 0`. -/
theorem exercise1_tschirnhaus (a₀ a₁ a₂ a₃ t : R) :
    a₃ ^ 2 * (a₀ + a₁ * t + a₂ * t ^ 2 + a₃ * t ^ 3) =
        (a₃ * t + a₂) ^ 3 + (a₁ * a₃ + a₂ ^ 2) * (a₃ * t + a₂) + (a₀ * a₃ ^ 2 + a₁ * a₂ * a₃) ∧
      (a₃ * t + a₂) ^ 2 + (a₁ * a₃ + a₂ ^ 2) = a₃ * (a₁ + a₃ * t ^ 2) := by
  have h2 : (2 : R) = 0 := CharTwo.two_eq_zero
  constructor
  · linear_combination (-(a₁ * a₂ * a₃) - a₂ * a₃ ^ 2 * t ^ 2 - 2 * a₂ ^ 2 * a₃ * t - a₂ ^ 3) * h2
  · linear_combination (a₂ * a₃ * t + a₂ ^ 2) * h2

/-- **Step 1 of the proof of Theorem 11.50.2** (Volume 9 of the handbook). In characteristic `2`, `u (ζ + c) ^ 3 = u (ζ ^ 3 + c ζ ^ 2 + c ^ 2 ζ + c ^ 3)`. So the points of a line of the first kind of the height `3` in the rows `3` and `1` have the coefficients `u` and `u c ^ 2`. -/
theorem step_one_cube (u c z : R) :
    u * (z + c) ^ 3 = u * (z ^ 3 + c * z ^ 2 + c ^ 2 * z + c ^ 3) := by
  have h2 : (2 : R) = 0 := CharTwo.two_eq_zero
  linear_combination (c * u * z ^ 2 + c ^ 2 * u * z) * h2

/-- **The proof of Corollary 11.50.4, the height four** (Volume 9 of the handbook). In characteristic `2`, `u (ζ + c) ^ 4 = u (ζ ^ 4 + c ^ 4)`. -/
theorem fourth_power_char_two (u c z : R) : u * (z + c) ^ 4 = u * (z ^ 4 + c ^ 4) := by
  have h2 : (2 : R) = 0 := CharTwo.two_eq_zero
  linear_combination u * (2 * c * z ^ 3 + 3 * c ^ 2 * z ^ 2 + 2 * c ^ 3 * z) * h2

/-- **Step 4 of the proof of Theorem 11.50.2** (Volume 9 of the handbook). In characteristic `2`, `ψ ^ 2 + φ_0 ^ 2 = (ψ + φ_0) ^ 2`. -/
theorem step_four_sq (ψ φ : R) : ψ ^ 2 + φ ^ 2 = (ψ + φ) ^ 2 := by
  rw [add_pow_char]

end Hasse

/-! ### Exercise 3: the line of the second kind of the height three -/

section LineSecondKind

open Polynomial

variable {k : Type*} [Field k] [CharP k 2]

/-- **Exercise 3** (Volume 9, Section 11.50, of the handbook), with Step 1 of the proof of Theorem 11.50.2. In characteristic `2`, let `Q = u_1 ζ + u_3 ζ ^ 3` with `u_3 ≠ 0`. Then `Q' = u_1 + u_3 ζ ^ 2`. If `u_1 = u_3 c ^ 2`, then `Q' = u_3 (ζ - c) ^ 2`. The order of `Q'` at `c` is `2` if `u_1 = u_3 c ^ 2`, and `0` if not. -/
theorem exercise3_derivative [DecidableEq k] (u₁ u₃ c : k) (hu₃ : u₃ ≠ 0) :
    derivative (C u₁ * X + C u₃ * X ^ 3) = C u₁ + C u₃ * X ^ 2 ∧
      (u₁ = u₃ * c ^ 2 → derivative (C u₁ * X + C u₃ * X ^ 3) = C u₃ * (X - C c) ^ 2) ∧
      rootMultiplicity c (derivative (C u₁ * X + C u₃ * X ^ 3)) =
        if u₁ = u₃ * c ^ 2 then 2 else 0 := by
  have h2 : (2 : k) = 0 := CharTwo.two_eq_zero
  have h2X : (2 : k[X]) = 0 := CharTwo.two_eq_zero
  have h3 : (3 : k) = 1 := by linear_combination h2
  have hd : derivative (C u₁ * X + C u₃ * X ^ 3) = C u₁ + C u₃ * X ^ 2 := by
    simp only [derivative_add, derivative_C_mul_X, derivative_C_mul_X_pow]
    norm_num [h3]
    rw [← C_mul, h3, mul_one]
  have hsq : u₁ = u₃ * c ^ 2 → derivative (C u₁ * X + C u₃ * X ^ 3) = C u₃ * (X - C c) ^ 2 := by
    intro h
    rw [hd, h, C_mul, C_pow]
    linear_combination (C u₃ * X * C c) * h2X
  refine ⟨hd, hsq, ?_⟩
  split_ifs with h
  · rw [hsq h, rootMultiplicity_mul (mul_ne_zero (C_ne_zero.2 hu₃) (pow_ne_zero _ (X_sub_C_ne_zero c))),
      rootMultiplicity_C, rootMultiplicity_X_sub_C_pow, zero_add]
  · refine rootMultiplicity_eq_zero fun h0 => h ?_
    rw [IsRoot.def, hd] at h0
    simp only [eval_add, eval_C, eval_mul, eval_pow, eval_X] at h0
    linear_combination h0 - u₃ * c ^ 2 * h2

end LineSecondKind

/-! ### The rows of the leading lines -/

section Rows

variable {κ : Type*}

/-- **Step 2 of the proofs of Theorems 11.50.2 and 11.50.3, and Corollary 11.50.4** (Volume 9 of the handbook). If the point of the line in the row `l` gives `E_j - l n_j = B + l M_j`, then `E_j = B + l M_{j+1}`. The case `l = 2` is `T7RigidShape.exponent_rowTwo`. The cases `l = 3` and `l = 4` give `E_j = K + 3 M_{j+1}` and `E_j = B_4 + 4 M_{j+1}`. -/
theorem exponent_row (n : ℕ → κ → ℤ) {E B : κ → ℤ} (l : ℤ) (j : ℕ)
    (h : E - l • n j = B + l • arcM n j) : E = B + l • arcM n (j + 1) := by
  rw [arcM_succ, smul_add, ← add_assoc, ← h]
  abel

/-- **Step 2 of the proof of Theorem 11.50.3, the constant exponent** (Volume 9 of the handbook). If `E_j = B_j + 2 M_{j+1}`, `E_{j+1} = B_{j+1} + 2 M_{j+2}` and `E_{j+1} = E_j + 2 n_{j+1}`, then `B_{j+1} = B_j`. -/
theorem exponent_const (n : ℕ → κ → ℤ) {E E' B B' : κ → ℤ} (j : ℕ)
    (hj : E = B + (2 : ℤ) • arcM n (j + 1)) (hj' : E' = B' + (2 : ℤ) • arcM n (j + 1 + 1))
    (hE : E' = E + (2 : ℤ) • n (j + 1)) : B' = B := by
  rw [arcM_succ n (j + 1), hE, hj, smul_add] at hj'
  funext i
  have := congrFun hj' i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
  omega

end Rows

/-! ### Recentering in characteristic two -/

section Recenter

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {S : Type*} [CommRing S] [CharP S 2]

/-- **Step 5 of the proof of Theorem 11.50.3, part (i)** (Volume 9 of the handbook). Lemma 11.47.1, part 2, for `y = a_2 + a_3 t` at `t = ψ_{<j} = ∑_σ x ^ σ s_σ ^ 2`: the component of the class `ρ` of `y_{<j}` is `Y_ρ = a_(2, ρ) + ∑_σ x ^ (σ \ ρ) a_(3, σ ⊕ ρ) s_σ`. -/
theorem y_components (X : Multiplicative (κ → ℤ) →* S) (a₂ a₃ s : (κ → Fin 2) → S) :
    (∑ ρ, xc X ρ * a₂ ρ ^ 2) + (∑ σ, xc X σ * s σ ^ 2) * ∑ ρ, xc X ρ * a₃ ρ ^ 2 =
      ∑ ρ, xc X ρ * (a₂ ρ + ∑ σ, xc X (classDiff σ ρ) * a₃ (classXor σ ρ) * s σ) ^ 2 := by
  rw [sum_sq_add_mul_sum_sq X s a₂ a₃]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  congr 3
  exact Finset.sum_congr rfl fun σ _ => by ring

/-- **Step 5 of the proof of Theorem 11.50.3, the recentering** (Volume 9 of the handbook). In characteristic `2`, let `P_ρ*(t) = a_(0, ρ*) + a_(2, ρ*) t + a_(4, ρ*) t ^ 2` and `Q_τ(t) = a_(1, τ) + a_(3, τ) t`. Substitute `ψ = s + ε` and `ψ_σ = s_σ + ε_σ` in `R = P_ρ*(ψ) + ∑_σ x ^ (σ \ ρ*) ψ_σ Q_(σ ⊕ ρ*)(ψ)`. Then `R = D_j + Y_j ε + ∑_σ λ_(j, σ) ε_σ + Z_j` with the Laurent polynomials `D_j`, `Y_j`, `λ_(j, σ)` and the quadratic part `Z_j` of the handbook. -/
theorem recenter (X : Multiplicative (κ → ℤ) →* S) (ρ : κ → Fin 2) (a₀ a₂ a₄ s ε : S)
    (a₁ a₃ sc εc : (κ → Fin 2) → S) :
    a₀ + a₂ * (s + ε) + a₄ * (s + ε) ^ 2 +
        ∑ σ, xc X (classDiff σ ρ) * (sc σ + εc σ) *
          (a₁ (classXor σ ρ) + a₃ (classXor σ ρ) * (s + ε)) =
      (a₀ + a₂ * s + a₄ * s ^ 2 +
          ∑ σ, xc X (classDiff σ ρ) * sc σ * (a₁ (classXor σ ρ) + a₃ (classXor σ ρ) * s)) +
        (a₂ + ∑ σ, xc X (classDiff σ ρ) * a₃ (classXor σ ρ) * sc σ) * ε +
        ∑ σ, xc X (classDiff σ ρ) * (a₁ (classXor σ ρ) + a₃ (classXor σ ρ) * s) * εc σ +
        (a₄ * ε ^ 2 + ∑ σ, xc X (classDiff σ ρ) * a₃ (classXor σ ρ) * ε * εc σ) := by
  have h2 : (2 : S) = 0 := CharTwo.two_eq_zero
  have key : ∀ σ, xc X (classDiff σ ρ) * (sc σ + εc σ) *
      (a₁ (classXor σ ρ) + a₃ (classXor σ ρ) * (s + ε)) =
        xc X (classDiff σ ρ) * sc σ * (a₁ (classXor σ ρ) + a₃ (classXor σ ρ) * s) +
          xc X (classDiff σ ρ) * a₃ (classXor σ ρ) * sc σ * ε +
          xc X (classDiff σ ρ) * (a₁ (classXor σ ρ) + a₃ (classXor σ ρ) * s) * εc σ +
          xc X (classDiff σ ρ) * a₃ (classXor σ ρ) * ε * εc σ := fun σ => by ring
  simp only [key, Finset.sum_add_distrib, add_mul, Finset.sum_mul]
  linear_combination (a₄ * s * ε) * h2

/-- **Step 6 of the proof of Theorem 11.50.3, the identity** (Volume 9 of the handbook). In a field of characteristic `2`, let `R = D + Y ε + ∑_σ λ_σ ε_σ + Z` with `Y ≠ 0`. Put `α = (D + Y s + ∑_σ λ_σ s_σ) / Y` and `μ_σ = λ_σ / Y`. Then `(s + ε) + α + ∑_σ μ_σ (s_σ + ε_σ) = (R + Z) / Y`. With `ψ = s + ε` and `ψ_σ = s_σ + ε_σ` this is `ψ + α + ∑_σ μ_σ ψ_σ = (R + Z_j) / Y_j`. -/
theorem step_six_identity {K ι : Type*} [Field K] [CharP K 2] [Fintype ι] {D Y R Z s ε : K}
    {lam sc εc : ι → K} (hY : Y ≠ 0) (hR : R = D + Y * ε + ∑ σ, lam σ * εc σ + Z) :
    (s + ε) + (D + Y * s + ∑ σ, lam σ * sc σ) / Y + ∑ σ, lam σ / Y * (sc σ + εc σ) =
      (R + Z) / Y := by
  have h2 : (2 : K) = 0 := CharTwo.two_eq_zero
  have hs : ∑ σ, lam σ / Y * (sc σ + εc σ) =
      (∑ σ, lam σ * sc σ + ∑ σ, lam σ * εc σ) / Y := by
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun σ _ => by ring
  rw [hs, eq_div_iff hY, add_mul, add_mul, div_mul_cancel₀ _ hY, div_mul_cancel₀ _ hY, hR]
  linear_combination (Y * s + ∑ σ, lam σ * sc σ - Z) * h2

/-- **Exercise 5** (Volume 9, Section 11.50, of the handbook). If `a_3 = 0` and `a_4 = 0`, then `Y_j = a_(2, ρ*)` and `D_j + Y_j ψ_{<j} + ∑_σ λ_(j, σ) ψ_{<j, σ} = a_(0, ρ*)`. So the element `α` of Step 6 of the proof of Theorem 11.50.3 is `a_(0, ρ*) / a_(2, ρ*)` for each `j`, the element `α` of Step 5 of the proof of Theorem 11.47.8. -/
theorem exercise5 (X : Multiplicative (κ → ℤ) →* S) (ρ : κ → Fin 2) (a₀ a₂ a₄ s : S)
    (a₁ a₃ sc : (κ → Fin 2) → S) (ha₃ : ∀ τ, a₃ τ = 0) (ha₄ : a₄ = 0) :
    a₂ + ∑ σ, xc X (classDiff σ ρ) * a₃ (classXor σ ρ) * sc σ = a₂ ∧
      (a₀ + a₂ * s + a₄ * s ^ 2 +
          ∑ σ, xc X (classDiff σ ρ) * sc σ * (a₁ (classXor σ ρ) + a₃ (classXor σ ρ) * s)) +
        (a₂ + ∑ σ, xc X (classDiff σ ρ) * a₃ (classXor σ ρ) * sc σ) * s +
        ∑ σ, xc X (classDiff σ ρ) * (a₁ (classXor σ ρ) + a₃ (classXor σ ρ) * s) * sc σ = a₀ := by
  have h2 : (2 : S) = 0 := CharTwo.two_eq_zero
  simp only [ha₃, ha₄, mul_zero, zero_mul, add_zero, Finset.sum_const_zero, true_and]
  have e : ∑ σ, xc X (classDiff σ ρ) * a₁ (classXor σ ρ) * sc σ =
      ∑ σ, xc X (classDiff σ ρ) * sc σ * a₁ (classXor σ ρ) :=
    Finset.sum_congr rfl fun σ _ => by ring
  rw [e]
  linear_combination (a₂ * s + ∑ σ, xc X (classDiff σ ρ) * sc σ * a₁ (classXor σ ρ)) * h2

/-- **Step 5 of the proof of Theorem 11.50.7** (Volume 9 of the handbook). In characteristic `2`, let `R = D + Y ε + ∑_σ λ_σ ε_σ + a_(4, ρ*) ε ^ 2 + Z'` and `N = D + Y s + ∑_σ λ_σ s_σ + a_(4, ρ*) s ^ 2`. Then `a_(4, ρ*) (s + ε) ^ 2 + Y (s + ε) + ∑_σ λ_σ (s_σ + ε_σ) + N = R + Z'`. With `ψ = s + ε` this is the quadratic expression `a_(4, ρ*) ψ ^ 2 + Y_j ψ + ∑_σ λ_(j, σ) ψ_σ + N_j = R + Z'_j`. -/
theorem step_five_quadratic {ι : Type*} [Fintype ι] {D Y R Z a₄ s ε : S} {lam sc εc : ι → S}
    (hR : R = D + Y * ε + ∑ σ, lam σ * εc σ + a₄ * ε ^ 2 + Z) :
    a₄ * (s + ε) ^ 2 + Y * (s + ε) + ∑ σ, lam σ * (sc σ + εc σ) +
        (D + Y * s + ∑ σ, lam σ * sc σ + a₄ * s ^ 2) = R + Z := by
  have h2 : (2 : S) = 0 := CharTwo.two_eq_zero
  rw [hR, add_pow_char]
  simp only [mul_add, Finset.sum_add_distrib]
  linear_combination (Y * s + ∑ σ, lam σ * sc σ + a₄ * s ^ 2 - Z) * h2

omit [CharP S 2] in
/-- The sum of the class `0` in `T7RigidShape.mul_sum_sq`: `σ \ 0 = σ` and `σ ⊕ 0 = σ`. -/
theorem sum_classZero (X : Multiplicative (κ → ℤ) →* S) (e b : (κ → Fin 2) → S) :
    ∑ σ, xc X (classDiff σ 0) * e σ * b (classXor σ 0) = ∑ σ, xc X σ * e σ * b σ := by
  simp only [classDiff_zero, classXor_zero]

/-- **Step 6 of the proof of Theorem 11.50.7, `e_0(Θ) = θ ^ 2`** (Volume 9 of the handbook). In characteristic `2`, write `ψ = ∑_σ x ^ σ ψ_σ ^ 2`, `ψ_σ = ∑_τ x ^ τ ψ_(σ, τ) ^ 2`, `A = ∑_σ x ^ σ A_σ ^ 2`, `ν_σ = ∑_τ x ^ τ ν_(σ, τ) ^ 2` and `α = ∑_ρ x ^ ρ α_ρ ^ 2`. Then `Θ = ψ ^ 2 + A ψ + ∑_σ ν_σ ψ_σ + α` is `∑_ρ x ^ ρ T_ρ ^ 2` with an explicit `T`, and `T_0 = θ = ψ + α_0 + ∑_σ x ^ σ A_σ ψ_σ + ∑_(σ, τ) x ^ τ ν_(σ, τ) ψ_(σ, τ)`. -/
theorem theta_class_zero (X : Multiplicative (κ → ℤ) →* S) {ψ A α : S}
    {ν pc Ac αc : (κ → Fin 2) → S} {pcc νc : (κ → Fin 2) → (κ → Fin 2) → S}
    (hψ : ψ = ∑ σ, xc X σ * pc σ ^ 2) (hψσ : ∀ σ, pc σ = ∑ τ, xc X τ * pcc σ τ ^ 2)
    (hA : A = ∑ σ, xc X σ * Ac σ ^ 2) (hν : ∀ σ, ν σ = ∑ τ, xc X τ * νc σ τ ^ 2)
    (hα : α = ∑ ρ, xc X ρ * αc ρ ^ 2) :
    let T : (κ → Fin 2) → S := fun ρ => (if ρ = 0 then ψ else 0) + αc ρ +
      ∑ σ, xc X (classDiff σ ρ) * Ac σ * pc (classXor σ ρ) +
      ∑ σ, ∑ τ, xc X (classDiff τ ρ) * νc σ τ * pcc σ (classXor τ ρ)
    ψ ^ 2 + A * ψ + ∑ σ, ν σ * pc σ + α = ∑ ρ, xc X ρ * T ρ ^ 2 ∧
      T 0 = ψ + αc 0 + ∑ σ, xc X σ * Ac σ * pc σ + ∑ σ, ∑ τ, xc X τ * νc σ τ * pcc σ τ := by
  intro T
  refine ⟨?_, ?_⟩
  · have h1 : A * ψ = ∑ ρ, xc X ρ * (∑ σ, xc X (classDiff σ ρ) * Ac σ * pc (classXor σ ρ)) ^ 2 := by
      rw [hA, hψ]
      exact mul_sum_sq X Ac pc
    have h2 : ∀ σ, ν σ * pc σ =
        ∑ ρ, xc X ρ * (∑ τ, xc X (classDiff τ ρ) * νc σ τ * pcc σ (classXor τ ρ)) ^ 2 := by
      intro σ
      rw [hν σ, hψσ σ]
      exact mul_sum_sq X (νc σ) (pcc σ)
    have h3 : ψ ^ 2 = ∑ ρ : κ → Fin 2, xc X ρ * (if ρ = 0 then ψ else 0) ^ 2 := by
      rw [Finset.sum_eq_single (0 : κ → Fin 2) (fun ρ _ hρ => by simp [hρ])
        (fun h => absurd (Finset.mem_univ _) h)]
      simp [xc_zero]
    have hT : ∀ ρ : κ → Fin 2, T ρ ^ 2 = (if ρ = 0 then ψ else 0) ^ 2 + αc ρ ^ 2 +
        (∑ σ, xc X (classDiff σ ρ) * Ac σ * pc (classXor σ ρ)) ^ 2 +
        ∑ σ, (∑ τ, xc X (classDiff τ ρ) * νc σ τ * pcc σ (classXor τ ρ)) ^ 2 := by
      intro ρ
      simp only [T]
      rw [add_pow_char, add_pow_char, add_pow_char, sum_pow_char (p := 2) (s := Finset.univ)
        (f := fun σ => ∑ τ, xc X (classDiff τ ρ) * νc σ τ * pcc σ (classXor τ ρ))]
    rw [h1, Finset.sum_congr rfl fun σ _ => h2 σ, hα, h3]
    simp only [hT, mul_add, Finset.mul_sum, Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun σ ρ => xc X ρ *
      (∑ τ, xc X (classDiff τ ρ) * νc σ τ * pcc σ (classXor τ ρ)) ^ 2)]
    ring
  · simp only [T, ↓reduceIte, classDiff_zero, classXor_zero]

end Recenter

/-! ### The inequalities of the proofs -/

section Bounds

open Filter Topology

variable {κ : Type*}

/-- **Step 5 of the proofs of Theorems 11.50.3 and 11.50.7, part (ii)** (Volume 9 of the handbook). Let `τ = σ ⊕ ρ*`, `β' = (β - w(ρ*)) / 2` and `w(Q_τ(ψ_{<j})) ≥ min((β + c - w(τ)) / 2, (κ - w(τ)) / 2 + γ_j)`. Then `w(λ_(j, σ)) - β' ≥ min((c + w(σ)) / 2, (w(σ) + 2 γ_j + κ - β) / 2)`, for `λ_(j, σ) = x ^ (σ \ ρ*) Q_τ(ψ_{<j})`. Theorem 11.50.3 uses `c = Λ` and `κ - β = -δ`, and Theorem 11.50.7 uses `c = 3 Λ` and `κ - β = Λ + δ`. -/
theorem lambda_bound (w : (κ → ℤ) →+ ℝ) (σ ρ : κ → Fin 2) {β κ' c γ v : ℝ}
    (hv : min ((β + c - w (cls (classXor σ ρ))) / 2) ((κ' - w (cls (classXor σ ρ))) / 2 + γ) ≤ v) :
    min ((c + w (cls σ)) / 2) ((w (cls σ) + 2 * γ + κ' - β) / 2) ≤
      w (cls (classDiff σ ρ)) + v - (β - w (cls ρ)) / 2 := by
  have e := congrArg w (two_smul_cls_classDiff σ ρ)
  rw [map_sub, map_add, map_nsmul, nsmul_eq_mul] at e
  push_cast at e
  rcases le_total ((β + c - w (cls (classXor σ ρ))) / 2) ((κ' - w (cls (classXor σ ρ))) / 2 + γ)
    with h | h
  · rw [min_eq_left h] at hv
    exact (min_le_left _ _).trans (by linarith)
  · rw [min_eq_right h] at hv
    exact (min_le_right _ _).trans (by linarith)

/-- **Step 5 of the proof of Theorem 11.50.3, part (iii)** (Volume 9 of the handbook). With `τ = σ ⊕ ρ*` and `β' = (β - w(ρ*)) / 2`, `w(σ \ ρ*) + (κ - w(τ)) / 2 + γ_j + (γ_j - w(σ)) / 2 = β' + (3 γ_j - δ) / 2` for `δ = β - κ`. This is the value of `x ^ (σ \ ρ*) a_(3, τ) ε ε_σ`. -/
theorem quadratic_value (w : (κ → ℤ) →+ ℝ) (σ ρ : κ → Fin 2) (β κ' γ : ℝ) :
    w (cls (classDiff σ ρ)) + (κ' - w (cls (classXor σ ρ))) / 2 + γ + (γ - w (cls σ)) / 2 =
      (β - w (cls ρ)) / 2 + (3 * γ - (β - κ')) / 2 := by
  have e := congrArg w (two_smul_cls_classDiff σ ρ)
  rw [map_sub, map_add, map_nsmul, nsmul_eq_mul] at e
  push_cast at e
  linarith

/-- **Step 5 of the proof of Theorem 11.50.3, the choice of `j`** (Volume 9 of the handbook). If `γ_j → Λ` and `δ < Λ` and `γ_J < Λ`, then there is `j ≥ J` with `2 γ_j ≥ Λ + δ`, `3 γ_j ≥ 2 Λ + δ` and `2 γ_j ≥ Λ + γ_J`. -/
theorem exists_index_height_two {γ : ℕ → ℝ} {Λ δ : ℝ} (J : ℕ) (hγ : Tendsto γ atTop (𝓝 Λ))
    (hδ : δ < Λ) (hJ : γ J < Λ) :
    ∃ j ≥ J, Λ + δ ≤ 2 * γ j ∧ 2 * Λ + δ ≤ 3 * γ j ∧ Λ + γ J ≤ 2 * γ j := by
  have hm : max (max ((Λ + δ) / 2) ((2 * Λ + δ) / 3)) ((Λ + γ J) / 2) < Λ := by
    simp only [max_lt_iff]
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> linarith
  obtain ⟨j, h1, h2⟩ := ((hγ.eventually (lt_mem_nhds hm)).and (eventually_ge_atTop J)).exists
  simp only [max_lt_iff] at h1
  exact ⟨j, h2, by linarith [h1.1.1], by linarith [h1.1.2], by linarith [h1.2]⟩

/-- **Step 5 of the proof of Theorem 11.50.3, the bounds at the chosen `j`** (Volume 9 of the handbook). If `2 γ_j ≥ Λ + δ`, `3 γ_j ≥ 2 Λ + δ` and `2 γ_j ≥ Λ + γ_J`, then the bound of (ii) is at least `(Λ + w(σ)) / 2`, the bound `(3 γ_j - δ) / 2` of (iii) is at least `Λ`, and `2 γ_j - γ_J ≥ Λ`. -/
theorem step_five_bounds {Λ δ γ γJ s : ℝ} (h₁ : Λ + δ ≤ 2 * γ) (h₂ : 2 * Λ + δ ≤ 3 * γ)
    (h₃ : Λ + γJ ≤ 2 * γ) :
    (Λ + s) / 2 ≤ min ((Λ + s) / 2) ((s + 2 * γ - δ) / 2) ∧ Λ ≤ (3 * γ - δ) / 2 ∧
      Λ ≤ 2 * γ - γJ := by
  refine ⟨le_min le_rfl (by linarith), by linarith, by linarith⟩

/-- **Step 1 of the proof of Theorem 11.50.7, `δ > 0`** (Volume 9 of the handbook). If `κ > β + γ_j` for each `j`, `γ_j → Λ` and `κ ≠ β + Λ`, then `δ = κ - β - Λ > 0`. -/
theorem delta_pos {γ : ℕ → ℝ} {β κ' Λ : ℝ} (hγ : Tendsto γ atTop (𝓝 Λ))
    (h : ∀ j, β + γ j < κ') (hne : κ' ≠ β + Λ) : 0 < κ' - β - Λ := by
  have := add_le_of_forall_lt hγ h
  have : β + Λ < κ' := lt_of_le_of_ne this (Ne.symm hne)
  linarith

/-- **Step 4 of the proof of Theorem 11.50.7, the choice of `j`** (Volume 9 of the handbook). If `γ_j → Λ` and `δ > 0`, then there is `j` with `γ_j ≥ Λ - δ / 3`. -/
theorem exists_index_height_four {γ : ℕ → ℝ} {Λ δ : ℝ} (hγ : Tendsto γ atTop (𝓝 Λ))
    (hδ : 0 < δ) : ∃ j, Λ - δ / 3 ≤ γ j := by
  obtain ⟨j, hj⟩ := (hγ.eventually (lt_mem_nhds (by linarith : Λ - δ / 3 < Λ))).exists
  exact ⟨j, hj.le⟩

/-- **Step 4 of the proof of Theorem 11.50.7, the three bounds** (Volume 9 of the handbook). Let `δ > 0` and `γ_j ≥ Λ - δ / 3`. Then (i) `min(β + 2 Λ, β + Λ + δ + γ_j) ≥ β + 2 Λ`, (ii) `min((3 Λ + w(σ)) / 2, (Λ + δ + w(σ)) / 2 + γ_j) ≥ (3 Λ + w(σ)) / 2` and (iii) `(Λ + δ + 3 γ_j) / 2 ≥ 2 Λ`. -/
theorem step_four_bounds {Λ δ γ β s : ℝ} (hδ : 0 < δ) (hγ : Λ - δ / 3 ≤ γ) :
    β + 2 * Λ ≤ min (β + 2 * Λ) (β + Λ + δ + γ) ∧
      (3 * Λ + s) / 2 ≤ min ((3 * Λ + s) / 2) ((Λ + δ + s) / 2 + γ) ∧
      2 * Λ ≤ (Λ + δ + 3 * γ) / 2 := by
  refine ⟨le_min le_rfl (by linarith), le_min le_rfl (by linarith), by linarith⟩

/-- **Step 6 of the proof of Theorem 11.50.7, the coefficient bounds** (Volume 9 of the handbook). If `2 w(A_σ) + w(σ) ≥ Λ`, then `w(x ^ σ A_σ) ≥ (Λ + w(σ)) / 2`. If `2 w(ν_(σ, τ)) + w(τ) ≥ (3 Λ + w(σ)) / 2`, then `w(x ^ τ ν_(σ, τ)) ≥ (3 Λ + w(σ) + 2 w(τ)) / 4`. These are the hypotheses of `finite_of_contraction_two` for `μ_σ = x ^ σ A_σ` and `χ_(σ, τ) = x ^ τ ν_(σ, τ)`. -/
theorem step_six_bounds {Λ s t a b : ℝ} (ha : Λ ≤ 2 * a + s) (hb : (3 * Λ + s) / 2 ≤ 2 * b + t) :
    (Λ + s) / 2 ≤ s + a ∧ (3 * Λ + s + 2 * t) / 4 ≤ t + b := by
  constructor <;> linarith

/-- **Theorem 11.50.7, the assumption** (Volume 9 of the handbook). If `Λ` is not a value of `w`, then `w(K) ≠ w(B) + Λ` for all exponents `K` and `B`. So `w(a_3) ≠ w(π(a_4)) + Λ` if `a_3 ≠ 0`. -/
theorem ne_add_of_forall_ne (w : (κ → ℤ) →+ ℝ) {Λ : ℝ} (hΛ : ∀ K, w K ≠ Λ) (K B : κ → ℤ) :
    w K ≠ w B + Λ := fun h => hΛ (K - B) (by rw [map_sub]; linarith)

/-- **Theorem 11.50.7, the Pell arc** (Volume 9 of the handbook). The bound `Λ = 1 / √2` of the Pell arc is not a value `a + b √2` of the weight with `w(e_1) = 1` and `w(e_2) = √2`. -/
theorem pell_bound_ne (a b : ℤ) : (a : ℝ) + b * Real.sqrt 2 ≠ 1 / Real.sqrt 2 := by
  intro h
  have h0 : 0 < Real.sqrt 2 := by positivity
  have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  rw [eq_div_iff h0.ne'] at h
  have h1 : (a : ℝ) * Real.sqrt 2 = 1 - 2 * b := by linear_combination h - (b : ℝ) * hs
  by_cases ha : a = 0
  · subst ha
    have : (1 : ℝ) = 2 * b := by simp only [Int.cast_zero, zero_mul] at h1; linarith
    have : (1 : ℤ) = 2 * b := by exact_mod_cast this
    omega
  · have ha' : (a : ℝ) ≠ 0 := by exact_mod_cast ha
    refine irrational_sqrt_two ⟨((1 - 2 * b) / a : ℚ), ?_⟩
    push_cast
    rw [div_eq_iff ha']
    linarith

end Bounds

/-! ### Example 11.50.6 and Exercises 4 and 6 -/

section Example

variable {S : Type*} [CommRing S] [CharP S 2]

/-- **Example 11.50.6, part 1, the coefficients** (Volume 9 of the handbook). In characteristic `2`, `x ^ D (t + s) ^ 2 (t + 1) = x ^ D s ^ 2 + x ^ D s ^ 2 t + x ^ D t ^ 2 + x ^ D t ^ 3`. So `a_3 = a_2 = x ^ D` and `a_1 = a_0 = x ^ D ψ_{<J} ^ 2`. -/
theorem example_part1_coeffs (x s t : S) :
    x * (t + s) ^ 2 * (t + 1) = x * s ^ 2 + x * s ^ 2 * t + x * t ^ 2 + x * t ^ 3 := by
  have h2 : (2 : S) = 0 := CharTwo.two_eq_zero
  linear_combination (s * t * x + s * t ^ 2 * x) * h2

/-- **Example 11.50.6, part 1, the polynomial `Ψ_j`** (Volume 9 of the handbook). In characteristic `2`, with `r = ψ_{<j}`, `s = ψ_{<J}` and `U = x ^ (M_j) T`, `x ^ D (r + U + s) ^ 2 (r + U + 1) = x ^ D ((s + r) ^ 2 + U ^ 2) (1 + r + U)`. Here `s + r = ε'`. -/
theorem example_part1_psi (x s r U : S) :
    x * (r + U + s) ^ 2 * (r + U + 1) = x * ((s + r) ^ 2 + U ^ 2) * (1 + r + U) := by
  have h2 : (2 : S) = 0 := CharTwo.two_eq_zero
  linear_combination (U * r * s * x + U * r * x + U * r ^ 2 * x + U * s * x + U ^ 2 * r * x +
    U ^ 2 * s * x) * h2

/-- **Example 11.50.6, part 2, the polynomial `Ψ_j`** (Volume 9 of the handbook). In characteristic `2`, with `ε' = s + r`, `x ^ D (r + U + s) ^ 3 = x ^ D (ε' ^ 3 + ε' ^ 2 U + ε' U ^ 2 + U ^ 3)`. -/
theorem example_part2_psi (x s r U : S) :
    x * (r + U + s) ^ 3 =
      x * ((s + r) ^ 3 + (s + r) ^ 2 * U + (s + r) * U ^ 2 + U ^ 3) := by
  have h2 : (2 : S) = 0 := CharTwo.two_eq_zero
  linear_combination (2 * U * r * s * x + U * r ^ 2 * x + U * s ^ 2 * x + U ^ 2 * r * x +
    U ^ 2 * s * x) * h2

/-- **Exercise 6** (Volume 9, Section 11.50, of the handbook). In characteristic `2`, `x ^ D (t + s) ^ 3 = x ^ D s ^ 3 + x ^ D s ^ 2 t + x ^ D s t ^ 2 + x ^ D t ^ 3`. So `a_3 = x ^ D` and `a_1 = x ^ D ψ_{<J} ^ 2`, `φ = a_1 / a_3 = ψ_{<J} ^ 2` and `φ_0 = ψ_{<J}`. Also `ψ + φ_0 = ψ - ψ_{<J} = ε_J`. -/
theorem exercise6 (x s t ψ : S) :
    x * (t + s) ^ 3 = x * s ^ 3 + x * s ^ 2 * t + x * s * t ^ 2 + x * t ^ 3 ∧ ψ + s = ψ - s := by
  have h2 : (2 : S) = 0 := CharTwo.two_eq_zero
  exact ⟨by linear_combination (s * t ^ 2 * x + s ^ 2 * t * x) * h2,
    by linear_combination s * h2⟩

/-- **Exercise 4, `F_3`** (Volume 9, Section 11.50, of the handbook). With `y_1 = x_1 ^ {-1}` the substitution `t_2 = x ^ (n_2) (1 + t_3) = y_1 ^ 7 x_2 ^ 5 (1 + t_3)` maps `x_1 ^ 15 t_2 ^ 2 + x_1 x_2 ^ 10` to the one monomial `x_1 x_2 ^ 10 t_3 ^ 2`, with the exponent `(1, 10, 2)`. -/
theorem exercise4_G₃ {x₁ x₂ y₁ t₃ : S} (h₁ : x₁ * y₁ = 1) :
    x₁ ^ 15 * (y₁ ^ 7 * x₂ ^ 5 * (1 + t₃)) ^ 2 + x₁ * x₂ ^ 10 = x₁ * x₂ ^ 10 * t₃ ^ 2 := by
  have h2 : (2 : S) = 0 := CharTwo.two_eq_zero
  have h14 : (x₁ * y₁) ^ 14 = 1 := by rw [h₁, one_pow]
  linear_combination x₁ * x₂ ^ 10 * (1 + t₃) ^ 2 * h14 + x₁ * x₂ ^ 10 * (1 + t₃) * h2

/-- **Exercise 4, the three substitutions** (Volume 9, Section 11.50, of the handbook). In Example 11.50.6, part 1, with `J = 3`, `c_i = 1` and `D = (11, 2)`, `F_0 = G (t + 1)` with `G = x_1 ^ 11 x_2 ^ 2 t ^ 2 + x_1 ^ 9 x_2 ^ 4 + x_1 ^ 15 + x_1 x_2 ^ 10`. The substitutions `t = y_1 x_2 (1 + t_1)`, `t_1 = x_1 ^ 3 y_2 ^ 2 (1 + t_2)` and `t_2 = y_1 ^ 7 x_2 ^ 5 (1 + t_3)` map `G` to `x_1 x_2 ^ 10 t_3 ^ 2`. The factor `G` of `F_1`, `F_2` and `F_3` is given by `T7RigidShape.exercise3_F₁`, `T7RigidShape.exercise3_F₂` and `exercise4_G₃`. -/
theorem exercise4_G {x₁ x₂ y₁ y₂ t t₁ t₂ t₃ : S} (h₁ : x₁ * y₁ = 1) (h₂ : x₂ * y₂ = 1)
    (ht : t = y₁ * x₂ * (1 + t₁)) (ht₁ : t₁ = x₁ ^ 3 * y₂ ^ 2 * (1 + t₂))
    (ht₂ : t₂ = y₁ ^ 7 * x₂ ^ 5 * (1 + t₃)) :
    x₁ ^ 11 * x₂ ^ 2 * t ^ 2 + x₁ ^ 9 * x₂ ^ 4 + x₁ ^ 15 + x₁ * x₂ ^ 10 =
      x₁ * x₂ ^ 10 * t₃ ^ 2 := by
  rw [ht, exercise3_F₁ h₁, ht₁, exercise3_F₂ h₂, ht₂, exercise4_G₃ h₁]

/-- **Exercise 4, the values** (Volume 9, Section 11.50, of the handbook). With `w(e_1) = 1` and `w(e_2) = √2` the values `g_j = w(D) + 2 γ_j` for `D = (11, 2)` are `9 + 4 √2 < 15 < 1 + 10 √2 < 35 - 14 √2`. The value `35 - 14 √2` of the pair `3` is less than `β + 2 Λ = 11 + 3 √2`, and the difference `17 √2 - 24` lies in `(0, 1 / 20)`. The exponents `D + 2 M_{j+1}` are `T7RigidShape.example_exponents`. -/
theorem exercise4_values :
    9 + 4 * Real.sqrt 2 < 15 ∧ (15 : ℝ) < 1 + 10 * Real.sqrt 2 ∧
      1 + 10 * Real.sqrt 2 < 35 - 14 * Real.sqrt 2 ∧
      (11 + 2 * Real.sqrt 2) + 2 * (1 / Real.sqrt 2) = 11 + 3 * Real.sqrt 2 ∧
      35 - 14 * Real.sqrt 2 < 11 + 3 * Real.sqrt 2 ∧
      (11 + 3 * Real.sqrt 2) - (35 - 14 * Real.sqrt 2) = 17 * Real.sqrt 2 - 24 ∧
      0 < 17 * Real.sqrt 2 - 24 ∧ 17 * Real.sqrt 2 - 24 < 1 / 20 := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h0 : 0 < Real.sqrt 2 := by positivity
  have hl : 2 * (1 / Real.sqrt 2) = Real.sqrt 2 := by
    rw [mul_one_div, div_eq_iff h0.ne', Real.mul_self_sqrt (by norm_num)]
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by rw [hl]; ring, by nlinarith, by ring,
    by nlinarith, by nlinarith⟩

/-- **Example 11.50.6, the value of the pair `3`** (Volume 9 of the handbook). For the Pell arc `M_4 = (12, -8)`, so `w(D + 2 M_4) = 35 - 14 √2` for `D = (11, 2)`. -/
theorem example_pellM_four : pellM 4 = (12, -8) := by
  decide

end Example

end T7RigidDegreeFour

end Singularity
