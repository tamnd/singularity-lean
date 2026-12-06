/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T7LineField
import Singularity.Valuation.T7MonomialVariables
import Singularity.Valuation.T7LeadingLine
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# Good rings and leading vectors over a field of free rank zero (Target T7)

This module is part of the work on Target T7 (issue #685), Level 7, box B7, case D. It formalizes the algebraic core of Section 11.53 of Volume 9 of the handbook, "Good rings and leading vectors over a field of free rank zero". The section works with the field `E' = E(a ^ (1 / p))`, where `E = k(x₁, x₂, x₃, t)` has the valuation of Theorem 11.51.5, `a = (x₁ ^ p + x₁) / (t ^ (p ^ 2) - t)`, `U = a ^ (1 / p)`, `V = t` and `W = U V ^ p - x₁`. The valuations, the good rings and the log Jacobian ideals of good rings are not in this module. So this module proves the parts of the proofs that do not need them: the relations of the field `E'` in characteristic `p`, the arithmetic of the values as statements on real numbers, the unimodular charts of Proposition 11.53.2, the forms and the minors of Proposition 11.53.3, and the leading vector of Theorem 11.53.5 as a statement on polynomials of one variable. It uses the relations and the forms of `T7LineField` (Section 11.48), the log forms and the charts of `T7MonomialVariables` (Section 11.49), and `T7LeadingLine.span_range_mulVec_eq`.

## Main results

* `exercise1_identity`, `value_relation_s'` and `exercise3_mem_pow` (the setting and Exercises 1 and 3): the identity `(U V ^ p - x₁) ^ p + (U V ^ p - x₁) - U ^ p V - U V ^ p = U ^ p (V ^ (p ^ 2) - V) - (x₁ ^ p + x₁)`, the relation `V ^ (p ^ 2) - V = s' ^ p U ^ (p ^ 2 - p) + s'` and `V + s' = (V ^ p - s' U ^ (p - 1)) ^ p`. The relations `W ^ p + W = c`, `c = z + z ^ p y ^ (p ^ 2 - 1)` and `χ ^ p + χ = y ^ (p + 1) (W ^ p + W)` are `T7LineField.hermitian_eq`, `T7LineField.hermitian_c_eq` and `T7LineField.chi_artinSchreier`.
* `delta_cases`, `caseB_values`, `caseB_value_W` and `exercise2_caseA` (the values and Exercise 2): the signs of `δ` in the three cases, the values of `y`, `z` and `χ` in case B, `ν(W) = γ₁` in case B, and the good parameters of `S_A` for each `τ`.
* `tie_line_iff`, `tie_coeffs_ne_zero`, `exercise4_iff` and `exercise4_support` (Lemma 11.53.1, part 3, and Exercise 4): the tie line is `ℚ (c₂, c₃)`, and the difference `p (1, -1)` of the support of `b₁` lies on it if and only if `c₂ + c₃ = 0`.
* `caseBMatrix`, `chiMatrix`, `sMatrix` and `sMatrixInv`, with `caseBMatrix_mul_self`, `chiMatrix_mul_self`, `sMatrixInv_mul`, their determinants, `toricMonomial_caseB`, `toricMonomial_chi`, `toricMonomial_s`, `logForm_caseB`, `logForm_chi`, `logForm_s`, `span_caseB`, `span_chi` and `span_s` (Proposition 11.53.2): the exponent matrices of the parameters `(y, z)`, `(y, χ)` and `(s', U)` in the parameters `(U, V)` and `(x₁, U)`. They are unimodular, so the log forms change by an integer matrix and the log Jacobian ideal does not change.
* `relation_factor`, `galois_shift_iff`, `not_dvd_succ` and `caseB_monomials` (Proposition 11.53.2, the proof): `h = X ε - h₀` with a unit `ε`, the Galois group `V ↦ V + γ` with `γ ∈ 𝔽_(p ^ 2)`, the degree argument, and `U ^ p V = z`, `U V ^ p = z ^ p y ^ (p ^ 2 - 1)` in case B.
* `b1_coeff_ne_zero`, `b1_coeff_ne_zero'`, `prop3_part1`, `prop3_part2`, `prop3_part2_minor` and `prop3_part3` (Proposition 11.53.3): the forms of `b₁ = x₂ ^ p U W + x₃ ^ p V` over the fields `L`, `L''` and `L_W`, their minors, and the non-vanishing of the coefficients.
* `toricMonomial_add_zsmul`, `rz_ne_zero`, `leading_vector_formula`, `eval_sum_monomial`, `leading_vector_eq_zero_iff_indep`, `X_pow_mul_derivative` and `leading_vector_eq_zero_iff_dep` (Theorem 11.53.5, parts 1, 2, 4 and 5, and Exercise 5): `Y ^ (c + n r₀) = Y ^ c ζ ^ n`, `r_z ≠ 0`, `Λ(f) = P(c_ζ) c_(e*) + c_ζ P'(c_ζ) r₀`, and `Λ(f) = 0` if and only if `c_ζ` is a multiple root of `P`, or a root of `(X ^ l P)'` in the dependent case.
* `exercise5_example` (Exercise 5): `P = X ^ p - c ^ p` has two terms and `Λ = 0` in the independent case.
* `example7_part2`, `example7_n` and `example7_derivative` (Example 11.53.7): the explicit `τ = γ₁ / p + γ₂ / p ^ 2` in case A with no tie, the integers `n = ±1, ±p`, and `P' = 0` for `P = ε₁ X ^ p + ε₂`.
* `example8_expand`, `example8_root`, `example8_derivation` and `example8_derivation_dvd` (Example 11.53.8): the expansion of `Y ^ c (ζ - c_ζ) ^ n`, the root of multiplicity `n` of `(X - c_ζ) ^ n`, and the derivative `∂_(t') f`.

No hypothesis is a claim of the handbook. The facts on the values are hypotheses of the lemmas on real numbers, and each docstring says which step of the handbook gives them.

## What is not proved

* The valuation `ν` on `E` and `E'`, Kuhlmann's theorem behind Theorem 11.51.5 and the rational ranks are not in Lean. So Lemma 11.53.1, parts 1, 2 and 4, is not in Lean, and part 3 is in Lean only as the computation of the tie line from `τ = c₁ γ₁ + c₂ γ₂ + c₃ γ₃`.
* The good rings `Singularity.IsGoodRing` of Proposition 11.53.2 are not constructed, because Lemma 3.50.3 and the field degrees `[E' : L] = p`, `[E' : L''] = p ^ 2` and `[E' : L_W] = p` are not in Lean. Only the charts, the relations and the factorizations of its proof are in Lean.
* Proposition 11.53.3, part 4, needs Theorem 11.48.3 and Theorem 11.44.4 on good rings, and a basis of the Kähler differentials of `E'`. It is not in Lean. Parts 1 to 3 are in Lean as identities between derivations and minors.
* Lemma 11.53.4 uses the quadratic sequence of a surface (Theorem 11.11.9, Lemma 11.11.5), and it is not in Lean. The preparations, the sets `N⁺` and `T`, the chart `R'` of Theorem 11.53.5, part 2, and Theorem 11.35.3 are not in Lean. So Theorem 11.53.5 and Corollary 11.53.6 are not in Lean as whole statements. Only the steps above are.
* Remark 11.53.9 restates other results, and Problem 11.53.10 is open.

## References

* The handbook, Volume 9, Section 11.53 (Lemma 11.53.1, Propositions 11.53.2 and 11.53.3, Theorem 11.53.5, Examples 11.53.7 and 11.53.8, Exercises 1 to 5).
-/

open Polynomial Matrix

namespace Singularity

namespace T7GoodRings

open T7MonomialVariables

/-! ### The setting: relations in characteristic `p` -/

section Relations

variable {K : Type*} [Field K] {p : ℕ} [hp : Fact p.Prime] [CharP K p]

/-- **Exercise 1 of Section 11.53, the identity** (Volume 9 of the handbook). In characteristic `p`, `(U V ^ p - x₁) ^ p + (U V ^ p - x₁) - U ^ p V - U V ^ p = U ^ p (V ^ (p ^ 2) - V) - (x₁ ^ p + x₁)`. With `U ^ p = a` and `a (V ^ (p ^ 2) - V) = x₁ ^ p + x₁` this gives `W ^ p + W = c`, which is `T7LineField.hermitian_eq` with `s = x₁`. -/
theorem exercise1_identity (U V x₁ : K) :
    (U * V ^ p - x₁) ^ p + (U * V ^ p - x₁) - U ^ p * V - U * V ^ p =
      U ^ p * (V ^ (p ^ 2) - V) - (x₁ ^ p + x₁) := by
  rw [sub_pow_char, mul_pow, ← pow_mul, ← sq]
  ring

omit hp [CharP K p] in
/-- **The setting of Section 11.53, the element `s'`** (Volume 9 of the handbook). Let `U ≠ 0`, `U ^ p = a`, `a (V ^ (p ^ 2) - V) = x₁ ^ p + x₁` and `s' = x₁ U ^ (-p)`, that is, `s' U ^ p = x₁`. Then `V ^ (p ^ 2) - V = s' ^ p U ^ (p ^ 2 - p) + s'`. -/
theorem value_relation_s' {a U V x₁ s' : K} (hU0 : U ≠ 0) (hU : U ^ p = a)
    (ha : a * (V ^ (p ^ 2) - V) = x₁ ^ p + x₁) (hs : s' * U ^ p = x₁) :
    V ^ (p ^ 2) - V = s' ^ p * U ^ (p ^ 2 - p) + s' := by
  have hle : p ≤ p ^ 2 := Nat.le_self_pow two_ne_zero p
  have hpow : U ^ p * U ^ (p ^ 2 - p) = U ^ (p ^ 2) := by
    rw [← pow_add]
    congr 1
    omega
  apply mul_left_cancel₀ (pow_ne_zero p hU0)
  rw [hU, ha, ← hU, ← hs, mul_pow, ← pow_mul, ← sq]
  linear_combination (-s' ^ p) * hpow

/-- **Exercise 3 of Section 11.53, the last claim** (Volume 9 of the handbook). If `V ^ (p ^ 2) - V = s' ^ p U ^ (p ^ 2 - p) + s'`, then `V + s' = (V ^ p - s' U ^ (p - 1)) ^ p`. So `V + x₁ U ^ (-p)` lies in `E' ^ p`. -/
theorem exercise3_mem_pow {U V s' : K} (hrel : V ^ (p ^ 2) - V = s' ^ p * U ^ (p ^ 2 - p) + s') :
    V + s' = (V ^ p - s' * U ^ (p - 1)) ^ p := by
  have he : (p - 1) * p = p ^ 2 - p := by rw [Nat.sub_mul, one_mul, sq]
  rw [sub_pow_char, mul_pow, ← pow_mul, ← pow_mul, ← sq, he]
  linear_combination -hrel

omit hp [CharP K p] in
/-- **Exercise 3 of Section 11.53, the element `b`** (Volume 9 of the handbook). If `W ^ p + W = c`, then `b = x₂ - W ^ p` satisfies `b = x₂ + W - c`. -/
theorem exercise3_b {W c x₂ : K} (hc : W ^ p + W = c) : x₂ - W ^ p = x₂ + W - c := by
  linear_combination -hc

end Relations

/-! ### The values -/

section Values

/-- **The setting of Section 11.53, the three cases** (Volume 9 of the handbook). Let `p > 0` and `p δ = γ₁ - τ`, where `δ = ν(U)`, `γ₁ = ν(x₁)` and `τ = ν(t)`. Then case A (`τ < γ₁`) means `δ > 0`, case B (`τ > γ₁`) means `δ < 0`, and case C (`τ = γ₁`) means `δ = 0`. Also `ν(s') = γ₁ - p δ = τ`. -/
theorem delta_cases {p δ γ₁ τ : ℝ} (hp : 0 < p) (hδ : p * δ = γ₁ - τ) :
    (τ < γ₁ ↔ 0 < δ) ∧ (γ₁ < τ ↔ δ < 0) ∧ (τ = γ₁ ↔ δ = 0) ∧ γ₁ - p * δ = τ := by
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩,
    by linarith⟩
  · by_contra h'
    nlinarith
  · nlinarith
  · by_contra h'
    nlinarith
  · nlinarith
  · subst h
    rcases mul_eq_zero.1 (hδ.trans (sub_self _)) with h | h
    · exact absurd h hp.ne'
    · exact h
  · subst h
    linarith [hδ.symm.trans (mul_zero p)]

/-- **The setting of Section 11.53, case B** (Volume 9 of the handbook). Let `p > 1`, `γ₁ > 0`, `p δ = γ₁ - τ` and `γ₁ < τ`. With `y = U⁻¹`, `z = U ^ p V` and `χ = V / U`, the values are `ν(y) = -δ > 0`, `ν(z) = p δ + τ = γ₁` and `ν(χ) = τ - δ > 0`. In the proof of Proposition 11.53.2, `ν(U V ^ p) - ν(U ^ p V) = (δ + p τ) - (p δ + τ) = (p - 1)(τ - δ) > 0`, so `ν(c) = γ₁`. -/
theorem caseB_values {p δ γ₁ τ : ℝ} (hp : 1 < p) (hγ : 0 < γ₁) (hδ : p * δ = γ₁ - τ)
    (hB : γ₁ < τ) :
    0 < -δ ∧ p * δ + τ = γ₁ ∧ 0 < τ - δ ∧
      (δ + p * τ) - (p * δ + τ) = (p - 1) * (τ - δ) ∧ 0 < (p - 1) * (τ - δ) := by
  have hδ0 : δ < 0 := ((delta_cases (by linarith) hδ).2.1).1 hB
  refine ⟨by linarith, by linarith, by linarith, by ring, ?_⟩
  exact mul_pos (by linarith) (by linarith [hγ])

/-- **Exercise 2 of Section 11.53, case B** (Volume 9 of the handbook). Let `p > 1` and `w = ν(W) > 0`. The values of `W ^ p` and `W` are `p w ≠ w`, so `ν(W ^ p + W) = min (p w) w`. Since `W ^ p + W = c` and `ν(c) = γ₁` (`caseB_values`), this minimum is `γ₁`. Then `ν(W) = γ₁`. -/
theorem caseB_value_W {p w γ₁ : ℝ} (hp : 1 < p) (hw : 0 < w) (h : min (p * w) w = γ₁) :
    w = γ₁ := by
  rwa [min_eq_right (by nlinarith)] at h

/-- **Exercise 2 of Section 11.53, case A** (Volume 9 of the handbook). Let `γ₁, γ₂, γ₃` be linearly independent over `ℚ`, and let `γ₁ = p δ + τ`. Then `δ` and `τ` do not both lie in `ℚ γ₂ + ℚ γ₃`. So the values `(τ, γ₂, γ₃)` or the values `(δ, γ₂, γ₃)` are linearly independent, and `S_A` has good parameters for each `τ`. -/
theorem exercise2_caseA {γ₁ γ₂ γ₃ δ τ : ℝ} (p : ℕ) (hγ : LinearIndependent ℚ ![γ₁, γ₂, γ₃])
    (h1 : γ₁ = p * δ + τ) :
    LinearIndependent ℚ ![τ, γ₂, γ₃] ∨ LinearIndependent ℚ ![δ, γ₂, γ₃] := by
  have e : ∀ x : ℝ, ![x, γ₂, γ₃] = Fin.cons x ![γ₂, γ₃] := fun x => rfl
  rw [e, linearIndependent_finCons] at hγ
  rw [e, e, linearIndependent_finCons, linearIndependent_finCons]
  by_contra hne
  obtain ⟨h1', h2'⟩ := not_or.1 hne
  have hτ : τ ∈ Submodule.span ℚ (Set.range ![γ₂, γ₃]) := by
    by_contra h
    exact h1' ⟨hγ.1, h⟩
  have hδ : δ ∈ Submodule.span ℚ (Set.range ![γ₂, γ₃]) := by
    by_contra h
    exact h2' ⟨hγ.1, h⟩
  refine hγ.2 ?_
  have : γ₁ = (p : ℚ) • δ + τ := by rw [h1, Rat.smul_def, Rat.cast_natCast]
  rw [this]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ hδ) hτ

end Values

/-! ### Lemma 11.53.1, part 3: the tie line -/

section TieLine

variable {γ₁ γ₂ γ₃ τ : ℝ} {c₁ c₂ c₃ : ℚ}

/-- The coefficients of a vanishing combination of three values that are linearly independent over `ℚ` are `0`. -/
theorem eq_zero_of_comb (hγ : LinearIndependent ℚ ![γ₁, γ₂, γ₃]) {a b c : ℚ}
    (h : (a : ℝ) * γ₁ + b * γ₂ + c * γ₃ = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  have h' := Fintype.linearIndependent_iff.1 hγ ![a, b, c] (by
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Rat.smul_def]
    exact h)
  exact ⟨h' 0, h' 1, h' 2⟩

/-- **Lemma 11.53.1, part 3, the tie line** (Volume 9 of the handbook). Let `γ₁, γ₂, γ₃` be linearly independent over `ℚ`, and let `τ = c₁ γ₁ + c₂ γ₂ + c₃ γ₃`. Then `n₂ γ₂ + n₃ γ₃` lies in `ℚ γ₁ + ℚ τ` if and only if `(n₂, n₃) = β (c₂, c₃)` for some `β ∈ ℚ`. If `τ ∉ ℚ γ₁`, then `ℚ γ₁ + ℚ τ = Q₁ = ℚ Γ_(F'₁)`, so the tie line `ℓ` is `ℚ (c₂, c₃)`. -/
theorem tie_line_iff (hγ : LinearIndependent ℚ ![γ₁, γ₂, γ₃])
    (hτ : τ = c₁ * γ₁ + c₂ * γ₂ + c₃ * γ₃) (n₂ n₃ : ℚ) :
    (∃ α β : ℚ, (n₂ : ℝ) * γ₂ + n₃ * γ₃ = α * γ₁ + β * τ) ↔
      ∃ β : ℚ, n₂ = β * c₂ ∧ n₃ = β * c₃ := by
  constructor
  · rintro ⟨α, β, h⟩
    obtain ⟨-, h2, h3⟩ := eq_zero_of_comb hγ (a := -(α + β * c₁)) (b := n₂ - β * c₂)
      (c := n₃ - β * c₃) (by rw [hτ] at h; push_cast; linear_combination h)
    exact ⟨β, by linarith, by linarith⟩
  · rintro ⟨β, h2, h3⟩
    refine ⟨-(β * c₁), β, ?_⟩
    rw [hτ, h2, h3]
    push_cast
    ring

/-- **Lemma 11.53.1, part 3, the vector `(c₂, c₃)`** (Volume 9 of the handbook). If `τ = c₁ γ₁ + c₂ γ₂ + c₃ γ₃` is not in `ℚ γ₁`, then `(c₂, c₃) ≠ 0`. -/
theorem tie_coeffs_ne_zero (hτ : τ = c₁ * γ₁ + c₂ * γ₂ + c₃ * γ₃)
    (hτ1 : ∀ q : ℚ, τ ≠ q * γ₁) : (c₂, c₃) ≠ (0, 0) := by
  intro h
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact hτ1 c₁ (by rw [hτ]; push_cast; ring)

/-- **Exercise 4 of Section 11.53** (Volume 9 of the handbook). Let `(c₂, c₃) ≠ 0` and `m ≠ 0`. Then `m (1, -1)` lies on the line `ℚ (c₂, c₃)` if and only if `c₂ + c₃ = 0`. -/
theorem exercise4_iff (hc : (c₂, c₃) ≠ (0, 0)) {m : ℚ} (hm : m ≠ 0) :
    (∃ β : ℚ, m = β * c₂ ∧ -m = β * c₃) ↔ c₂ + c₃ = 0 := by
  constructor
  · rintro ⟨β, h2, h3⟩
    have hβ : β ≠ 0 := by
      rintro rfl
      exact hm (by rw [h2, zero_mul])
    have : β * (c₂ + c₃) = 0 := by linear_combination -h2 - h3
    exact (mul_eq_zero.1 this).resolve_left hβ
  · intro h
    have h3 : c₃ = -c₂ := by linarith
    have h2 : c₂ ≠ 0 := by
      rintro rfl
      exact hc (by rw [h3, neg_zero])
    refine ⟨m / c₂, by field_simp, ?_⟩
    rw [h3]
    field_simp

/-- **Exercise 4 of Section 11.53 and Example 11.53.7, part 2** (Volume 9 of the handbook). Let `γ₁, γ₂, γ₃` be linearly independent over `ℚ`, and let `τ = c₁ γ₁ + c₂ γ₂ + c₃ γ₃ ∉ ℚ γ₁`. The difference `p (1, -1)` of the support `{(p, 0), (0, p)}` of `b₁` lies on the tie line, that is, `p γ₂ - p γ₃ ∈ ℚ γ₁ + ℚ τ`, if and only if `c₂ + c₃ = 0`. -/
theorem exercise4_support (hγ : LinearIndependent ℚ ![γ₁, γ₂, γ₃])
    (hτ : τ = c₁ * γ₁ + c₂ * γ₂ + c₃ * γ₃) (hτ1 : ∀ q : ℚ, τ ≠ q * γ₁) {p : ℕ} (hp : p ≠ 0) :
    (∃ α β : ℚ, (p : ℝ) * γ₂ - p * γ₃ = α * γ₁ + β * τ) ↔ c₂ + c₃ = 0 := by
  rw [← exercise4_iff (tie_coeffs_ne_zero hτ hτ1) (m := p) (by exact_mod_cast hp),
    ← tie_line_iff hγ hτ]
  push_cast
  simp only [neg_mul, ← sub_eq_add_neg]

end TieLine

/-! ### Proposition 11.53.2: the unimodular charts -/

section Charts

variable (p : ℕ)

/-- The exponents of `y = U⁻¹` and `z = U ^ p V` in `(U, V)`, for the ring `S_B` of Proposition 11.53.2, part 2. -/
def caseBMatrix : Matrix (Fin 2) (Fin 2) ℤ := !![-1, 0; (p : ℤ), 1]

/-- The exponents of `y = U⁻¹` and `χ = V / U` in `(U, V)`, for the ring `S^W_B` of Proposition 11.53.2, part 2. -/
def chiMatrix : Matrix (Fin 2) (Fin 2) ℤ := !![-1, 0; -1, 1]

/-- The exponents of `s' = x₁ U ^ (-p)` and `U` in `(x₁, U)`, for the rings `S''_A` and `S''_C` of Proposition 11.53.2. -/
def sMatrix : Matrix (Fin 2) (Fin 2) ℤ := !![1, -(p : ℤ); 0, 1]

/-- The exponents of `x₁ = s' U ^ p` and `U` in `(s', U)`. -/
def sMatrixInv : Matrix (Fin 2) (Fin 2) ℤ := !![1, (p : ℤ); 0, 1]

/-- **Proposition 11.53.2, part 2, the chart of `S_B`** (Volume 9 of the handbook). The matrix of `(y, z)` is its own inverse: `U = y⁻¹` and `V = z y ^ p`. -/
theorem caseBMatrix_mul_self : caseBMatrix p * caseBMatrix p = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [caseBMatrix, Matrix.mul_apply, Fin.sum_univ_two]

/-- **Proposition 11.53.2, part 2, the chart of `S^W_B`** (Volume 9 of the handbook). The matrix of `(y, χ)` is its own inverse: `U = y⁻¹` and `V = χ y⁻¹`. -/
theorem chiMatrix_mul_self : chiMatrix * chiMatrix = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [chiMatrix, Matrix.mul_apply, Fin.sum_univ_two]

/-- **Proposition 11.53.2, the chart of `S''_A`** (Volume 9 of the handbook). The matrix of `(x₁, U)` in `(s', U)` is the inverse of the matrix of `(s', U)` in `(x₁, U)`. -/
theorem sMatrixInv_mul : sMatrixInv p * sMatrix p = 1 ∧ sMatrix p * sMatrixInv p = 1 := by
  constructor <;>
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [sMatrix, sMatrixInv, Matrix.mul_apply, Fin.sum_univ_two]

/-- **Proposition 11.53.2, the determinants** (Volume 9 of the handbook). The three charts are unimodular: the determinants are `-1`, `-1` and `1`. -/
theorem det_charts :
    (caseBMatrix p).det = -1 ∧ chiMatrix.det = -1 ∧ (sMatrix p).det = 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [caseBMatrix, chiMatrix, sMatrix, Matrix.det_fin_two]

/-- The determinants of the three charts are units. -/
theorem isUnit_det_charts :
    IsUnit (caseBMatrix p).det ∧ IsUnit chiMatrix.det ∧ IsUnit (sMatrix p).det := by
  obtain ⟨h1, h2, h3⟩ := det_charts p
  rw [h1, h2, h3]
  exact ⟨isUnit_one.neg, isUnit_one.neg, isUnit_one⟩

variable {p} {G : Type*} [CommGroup G]

/-- **Proposition 11.53.2, part 2, the parameters of `S_B`** (Volume 9 of the handbook). The rows of `caseBMatrix` give `y = U⁻¹` and `z = U ^ p V`. -/
theorem toricMonomial_caseB (U V : G) :
    toricMonomial ![U, V] (caseBMatrix p 0) = U⁻¹ ∧
      toricMonomial ![U, V] (caseBMatrix p 1) = U ^ p * V := by
  simp [toricMonomial, caseBMatrix, Fin.prod_univ_two]

/-- **Proposition 11.53.2, part 2, the parameters of `S^W_B`** (Volume 9 of the handbook). The rows of `chiMatrix` give `y = U⁻¹` and `χ = V U⁻¹`. -/
theorem toricMonomial_chi (U V : G) :
    toricMonomial ![U, V] (chiMatrix 0) = U⁻¹ ∧
      toricMonomial ![U, V] (chiMatrix 1) = U⁻¹ * V := by
  simp [toricMonomial, chiMatrix, Fin.prod_univ_two]

/-- **Proposition 11.53.2, the parameters of `S''_A`** (Volume 9 of the handbook). The rows of `sMatrix` give `s' = x₁ U ^ (-p)` and `U`. -/
theorem toricMonomial_s (x₁ U : G) :
    toricMonomial ![x₁, U] (sMatrix p 0) = x₁ * (U ^ p)⁻¹ ∧
      toricMonomial ![x₁, U] (sMatrix p 1) = U := by
  simp [toricMonomial, sMatrix, Fin.prod_univ_two]

variable {R K M : Type*} [CommRing R] [Field K] [Algebra R K] [AddCommGroup M] [Module K M]
  [Module R M] (D : Derivation R K M)

/-- **Proposition 11.53.2, part 2, the log forms on `S_B`** (Volume 9 of the handbook). By `T7MonomialVariables.logForm_eq_sum_chart` for the chart `caseBMatrix`, `dU / U = -dy / y` and `dV / V = p dy / y + dz / z`. -/
theorem logForm_caseB (U V : Kˣ) :
    logForm D (U : K) = -logForm D ((U⁻¹ : Kˣ) : K) ∧
      logForm D (V : K) = (p : ℤ) • logForm D ((U⁻¹ : Kˣ) : K) +
        logForm D ((U ^ p * V : Kˣ) : K) := by
  have h0 := logForm_eq_sum_chart D ![U, V] (caseBMatrix_mul_self p) 0
  have h1 := logForm_eq_sum_chart D ![U, V] (caseBMatrix_mul_self p) 1
  obtain ⟨e0, e1⟩ := toricMonomial_caseB (p := p) U V
  simp only [Fin.sum_univ_two, e0, e1] at h0 h1
  refine ⟨?_, ?_⟩
  · simpa [caseBMatrix] using h0
  · simpa [caseBMatrix] using h1

/-- **Proposition 11.53.2, part 2, the log forms on `S^W_B`** (Volume 9 of the handbook). By `T7MonomialVariables.logForm_eq_sum_chart` for the chart `chiMatrix`, `dU / U = -dy / y` and `dV / V = -dy / y + dχ / χ`. -/
theorem logForm_chi (U V : Kˣ) :
    logForm D (U : K) = -logForm D ((U⁻¹ : Kˣ) : K) ∧
      logForm D (V : K) = -logForm D ((U⁻¹ : Kˣ) : K) + logForm D ((U⁻¹ * V : Kˣ) : K) := by
  have h0 := logForm_eq_sum_chart D ![U, V] chiMatrix_mul_self 0
  have h1 := logForm_eq_sum_chart D ![U, V] chiMatrix_mul_self 1
  obtain ⟨e0, e1⟩ := toricMonomial_chi U V
  simp only [Fin.sum_univ_two, e0, e1] at h0 h1
  refine ⟨?_, ?_⟩
  · simpa [chiMatrix] using h0
  · simpa [chiMatrix] using h1

/-- **Proposition 11.53.2, the log forms on `S''_A`** (Volume 9 of the handbook). By `T7MonomialVariables.logForm_eq_sum_chart` for the chart `sMatrix` and its inverse, `dx₁ / x₁ = ds' / s' + p dU / U`. -/
theorem logForm_s (x₁ U : Kˣ) :
    logForm D (x₁ : K) = logForm D ((x₁ * (U ^ p)⁻¹ : Kˣ) : K) + (p : ℤ) • logForm D (U : K) := by
  have h0 := logForm_eq_sum_chart D ![x₁, U] (sMatrixInv_mul p).1 0
  obtain ⟨e0, e1⟩ := toricMonomial_s (p := p) x₁ U
  simp only [Fin.sum_univ_two, e0, e1] at h0
  simpa [sMatrixInv] using h0

omit [Field K] [Algebra R K] [Module K M] [Module R M] in
/-- **Proposition 11.53.2, part 2, the log Jacobian ideal on `S_B`** (Volume 9 of the handbook). If a form is `φ_U dU / U + φ_V dV / V`, then in the chart `(y, z)` it is `(-φ_U + p φ_V) dy / y + φ_V dz / z`. The transposed matrix of `caseBMatrix` is unimodular, so by `T7LeadingLine.span_range_mulVec_eq` the two vectors generate the same ideal. -/
theorem span_caseB {A : Type*} [CommRing A] (φU φV : A) :
    Ideal.span (Set.range ![-φU + p * φV, φV]) = Ideal.span (Set.range ![φU, φV]) := by
  have h := T7LeadingLine.span_range_mulVec_eq (caseBMatrix p)ᵀ
    (by rw [det_transpose]; exact (isUnit_det_charts p).1) (fun _ => (1 : A))
    (fun _ => isUnit_one) ![φU, φV]
  simp only [mul_one] at h
  rw [← h]
  congr 2
  ext i
  fin_cases i <;> simp [caseBMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

omit [Field K] [Algebra R K] [Module K M] [Module R M] in
/-- **Proposition 11.53.2, part 2, the log Jacobian ideal on `S^W_B`** (Volume 9 of the handbook). In the chart `(y, χ)` the form `φ_U dU / U + φ_V dV / V` is `(-φ_U - φ_V) dy / y + φ_V dχ / χ`, and the two vectors generate the same ideal. -/
theorem span_chi {A : Type*} [CommRing A] (φU φV : A) :
    Ideal.span (Set.range ![-φU - φV, φV]) = Ideal.span (Set.range ![φU, φV]) := by
  have h := T7LeadingLine.span_range_mulVec_eq chiMatrixᵀ
    (by rw [det_transpose]; exact (isUnit_det_charts 0).2.1) (fun _ => (1 : A))
    (fun _ => isUnit_one) ![φU, φV]
  simp only [mul_one] at h
  rw [← h]
  congr 2
  ext i
  fin_cases i <;> simp [chiMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two, sub_eq_add_neg]

omit [Field K] [Algebra R K] [Module K M] [Module R M] in
/-- **Proposition 11.53.2, the log Jacobian ideal on `S''_A`** (Volume 9 of the handbook). In the chart `(s', U)` the form `φ_1 dx₁ / x₁ + φ_U dU / U` is `φ_1 ds' / s' + (p φ_1 + φ_U) dU / U`, and the two vectors generate the same ideal. -/
theorem span_s {A : Type*} [CommRing A] (φ₁ φU : A) :
    Ideal.span (Set.range ![φ₁, p * φ₁ + φU]) = Ideal.span (Set.range ![φ₁, φU]) := by
  have hdet : IsUnit (sMatrixInv p)ᵀ.det := by
    rw [det_transpose]
    simp [sMatrixInv, Matrix.det_fin_two]
  have h := T7LeadingLine.span_range_mulVec_eq (sMatrixInv p)ᵀ hdet (fun _ => (1 : A))
    (fun _ => isUnit_one) ![φ₁, φU]
  simp only [mul_one] at h
  rw [← h]
  congr 2
  ext i
  fin_cases i <;> simp [sMatrixInv, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

end Charts

/-! ### Proposition 11.53.2: the relations of the proof -/

section ChartRelations

variable {K : Type*} [Field K] {p : ℕ} [hp : Fact p.Prime] [CharP K p]

omit [CharP K p] in
/-- **Proposition 11.53.2, the relations `h = X ε - h₀`** (Volume 9 of the handbook). `X ^ p + X = X (1 + X ^ (p - 1))` and `X ^ (p ^ 2) - X = X (X ^ (p ^ 2 - 1) - 1)`. The factors `ε = 1 + X ^ (p - 1)` and `ε = X ^ (p ^ 2 - 1) - 1` have the constant terms `1` and `-1`, so they are units near `X = 0`. -/
theorem relation_factor {A : Type*} [CommRing A] (x : A) :
    x ^ p + x = x * (1 + x ^ (p - 1)) ∧ x ^ (p ^ 2) - x = x * (x ^ (p ^ 2 - 1) - 1) := by
  have h1 : 1 ≤ p := hp.out.one_lt.le
  have h2 : 1 ≤ p ^ 2 := Nat.one_le_pow _ _ hp.out.pos
  constructor
  · rw [mul_add, mul_one, ← pow_succ', Nat.sub_add_cancel h1, add_comm]
  · rw [mul_sub, mul_one, ← pow_succ', Nat.sub_add_cancel h2]

/-- **Proposition 11.53.2, part 4, the Galois group of `E' / L''`** (Volume 9 of the handbook). In characteristic `p`, `W` is a root of `X ^ (p ^ 2) - X - (V ^ (p ^ 2) - V)` if and only if `γ = W - V` satisfies `γ ^ (p ^ 2) = γ`, that is, `γ ∈ 𝔽_(p ^ 2)`. So the roots are the `V + γ`, and the group is `{V ↦ V + γ}`. -/
theorem galois_shift_iff (V W : K) :
    W ^ (p ^ 2) - W = V ^ (p ^ 2) - V ↔ (W - V) ^ (p ^ 2) = W - V := by
  rw [sub_pow_char_pow]
  constructor <;> intro h <;> linear_combination h

/-- **Proposition 11.53.2, the degree argument** (Volume 9 of the handbook). For `p ≥ 2`, `p` does not divide `p + 1`. This rules out `p deg W = p + 1` for `W ∈ k[U, V]` and `α ^ p = U ^ (-p-1)` for `α ∈ k[U^(±1)]`. -/
theorem not_dvd_succ {q : ℕ} (hq : 2 ≤ q) : ¬ q ∣ q + 1 := by
  intro h
  have := (Nat.dvd_add_right (dvd_refl q)).1 h
  have := Nat.le_of_dvd one_pos this
  omega

omit hp [CharP K p] in
/-- **Proposition 11.53.2, the proof, case B** (Volume 9 of the handbook). If `U y = 1` and `V = z y ^ p`, then `U ^ p V = z` and `U V ^ p = z ^ p y ^ (p ^ 2 - 1)`. So `c = z + z ^ p y ^ (p ^ 2 - 1)`, as in `T7LineField.hermitian_c_eq`. -/
theorem caseB_monomials {U V y z : K} (hy : U * y = 1) (hV : V = z * y ^ p) (hp1 : 1 ≤ p) :
    U ^ p * V = z ∧ U * V ^ p = z ^ p * y ^ (p ^ 2 - 1) := by
  have hUy : (U * y) ^ p = 1 := by rw [hy, one_pow]
  have h2 : 1 ≤ p ^ 2 := Nat.one_le_pow _ _ hp1
  constructor
  · rw [hV, ← mul_assoc, mul_comm (U ^ p) z, mul_assoc, ← mul_pow, hUy, mul_one]
  · have e : y ^ (p ^ 2) = y * y ^ (p ^ 2 - 1) := by rw [← pow_succ', Nat.sub_add_cancel h2]
    rw [hV, mul_pow, ← pow_mul, ← sq, e]
    linear_combination (z ^ p * y ^ (p ^ 2 - 1)) * hy

end ChartRelations

/-! ### Proposition 11.53.3: no pair for `b₁` on the explicit rings -/

section NoPair

variable {K : Type*} [Field K] {p : ℕ} [hp : Fact p.Prime] [CharP K p]

omit [CharP K p] in
/-- **Proposition 11.53.3, parts 1 to 3, the coefficient** (Volume 9 of the handbook). If `U, x₂, x₃` are algebraically independent over `k`, then `x₃ ^ p + x₂ ^ p U ^ (p + 1) ≠ 0`. -/
theorem b1_coeff_ne_zero {k : Type*} [Field k] [Algebra k K] {U x₂ x₃ : K}
    (hind : AlgebraicIndependent k ![U, x₂, x₃]) : x₃ ^ p + x₂ ^ p * U ^ (p + 1) ≠ 0 := by
  intro h
  have hP : MvPolynomial.aeval ![U, x₂, x₃]
      (MvPolynomial.X 2 ^ p + MvPolynomial.X 1 ^ p * MvPolynomial.X 0 ^ (p + 1) :
        MvPolynomial (Fin 3) k) = MvPolynomial.aeval ![U, x₂, x₃] (0 : MvPolynomial (Fin 3) k) := by
    simpa using h
  have h0 := congrArg (MvPolynomial.eval ![(0 : k), 0, 1]) (hind hP)
  simp [hp.out.ne_zero] at h0

omit hp [CharP K p] in
/-- **Proposition 11.53.3, parts 2 and 3, the coefficient** (Volume 9 of the handbook). If `U y = 1` and `x₃ ^ p + x₂ ^ p U ^ (p + 1) ≠ 0`, then `x₂ ^ p U + x₃ ^ p U ^ (-p) ≠ 0`, written `x₂ ^ p U + x₃ ^ p y ^ p ≠ 0`. -/
theorem b1_coeff_ne_zero' {U y x₂ x₃ : K} (hy : U * y = 1)
    (h : x₃ ^ p + x₂ ^ p * U ^ (p + 1) ≠ 0) : x₂ ^ p * U + x₃ ^ p * y ^ p ≠ 0 := by
  intro h0
  apply h
  have hUy : (U * y) ^ p = 1 := by rw [hy, one_pow]
  linear_combination U ^ p * h0 - x₃ ^ p * hUy

variable {R : Type*} [CommRing R] [Algebra R K]

omit hp in
/-- **Proposition 11.53.3, part 1** (Volume 9 of the handbook). On `L = k(U, V, x₂, x₃)` put `θ = W`, `g₁ = x₂ ^ p U` and `g₀ = x₃ ^ p V`. Since `dW = V ^ p dU + U ^ p dV` (`T7LineField.derivation_W`), `dg₁ ∧ (dg₀ + g₁ dW) = x₂ ^ p (x₃ ^ p + x₂ ^ p U ^ (p + 1)) dU ∧ dV`. The product is written with `2 × 2` minors of two derivations `D₁, D₂`. -/
theorem prop3_part1 (D₁ D₂ : Derivation R K K) {U V W x₂ x₃ : K}
    (hc : W ^ p + W = U ^ p * V + U * V ^ p) :
    D₁ (x₂ ^ p * U) * (D₂ (x₃ ^ p * V) + x₂ ^ p * U * D₂ W) -
        D₂ (x₂ ^ p * U) * (D₁ (x₃ ^ p * V) + x₂ ^ p * U * D₁ W) =
      x₂ ^ p * (x₃ ^ p + x₂ ^ p * U ^ (p + 1)) * (D₁ U * D₂ V - D₂ U * D₁ V) := by
  rw [T7LineField.derivation_W D₁ hc, T7LineField.derivation_W D₂ hc]
  simp only [Derivation.leibniz, T7RationalFields.derivation_pow_eq_zero, smul_eq_mul]
  ring

omit hp in
/-- **Proposition 11.53.3, part 2, the forms** (Volume 9 of the handbook). On `L'' = k(U, x₁, x₂, x₃)` put `θ = V`, so `g₀ = -x₂ ^ p U x₁`, `g₁ = x₃ ^ p` and `g_p = x₂ ^ p U ^ 2`. With `dV = -y ^ p dx₁` (`T7LineField.derivation_V`, `y = U⁻¹`), `ω₀ = dg₀ + g₁ dV = -x₂ ^ p x₁ dU - (x₂ ^ p U + x₃ ^ p y ^ p) dx₁`, `dg₁ = 0`, `p g_p dV = 0` and `ω_p = dg_p = 2 x₂ ^ p U dU`. -/
theorem prop3_part2 {M : Type*} [AddCommGroup M] [Module K M] [Module R M]
    (D : Derivation R K M) {U V x₁ y x₂ x₃ : K} (hV : V ^ (p ^ 2) - V = (x₁ ^ p + x₁) * y ^ p) :
    D (-(x₂ ^ p * U * x₁)) + x₃ ^ p • D V =
        -((x₂ ^ p * x₁) • D U) - (x₂ ^ p * U + x₃ ^ p * y ^ p) • D x₁ ∧
      D (x₃ ^ p) = 0 ∧ (p : K) • ((x₂ ^ p * U ^ 2) • D V) = 0 ∧
      D (x₂ ^ p * U ^ 2) = (2 * x₂ ^ p * U) • D U := by
  have hV' := T7LineField.derivation_V D hV
  refine ⟨?_, T7RationalFields.derivation_pow_eq_zero D x₃, by
    rw [CharP.cast_eq_zero, zero_smul], ?_⟩
  · rw [hV', map_neg]
    simp only [Derivation.leibniz, T7RationalFields.derivation_pow_eq_zero, smul_zero, add_zero]
    module
  · rw [Derivation.leibniz, T7RationalFields.derivation_pow_eq_zero D x₂, smul_zero, add_zero,
      Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul K]
    module

omit hp in
/-- **Proposition 11.53.3, part 2, the minor** (Volume 9 of the handbook). In the notation of `prop3_part2`, `ω_p ∧ ω₀ = -2 x₂ ^ p U (x₂ ^ p U + x₃ ^ p y ^ p) dU ∧ dx₁`. So for `p ≥ 3`, `x₂ U ≠ 0` and `x₂ ^ p U + x₃ ^ p y ^ p ≠ 0` (`b1_coeff_ne_zero'`) the forms `ω₀` and `ω_p` span a space of dimension `2`. The product is written with `2 × 2` minors of two derivations `D₁, D₂`. -/
theorem prop3_part2_minor (D₁ D₂ : Derivation R K K) {U V x₁ y x₂ x₃ : K}
    (hV : V ^ (p ^ 2) - V = (x₁ ^ p + x₁) * y ^ p) :
    D₁ (x₂ ^ p * U ^ 2) * (D₂ (-(x₂ ^ p * U * x₁)) + x₃ ^ p * D₂ V) -
        D₂ (x₂ ^ p * U ^ 2) * (D₁ (-(x₂ ^ p * U * x₁)) + x₃ ^ p * D₁ V) =
      -(2 * x₂ ^ p * U * (x₂ ^ p * U + x₃ ^ p * y ^ p)) * (D₁ U * D₂ x₁ - D₂ U * D₁ x₁) := by
  obtain ⟨h1, -, -, h4⟩ := prop3_part2 D₁ hV (x₂ := x₂) (x₃ := x₃)
  obtain ⟨h1', -, -, h4'⟩ := prop3_part2 D₂ hV (x₂ := x₂) (x₃ := x₃)
  simp only [smul_eq_mul] at h1 h4 h1' h4'
  rw [h1, h4, h1', h4']
  ring

omit hp in
/-- **Proposition 11.53.3, part 3** (Volume 9 of the handbook). On `L_W = k(U, W, x₂, x₃)` put `θ = χ`, `g₁ = x₃ ^ p U` and `g₀ = x₂ ^ p U W`, with `y = U⁻¹`. If `χ ^ p + χ = y ^ (p + 1) (W ^ p + W)`, then `T7LineField.smul_derivation_chi` gives `dg₁ ∧ (dg₀ + g₁ dχ) = x₃ ^ p (x₂ ^ p U + x₃ ^ p y ^ p) dU ∧ dW`. The product is written with `2 × 2` minors of two derivations `D₁, D₂`. -/
theorem prop3_part3 (D₁ D₂ : Derivation R K K) {U W χ y x₂ x₃ : K} (hy : U * y = 1)
    (hχ : χ ^ p + χ = y ^ (p + 1) * (W ^ p + W)) :
    D₁ (x₃ ^ p * U) * (D₂ (x₂ ^ p * U * W) + x₃ ^ p * U * D₂ χ) -
        D₂ (x₃ ^ p * U) * (D₁ (x₂ ^ p * U * W) + x₃ ^ p * U * D₁ χ) =
      x₃ ^ p * (x₂ ^ p * U + x₃ ^ p * y ^ p) * (D₁ U * D₂ W - D₂ U * D₁ W) := by
  have h1 := T7LineField.smul_derivation_chi D₁ hy hχ
  have h2 := T7LineField.smul_derivation_chi D₂ hy hχ
  simp only [smul_eq_mul] at h1 h2
  have e1 : x₃ ^ p * U * D₁ χ = x₃ ^ p * (U * D₁ χ) := by ring
  have e2 : x₃ ^ p * U * D₂ χ = x₃ ^ p * (U * D₂ χ) := by ring
  rw [e1, e2, h1, h2]
  simp only [Derivation.leibniz, T7RationalFields.derivation_pow_eq_zero, smul_eq_mul]
  ring

end NoPair

/-! ### Theorem 11.53.5: the leading vector -/

section Leading

/-- **Theorem 11.53.5, part 2, the ties** (Volume 9 of the handbook). For Laurent monomials, `Y ^ (c + n r₀) = Y ^ c (Y ^ r₀) ^ n`. With `ζ = Y ^ r₀` and `c_e = c_(e*) + n_e r₀` this is `Y ^ (c_e) = Y ^ (c_(e*)) ζ ^ (n_e)`. -/
theorem toricMonomial_add_zsmul {n : ℕ} {G : Type*} [CommGroup G] (Y : Fin n → G)
    (c r : Fin n → ℤ) (j : ℤ) :
    toricMonomial Y (c + j • r) = toricMonomial Y c * toricMonomial Y r ^ j := by
  simp only [toricMonomial, Pi.add_apply, Pi.smul_apply, smul_eq_mul, _root_.zpow_add, _root_.zpow_mul',
    Finset.prod_mul_distrib, Finset.prod_zpow]

/-- **Theorem 11.53.5, part 1, `r_z ≠ 0`** (Volume 9 of the handbook). Let the values `ν(u₁), ν(u₂)` be linearly independent over `ℤ` (Lemma 11.53.4, part 1), and let `r₀ = (r_u, r_z) ≠ 0` be in the kernel of `w`, that is, `r_u · ν(u) + r_z · ν(z) = 0`. Then `r_z ≠ 0`, and `r_z · ν(z) = -r_u · ν(u)` lies in `ℚ Γ_F`, so `r_z ∈ ℓ_z`. -/
theorem rz_ne_zero {q : ℕ} {a : Fin 2 → ℝ} (ha : LinearIndependent ℤ a) {b : Fin q → ℝ}
    {ru : Fin 2 → ℤ} {rz : Fin q → ℤ}
    (hw : ∑ i, (ru i : ℝ) * a i + ∑ j, (rz j : ℝ) * b j = 0) (hr : ru ≠ 0 ∨ rz ≠ 0) :
    rz ≠ 0 ∧ ∑ j, (rz j : ℝ) * b j = -∑ i, (ru i : ℝ) * a i := by
  refine ⟨?_, by linarith⟩
  rintro rfl
  simp only [Pi.zero_apply, Int.cast_zero, zero_mul, Finset.sum_const_zero, add_zero] at hw
  have h := Fintype.linearIndependent_iff.1 ha ru (by simpa [zsmul_eq_mul] using hw)
  exact hr.elim (fun h' => h' (funext h)) (fun h' => h' rfl)

/-- **Theorem 11.53.5, part 4, and Exercise 5 of Section 11.53** (Volume 9 of the handbook). Let `w̄_e = ε̄_e c_e` and `c_e = c_(e*) + n_e r₀`. Then `Λ(f) = ∑_e c_ζ ^ (n_e) ε̄_e (c_(e*) + n_e r₀) = P(c_ζ) c_(e*) + c_ζ P'(c_ζ) r₀`, where `P(c) = ∑_e ε̄_e c ^ (n_e)` and `c P'(c) = ∑_e ε̄_e n_e c ^ (n_e)` for the Laurent polynomial `P`. -/
theorem leading_vector_formula {ι k N : Type*} [Field k] [AddCommGroup N] [Module k N]
    (T : Finset ι) (ε : ι → k) (n : ι → ℤ) (c : k) (v r : N) :
    ∑ e ∈ T, (ε e * c ^ n e) • (v + (n e : k) • r) =
      (∑ e ∈ T, ε e * c ^ n e) • v + (∑ e ∈ T, ε e * (n e : k) * c ^ n e) • r := by
  rw [Finset.sum_smul, Finset.sum_smul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [smul_add, smul_smul]
  congr 1
  ring

/-- **Theorem 11.53.5, part 4, the polynomial `P`** (Volume 9 of the handbook). For `P = ∑_e ε_e X ^ (n_e)` with `n_e ∈ ℕ`, `P(c) = ∑_e ε_e c ^ (n_e)` and `c P'(c) = ∑_e ε_e n_e c ^ (n_e)`. Another choice of `e*` multiplies `Λ(f)` by a power of `c_ζ`, so we may take `e*` with the least `n_e` and read `P` in `k[X]`. -/
theorem eval_sum_monomial {ι k : Type*} [Field k] (T : Finset ι) (ε : ι → k) (n : ι → ℕ) (c : k) :
    (∑ e ∈ T, C (ε e) * X ^ n e).eval c = ∑ e ∈ T, ε e * c ^ n e ∧
      c * (derivative (∑ e ∈ T, C (ε e) * X ^ n e)).eval c = ∑ e ∈ T, ε e * (n e : k) * c ^ n e := by
  refine ⟨by simp [eval_finsetSum], ?_⟩
  rw [derivative_sum, eval_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [derivative_C_mul_X_pow, eval_mul, eval_C, eval_pow, eval_X]
  rcases Nat.eq_zero_or_pos (n e) with h | h
  · simp [h]
  · obtain ⟨m, hm⟩ : ∃ m, n e = m + 1 := ⟨n e - 1, by omega⟩
    rw [hm, Nat.add_sub_cancel, pow_succ]
    ring

/-- **Theorem 11.53.5, part 5, the independent case** (Volume 9 of the handbook). Let `P ≠ 0`, `c ≠ 0`, and let `v = c_(e*)` and `r = r₀` be linearly independent. Then `Λ = P(c) v + c P'(c) r` is `0` if and only if `c` is a root of `P` of multiplicity at least `2`. -/
theorem leading_vector_eq_zero_iff_indep {k N : Type*} [Field k] [AddCommGroup N] [Module k N]
    {P : k[X]} (hP : P ≠ 0) {c : k} (hc : c ≠ 0) {v r : N} (hvr : LinearIndependent k ![v, r]) :
    P.eval c • v + (c * (derivative P).eval c) • r = 0 ↔ 1 < P.rootMultiplicity c := by
  rw [one_lt_rootMultiplicity_iff_isRoot hP]
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := LinearIndependent.pair_iff.1 hvr _ _ h
    exact ⟨h1, (mul_eq_zero.1 h2).resolve_left hc⟩
  · rintro ⟨h1, h2⟩
    rw [h1.eq_zero, h2.eq_zero, zero_smul, mul_zero, zero_smul, add_zero]

/-- **Theorem 11.53.5, part 5, the identity of the dependent case** (Volume 9 of the handbook). `c (X ^ l P)'(c) = c ^ l (l P(c) + c P'(c))`. -/
theorem X_pow_mul_derivative {k : Type*} [Field k] (P : k[X]) (c : k) (l : ℕ) :
    c * (derivative (X ^ l * P)).eval c = c ^ l * ((l : k) * P.eval c + c * (derivative P).eval c) := by
  rcases l with _ | l
  · simp
  · rw [derivative_mul, derivative_X_pow]
    simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X, Nat.add_sub_cancel]
    push_cast
    ring

/-- **Theorem 11.53.5, part 5, the dependent case** (Volume 9 of the handbook). Let `c ≠ 0`, `r = r₀ ≠ 0`, and `c_(e*) = l r₀` with `l ∈ ℕ`. Then `Λ = P(c) c_(e*) + c P'(c) r₀` is `0` if and only if `(X ^ l P)'(c) = 0`. -/
theorem leading_vector_eq_zero_iff_dep {k N : Type*} [Field k] [AddCommGroup N] [Module k N]
    [NoZeroSMulDivisors k N] (P : k[X]) {c : k} (hc : c ≠ 0) {r : N} (hr : r ≠ 0) (l : ℕ) :
    P.eval c • ((l : k) • r) + (c * (derivative P).eval c) • r = 0 ↔
      (derivative (X ^ l * P)).eval c = 0 := by
  rw [smul_smul, ← add_smul, smul_eq_zero, or_iff_left hr]
  have h := X_pow_mul_derivative P c l
  constructor
  · intro h0
    have : c * (derivative (X ^ l * P)).eval c = 0 := by
      rw [h]
      linear_combination c ^ l * h0
    exact (mul_eq_zero.1 this).resolve_left hc
  · intro h0
    rw [h0, mul_zero] at h
    have := (mul_eq_zero.1 h.symm).resolve_left (pow_ne_zero l hc)
    linear_combination this

/-- **Exercise 5 of Section 11.53, the example** (Volume 9 of the handbook). In characteristic `p`, `P = X ^ p - c ^ p` has two terms, `P(c) = 0` and `P' = 0`. So `Λ = P(c) c_(e*) + c P'(c) r₀ = 0` even when `c_(e*)` and `r₀` are independent, and `c` is a root of multiplicity `p ≥ 2`. -/
theorem exercise5_example {k : Type*} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] (c : k) :
    (X ^ p - C (c ^ p)).eval c = 0 ∧ derivative (X ^ p - C (c ^ p) : k[X]) = 0 := by
  refine ⟨by simp, ?_⟩
  rw [derivative_sub, derivative_C, sub_zero, derivative_X_pow, CharP.cast_eq_zero, C_0, zero_mul]

end Leading

/-! ### Examples 11.53.7 and 11.53.8 -/

section Examples

/-- **Example 11.53.7, part 2** (Volume 9 of the handbook). Let `p ≥ 2`, `0 < γ₂ < γ₁`, and let `γ₁, γ₂, γ₃` be linearly independent over `ℚ`. Put `τ = γ₁ / p + γ₂ / p ^ 2`, so `c₁ = 1 / p`, `c₂ = 1 / p ^ 2` and `c₃ = 0`. Then `0 < τ < γ₁`, so `τ` lies in case A, `τ ∉ ℚ γ₁`, and `p γ₂ - p γ₃ ∉ ℚ γ₁ + ℚ τ`, because `c₂ + c₃ = 1 / p ^ 2 ≠ 0` (`exercise4_support`). So the two terms of `b₁` do not tie. -/
theorem example7_part2 {γ₁ γ₂ γ₃ : ℝ} {p : ℕ} (hp : 2 ≤ p) (hγ : LinearIndependent ℚ ![γ₁, γ₂, γ₃])
    (h2 : 0 < γ₂) (h21 : γ₂ < γ₁) :
    0 < γ₁ / p + γ₂ / p ^ 2 ∧ γ₁ / p + γ₂ / p ^ 2 < γ₁ ∧
      (∀ q : ℚ, γ₁ / p + γ₂ / p ^ 2 ≠ q * γ₁) ∧
      ¬ ∃ α β : ℚ, (p : ℝ) * γ₂ - p * γ₃ = α * γ₁ + β * (γ₁ / p + γ₂ / p ^ 2) := by
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : (p : ℝ) ≠ 0 := by positivity
  have hτ : γ₁ / p + γ₂ / p ^ 2 = ((1 / p : ℚ) : ℝ) * γ₁ + ((1 / p ^ 2 : ℚ) : ℝ) * γ₂ +
      ((0 : ℚ) : ℝ) * γ₃ := by
    push_cast
    ring
  have hτ1 : ∀ q : ℚ, γ₁ / p + γ₂ / p ^ 2 ≠ q * γ₁ := by
    intro q hq
    rw [hτ] at hq
    have := (eq_zero_of_comb hγ (a := 1 / p - q) (b := 1 / p ^ 2) (c := 0)
      (by push_cast at hq ⊢; linear_combination hq)).2.1
    have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
    exact (by positivity : (1 / p ^ 2 : ℚ) ≠ 0) this
  have hγ1 : 0 < γ₁ := by linarith
  refine ⟨by positivity, ?_, hτ1, ?_⟩
  · have h1 : γ₁ / p ≤ γ₁ / 2 := div_le_div_of_nonneg_left hγ1.le (by norm_num) hp'
    have h4 : (4 : ℝ) ≤ p ^ 2 := by nlinarith
    have h3 : γ₂ / p ^ 2 ≤ γ₂ / 4 := div_le_div_of_nonneg_left h2.le (by norm_num) h4
    linarith
  · rw [exercise4_support hγ hτ hτ1 (by omega)]
    have : (1 / p ^ 2 : ℚ) ≠ 0 := by
      have : (p : ℚ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
      positivity
    simpa using this

/-- **Example 11.53.7, part 3, the integers `n`** (Volume 9 of the handbook). If `e₁ - e₂ = p (1, -1) = n r_z` with `r_z = j (1, -1)`, then `n j = p`. For a prime `p` this gives `n ∈ {1, -1, p, -p}`. -/
theorem example7_n {p : ℕ} (hp : p.Prime) {n j : ℤ} (hnj : n * j = p) :
    n = 1 ∨ n = -1 ∨ n = p ∨ n = -p := by
  have hd : n.natAbs ∣ p := by
    have : n ∣ (p : ℤ) := ⟨j, hnj.symm⟩
    exact Int.natAbs_dvd_natAbs.2 this |>.trans (by simp)
  rcases hp.eq_one_or_self_of_dvd _ hd with h | h
  · rcases Int.natAbs_eq n with h' | h' <;> rw [h] at h' <;> simp_all
  · rcases Int.natAbs_eq n with h' | h' <;> rw [h] at h' <;> simp_all

/-- **Example 11.53.7, part 3, the derivative** (Volume 9 of the handbook). In characteristic `p`, `P = ε₁ X ^ p + ε₂` has `P' = 0`. For `n = -p`, `X ^ p P = ε₁ + ε₂ X ^ p` also has the derivative `0`. So `Λ(f) = P(c_ζ) c_(e*)`, and `Λ(f) = 0` exactly when `P(c_ζ) = 0`. -/
theorem example7_derivative {k : Type*} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] (ε₁ ε₂ : k) :
    derivative (C ε₁ * X ^ p + C ε₂) = 0 := by
  rw [derivative_add, derivative_C, add_zero, derivative_C_mul_X_pow, CharP.cast_eq_zero, mul_zero,
    C_0, zero_mul]

/-- **Example 11.53.8, the expansion** (Volume 9 of the handbook). `Y ^ c (ζ - c_ζ) ^ n = ∑_j (n choose j) (-c_ζ) ^ (n - j) Y ^ c ζ ^ j`. With `Y ^ c ζ ^ j = Y ^ (c + j r₀)` (`toricMonomial_add_zsmul`), all terms of `f` tie along `r₀`. -/
theorem example8_expand {A : Type*} [CommRing A] (Yc ζ a : A) (n : ℕ) :
    Yc * (ζ - a) ^ n = ∑ j ∈ Finset.range (n + 1), (n.choose j : A) * (-a) ^ (n - j) * (Yc * ζ ^ j) := by
  rw [sub_eq_add_neg, add_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- **Example 11.53.8, the leading vector** (Volume 9 of the handbook). For `n ≥ 2`, `P₀ = (X - c_ζ) ^ n` has `c_ζ` as a root of multiplicity `n ≥ 2`, so `P₀(c_ζ) = P₀'(c_ζ) = 0` and `Λ(f) = 0`. -/
theorem example8_root {k : Type*} [Field k] (a : k) {n : ℕ} (hn : 2 ≤ n) :
    1 < ((X - C a) ^ n).rootMultiplicity a ∧ ((X - C a) ^ n).eval a = 0 ∧
      (derivative ((X - C a) ^ n)).eval a = 0 := by
  refine ⟨by rw [rootMultiplicity_X_sub_C_pow]; omega, by simp; omega, ?_⟩
  rw [derivative_X_sub_C_pow]
  simp only [eval_mul, eval_C, eval_pow, eval_sub, eval_X, sub_self]
  rw [zero_pow (by omega), mul_zero]

/-- **Example 11.53.8, the ideal** (Volume 9 of the handbook). Let `f = m ζ ^ (a + 1) t ^ (n + 1)` with `dm = 0` and `dζ = dt`, as for `x'^b ζ ^ (c₀) t' ^ n` with `t' = ζ - c_ζ`. Then `df = m ζ ^ a t ^ n ((n + 1) ζ + (a + 1) t) dt`. If `p ∤ n + 1`, the factor `(n + 1) ζ + (a + 1) t` has the residue `(n + 1) c_ζ ≠ 0`, so it is a unit, and `J_(D')(f) = x'^b t' ^ n R'`. -/
theorem example8_derivation {R K M : Type*} [CommRing R] [Field K] [Algebra R K] [AddCommGroup M]
    [Module K M] [Module R M] (D : Derivation R K M) {m ζ t : K} (hm : D m = 0) (hζ : D ζ = D t)
    (a n : ℕ) :
    D (m * ζ ^ (a + 1) * t ^ (n + 1)) = (m * ζ ^ a * t ^ n * ((n + 1) * ζ + (a + 1) * t)) • D t := by
  simp only [Derivation.leibniz, Derivation.leibniz_pow, hm, hζ, smul_zero, add_zero,
    Nat.add_sub_cancel]
  rw [← Nat.cast_smul_eq_nsmul K, ← Nat.cast_smul_eq_nsmul K]
  push_cast
  module

/-- **Example 11.53.8, the case `p ∣ n`** (Volume 9 of the handbook). If `n = 0` in `K`, `dm = 0` and `dζ = dt`, then `d(m ζ ^ (a + 1) t ^ n) = (a + 1) m ζ ^ a t ^ n dt`. So `J_(D')(f) = x'^b t' ^ n R'` when `(b, c₀) ≢ 0` modulo `p`. -/
theorem example8_derivation_dvd {R K M : Type*} [CommRing R] [Field K] [Algebra R K]
    [AddCommGroup M] [Module K M] [Module R M] (D : Derivation R K M) {m ζ t : K} (hm : D m = 0)
    (hζ : D ζ = D t) (a n : ℕ) (hn : (n : K) = 0) :
    D (m * ζ ^ (a + 1) * t ^ n) = ((a + 1) * m * ζ ^ a * t ^ n) • D t := by
  simp only [Derivation.leibniz, Derivation.leibniz_pow, hm, hζ, smul_zero, add_zero,
    Nat.add_sub_cancel]
  rw [← Nat.cast_smul_eq_nsmul K, ← Nat.cast_smul_eq_nsmul K, hn, zero_smul, smul_zero, zero_add]
  push_cast
  module

end Examples

end T7GoodRings

end Singularity
