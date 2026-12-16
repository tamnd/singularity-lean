/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Letter.Spec.Defs

/-!
# The small elements of the evaluation at a Gauss point

Fix a polynomial `U` over the integers `𝒪_K` of `K`, a point `P₀` and parameters `c₀`, with
`(P₀, c₀)` admissible for `U` and `c₀` a Gauss point over `P₀(K)`. The evaluation
`π₀ = evalWithInv U P₀ c₀` sends `Y` to `U(P₀, c₀)⁻¹` and `X` to `c₀`. This file shows that a
polynomial `a` of `𝒪_K[Y, X]` with `|π₀ a| < 1` lies in `smallInvIdeal U`, the ideal spanned by the
small constants and `Y U - 1`. So the residue of `π₀` is injective on `𝒪_K[Y, X] / smallInvIdeal U`,
which is `k_K[X][1/Ū]`.

## Main results

* `Charts.Letter.mem_smallInvIdeal_of_absVal_lt_one`: `|π₀ a| < 1` implies
  `a ∈ smallInvIdeal U`.

## The proof

By induction on `a`, there are `N` and `b ∈ 𝒪_K[X]` with `U^N a - b` a multiple of `Y U - 1`. So
`π₀ b = U(P₀, c₀)^N π₀ a`, and `|π₀ b| < 1`. At the Gauss point `c₀`, every coefficient of `b`,
mapped by `P₀`, is at most `|π₀ b|`. Since `P₀` is isometric, the coefficients of `b` are small,
so `b` lies in the ideal. Then so does `U^N a`, and so does `a = (Y U)^N a - ((Y U)^N - 1) a`.

This is part of block B3.4b (the Henselian specialization of a letter) in the proof of
Statement C (issue #1435).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPolynomial

universe u

namespace Singularity.Charts.Letter

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

local notation "Ω" => HahnSeries ℝ κ

variable {K : IntermediateField k (HahnSeries ℝ κ)} {n : ℕ}

/-- For every `a` of `𝒪_K[Y, X]`, some `U^N a` is a polynomial `b` in `X` modulo `Y U - 1`. -/
private theorem exists_pow_mul_sub_rename_eq (U : MvPolynomial (Fin n) (unitBall K))
    (a : MvPolynomial (Option (Fin n)) (unitBall K)) :
    ∃ (N : ℕ) (b : MvPolynomial (Fin n) (unitBall K))
      (c : MvPolynomial (Option (Fin n)) (unitBall K)),
      rename some U ^ N * a - rename some b = c * (X none * rename some U - 1) := by
  induction a using MvPolynomial.induction_on with
  | C r => exact ⟨0, C r, 0, by simp⟩
  | add p q hp hq =>
    obtain ⟨N₁, b₁, c₁, h₁⟩ := hp
    obtain ⟨N₂, b₂, c₂, h₂⟩ := hq
    refine ⟨N₁ + N₂, U ^ N₂ * b₁ + U ^ N₁ * b₂,
      rename some U ^ N₂ * c₁ + rename some U ^ N₁ * c₂, ?_⟩
    simp only [map_add, map_mul, map_pow]
    linear_combination rename some U ^ N₂ * h₁ + rename some U ^ N₁ * h₂
  | mul_X p i hp =>
    obtain ⟨N, b, c, h⟩ := hp
    cases i with
    | none =>
      refine ⟨N + 1, b, rename some U ^ N * p + c, ?_⟩
      linear_combination h
    | some i =>
      refine ⟨N, b * X i, c * X (some i), ?_⟩
      rw [map_mul, rename_X]
      linear_combination X (some i) * h

/-- **Small values come from the ideal.** At an admissible Gauss point `(P₀, c₀)`, a polynomial
`a` of `𝒪_K[Y, X]` with `|a(P₀, U(P₀, c₀)⁻¹, c₀)| < 1` lies in `smallInvIdeal U`. -/
theorem mem_smallInvIdeal_of_absVal_lt_one {U : MvPolynomial (Fin n) (unitBall K)}
    {P₀ : K →ₐ[k] Ω} {c₀ : Fin n → Ω} (hA : IsAdmissibleAt (map (unitBall K).subtype U) P₀ c₀)
    (hG : LargeField.IsGaussPoint absVal P₀.fieldRange.toSubfield c₀)
    {a : MvPolynomial (Option (Fin n)) (unitBall K)} (ha : absVal (evalWithInv U P₀ c₀ a) < 1) :
    a ∈ smallInvIdeal U := by
  set φ : unitBall K →+* Ω := (P₀ : K →+* Ω).comp (unitBall K).subtype
  set u := eval₂ φ c₀ U
  have hu : absVal u = 1 := by
    have h1 := hA.abs_eval
    rwa [evalAt_apply, eval₂_map] at h1
  have hu0 : u ≠ 0 := fun h => by simp [h] at hu
  have hren : ∀ q : MvPolynomial (Fin n) (unitBall K),
      evalWithInv U P₀ c₀ (rename some q) = eval₂ φ c₀ q := fun q => by
    simp only [evalWithInv, coe_eval₂Hom, eval₂_rename, Function.comp_def, Option.elim_some]
    rfl
  obtain ⟨N, b, c, h⟩ := exists_pow_mul_sub_rename_eq U a
  -- The value of `b` is `u ^ N` times the value of `a`.
  have hb : eval₂ φ c₀ b = u ^ N * evalWithInv U P₀ c₀ a := by
    have h' := congrArg (evalWithInv U P₀ c₀) h
    rw [map_mul (evalWithInv U P₀ c₀) c, evalWithInv_X_none_mul_sub_one U P₀ c₀ hu0, mul_zero,
      map_sub, map_mul, map_pow, hren, hren, sub_eq_zero] at h'
    exact h'.symm
  have hb1 : absVal (eval₂ φ c₀ b) < 1 := by
    rw [hb, map_mul, map_pow, hu, one_pow, one_mul]
    exact ha
  -- At the Gauss point, the coefficients of `b` are small.
  let ψ : unitBall K →+* P₀.fieldRange.toSubfield :=
    φ.codRestrict P₀.fieldRange.toSubfield fun r => AlgHom.mem_fieldRange.2 ⟨(r : K), rfl⟩
  have hsmall : ∀ d, absVal (((b.coeff d : unitBall K) : K) : Ω) < 1 := fun d => by
    have hcoeff : absVal (P₀ (b.coeff d : K)) ≤ absVal (eval₂ φ c₀ b) := by
      have h1 := hG (map ψ b) d
      rwa [coeff_map, aeval_def, eval₂_map] at h1
    rw [← hA.isPt]
    exact hcoeff.trans_lt hb1
  have hbI : rename some b ∈ smallInvIdeal U := by
    rw [b.as_sum, map_sum]
    refine Ideal.sum_mem _ fun d _ => ?_
    rw [rename_monomial, monomial_eq]
    exact Ideal.mul_mem_right _ _ (C_mem_smallInvIdeal (hsmall d))
  -- So `U ^ N a` lies in the ideal, and so does `a`.
  have he := X_none_mul_sub_one_mem_smallInvIdeal U
  have hUa : rename some U ^ N * a ∈ smallInvIdeal U := by
    rw [← sub_add_cancel (rename some U ^ N * a) (rename some b), h]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ he) hbI
  obtain ⟨d, hd⟩ := sub_dvd_pow_sub_pow (X none * rename some U) 1 N
  rw [one_pow] at hd
  have key : a = X none ^ N * (rename some U ^ N * a) - d * a * (X none * rename some U - 1) := by
    linear_combination (-a) * hd
  rw [key]
  exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ hUa) (Ideal.mul_mem_left _ _ he)

end Singularity.Charts.Letter
