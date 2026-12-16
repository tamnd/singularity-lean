/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.Polynomial.Taylor
import Singularity.Flows.Proof.Frame.Wound

/-!
# Coefficient matrices of curves

This file is part of the canonical subgroup C1 of item F41 (S9) of the plan for the proof of Statement F (issue #1434). A curve is a matrix `γ` over a polynomial ring `R[t]`, and its coefficient matrices are the matrices of the coefficients of `t ^ i`. For curves through `1` the coefficient of `t` is additive under products and changes sign under inverses. The rescaling `t ↦ ρ t` multiplies the coefficient of `t ^ i` by `ρ ^ i`, and conjugation by constant matrices conjugates every coefficient.

A curve is additive when `γ(s + t) = γ(s) γ(t)`. This is equivalent to the binomial identities `γ_i γ_j = C(i + j, j) γ_(i + j)` on its coefficient matrices. In characteristic `p`, an additive curve over a field whose coefficient of `t` vanishes has nonzero coefficients only at multiples of `p`, so it is a curve in `t ^ p`.

## Main definitions

* `Singularity.Wound.coeffMatrix γ i`: the matrix of the coefficients of `t ^ i` of the entries of `γ`.
* `Singularity.Wound.IsAdditiveCurve γ`: the identity `γ(s + t) = γ(s) γ(t)` over `R[s][t]`.

## Main results

* `Singularity.Wound.coeffMatrix_mul`: the coefficient matrices of a product are the Cauchy products.
* `Singularity.Wound.coeffMatrix_mul_one` and `Singularity.Wound.coeffMatrix_one_of_mul_eq_one`: the coefficient of `t` of curves through `1` is additive under products and changes sign under inverses.
* `Singularity.Wound.coeffMatrix_rescale`: the rescaling `t ↦ ρ t` multiplies the coefficient of `t ^ i` by `ρ ^ i`.
* `Singularity.Wound.coeffMatrix_C_mul_mul_C`: conjugation by constant matrices.
* `Singularity.Wound.isAdditiveCurve_iff`: additivity is the binomial identities on coefficient matrices.
* `Singularity.Wound.IsAdditiveCurve.coeffMatrix_eq_zero_of_not_dvd` and `Singularity.Wound.eq_map_expand_of_coeffMatrix`: the Frobenius lemma for additive curves whose coefficient of `t` vanishes.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open Polynomial

namespace Singularity

namespace Wound

variable {m : ℕ} {R : Type*} [CommRing R]

section Coeff

/-- The matrix of the coefficients of `t ^ i` of the entries of the curve `γ`. -/
noncomputable def coeffMatrix (γ : Matrix (Fin m) (Fin m) R[X]) (i : ℕ) :
    Matrix (Fin m) (Fin m) R :=
  γ.map fun f => f.coeff i

@[simp]
theorem coeffMatrix_apply (γ : Matrix (Fin m) (Fin m) R[X]) (i : ℕ) (a l : Fin m) :
    coeffMatrix γ i a l = (γ a l).coeff i :=
  rfl

/-- A curve is determined by its coefficient matrices. -/
theorem coeffMatrix_injective {γ δ : Matrix (Fin m) (Fin m) R[X]}
    (h : ∀ i, coeffMatrix γ i = coeffMatrix δ i) : γ = δ := by
  ext a l i
  simpa using congrArg (fun M => M a l) (h i)

theorem coeffMatrix_zero_eq (γ : Matrix (Fin m) (Fin m) R[X]) :
    coeffMatrix γ 0 = γ.map constantCoeff := by
  ext a l
  simp

theorem coeffMatrix_one_zero : coeffMatrix (1 : Matrix (Fin m) (Fin m) R[X]) 0 = 1 := by
  ext a l
  by_cases h : a = l <;> simp [Matrix.one_apply, h]

theorem coeffMatrix_one_of_ne_zero {i : ℕ} (hi : i ≠ 0) :
    coeffMatrix (1 : Matrix (Fin m) (Fin m) R[X]) i = 0 := by
  ext a l
  by_cases h : a = l <;> simp [h, coeff_one, hi]

theorem coeffMatrix_add (γ δ : Matrix (Fin m) (Fin m) R[X]) (i : ℕ) :
    coeffMatrix (γ + δ) i = coeffMatrix γ i + coeffMatrix δ i := by
  ext a l
  simp

/-- The coefficient matrices of a product are the Cauchy products of those of the factors. -/
theorem coeffMatrix_mul (γ δ : Matrix (Fin m) (Fin m) R[X]) (n : ℕ) :
    coeffMatrix (γ * δ) n =
      ∑ x ∈ Finset.antidiagonal n, coeffMatrix γ x.1 * coeffMatrix δ x.2 := by
  ext a l
  simp only [coeffMatrix_apply, Matrix.mul_apply, finsetSum_coeff, coeff_mul, Matrix.sum_apply]
  exact Finset.sum_comm

theorem coeffMatrix_mul_zero (γ δ : Matrix (Fin m) (Fin m) R[X]) :
    coeffMatrix (γ * δ) 0 = coeffMatrix γ 0 * coeffMatrix δ 0 := by
  rw [coeffMatrix_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton]

/-- The coefficient of `t` of a product of curves through `1` is the sum of those of the factors. -/
theorem coeffMatrix_mul_one {γ δ : Matrix (Fin m) (Fin m) R[X]} (hγ : coeffMatrix γ 0 = 1)
    (hδ : coeffMatrix δ 0 = 1) : coeffMatrix (γ * δ) 1 = coeffMatrix γ 1 + coeffMatrix δ 1 := by
  rw [coeffMatrix_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero,
    Finset.sum_singleton]
  simp only [zero_add, hγ, hδ, one_mul, mul_one]
  exact add_comm _ _

/-- The coefficient of `t` of the inverse of a curve through `1` is the negative. -/
theorem coeffMatrix_one_of_mul_eq_one {γ δ : Matrix (Fin m) (Fin m) R[X]} (hγ : coeffMatrix γ 0 = 1)
    (h : γ * δ = 1) : coeffMatrix δ 0 = 1 ∧ coeffMatrix δ 1 = -coeffMatrix γ 1 := by
  have hδ : coeffMatrix δ 0 = 1 := by
    have := coeffMatrix_mul_zero γ δ
    rwa [h, coeffMatrix_one_zero, hγ, one_mul, eq_comm] at this
  refine ⟨hδ, ?_⟩
  have := coeffMatrix_mul_one hγ hδ
  rw [h, coeffMatrix_one_of_ne_zero one_ne_zero] at this
  exact eq_neg_of_add_eq_zero_right this.symm

theorem coeffMatrix_map {S : Type*} [CommRing S] (T : R →+* S) (γ : Matrix (Fin m) (Fin m) R[X])
    (i : ℕ) : coeffMatrix (γ.map (Polynomial.map T)) i = (coeffMatrix γ i).map T := by
  ext a l
  simp [coeff_map]

theorem coeffMatrix_C_mul (A : Matrix (Fin m) (Fin m) R) (γ : Matrix (Fin m) (Fin m) R[X])
    (i : ℕ) : coeffMatrix (A.map C * γ) i = A * coeffMatrix γ i := by
  ext a l
  simp only [coeffMatrix_apply, Matrix.mul_apply, Matrix.map_apply, finsetSum_coeff, coeff_C_mul]

theorem coeffMatrix_mul_C (γ : Matrix (Fin m) (Fin m) R[X]) (B : Matrix (Fin m) (Fin m) R)
    (i : ℕ) : coeffMatrix (γ * B.map C) i = coeffMatrix γ i * B := by
  ext a l
  simp only [coeffMatrix_apply, Matrix.mul_apply, Matrix.map_apply, finsetSum_coeff, coeff_mul_C]

/-- Conjugation by constant matrices acts on every coefficient matrix. -/
theorem coeffMatrix_C_mul_mul_C (A : Matrix (Fin m) (Fin m) R) (γ : Matrix (Fin m) (Fin m) R[X])
    (B : Matrix (Fin m) (Fin m) R) (i : ℕ) :
    coeffMatrix (A.map C * γ * B.map C) i = A * coeffMatrix γ i * B := by
  rw [coeffMatrix_mul_C, coeffMatrix_C_mul]

theorem coeff_eval₂_C_mul_X (ρ : R) (f : R[X]) (i : ℕ) :
    (f.eval₂ C (C ρ * X)).coeff i = ρ ^ i * f.coeff i := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => rw [eval₂_add, coeff_add, hf, hg, coeff_add, mul_add]
  | monomial n a =>
    rw [eval₂_monomial, mul_pow, ← C_pow, ← mul_assoc, ← C_mul, coeff_C_mul_X_pow, coeff_monomial]
    by_cases h : n = i
    · subst h
      simp [mul_comm]
    · simp [h, Ne.symm h]

/-- The rescaling `t ↦ ρ t` multiplies the coefficient of `t ^ i` by `ρ ^ i`. -/
theorem coeffMatrix_rescale (ρ : R) (γ : Matrix (Fin m) (Fin m) R[X]) (i : ℕ) :
    coeffMatrix (γ.map (eval₂RingHom C (C ρ * X))) i = ρ ^ i • coeffMatrix γ i := by
  ext a l
  simp [coeff_eval₂_C_mul_X]

end Coeff

section Additive

/-- `γ(s + t) = γ(s) γ(t)` as matrices over `R[s][t]`, with inner variable `s = C X` and outer
variable `t = X`. -/
def IsAdditiveCurve (γ : Matrix (Fin m) (Fin m) R[X]) : Prop :=
  γ.map (eval₂ (C.comp C) (C X + X : R[X][X])) =
    γ.map (fun f => C f) * γ.map (Polynomial.map C)

theorem eval₂_C_comp_C_add_X (f : R[X]) :
    f.eval₂ (C.comp C) (C X + X : R[X][X]) = taylor (X : R[X]) (f.map C) := by
  rw [taylor_apply, comp, eval₂_map]
  congr 1
  exact add_comm _ _

theorem coeff_coeff_eval₂_C_comp_C_add_X (f : R[X]) (i j : ℕ) :
    ((f.eval₂ (C.comp C) (C X + X : R[X][X])).coeff j).coeff i =
      ((i + j).choose j : R) * f.coeff (i + j) := by
  rw [eval₂_C_comp_C_add_X, taylor_coeff, hasseDeriv_map, eval_map, eval₂_C_X, hasseDeriv_coeff]

theorem coeff_coeff_mul_map_C (γ : Matrix (Fin m) (Fin m) R[X]) (a l : Fin m) (i j : ℕ) :
    (((γ.map (fun f => C f) * γ.map (Polynomial.map C)) a l).coeff j).coeff i =
      (coeffMatrix γ i * coeffMatrix γ j) a l := by
  simp only [Matrix.mul_apply, Matrix.map_apply, finsetSum_coeff, coeff_C_mul, coeff_map,
    coeff_mul_C, coeffMatrix_apply]

/-- Additivity is the binomial identities `γ_i γ_j = C(i + j, j) γ_(i + j)` on the coefficient
matrices. -/
theorem isAdditiveCurve_iff {γ : Matrix (Fin m) (Fin m) R[X]} :
    IsAdditiveCurve γ ↔
      ∀ i j,
        coeffMatrix γ i * coeffMatrix γ j = ((i + j).choose j : R) • coeffMatrix γ (i + j) := by
  constructor
  · intro h i j
    ext a l
    rw [← coeff_coeff_mul_map_C, ← h, Matrix.map_apply, coeff_coeff_eval₂_C_comp_C_add_X,
      Matrix.smul_apply, coeffMatrix_apply, smul_eq_mul]
  · intro h
    ext a l j i
    rw [Matrix.map_apply, coeff_coeff_eval₂_C_comp_C_add_X, coeff_coeff_mul_map_C, h,
      Matrix.smul_apply, coeffMatrix_apply, smul_eq_mul]

/-- **Frobenius lemma.** In characteristic `p`, an additive curve over a field whose coefficient of
`t` vanishes has zero coefficient matrices away from the multiples of `p`. -/
theorem IsAdditiveCurve.coeffMatrix_eq_zero_of_not_dvd {K : Type*} [Field K] (p : ℕ) [CharP K p]
    {γ : Matrix (Fin m) (Fin m) K[X]} (hγ : IsAdditiveCurve γ) (h1 : coeffMatrix γ 1 = 0) {n : ℕ}
    (hn : ¬ p ∣ n) : coeffMatrix γ n = 0 := by
  obtain _ | k := n
  · exact absurd (dvd_zero p) hn
  have h := isAdditiveCurve_iff.mp hγ 1 k
  rw [h1, zero_mul, add_comm 1 k, Nat.choose_succ_self_right, eq_comm, smul_eq_zero] at h
  refine h.resolve_left ?_
  rw [CharP.cast_eq_zero_iff K p]
  exact hn

/-- A curve whose coefficient matrices vanish away from the multiples of `p` is a curve in
`t ^ p`. -/
theorem eq_map_expand_of_coeffMatrix {p : ℕ} (hp : p ≠ 0) {γ : Matrix (Fin m) (Fin m) R[X]}
    (h : ∀ n, ¬ p ∣ n → coeffMatrix γ n = 0) :
    γ = (γ.map (contract p)).map (expand R p) := by
  refine coeffMatrix_injective fun n => ?_
  ext a l
  simp only [coeffMatrix_apply, Matrix.map_apply, coeff_expand (Nat.pos_of_ne_zero hp),
    coeff_contract hp]
  split_ifs with hn
  · rw [Nat.div_mul_cancel hn]
  · simpa using congrArg (fun M => M a l) (h n hn)

theorem coeffMatrix_contract {p : ℕ} (hp : p ≠ 0) (γ : Matrix (Fin m) (Fin m) R[X]) (n : ℕ) :
    coeffMatrix (γ.map (contract p)) n = coeffMatrix γ (n * p) := by
  ext a l
  simp [coeff_contract hp]

end Additive

end Wound

end Singularity
