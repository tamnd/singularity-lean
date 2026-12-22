/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Algebra.MvPolynomial.Degrees

/-!
# Weighted degree bounds for characteristic polynomials

Let `A = R[X_1, …, X_e]`. A polynomial `f` over `A` has weight bound `d` with slope `m` when `deg f ≤ d` and the
coefficient of `X ^ k` has total degree at most `(d - k) m` (`HasWeightBound`). The bound is closed under sums,
negation and integer multiples at a fixed weight, and weights add under products (`hasWeightBound_mul`,
`hasWeightBound_prod`). The variable `X` has weight `1`, and a constant of total degree at most `d m` has weight `d`.

For a square matrix `M` over `A` of size `n` whose entries have total degree at most `m`, every entry of `X - M` has
weight `1`, so the determinant expansion gives weight `n` for the characteristic polynomial
(`hasWeightBound_charpoly`). Since the characteristic polynomial is monic of degree `n`, its coefficients satisfy
`deg χ_k ≤ (deg χ - k) m` (`charpoly_coeff_degree_le`). This is the hypothesis shape of `exists_residueDegreeBound`.

Example: for `n = 2` and `M = !![a, b; c, d]` with entries of degree at most `m`, the characteristic polynomial is
`X ^ 2 - (a + d) X + (a d - b c)`. The coefficient of `X` has degree at most `m = (2 - 1) m`, and the constant
coefficient has degree at most `2 m`.

## Source

The use of weighted degree bounds on characteristic polynomials in the residue degree bound follows the anonymous
Lean proof of resolution of singularities posted by Bhargav Bhatt and János Kollár
(https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open Polynomial

namespace Singularity.LargeField.Stab

variable {R σ : Type*} [CommRing R] {m d e : ℕ} {f g : (MvPolynomial σ R)[X]}

/-- A polynomial `f` over `R[X_1, …, X_e]` has weight bound `d` with slope `m` when `deg f ≤ d` and the coefficient
of `X ^ k` has total degree at most `(d - k) m`. -/
def HasWeightBound (m d : ℕ) (f : (MvPolynomial σ R)[X]) : Prop :=
  f.natDegree ≤ d ∧ ∀ k, (f.coeff k).totalDegree ≤ (d - k) * m

/-- The zero polynomial has every weight bound. -/
theorem hasWeightBound_zero : HasWeightBound m d (0 : (MvPolynomial σ R)[X]) :=
  ⟨by simp, fun k => by simp⟩

/-- A constant of total degree at most `d m` has weight bound `d`. -/
theorem hasWeightBound_C {a : MvPolynomial σ R} (ha : a.totalDegree ≤ d * m) : HasWeightBound m d (C a) := by
  refine ⟨(natDegree_C a).trans_le (Nat.zero_le _), fun k => ?_⟩
  rw [coeff_C]
  split_ifs with hk
  · subst hk
    simpa using ha
  · simp

/-- The constant `1` has weight bound `0`. -/
theorem hasWeightBound_one : HasWeightBound m 0 (1 : (MvPolynomial σ R)[X]) := by
  simpa using hasWeightBound_C (σ := σ) (R := R) (m := m) (d := 0) (a := 1) (by simp)

/-- The variable `X` has weight bound `1`. -/
theorem hasWeightBound_X : HasWeightBound m 1 (X : (MvPolynomial σ R)[X]) := by
  refine ⟨natDegree_X_le, fun k => ?_⟩
  rw [coeff_X]
  split_ifs <;> simp

/-- A weight bound can be raised. -/
theorem hasWeightBound_mono (hf : HasWeightBound m d f) (h : d ≤ e) : HasWeightBound m e f :=
  ⟨hf.1.trans h, fun k => (hf.2 k).trans (Nat.mul_le_mul_right _ (Nat.sub_le_sub_right h k))⟩

/-- Weight bounds are closed under sums. -/
theorem hasWeightBound_add (hf : HasWeightBound m d f) (hg : HasWeightBound m d g) :
    HasWeightBound m d (f + g) :=
  ⟨(natDegree_add_le _ _).trans (max_le hf.1 hg.1), fun k => by
    rw [coeff_add]
    exact (MvPolynomial.totalDegree_add _ _).trans (max_le (hf.2 k) (hg.2 k))⟩

/-- Weight bounds are closed under integer multiples. -/
theorem hasWeightBound_zsmul (hf : HasWeightBound m d f) (z : ℤ) : HasWeightBound m d (z • f) :=
  ⟨(natDegree_smul_le _ _).trans hf.1, fun k => by
    rw [coeff_smul]
    exact (MvPolynomial.totalDegree_smul_le _ _).trans (hf.2 k)⟩

/-- Weight bounds are closed under negation. -/
theorem hasWeightBound_neg (hf : HasWeightBound m d f) : HasWeightBound m d (-f) := by
  simpa using hasWeightBound_zsmul hf (-1)

/-- Weight bounds are closed under differences. -/
theorem hasWeightBound_sub (hf : HasWeightBound m d f) (hg : HasWeightBound m d g) :
    HasWeightBound m d (f - g) := by
  rw [sub_eq_add_neg]
  exact hasWeightBound_add hf (hasWeightBound_neg hg)

/-- Weights add under products. -/
theorem hasWeightBound_mul (hf : HasWeightBound m d f) (hg : HasWeightBound m e g) :
    HasWeightBound m (d + e) (f * g) := by
  refine ⟨natDegree_mul_le.trans (add_le_add hf.1 hg.1), fun k => ?_⟩
  rw [coeff_mul]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun x hx => ?_)
  rw [Finset.mem_antidiagonal] at hx
  rcases le_or_gt x.1 d with ha | ha
  · rcases le_or_gt x.2 e with hb | hb
    · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      calc _ ≤ (d - x.1) * m + (e - x.2) * m := add_le_add (hf.2 _) (hg.2 _)
        _ = (d + e - k) * m := by
          rw [← add_mul]
          congr 1
          omega
    · rw [coeff_eq_zero_of_natDegree_lt (hg.1.trans_lt hb), mul_zero, MvPolynomial.totalDegree_zero]
      exact Nat.zero_le _
  · rw [coeff_eq_zero_of_natDegree_lt (hf.1.trans_lt ha), zero_mul, MvPolynomial.totalDegree_zero]
    exact Nat.zero_le _

/-- Weights add under finite products. -/
theorem hasWeightBound_prod {ι : Type*} (s : Finset ι) (f : ι → (MvPolynomial σ R)[X]) (d : ι → ℕ)
    (h : ∀ i ∈ s, HasWeightBound m (d i) (f i)) : HasWeightBound m (∑ i ∈ s, d i) (∏ i ∈ s, f i) := by
  induction s using Finset.cons_induction with
  | empty => simpa using hasWeightBound_one (σ := σ) (R := R) (m := m)
  | cons a s ha ih =>
    rw [Finset.prod_cons, Finset.sum_cons]
    exact hasWeightBound_mul (h a (by simp)) (ih fun i hi => h i (by simp [hi]))

/-- Weight bounds are closed under finite sums. -/
theorem hasWeightBound_sum {ι : Type*} (s : Finset ι) (f : ι → (MvPolynomial σ R)[X])
    (h : ∀ i ∈ s, HasWeightBound m d (f i)) : HasWeightBound m d (∑ i ∈ s, f i) := by
  induction s using Finset.cons_induction with
  | empty => simpa using hasWeightBound_zero (σ := σ) (R := R) (m := m) (d := d)
  | cons a s ha ih =>
    rw [Finset.sum_cons]
    exact hasWeightBound_add (h a (by simp)) (ih fun i hi => h i (by simp [hi]))

/-- If the entries of a square matrix `M` of size `n` have total degree at most `m`, its characteristic polynomial
has weight bound `n` with slope `m`. -/
theorem hasWeightBound_charpoly {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n (MvPolynomial σ R))
    (hM : ∀ i j, (M i j).totalDegree ≤ m) : HasWeightBound m (Fintype.card n) M.charpoly := by
  have hE : ∀ i j, HasWeightBound m 1 (M.charmatrix i j) := by
    intro i j
    have hC : HasWeightBound m 1 (C (M i j)) := hasWeightBound_C (by simpa using hM i j)
    have h : M.charmatrix i j = (if i = j then X else 0) - C (M i j) := by
      simp [Matrix.charmatrix_apply, Matrix.diagonal_apply]
    rw [h]
    split_ifs
    · exact hasWeightBound_sub hasWeightBound_X hC
    · exact hasWeightBound_sub hasWeightBound_zero hC
  rw [Matrix.charpoly, Matrix.det_apply]
  refine hasWeightBound_sum _ _ fun τ _ => ?_
  have hp : HasWeightBound m (Fintype.card n) (∏ i, M.charmatrix (τ i) i) := by
    simpa using hasWeightBound_prod Finset.univ (fun i => M.charmatrix (τ i) i) (fun _ => 1) fun i _ => hE _ _
  rw [Units.smul_def]
  exact hasWeightBound_zsmul hp _

/-- If the entries of a square matrix `M` have total degree at most `m`, the coefficients of its characteristic
polynomial `χ` satisfy `deg χ_k ≤ (deg χ - k) m`. -/
theorem charpoly_coeff_degree_le [Nontrivial R] {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n (MvPolynomial σ R)) (hM : ∀ i j, (M i j).totalDegree ≤ m) (k : ℕ) :
    (M.charpoly.coeff k).totalDegree ≤ (M.charpoly.natDegree - k) * m := by
  rw [Matrix.charpoly_natDegree_eq_dim]
  exact (hasWeightBound_charpoly M hM).2 k

end Singularity.LargeField.Stab
