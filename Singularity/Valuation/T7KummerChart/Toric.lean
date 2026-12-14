/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T7KummerChart.Plane
import Mathlib.Data.Matrix.Block
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Tame transfer by a toric Kummer chart (Target T7)

This module is part of Target T7, box B7 of issue #685. It formalizes the algebraic core of Section 11.58 of Volume 9 of the handbook. Section 11.58 makes a tame Kummer extension with monomial radicands into a toric Kummer chart, and transfers a monomial form of the log vectors to the new chart. The companion module `Singularity.Valuation.T7KummerChart.Plane` treats Section 11.56.

## Main results

* `toricMonomial_append`, `eq_toricMonomial_chart`, `pow_toricMonomial_kummer`, `zeta_pow_eq`, `exponent_eq_zero`, `zeta_pow_eq_unit`: Theorem 11.58.1, Step 2. The old parameters and the radicals are monomials in the new variables, and the kernel monomials `ζ` have `ζ ^ N` equal to a unit.
* `span_toric_sup`, together with `span_kummer_unit_sup` of the plane module: Theorem 11.58.1, Step 3, the generators of the maximal ideal.
* `mulVecM`, `toric_forms_solve`, `toricMatrix`, `det_toricMatrix`, `toric_logVector`, `isUnit_det_one_sub`, `exists_toricMatrix`, `logForm_eq_of_pow_eq`: Theorem 11.58.1, Step 4. The log vector in the new chart is `M ψ` for a matrix `M` with a unit determinant.
* `index_dvd_prod`, `not_dvd_prod`: Theorem 11.58.1, part 3, and Lemma 11.58.3, part 2. The index of the value groups divides `n_1 ⋯ n_r`, so it is prime to `p`.
* `exists_nsmul_eq_of_coprime_of_le`, `pDivisible_iff_of_coprime`: Lemma 11.58.3, part 3.
* `eq_zero_of_not_dvd_pow_mul`, `exists_tame_decomposition`, `pow_div_eq_of_pow_eq`: the arithmetic of Proposition 11.58.5, parts 1, 2 and 3. `exercise_tame_decomposition` is Exercise 2.
* `isEisensteinAt_X_pow_sub_C`, `irreducible_X_pow_sub_C_of_prime`, `finrank_adjoin_of_prime`, `finrank_adjoin_le_of_pow_eq`, `logVector_trans`, `isUnitMonomial_tower_radicand`: Corollary 11.58.6. By the criterion of Eisenstein, `X ^ n - x` is irreducible for a prime element `x`, so each degree `n` occurs.
* `kummer_adjugate`, `line_eq`, `valuation_line_tail_lt`, `valuation_mul_one_add`, `one_add_ne_zero_of_lt`, `line_solve`: the algebra of Theorem 11.58.7.
* `binary_term`, `det_binary`, `exists_coeff_ne_zero`: Corollary 11.58.8. `exercise_line_two` is Exercise 3.
* `golden_kernel`, `golden_basis`, `golden_values`, `golden_monomials`, `golden_logVector`, `golden_det_logMatrix`, `golden_blowups`, `golden_exponents`: Example 11.58.2, with the golden ratio.
* `example_lattice`, `example_identities`, `example_other_sign`: Example 11.58.9.
* `logVector_change_t`: Example 11.58.10, part 1, and Exercise 4.

## What is not proved

The geometry of the handbook is not in Lean or Mathlib. The results here take its output as explicit hypotheses, and the docstrings say so. This covers the toric processes and the regular local rings of the charts, the henselization and the root with the residue `1` in Proposition 11.58.5, the theorem of Ostrowski (`[E^h : E_1^h] = p^a e`), Lemma 4.4.1, Theorem 11.35.3, and the fact that a regular local ring is a factorial ring. The existence of the toric chart in Theorem 11.58.1 is not proved: only its algebraic steps are.

Corollary 11.58.6 says that the degree of the tower divides `n_1 ⋯ n_r`. The handbook gets this from `[F_i : F_(i-1)] ≤ n_i`, but that bound gives only `≤`, not divisibility. This module proves the bound `finrank_adjoin_le_of_pow_eq` and the equality `finrank_adjoin_of_prime` for a prime radicand. It does not prove the divisibility.

## References

* Volume 9 of the handbook, Section 11.58, "Tame transfer by a toric Kummer chart".
-/

open Polynomial Matrix

namespace Singularity

namespace T7KummerChart

open T7RamifiedStep T7MonomialVariables

/-! ### The monomials of the chart (Theorem 11.58.1, Step 2) -/

section Monomials

variable {G : Type*} [CommGroup G]

theorem toricMonomial_zsmul {n : ℕ} (y : Fin n → G) (j : ℤ) (a : Fin n → ℤ) :
    toricMonomial y (j • a) = toricMonomial y a ^ j := by
  rw [← toricChar_apply, map_zsmul, toMul_zsmul, toricChar_apply]

theorem toricMonomial_add {n : ℕ} (y : Fin n → G) (a b : Fin n → ℤ) :
    toricMonomial y (a + b) = toricMonomial y a * toricMonomial y b := by
  rw [← toricChar_apply, map_add, toMul_add, toricChar_apply, toricChar_apply]

theorem toricMonomial_sum {n : ℕ} {κ : Type*} (s : Finset κ) (y : Fin n → G)
    (a : κ → Fin n → ℤ) : toricMonomial y (∑ i ∈ s, a i) = ∏ i ∈ s, toricMonomial y (a i) := by
  rw [← toricChar_apply, map_sum, toMul_sum]
  simp only [toricChar_apply]

/-- **Theorem 11.58.1, Step 2, the joint monomials** (Volume 9 of the handbook). For `c = (c', c'')` the monomial `Θ^c` in the parameters `x` and the radicals `θ` is `x^(c') θ^(c'')`. -/
theorem toricMonomial_append {m r : ℕ} (x : Fin m → G) (θ : Fin r → G) (c : Fin (m + r) → ℤ) :
    toricMonomial (Fin.append x θ) c =
      toricMonomial x (fun i => c (Fin.castAdd r i)) *
        toricMonomial θ (fun i => c (Fin.natAdd m i)) := by
  simp only [toricMonomial, Fin.prod_univ_add, Fin.append_left, Fin.append_right]

/-- **Theorem 11.58.1, Step 2, the old variables** (Volume 9 of the handbook). Let `P` be the matrix with the rows `β_1, ..., β_m, r_1, ..., r_r`, and let `Q P = 1`. Put `X_l = Θ^(P l)`, so that `X = (x''', ζ)`. Then each `Θ_i` is the monomial `X^(Q i)`. For `i ≤ m` this is `x_i = x'''^(b(e_i)) ζ^(c(e_i))`, and for the other `i` it is the same form for `θ_i`. -/
theorem eq_toricMonomial_chart {n : ℕ} (Θ : Fin n → G) {P Q : Matrix (Fin n) (Fin n) ℤ}
    (hQP : Q * P = 1) (i : Fin n) :
    Θ i = toricMonomial (fun l => toricMonomial Θ (P l)) (Q i) := by
  have h := toricMonomial_eq_chart Θ hQP (Pi.single i 1)
  rw [toricMonomial_single] at h
  rw [h, toricMonomial]
  simp only [single_vecMul_eq]

/-- **Theorem 11.58.1, Step 2, the powers of the radicals** (Volume 9 of the handbook). Let `θ_i ^ n_i = x^(a_i) u_i` and `n_i k_i = N`. Then `(θ^c)^N = x^(∑_i k_i c_i a_i) ∏_i u_i ^ (k_i c_i)`. -/
theorem pow_toricMonomial_kummer {m r : ℕ} {x : Fin m → G} {θ u : Fin r → G} {n k : Fin r → ℕ}
    {a : Fin r → Fin m → ℤ} (hθ : ∀ i, θ i ^ n i = toricMonomial x (a i) * u i) {N : ℕ}
    (hN : ∀ i, n i * k i = N) (c : Fin r → ℤ) :
    toricMonomial θ c ^ N =
      toricMonomial x (∑ i, ((k i : ℤ) * c i) • a i) * ∏ i, u i ^ ((k i : ℤ) * c i) := by
  rw [toricMonomial_sum, ← Finset.prod_mul_distrib]
  show (∏ i, θ i ^ c i) ^ N = _
  rw [← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [toricMonomial_zsmul, ← mul_zpow, ← hθ i, ← zpow_natCast (θ i ^ c i) N,
    ← zpow_natCast (θ i) (n i), ← zpow_mul, ← zpow_mul, ← hN i]
  congr 1
  push_cast
  ring

/-- **Theorem 11.58.1, Step 2, the units of the kernel** (Volume 9 of the handbook). Let `ζ = Θ^ρ` with `ρ = (ρ', ρ'')`. Then `ζ^N = x^(A) ω` with `A = N ρ' + ∑_i k_i ρ''_i a_i` and `ω = ∏_i u_i ^ (k_i ρ''_i)`. -/
theorem zeta_pow_eq {m r : ℕ} {x : Fin m → G} {θ u : Fin r → G} {n k : Fin r → ℕ}
    {a : Fin r → Fin m → ℤ} (hθ : ∀ i, θ i ^ n i = toricMonomial x (a i) * u i) {N : ℕ}
    (hN : ∀ i, n i * k i = N) (ρ : Fin (m + r) → ℤ) :
    toricMonomial (Fin.append x θ) ρ ^ N =
      toricMonomial x ((N : ℤ) • (fun i => ρ (Fin.castAdd r i)) +
        ∑ i, ((k i : ℤ) * ρ (Fin.natAdd m i)) • a i) *
        ∏ i, u i ^ ((k i : ℤ) * ρ (Fin.natAdd m i)) := by
  rw [toricMonomial_append, mul_pow, pow_toricMonomial_kummer hθ hN, toricMonomial_add,
    toricMonomial_zsmul, zpow_natCast, mul_assoc]

/-- **Theorem 11.58.1, Step 2, `A = 0`** (Volume 9 of the handbook). Let `w` be a homomorphism, for example the valuation, that is injective on the monomials in `x`. If `ζ^N = x^A ω` with `w(ζ) = w(ω) = 1`, then `A = 0` and `ζ^N = ω`. -/
theorem exponent_eq_zero {H : Type*} [DivisionCommMonoid H] {m : ℕ} (w : G →* H)
    {x : Fin m → G} (hinj : ∀ A, w (toricMonomial x A) = 1 → A = 0) {ζ ω : G} {N : ℕ}
    {A : Fin m → ℤ} (h : ζ ^ N = toricMonomial x A * ω) (hζ : w ζ = 1) (hω : w ω = 1) :
    A = 0 ∧ ζ ^ N = ω := by
  have hA : w (toricMonomial x A) = 1 := by
    have h1 := congrArg w h
    rw [map_pow, hζ, one_pow, map_mul, hω, mul_one] at h1
    exact h1.symm
  have hA0 := hinj A hA
  refine ⟨hA0, ?_⟩
  rw [h, hA0]
  simp [toricMonomial]

/-- **Theorem 11.58.1, Step 2** (Volume 9 of the handbook). Let `θ_i ^ n_i = x^(a_i) u_i` with `w(u_i) = 1`, let `n_i k_i = N`, and let `w` be injective on the monomials in `x`. If `ζ = Θ^ρ` has `w(ζ) = 1`, that is, `ρ` lies in the kernel `Λ` of `w_1`, then `ζ^N = ∏_i u_i ^ (k_i ρ''_i)`, a unit. -/
theorem zeta_pow_eq_unit {H : Type*} [DivisionCommMonoid H] {m r : ℕ} (w : G →* H)
    {x : Fin m → G} (hinj : ∀ A, w (toricMonomial x A) = 1 → A = 0) {θ u : Fin r → G}
    {n k : Fin r → ℕ} {a : Fin r → Fin m → ℤ}
    (hθ : ∀ i, θ i ^ n i = toricMonomial x (a i) * u i) {N : ℕ} (hN : ∀ i, n i * k i = N)
    (hu : ∀ i, w (u i) = 1) {ρ : Fin (m + r) → ℤ} (hζ : w (toricMonomial (Fin.append x θ) ρ) = 1) :
    toricMonomial (Fin.append x θ) ρ ^ N = ∏ i, u i ^ ((k i : ℤ) * ρ (Fin.natAdd m i)) :=
  (exponent_eq_zero w hinj (zeta_pow_eq hθ hN ρ) hζ (by
    rw [map_prod]
    exact Finset.prod_eq_one fun i _ => by rw [map_zpow, hu i, one_zpow])).2

end Monomials

/-! ### The ideal of the chart (Theorem 11.58.1, Step 3) -/

section Ideals

variable {A : Type*} [CommRing A]

/-- **Theorem 11.58.1, Step 3, the parameters** (Volume 9 of the handbook). If `W` is a unit and `Z^b` lies in the ideal `I` of the elements `g`, then `h = x W - Z^b W'` and `x` give the same ideal modulo `I`. The relations `h_(m+l) = W_l^N - ω_l` are `Singularity.T7KummerChart.span_kummer_unit_sup`. -/
theorem span_toric_sup {I : Ideal A} {x W W' Zb : A} (hW : IsUnit W) (hZ : Zb ∈ I) :
    Ideal.span {x * W - Zb * W'} ⊔ I = Ideal.span {x} ⊔ I :=
  span_singleton_sup_eq hW (by
    have e : x * W - Zb * W' - W * x = -(Zb * W') := by ring
    rw [e]
    exact I.neg_mem (I.mul_mem_right _ hZ))

end Ideals

/-! ### The log vectors (Theorem 11.58.1, Step 4) -/

section LogVector

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- The action of a matrix over `R` on a vector of elements of an `R`-module, for example a column of forms. -/
def mulVecM {κ ι : Type*} [Fintype ι] (X : Matrix κ ι R) (u : ι → M) : κ → M :=
  fun i => ∑ j, X i j • u j

variable {κ ι : Type*} [Fintype ι]

theorem mulVecM_add (X : Matrix κ ι R) (u u' : ι → M) :
    mulVecM X (u + u') = mulVecM X u + mulVecM X u' := by
  funext i
  simp [mulVecM, smul_add, Finset.sum_add_distrib]

theorem mulVecM_smul (c : R) (X : Matrix κ ι R) (u : ι → M) :
    mulVecM X (c • u) = c • mulVecM X u := by
  funext i
  simp only [mulVecM, Pi.smul_apply, Finset.smul_sum, smul_smul, mul_comm]

theorem smul_mulVecM (c : R) (X : Matrix κ ι R) (u : ι → M) :
    mulVecM (c • X) u = c • mulVecM X u := by
  funext i
  simp only [mulVecM, Matrix.smul_apply, smul_eq_mul, Pi.smul_apply, Finset.smul_sum, smul_smul]

theorem sub_mulVecM (X Y : Matrix κ ι R) (u : ι → M) :
    mulVecM (X - Y) u = mulVecM X u - mulVecM Y u := by
  funext i
  simp [mulVecM, sub_smul, Finset.sum_sub_distrib]

theorem mulVecM_mulVecM {ι' : Type*} [Fintype ι'] (X : Matrix κ ι R) (Y : Matrix ι ι' R)
    (u : ι' → M) : mulVecM X (mulVecM Y u) = mulVecM (X * Y) u := by
  funext i
  simp only [mulVecM, Matrix.mul_apply, Finset.smul_sum, smul_smul, Finset.sum_smul]
  exact Finset.sum_comm

theorem one_mulVecM [DecidableEq ι] (u : ι → M) : mulVecM (1 : Matrix ι ι R) u = u := by
  funext i
  simp [mulVecM, Matrix.one_apply, ite_smul]

theorem mulVecM_smul_const (X : Matrix κ ι R) (a : ι → R) (w : M) :
    mulVecM X (fun j => a j • w) = fun i => (X *ᵥ a) i • w := by
  funext i
  simp [mulVecM, Matrix.mulVec, dotProduct, smul_smul, Finset.sum_smul]

/-- **Theorem 11.58.1, Step 4, the forms** (Volume 9 of the handbook). Let `u` be the column of the forms `dx_i / x_i` and `u'''` the column of the forms `dx'''_j / x'''_j`. If `u = B u''' + c C (A u + a dt)` with `c = 1/N`, and `G (1 - c C A) = 1`, then `u = G B u''' + c G C a dt`. -/
theorem toric_forms_solve [DecidableEq ι] {τ : Type*} [Fintype τ] {u u''' : ι → M} {dt : M}
    {B G : Matrix ι ι R} {C : Matrix ι τ R} {A : Matrix τ ι R} {a : τ → R} {c : R}
    (hu : u = mulVecM B u''' + c • mulVecM C (mulVecM A u + fun l => a l • dt))
    (hG : G * (1 - c • (C * A)) = 1) :
    u = mulVecM (G * B) u''' + fun i => (c * ((G * C) *ᵥ a) i) • dt := by
  have h1 : mulVecM (1 - c • (C * A)) u =
      mulVecM B u''' + c • mulVecM C (fun l => a l • dt) := by
    rw [sub_mulVecM, one_mulVecM, smul_mulVecM, ← mulVecM_mulVecM]
    nth_rewrite 1 [hu]
    rw [mulVecM_add, smul_add]
    abel
  have h2 := congrArg (mulVecM G) h1
  rw [mulVecM_mulVecM, hG, one_mulVecM, mulVecM_add, mulVecM_smul, mulVecM_mulVecM,
    mulVecM_mulVecM, mulVecM_smul_const] at h2
  rw [h2]
  congr 1
  funext i
  simp [smul_smul]

/-- The matrix `M` of Theorem 11.58.1, Step 4, on the index set `ι ⊕ Unit`, where the last index is the form `dt`. Its first block is `Bᵀ Gᵀ`, and its last row is `c aᵀ Cᵀ Gᵀ` followed by `1`. -/
def toricMatrix {τ : Type*} [Fintype τ] (G B : Matrix ι ι R) (C : Matrix ι τ R) (a : τ → R)
    (c : R) : Matrix (ι ⊕ Unit) (ι ⊕ Unit) R :=
  fromBlocks (G * B)ᵀ 0 (Matrix.of fun _ i => c * ((G * C) *ᵥ a) i) 1

/-- **Theorem 11.58.1, Step 4, the determinant** (Volume 9 of the handbook). `det M = det B · det G`. -/
theorem det_toricMatrix [DecidableEq ι] {τ : Type*} [Fintype τ] (G B : Matrix ι ι R)
    (C : Matrix ι τ R) (a : τ → R) (c : R) : (toricMatrix G B C a c).det = B.det * G.det := by
  rw [toricMatrix, det_fromBlocks_zero₁₂, det_one, mul_one, det_transpose, det_mul, mul_comm]

/-- **Theorem 11.58.1, Step 4, the new log vector** (Volume 9 of the handbook). If `u = G B u''' + c G C a dt`, then for each log vector `ψ = (φ, φ_(m+1))` we have `∑ ψ_l ω_l = ∑ (M ψ)_l ω'''_l`, where `ω = (u, dt)` and `ω''' = (u''', dt)`. So the new log vector is `M ψ`. -/
theorem toric_logVector [DecidableEq ι] {τ : Type*} [Fintype τ] {u u''' : ι → M} {dt : M}
    {G B : Matrix ι ι R} {C : Matrix ι τ R} {a : τ → R} {c : R}
    (hu : u = mulVecM (G * B) u''' + fun i => (c * ((G * C) *ᵥ a) i) • dt)
    (ψ : ι ⊕ Unit → R) :
    ∑ l, ψ l • Sum.elim u (fun _ => dt) l =
      ∑ l, (toricMatrix G B C a c *ᵥ ψ) l • Sum.elim u''' (fun _ => dt) l := by
  subst hu
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, toricMatrix, fromBlocks_mulVec]
  simp only [Sum.elim_inl, Sum.elim_inr, zero_mulVec, add_zero, one_mulVec, Function.comp_apply,
    Pi.add_apply, Finset.univ_unique, Finset.sum_singleton, mulVecM, smul_add, Finset.smul_sum,
    smul_smul, mulVec, dotProduct, transpose_apply, of_apply, add_smul, Finset.sum_smul,
    Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  simp only [mul_comm, mul_left_comm, add_assoc]

/-- **Theorem 11.58.1, Step 4, `det(1 - X)` is a unit** (Volume 9 of the handbook). If the entries of `X` lie in the maximal ideal of a local ring, then `det(1 - X)` is a unit, since its residue is `1`. -/
theorem isUnit_det_one_sub [IsLocalRing R] [DecidableEq ι] {X : Matrix ι ι R}
    (hX : ∀ i j, X i j ∈ IsLocalRing.maximalIdeal R) : IsUnit (1 - X).det := by
  rw [← IsLocalRing.residue_ne_zero_iff_isUnit, RingHom.map_det]
  have h : (IsLocalRing.residue R).mapMatrix (1 - X) = 1 := by
    ext i j
    have h0 := (IsLocalRing.residue_eq_zero_iff (X i j)).mpr (hX i j)
    by_cases hij : i = j
    · subst hij
      simp [h0]
    · simp [one_apply_ne hij, h0]
  rw [h, det_one]
  exact one_ne_zero

/-- **Theorem 11.58.1, Step 4** (Volume 9 of the handbook). Let `R` be a local ring, and let the forms satisfy `u = B u''' + c C (A u + a dt)`, where the entries of `A` lie in the maximal ideal and `det B` is a unit. Then there is a matrix `M` over `R` with a unit determinant such that the log vector `ψ` in the forms `(u, dt)` becomes `M ψ` in the forms `(u''', dt)`. -/
theorem exists_toricMatrix [IsLocalRing R] [DecidableEq ι] {τ : Type*} [Fintype τ]
    {u u''' : ι → M} {dt : M} {B : Matrix ι ι R} {C : Matrix ι τ R} {A : Matrix τ ι R}
    {a : τ → R} {c : R}
    (hu : u = mulVecM B u''' + c • mulVecM C (mulVecM A u + fun l => a l • dt))
    (hA : ∀ l i, A l i ∈ IsLocalRing.maximalIdeal R) (hB : IsUnit B.det) :
    ∃ T : Matrix (ι ⊕ Unit) (ι ⊕ Unit) R, IsUnit T.det ∧ ∀ ψ : ι ⊕ Unit → R,
      ∑ l, ψ l • Sum.elim u (fun _ => dt) l =
        ∑ l, (T *ᵥ ψ) l • Sum.elim u''' (fun _ => dt) l := by
  have hX : ∀ i j, (c • (C * A)) i j ∈ IsLocalRing.maximalIdeal R := fun i j => by
    simp only [Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul]
    exact Ideal.mul_mem_left _ _ (Ideal.sum_mem _ fun l _ => Ideal.mul_mem_left _ _ (hA l j))
  have hdet := isUnit_det_one_sub hX
  obtain ⟨G, hG, hGdet⟩ : ∃ G : Matrix ι ι R, G * (1 - c • (C * A)) = 1 ∧ IsUnit G.det :=
    ⟨_, nonsing_inv_mul _ hdet, isUnit_nonsing_inv_det _ hdet⟩
  refine ⟨toricMatrix G B C a c, ?_, toric_logVector (toric_forms_solve hu hG)⟩
  rw [det_toricMatrix]
  exact hB.mul hGdet

/-- **Theorem 11.58.1, Step 4, the roots of the units** (Volume 9 of the handbook). If `ζ^N = ω` and `c N = 1`, then `dζ / ζ = c dω / ω`. -/
theorem logForm_eq_of_pow_eq {R' K M' : Type*} [CommRing R'] [Field K] [Algebra R' K]
    [AddCommGroup M'] [Module K M'] [Module R' M'] (D : Derivation R' K M') {ζ ω : K}
    (hζ : ζ ≠ 0) {N : ℕ} (h : ζ ^ N = ω) {c : K} (hc : c * N = 1) :
    logForm D ζ = c • logForm D ω := by
  have h1 := logForm_zpow D (Units.mk0 ζ hζ) N
  simp only [zpow_natCast, Units.val_pow_eq_pow_val, Units.val_mk0] at h1
  rw [h] at h1
  rw [h1, natCast_zsmul, ← Nat.cast_smul_eq_nsmul K, smul_smul, hc, one_smul]

end LogVector

/-! ### The index of the value groups (Theorem 11.58.1, part 3, and Lemma 11.58.3) -/

section Index

variable {Γ : Type*} [AddCommGroup Γ]

/-- **Theorem 11.58.1, part 3, and Lemma 11.58.3, part 2, the index** (Volume 9 of the handbook). Let `H ≤ Γ`, and let `g_1, ..., g_r ∈ Γ` with `n_i g_i ∈ H`, such that `Γ = H + ∑_i ℤ g_i`. Then the index `(Γ : H)` divides `n_1 ⋯ n_r`, because `Γ / H` is a quotient of `⊕_i ℤ / n_i`. -/
theorem index_dvd_prod (H : AddSubgroup Γ) {r : ℕ} (g : Fin r → Γ) (n : Fin r → ℕ)
    (hn : ∀ i, n i • g i ∈ H) (hgen : ∀ γ, ∃ c : Fin r → ℤ, γ - ∑ i, c i • g i ∈ H) :
    H.index ∣ ∏ i, n i := by
  let f : ∀ i, ZMod (n i) →+ Γ ⧸ H := fun i =>
    ZMod.lift (n i) ⟨zmultiplesHom _ (QuotientAddGroup.mk (g i)), by
      rw [zmultiplesHom_apply, natCast_zsmul, ← QuotientAddGroup.mk_nsmul,
        QuotientAddGroup.eq_zero_iff]
      exact hn i⟩
  let F : (∀ i, ZMod (n i)) →+ Γ ⧸ H :=
    ∑ i, (f i).comp (Pi.evalAddMonoidHom (fun i => ZMod (n i)) i)
  have hF : Function.Surjective F := by
    intro q
    obtain ⟨γ, rfl⟩ := QuotientAddGroup.mk_surjective q
    obtain ⟨c, hc⟩ := hgen γ
    refine ⟨fun i => (c i : ZMod (n i)), ?_⟩
    have e : (QuotientAddGroup.mk γ : Γ ⧸ H) = QuotientAddGroup.mk' H (∑ i, c i • g i) := by
      rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_iff_sub_mem]
      exact hc
    rw [e, map_sum]
    simp only [F, f, AddMonoidHom.finsetSum_apply, AddMonoidHom.comp_apply,
      Pi.evalAddMonoidHom_apply, ZMod.lift_coe, zmultiplesHom_apply, map_zsmul,
      QuotientAddGroup.mk'_apply]
  have h1 := AddSubgroup.card_dvd_of_surjective hF
  rw [Nat.card_pi] at h1
  simp only [Nat.card_zmod] at h1
  exact h1

/-- **Theorem 11.58.1, part 3, prime to `p`** (Volume 9 of the handbook). If no `n_i` is divisible by the prime `p`, then `n_1 ⋯ n_r` is not divisible by `p`. -/
theorem not_dvd_prod {p : ℕ} (hp : p.Prime) {r : ℕ} {n : Fin r → ℕ} (hn : ∀ i, ¬ p ∣ n i) :
    ¬ p ∣ ∏ i, n i := by
  rw [Prime.dvd_finsetProd_iff hp.prime]
  rintro ⟨i, -, hi⟩
  exact hn i hi

/-- **Lemma 11.58.3, part 3, upward** (Volume 9 of the handbook). Let `e Γ ⊆ H` with `e` prime to `p`. If `H` is `p`-divisible, then `Γ` is `p`-divisible. The downward direction is `Singularity.T7KummerChart.exists_nsmul_eq_of_coprime`. -/
theorem exists_nsmul_eq_of_coprime_of_le {p e : ℕ} (hpe : Nat.Coprime p e) (H : AddSubgroup Γ)
    (hH : ∀ γ ∈ H, ∃ δ ∈ H, p • δ = γ) (he : ∀ γ : Γ, e • γ ∈ H) :
    ∀ γ : Γ, ∃ δ, p • δ = γ := by
  intro γ
  obtain ⟨δ, -, hδ⟩ := hH (e • γ) (he γ)
  have hδ' : (p : ℤ) • δ = (e : ℤ) • γ := by rw [natCast_zsmul, natCast_zsmul, hδ]
  have h1 : (1 : ℤ) = p * p.gcdA e + e * p.gcdB e := by
    have h := Nat.gcd_eq_gcd_ab p e
    rw [hpe] at h
    exact_mod_cast h
  refine ⟨p.gcdA e • γ + p.gcdB e • δ, ?_⟩
  rw [← natCast_zsmul, smul_add, smul_smul, smul_comm (p : ℤ) (p.gcdB e) δ, hδ', smul_smul,
    ← add_smul, mul_comm (p.gcdB e), ← h1, one_smul]

/-- **Lemma 11.58.3, part 3** (Volume 9 of the handbook). Let `e Γ ⊆ H` with `e` prime to `p`. Then `Γ` is `p`-divisible if and only if `H` is `p`-divisible. -/
theorem pDivisible_iff_of_coprime {p e : ℕ} (hpe : Nat.Coprime p e) (H : AddSubgroup Γ)
    (he : ∀ γ : Γ, e • γ ∈ H) :
    (∀ γ : Γ, ∃ δ, p • δ = γ) ↔ ∀ γ ∈ H, ∃ δ ∈ H, p • δ = γ :=
  ⟨fun hG => exists_nsmul_eq_of_coprime hpe hG H he,
    fun hH => exists_nsmul_eq_of_coprime_of_le hpe H hH he⟩

end Index

/-! ### Tame extensions and the henselization (Proposition 11.58.5) -/

section Henselization

/-- **Proposition 11.58.5, part 1, `a = 0`** (Volume 9 of the handbook). If `p^a e` is not divisible by the prime `p`, then `a = 0`. Here `p^a e = [E^h : E_1^h]` by the theorem of Ostrowski, which is not in Lean. -/
theorem eq_zero_of_not_dvd_pow_mul {p a e : ℕ} (h : ¬ p ∣ p ^ a * e) : a = 0 := by
  by_contra ha
  exact h (Dvd.dvd.mul_right (dvd_pow_self p ha) e)

/-- **Proposition 11.58.5, part 2** (Volume 9 of the handbook). Let `W ≤ Γ_1 ≤ Γ` be groups with `e Γ ⊆ Γ_1` for some `e` prime to `p`, and let `n γ ∈ W` with `n ≥ 1`. Then `γ = γ_1 + γ'` with `γ_1 ∈ Γ_1` and `N' γ' ∈ W` for some `N' ≥ 1` prime to `p`. -/
theorem exists_tame_decomposition {Γ : Type*} [AddCommGroup Γ] {p e : ℕ} (hp : p.Prime)
    (hpe : Nat.Coprime p e) (W Γ₁ : AddSubgroup Γ) (hW : W ≤ Γ₁) (he : ∀ γ : Γ, e • γ ∈ Γ₁)
    {γ : Γ} {n : ℕ} (hn : n ≠ 0) (hγ : n • γ ∈ W) :
    ∃ γ₁ ∈ Γ₁, ∃ γ' : Γ, ∃ N' : ℕ, N' ≠ 0 ∧ ¬ p ∣ N' ∧ N' • γ' ∈ W ∧ γ = γ₁ + γ' := by
  obtain ⟨a, N', hN', rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn p hp.ne_one
  have hcop : Nat.Coprime (p ^ a) N' :=
    Nat.Coprime.pow_left a ((Nat.Prime.coprime_iff_not_dvd hp).mpr hN')
  have h1 : (1 : ℤ) = (p ^ a : ℕ) * (p ^ a).gcdA N' + N' * (p ^ a).gcdB N' := by
    have h := Nat.gcd_eq_gcd_ab (p ^ a) N'
    rw [hcop] at h
    exact_mod_cast h
  have hγ' : ((p ^ a * N' : ℕ) : ℤ) • γ ∈ W := by rw [natCast_zsmul]; exact hγ
  refine ⟨((p ^ a).gcdB N' * N') • γ, ?_, ((p ^ a).gcdA N' * (p ^ a : ℕ)) • γ, N', ?_, hN', ?_, ?_⟩
  · have hpa : ((p ^ a : ℕ) : ℤ) • (((p ^ a).gcdB N' * N') • γ) ∈ Γ₁ := by
      apply hW
      have e1 : ((p ^ a : ℕ) : ℤ) • (((p ^ a).gcdB N' * N') • γ) =
          (p ^ a).gcdB N' • (((p ^ a * N' : ℕ) : ℤ) • γ) := by
        rw [smul_smul, smul_smul]
        congr 1
        push_cast
        ring
      rw [e1]
      exact W.zsmul_mem hγ' _
    have hee : (e : ℤ) • (((p ^ a).gcdB N' * N') • γ) ∈ Γ₁ := by
      rw [natCast_zsmul]
      exact he _
    have hcop2 : Nat.Coprime (p ^ a) e := Nat.Coprime.pow_left a hpe
    have h2 : (1 : ℤ) = (p ^ a : ℕ) * (p ^ a).gcdA e + e * (p ^ a).gcdB e := by
      have h := Nat.gcd_eq_gcd_ab (p ^ a) e
      rw [hcop2] at h
      exact_mod_cast h
    have e2 : ((p ^ a).gcdB N' * N') • γ =
        (p ^ a).gcdA e • (((p ^ a : ℕ) : ℤ) • (((p ^ a).gcdB N' * N') • γ)) +
          (p ^ a).gcdB e • ((e : ℤ) • (((p ^ a).gcdB N' * N') • γ)) := by
      rw [smul_smul, smul_smul ((p ^ a).gcdB e), ← add_smul, mul_comm ((p ^ a).gcdA e),
        mul_comm ((p ^ a).gcdB e), ← h2, one_smul]
    rw [e2]
    exact Γ₁.add_mem (Γ₁.zsmul_mem hpa _) (Γ₁.zsmul_mem hee _)
  · rintro rfl
    exact hN' (dvd_zero p)
  · have e3 : N' • (((p ^ a).gcdA N' * (p ^ a : ℕ)) • γ) =
        (p ^ a).gcdA N' • (((p ^ a * N' : ℕ) : ℤ) • γ) := by
      rw [← natCast_zsmul, smul_smul, smul_smul]
      congr 1
      push_cast
      ring
    rw [e3]
    exact W.zsmul_mem hγ' _
  · rw [← add_smul, mul_comm ((p ^ a).gcdB N'), mul_comm ((p ^ a).gcdA N'), add_comm, ← h1,
      one_smul]

/-- **Exercise 2 of Section 11.58** (Volume 9 of the handbook). For `p = 3`, `W = ℤ`, `Γ_1 = ℤ/3` and `γ = 1/6`, the proof of Proposition 11.58.5, part 2, gives `γ = -1/3 + 1/2`, with `γ_1 = -1/3 ∈ Γ_1` and `N' = 2`, `2 · (1/2) = 1 ∈ W`. -/
theorem exercise_tame_decomposition :
    (1 / 6 : ℚ) = (-1 : ℤ) * (1 / 3) + 1 / 2 ∧ (2 : ℚ) * (1 / 2) = (1 : ℤ) ∧ ¬ 3 ∣ 2 := by
  refine ⟨by norm_num, by norm_num, by decide⟩

/-- **Proposition 11.58.5, part 3, the radicals** (Volume 9 of the handbook). Let `y^n = g (1 + ε)` and `ρ^n = 1 + ε` with `ρ ≠ 0`. Then `θ = y / ρ` has `θ^n = g`. Here `g = c x^a`, and `ρ` is the root with the residue `1` in the henselization, which is not in Lean. -/
theorem pow_div_eq_of_pow_eq {K : Type*} [Field K] {y ρ g ε : K} {n : ℕ}
    (hy : y ^ n = g * (1 + ε)) (hρ : ρ ^ n = 1 + ε) (hρ0 : ρ ≠ 0) : (y / ρ) ^ n = g := by
  have h : (1 + ε) ≠ 0 := by
    rw [← hρ]
    exact pow_ne_zero n hρ0
  rw [div_pow, hy, hρ, mul_div_assoc, div_self h, mul_one]

end Henselization

/-! ### Kummer towers with monomial radicands (Corollary 11.58.6) -/

section Tower

/-- **Corollary 11.58.6, the log vectors along the tower** (Volume 9 of the handbook). If `ψ_1 = M_1 ψ_0` and `ψ_2 = M_2 ψ_1` with unit determinants, then `ψ_2 = (M_2 M_1) ψ_0`, and `det(M_2 M_1)` is a unit. -/
theorem logVector_trans {R : Type*} [CommRing R] {κ : Type*} [Fintype κ] [DecidableEq κ]
    {M₁ M₂ : Matrix κ κ R} {ψ₀ ψ₁ ψ₂ : κ → R} (h₁ : ψ₁ = M₁ *ᵥ ψ₀) (h₂ : ψ₂ = M₂ *ᵥ ψ₁)
    (hM₁ : IsUnit M₁.det) (hM₂ : IsUnit M₂.det) :
    ψ₂ = (M₂ * M₁) *ᵥ ψ₀ ∧ IsUnit (M₂ * M₁).det := by
  refine ⟨by rw [h₂, h₁, mulVec_mulVec], ?_⟩
  rw [det_mul]
  exact hM₂.mul hM₁

/-- **Corollary 11.58.6, the radicands** (Volume 9 of the handbook). If the old parameters `x'` and the radicals `θ_j` with `j < i` are Laurent monomials in `X` times units of `A`, then so is the radicand `x'^a v ∏_(j < i) θ_j ^ (c_j)` for a unit `v`. So Theorem 11.58.1 applies at each step of the tower. -/
theorem isUnitMonomial_tower_radicand {k L : Type*} [Field k] [Field L] [Algebra k L]
    {ι : Type*} [Fintype ι] {A : Subalgebra k L} {X : ι → L} (hX : ∀ i, X i ≠ 0) {m q : ℕ}
    {x' : Fin m → L} (hx' : ∀ l, IsUnitMonomial A X (x' l)) {θ : Fin q → L}
    (hθ : ∀ j, IsUnitMonomial A X (θ j)) {v : A} (hv : IsUnit v) (a : Fin m → ℤ)
    (c : Fin q → ℤ) :
    IsUnitMonomial A X (laurentMonomial x' a * (v : L) * laurentMonomial θ c) :=
  ((IsUnitMonomial.laurentMonomial_of hX hx' a).mul hX (IsUnitMonomial.of_isUnit hv)).mul hX
    (IsUnitMonomial.laurentMonomial_of hX hθ c)

/-- **Corollary 11.58.6, the degree of one step** (Volume 9 of the handbook). If `θ^n = s ∈ F` with `n ≥ 1`, then `[F(θ) : F] ≤ n`. -/
theorem finrank_adjoin_le_of_pow_eq {F L : Type*} [Field F] [Field L] [Algebra F L] {n : ℕ}
    (hn : 0 < n) {θ : L} {s : F} (hθ : θ ^ n = algebraMap F L s) :
    Module.finrank F (IntermediateField.adjoin F {θ}) ≤ n := by
  have hm : (X ^ n - C s).Monic := monic_X_pow_sub_C s hn.ne'
  have hroot : aeval θ (X ^ n - C s) = 0 := by simp [hθ]
  have hint : IsIntegral F θ := ⟨_, hm, by rwa [aeval_def] at hroot⟩
  rw [IntermediateField.adjoin.finrank hint]
  have h := minpoly.min F θ hm hroot
  rw [degree_X_pow_sub_C hn] at h
  exact natDegree_le_of_degree_le h

variable {R K : Type*} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]

/-- **Corollary 11.58.6, the criterion of Eisenstein** (Volume 9 of the handbook). If `x` is a prime element of `R` and `n ≥ 1`, then `X^n - x` is an Eisenstein polynomial for the prime ideal `(x)`. -/
theorem isEisensteinAt_X_pow_sub_C {x : R} (hx : Prime x) {n : ℕ} (hn : 0 < n) :
    (X ^ n - C x : R[X]).IsEisensteinAt (Ideal.span {x}) := by
  have hm : (X ^ n - C x : R[X]).Monic := monic_X_pow_sub_C x hn.ne'
  have hd : (X ^ n - C x : R[X]).natDegree = n := natDegree_X_pow_sub_C
  refine ⟨?_, ?_, ?_⟩
  · rw [hm.leadingCoeff, Ideal.mem_span_singleton]
    exact fun h => hx.not_isUnit (isUnit_of_dvd_one h)
  · intro k hk
    rw [hd] at hk
    rw [coeff_sub, coeff_X_pow, coeff_C, ite_eq_right hk.ne]
    split_ifs
    · rw [zero_sub]
      exact neg_mem (Ideal.mem_span_singleton_self x)
    · rw [sub_zero]
      exact zero_mem _
  · rw [coeff_sub, coeff_X_pow, coeff_C, ite_eq_right hn.ne, ite_eq_left rfl, zero_sub,
      Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    rintro ⟨r, hr⟩
    have h0 : x * (1 + x * r) = 0 := by linear_combination (-1 : R) * hr
    rcases mul_eq_zero.mp h0 with h | h
    · exact hx.ne_zero h
    · have h1 : x * -r = 1 := by linear_combination (-1 : R) * h
      exact hx.not_isUnit ⟨⟨x, -r, h1, by rw [mul_comm]; exact h1⟩, rfl⟩

/-- **Corollary 11.58.6, the degree `n`** (Volume 9 of the handbook). Let `R` be an integrally closed domain with the fraction field `K`, for example a regular local ring, and let `x` be a prime element of `R`. Then `X^n - x` is irreducible over `K`. -/
theorem irreducible_X_pow_sub_C_of_prime [IsIntegrallyClosed R] {x : R} (hx : Prime x) {n : ℕ}
    (hn : 0 < n) : Irreducible (X ^ n - C (algebraMap R K x)) := by
  have hm : (X ^ n - C x : R[X]).Monic := monic_X_pow_sub_C x hn.ne'
  have hirr : Irreducible (X ^ n - C x : R[X]) :=
    (isEisensteinAt_X_pow_sub_C hx hn).irreducible
      ((Ideal.span_singleton_prime hx.ne_zero).mpr hx) hm.isPrimitive
      (by rw [natDegree_X_pow_sub_C]; exact hn)
  have h := (hm.irreducible_iff_irreducible_map_fraction_map (K := K)).mp hirr
  simpa [Polynomial.map_sub, Polynomial.map_pow, map_X, map_C] using h

/-- **Corollary 11.58.6, each degree prime to `p` occurs** (Volume 9 of the handbook). Let `R` be an integrally closed domain with the fraction field `K`, and let `x` be a prime element of `R`. If `θ^n = x` with `n ≥ 1`, then `[K(θ) : K] = n`. In the handbook `R = R'` is a regular local ring, so a factorial ring, and `x = x'_1`. -/
theorem finrank_adjoin_of_prime [IsIntegrallyClosed R] {L : Type*} [Field L] [Algebra K L]
    {x : R} (hx : Prime x) {n : ℕ} (hn : 0 < n) {θ : L}
    (hθ : θ ^ n = algebraMap K L (algebraMap R K x)) :
    Module.finrank K (IntermediateField.adjoin K {θ}) = n := by
  have hirr := irreducible_X_pow_sub_C_of_prime (K := K) hx hn
  have hm : (X ^ n - C (algebraMap R K x)).Monic := monic_X_pow_sub_C _ hn.ne'
  have hroot : aeval θ (X ^ n - C (algebraMap R K x)) = 0 := by simp [hθ]
  have hint : IsIntegral K θ := ⟨_, hm, by rwa [aeval_def] at hroot⟩
  rw [IntermediateField.adjoin.finrank hint, ← minpoly.eq_of_irreducible_of_monic hirr hroot hm,
    natDegree_X_pow_sub_C]

end Tower

/-! ### Laurent polynomials on a line (Theorem 11.58.7 and Corollary 11.58.8) -/

section Line

/-- **Theorem 11.58.7, the Kummer form** (Volume 9 of the handbook). Write `z^s = x_2^(s_1) x_3^(s_2)` and `c = det(s_0, v)`. Then `x_2^c = (z^(s_0))^(v_2) (z^v)^(-s_(0,2))` and `x_3^c = (z^(s_0))^(-v_1) (z^v)^(s_(0,1))`. So `x_2` and `x_3` are roots of degree `c` of monomials in `z^(s_0)` and `y = z^v`. This replaces the elementary divisors of the handbook by the adjugate matrix. -/
theorem kummer_adjugate {G : Type*} [CommGroup G] (x₂ x₃ : G) (s v : Fin 2 → ℤ) :
    (x₂ ^ s 0 * x₃ ^ s 1) ^ v 1 * (x₂ ^ v 0 * x₃ ^ v 1) ^ (-s 1) =
        x₂ ^ (s 0 * v 1 - s 1 * v 0) ∧
      (x₂ ^ s 0 * x₃ ^ s 1) ^ (-v 0) * (x₂ ^ v 0 * x₃ ^ v 1) ^ s 0 =
        x₃ ^ (s 0 * v 1 - s 1 * v 0) := by
  constructor <;>
  · apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_zpow]
    module

variable {K : Type*} [Field K]

/-- **Theorem 11.58.7, the form of `Φ`** (Volume 9 of the handbook). With `Z = z^(s_0)` and `y = z^v` we have `z^(s_0 + j v) = Z y^j`, and `Φ = ∑_(j ∈ J) a_j Z y^j = a_(j_0) Z y^(j_0) (1 + μ)` with `μ = ∑_(j ≠ j_0) (a_j / a_(j_0)) y^(j - j_0)`. -/
theorem line_eq (J : Finset ℤ) (a : ℤ → K) (Z y : K) {j₀ : ℤ} (hj₀ : j₀ ∈ J) (ha : a j₀ ≠ 0)
    (hy : y ≠ 0) :
    ∑ j ∈ J, a j * Z * y ^ j =
      a j₀ * Z * y ^ j₀ * (1 + ∑ j ∈ J.erase j₀, a j / a j₀ * y ^ (j - j₀)) := by
  rw [← Finset.add_sum_erase J _ hj₀, mul_add, mul_one, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 : y ^ j₀ ≠ 0 := zpow_ne_zero _ hy
  rw [zpow_sub₀ hy]
  field_simp

/-- **Theorem 11.58.7, the value of `μ`** (Volume 9 of the handbook). If `ν(y) > 0`, the constants `a_j` have the value `0` and `j_0 = min J`, then `ν(μ) > 0`. -/
theorem valuation_line_tail_lt {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation K Γ₀) (J : Finset ℤ) (a : ℤ → K) {y : K} (hy : v y < 1) {j₀ : ℤ}
    (hj₀ : j₀ ∈ J) (hmin : ∀ j ∈ J, j₀ ≤ j) (ha : ∀ j ∈ J, v (a j) = 1) :
    v (∑ j ∈ J.erase j₀, a j / a j₀ * y ^ (j - j₀)) < 1 := by
  apply v.map_sum_lt one_ne_zero
  intro j hj
  have hjJ := Finset.mem_of_mem_erase hj
  have hpos : 0 < j - j₀ :=
    sub_pos.mpr (lt_of_le_of_ne (hmin j hjJ) (Finset.ne_of_mem_erase hj).symm)
  obtain ⟨n, hn⟩ : ∃ n : ℕ, j - j₀ = n := ⟨(j - j₀).toNat, (Int.toNat_of_nonneg hpos.le).symm⟩
  have hn0 : n ≠ 0 := by omega
  rw [hn, zpow_natCast, map_mul, map_div₀, ha j hjJ, ha j₀ hj₀, div_one, one_mul, map_pow]
  exact pow_lt_one₀ zero_le hy hn0

/-- **Theorem 11.58.7, the value of `Φ`** (Volume 9 of the handbook). If `Φ = g (1 + μ)` with `ν(μ) > 0`, then `ν(Φ) = ν(g)`. In particular `Φ ≠ 0` if `g ≠ 0`. -/
theorem valuation_mul_one_add {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation K Γ₀) {g μ : K} (hμ : v μ < 1) : v (g * (1 + μ)) = v g := by
  rw [map_mul, v.map_one_add_of_lt hμ, mul_one]

/-- If `ν(μ) > 0`, then `1 + μ ≠ 0`. -/
theorem one_add_ne_zero_of_lt {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation K Γ₀) {μ : K} (hμ : v μ < 1) : 1 + μ ≠ 0 := by
  intro h
  have h1 := v.map_one_add_of_lt hμ
  rw [h, map_zero] at h1
  exact zero_ne_one h1

/-- **Theorem 11.58.7, the radicand** (Volume 9 of the handbook). From `Φ = a_(j_0) Z y^(j_0) (1 + μ)` we get `z^(s_0) = Z = (Φ / a_(j_0)) y^(-j_0) (1 + μ)^(-1)`. -/
theorem line_solve {Φ Z y μ c : K} {j₀ : ℤ} (hΦ : Φ = c * Z * y ^ j₀ * (1 + μ)) (hc : c ≠ 0)
    (hy : y ≠ 0) (hμ : 1 + μ ≠ 0) : Z = Φ / c * y ^ (-j₀) * (1 + μ)⁻¹ := by
  have h1 : y ^ j₀ ≠ 0 := zpow_ne_zero _ hy
  rw [hΦ, zpow_neg]
  field_simp

/-- **Corollary 11.58.8, the binary forms** (Volume 9 of the handbook). With `s_0 = (n, 0)` and `v = (-1, 1)` the monomial `z^(s_0 + j v)` is `x_2^(n - j) x_3^j`. -/
theorem binary_term (x₂ x₃ : K) (n : ℕ) (j : ℤ) :
    x₂ ^ ((![(n : ℤ), 0] + j • ![-1, 1] : Fin 2 → ℤ) 0) *
        x₃ ^ ((![(n : ℤ), 0] + j • ![-1, 1] : Fin 2 → ℤ) 1) =
      x₂ ^ ((n : ℤ) - j) * x₃ ^ j := by
  simp [sub_eq_add_neg]

/-- **Corollary 11.58.8, the determinant** (Volume 9 of the handbook). `det(s_0, v) = n` for `s_0 = (n, 0)` and `v = (-1, 1)`. So it is prime to `p` when `n` is. -/
theorem det_binary (n : ℕ) : !![(n : ℤ), 0; -1, 1].det = n := by
  simp [det_fin_two]

/-- **Corollary 11.58.8, `J` is not empty** (Volume 9 of the handbook). If the binary form `Φ = ∑_(j ≤ n) a_j x_2^(n - j) x_3^j` is not `0`, then some `a_j` is not `0`. -/
theorem exists_coeff_ne_zero {n : ℕ} (a : ℕ → K) (x₂ x₃ : K)
    (hΦ : ∑ j ∈ Finset.range (n + 1), a j * x₂ ^ (n - j) * x₃ ^ j ≠ 0) : ∃ j ≤ n, a j ≠ 0 := by
  by_contra h
  apply hΦ
  refine Finset.sum_eq_zero fun j hj => ?_
  have h0 : a j = 0 := by
    by_contra h'
    exact h ⟨j, Nat.lt_succ_iff.mp (Finset.mem_range.mp hj), h'⟩
  rw [h0, zero_mul, zero_mul]

/-- **Exercise 3 of Section 11.58** (Volume 9 of the handbook). For `Φ = x_2 + x_3^2` we have `s_0 = (1, 0)`, `v = (-1, 2)` and `c = 2`. With `y = x_3^2 / x_2` we get `Φ = x_2 (1 + y)`, so `x_2 = Φ (1 + y)^(-1)` and `x_3^2 = Φ y (1 + y)^(-1)`. With `y' = x_2 / x_3^2` we get `x_2 = Φ y' (1 + y')^(-1)`. -/
theorem exercise_line_two {x₂ x₃ : K} (h₂ : x₂ ≠ 0) (h₃ : x₃ ≠ 0) (hΦ : x₂ + x₃ ^ 2 ≠ 0) :
    !![(1 : ℤ), 0; -1, 2].det = 2 ∧
      x₂ = (x₂ + x₃ ^ 2) * (1 + x₃ ^ 2 / x₂)⁻¹ ∧
      x₃ ^ 2 = (x₂ + x₃ ^ 2) * (x₃ ^ 2 / x₂) * (1 + x₃ ^ 2 / x₂)⁻¹ ∧
      x₂ = (x₂ + x₃ ^ 2) * (x₂ / x₃ ^ 2) * (1 + x₂ / x₃ ^ 2)⁻¹ := by
  have h3 : x₃ ^ 2 ≠ 0 := pow_ne_zero 2 h₃
  have e1 : 1 + x₃ ^ 2 / x₂ = (x₂ + x₃ ^ 2) / x₂ := by field_simp
  have e2 : 1 + x₂ / x₃ ^ 2 = (x₂ + x₃ ^ 2) / x₃ ^ 2 := by field_simp; ring
  refine ⟨by simp [det_fin_two], ?_, ?_, ?_⟩
  · rw [e1]
    field_simp
  · rw [e1]
    field_simp
  · rw [e2]
    field_simp

end Line

/-! ### The golden ratio (Example 11.58.2) -/

section Golden

open Real

/-- If `a φ + b = 0` with rational `a, b`, then `a = b = 0`, because `φ` is irrational. -/
theorem goldenRatio_eq_zero {a b : ℚ} (h : (a : ℝ) * goldenRatio + b = 0) : a = 0 ∧ b = 0 := by
  have ha : a = 0 := by
    by_contra ha
    apply goldenRatio_irrational
    refine ⟨-b / a, ?_⟩
    have ha' : (a : ℝ) ≠ 0 := by exact_mod_cast ha
    push_cast
    rw [div_eq_iff ha']
    linear_combination -h
  refine ⟨ha, ?_⟩
  rw [ha] at h
  simpa using h

/-- **Example 11.58.2, part 1, the kernel** (Volume 9 of the handbook). With `ν(x_1) = φ`, `ν(x_2) = 1` and `ν(θ) = (φ + 2) / 5`, the kernel of `w_1` is `ℤ (1, 2, -5)`. -/
theorem golden_kernel (c : Fin 3 → ℤ) :
    (c 0 : ℝ) * goldenRatio + c 1 + c 2 * ((goldenRatio + 2) / 5) = 0 ↔
      ∃ s : ℤ, c = s • ![1, 2, -5] := by
  constructor
  · intro h
    have h1 : ((5 * c 0 + c 2 : ℚ) : ℝ) * goldenRatio + ((5 * c 1 + 2 * c 2 : ℚ) : ℝ) = 0 := by
      push_cast
      linear_combination 5 * h
    obtain ⟨h2, h3⟩ := goldenRatio_eq_zero h1
    have h2' : 5 * c 0 + c 2 = 0 := by exact_mod_cast h2
    have h3' : 5 * c 1 + 2 * c 2 = 0 := by exact_mod_cast h3
    refine ⟨c 0, ?_⟩
    funext i
    fin_cases i <;> simp <;> omega
  · rintro ⟨s, rfl⟩
    simp
    ring

/-- **Example 11.58.2, part 1, the basis** (Volume 9 of the handbook). Let `P` have the rows `β_1 = (0, -1, 2)`, `β_2 = (0, 1, -1)` and `r = (1, 2, -5)`. Then `Q P = 1` for the integer matrix `Q` below, so `(β_1, β_2, r)` is a basis of `ℤ^3`, and `det P = -1`. The rows of `Q` give `e_1 = 3 β_1 + β_2 + r`, `e_2 = β_1 + 2 β_2` and `e_3 = β_1 + β_2`. -/
theorem golden_basis :
    !![(3 : ℤ), 1, 1; 1, 2, 0; 1, 1, 0] * !![(0 : ℤ), -1, 2; 0, 1, -1; 1, 2, -5] = 1 ∧
      !![(0 : ℤ), -1, 2; 0, 1, -1; 1, 2, -5].det = -1 ∧ !![(3 : ℤ), 1; 1, 2].det = 5 := by
  refine ⟨?_, by simp [det_fin_three], by simp [det_fin_two]⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]

/-- **Example 11.58.2, part 1, the values** (Volume 9 of the handbook). The new parameters have the values `w_1(β_1) = -1 + 2 (φ + 2) / 5 = (2 φ - 1) / 5` and `w_1(β_2) = 1 - (φ + 2) / 5 = (3 - φ) / 5`. Both are positive, and they are linearly independent over `ℚ`. -/
theorem golden_values :
    -1 + 2 * ((goldenRatio + 2) / 5) = (2 * goldenRatio - 1) / 5 ∧
      1 - (goldenRatio + 2) / 5 = (3 - goldenRatio) / 5 ∧
      0 < (2 * goldenRatio - 1) / 5 ∧ 0 < (3 - goldenRatio) / 5 ∧
      ∀ q₁ q₂ : ℚ, (q₁ : ℝ) * ((2 * goldenRatio - 1) / 5) + q₂ * ((3 - goldenRatio) / 5) = 0 →
        q₁ = 0 ∧ q₂ = 0 := by
  have h1 := one_lt_goldenRatio
  have h2 := goldenRatio_lt_two
  refine ⟨by ring, by ring, by linarith, by linarith, fun q₁ q₂ h => ?_⟩
  have h' : (((2 * q₁ - q₂) / 5 : ℚ) : ℝ) * goldenRatio + (((3 * q₂ - q₁) / 5 : ℚ) : ℝ) = 0 := by
    push_cast
    linear_combination h
  obtain ⟨ha, hb⟩ := goldenRatio_eq_zero h'
  constructor <;> linarith

/-- **Example 11.58.2, part 2, the monomials** (Volume 9 of the handbook). Let `θ^5 = x_1 x_2^2 (1 + t)`, `z_1 = θ^2 / x_2`, `z_2 = x_2 / θ` and `ζ = x_1 x_2^2 / θ^5`. Then `ζ = (1 + t)^(-1)`, `x_1 = z_1^3 z_2 ζ`, `x_2 = z_1 z_2^2` and `θ = z_1 z_2`. -/
theorem golden_monomials {K : Type*} [Field K] {x₁ x₂ θ t : K} (h₂ : x₂ ≠ 0) (hθ0 : θ ≠ 0)
    (ht : 1 + t ≠ 0) (hθ : θ ^ 5 = x₁ * x₂ ^ 2 * (1 + t)) :
    x₁ * x₂ ^ 2 / θ ^ 5 = (1 + t)⁻¹ ∧
      x₁ = (θ ^ 2 / x₂) ^ 3 * (x₂ / θ) * (x₁ * x₂ ^ 2 / θ ^ 5) ∧
      x₂ = θ ^ 2 / x₂ * (x₂ / θ) ^ 2 ∧ θ = θ ^ 2 / x₂ * (x₂ / θ) := by
  have hx₁ : x₁ ≠ 0 := by
    rintro rfl
    rw [zero_mul, zero_mul] at hθ
    exact hθ0 (pow_eq_zero_iff (by norm_num) |>.mp hθ)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hθ]
    field_simp
  · field_simp
  · field_simp
  · field_simp

/-- **Example 11.58.2, part 3, the log vector** (Volume 9 of the handbook). Let `x_1 = z_1^3 z_2 ζ`, `x_2 = z_1 z_2^2` and `ζ = (1 + t)^(-1)`, and let `D` be a derivation over a ring whose image of `1` is `1`. Then `φ_1 dx_1 / x_1 + φ_2 dx_2 / x_2 + φ_3 dt = (3 φ_1 + φ_2) dz_1 / z_1 + (φ_1 + 2 φ_2) dz_2 / z_2 + (φ_3 - φ_1 / (1 + t)) dt`. -/
theorem golden_logVector {R' K M' : Type*} [CommRing R'] [Field K] [Algebra R' K]
    [AddCommGroup M'] [Module K M'] [Module R' M'] (D : Derivation R' K M')
    {x₁ x₂ z₁ z₂ t : K} (h₁ : z₁ ≠ 0) (h₂ : z₂ ≠ 0) (ht : 1 + t ≠ 0)
    (hx₁ : x₁ = z₁ ^ 3 * z₂ * (1 + t)⁻¹) (hx₂ : x₂ = z₁ * z₂ ^ 2) (φ₁ φ₂ φ₃ : K) :
    φ₁ • logForm D x₁ + φ₂ • logForm D x₂ + φ₃ • D t =
      (3 * φ₁ + φ₂) • logForm D z₁ + (φ₁ + 2 * φ₂) • logForm D z₂ +
        (φ₃ - φ₁ / (1 + t)) • D t := by
  have hp : ∀ {y : K} (hy : y ≠ 0) (n : ℕ), logForm D (y ^ n) = (n : K) • logForm D y := by
    intro y hy n
    have h := logForm_zpow D (Units.mk0 y hy) n
    simp only [zpow_natCast, Units.val_pow_eq_pow_val, Units.val_mk0] at h
    rw [h, natCast_zsmul, Nat.cast_smul_eq_nsmul]
  have hinv : logForm D (1 + t)⁻¹ = -((1 + t)⁻¹ • D t) := by
    have h := logForm_zpow D (Units.mk0 (1 + t) ht) (-1)
    simp only [zpow_neg, zpow_one, Units.val_inv_eq_inv_val, Units.val_mk0, neg_smul,
      one_smul] at h
    rw [h, logForm, map_add, Derivation.map_one_eq_zero, zero_add]
  have e1 : logForm D x₁ = (3 : K) • logForm D z₁ + logForm D z₂ - (1 + t)⁻¹ • D t := by
    rw [hx₁, logForm_mul D (mul_ne_zero (pow_ne_zero 3 h₁) h₂) (inv_ne_zero ht),
      logForm_mul D (pow_ne_zero 3 h₁) h₂, hp h₁, hinv]
    push_cast
    abel
  have e2 : logForm D x₂ = logForm D z₁ + (2 : K) • logForm D z₂ := by
    rw [hx₂, logForm_mul D h₁ (pow_ne_zero 2 h₂), hp h₂]
    push_cast
    rfl
  rw [e1, e2]
  module

/-- **Example 11.58.2, part 3, the determinant** (Volume 9 of the handbook). The matrix of the new log vector has the determinant `5`. -/
theorem golden_det_logMatrix {K : Type*} [Field K] (t : K) :
    !![(3 : K), 1, 0; 1, 2, 0; -(1 + t)⁻¹, 0, 1].det = 5 := by
  simp [det_fin_three]
  norm_num

/-- **Example 11.58.2, part 4, the blow-ups** (Volume 9 of the handbook). The values go from `(φ, 1)` to `(φ - 1, 1)`, `(φ - 1, 2 - φ)`, `(2 φ - 3, 2 - φ)` and `(2 φ - 3, 5 - 3 φ)`. At each step the parameter of the larger value is replaced. The last pair is positive, its first value is the larger, and its ratio is `φ`, as at the start. -/
theorem golden_blowups :
    1 < goldenRatio ∧ goldenRatio - 1 < 1 ∧ 2 - goldenRatio < goldenRatio - 1 ∧
      2 * goldenRatio - 3 < 2 - goldenRatio ∧ 5 - 3 * goldenRatio < 2 * goldenRatio - 3 ∧
      0 < 5 - 3 * goldenRatio ∧ goldenRatio * (5 - 3 * goldenRatio) = 2 * goldenRatio - 3 := by
  have h1 := one_lt_goldenRatio
  have h2 := goldenRatio_lt_two
  have hsq := goldenRatio_sq
  refine ⟨h1, by linarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith,
    by linear_combination (-3 : ℝ) * hsq⟩

/-- **Example 11.58.2, part 4, the exponents** (Volume 9 of the handbook). The four blow-ups of Step 2 of Lemma 11.56.2 take the exponents `(1, 2)` to `(11, 7)`, which is `(1, 2)` modulo `5`. -/
theorem golden_exponents :
    blowupMove false 0 1 (blowupMove true 0 1 (blowupMove false 0 1
      (blowupMove true 0 1 ![(1 : ℤ), 2]))) = ![11, 7] ∧ (11 : ℤ) % 5 = 1 ∧ (7 : ℤ) % 5 = 2 := by
  refine ⟨?_, by norm_num, by norm_num⟩
  funext l
  fin_cases l <;> rfl

end Golden

/-! ### The element `x_2^2 + x_3^5` (Example 11.58.9) -/

section Example

variable {K : Type*} [Field K]

/-- **Example 11.58.9, the lattice** (Volume 9 of the handbook). `c = det(s_0, v) = 10` for `s_0 = (2, 0)` and `v = (-2, 5)`, `det(e'_1, e'_2) = -1` for `e'_1 = (-2, 5)` and `e'_2 = (1, -2)`, and `s_0 - 4 v = 10 e'_2`. -/
theorem example_lattice :
    !![(2 : ℤ), 0; -2, 5].det = 10 ∧ !![(-2 : ℤ), 5; 1, -2].det = -1 ∧
      ![(2 : ℤ), 0] - 4 • ![-2, 5] = 10 • ![1, -2] := by
  refine ⟨by simp [det_fin_two], by simp [det_fin_two], ?_⟩
  funext i
  fin_cases i <;> rfl

/-- **Example 11.58.9, the identities** (Volume 9 of the handbook). Let `Φ = x_2^2 + x_3^5`, `y = X_1 = x_3^5 / x_2^2` and `X_2 = x_2 / x_3^2`. Then `X_2^10 = Φ y^(-4) (1 + y)^(-1)`, `x_2 = X_1^2 X_2^5` and `x_3 = X_1 X_2^2`. -/
theorem example_identities {x₂ x₃ : K} (h₂ : x₂ ≠ 0) (h₃ : x₃ ≠ 0) (hΦ : x₂ ^ 2 + x₃ ^ 5 ≠ 0) :
    (x₂ / x₃ ^ 2) ^ 10 =
        (x₂ ^ 2 + x₃ ^ 5) * (x₃ ^ 5 / x₂ ^ 2) ^ (-4 : ℤ) * (1 + x₃ ^ 5 / x₂ ^ 2)⁻¹ ∧
      x₂ = (x₃ ^ 5 / x₂ ^ 2) ^ 2 * (x₂ / x₃ ^ 2) ^ 5 ∧
      x₃ = x₃ ^ 5 / x₂ ^ 2 * (x₂ / x₃ ^ 2) ^ 2 := by
  have e1 : 1 + x₃ ^ 5 / x₂ ^ 2 = (x₂ ^ 2 + x₃ ^ 5) / x₂ ^ 2 := by field_simp
  refine ⟨?_, ?_, ?_⟩
  · rw [e1, zpow_neg, zpow_ofNat]
    field_simp
  · field_simp
  · field_simp

/-- **Example 11.58.9, the other sign** (Volume 9 of the handbook). With `y' = x_2^2 / x_3^5` we have `Φ = x_3^5 (1 + y')` and `x_2^2 = Φ y' (1 + y')^(-1)`. -/
theorem example_other_sign {x₂ x₃ : K} (h₃ : x₃ ≠ 0) (hΦ : x₂ ^ 2 + x₃ ^ 5 ≠ 0) :
    x₂ ^ 2 + x₃ ^ 5 = x₃ ^ 5 * (1 + x₂ ^ 2 / x₃ ^ 5) ∧
      x₂ ^ 2 = (x₂ ^ 2 + x₃ ^ 5) * (x₂ ^ 2 / x₃ ^ 5) * (1 + x₂ ^ 2 / x₃ ^ 5)⁻¹ := by
  have h5 : x₃ ^ 5 ≠ 0 := pow_ne_zero 5 h₃
  have e1 : 1 + x₂ ^ 2 / x₃ ^ 5 = (x₂ ^ 2 + x₃ ^ 5) / x₃ ^ 5 := by field_simp; ring
  refine ⟨?_, ?_⟩
  · rw [e1]
    field_simp
  · rw [e1]
    field_simp

end Example

/-! ### A chart that changes `t` (Example 11.58.10, part 1, and Exercise 4) -/

section ChangeT

/-- **Example 11.58.10, part 1, and Exercise 4** (Volume 9 of the handbook). Let `t = x^c (λ + t')`, so that `dt = ∑_i c_i t dx_i / x_i + x^c dt'`. Then the log vector changes as `φ'_i = φ_i + c_i t φ_(m+1)` and `φ'_(m+1) = x^c φ_(m+1)`. -/
theorem logVector_change_t {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {ι : Type*}
    [Fintype ι] (u : ι → M) (dt dt' : M) (c : ι → R) (t X : R)
    (hdt : dt = ∑ i, (c i * t) • u i + X • dt') (φ : ι → R) (φ' : R) :
    ∑ i, φ i • u i + φ' • dt = ∑ i, (φ i + c i * t * φ') • u i + (X * φ') • dt' := by
  subst hdt
  simp only [smul_add, Finset.smul_sum, smul_smul]
  rw [← add_assoc, ← Finset.sum_add_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [← add_smul]
    congr 1
    ring
  · rw [mul_comm]

end ChangeT

end T7KummerChart

end Singularity
