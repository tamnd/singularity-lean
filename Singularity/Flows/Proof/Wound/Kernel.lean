/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Wound.Defs

/-!
# Anisotropic kernels are constant

This file is part of item F32b-B of the plan for the proof of Statement F (issue #1434). It proves the input `Singularity.Wound.AnisotropicKernelConstant`: if an additive polynomial `∑ l, ∑ i ≤ d l, α l i * y l ^ p ^ i` with anisotropic principal part vanishes at polynomials `f l` without constant term, then every `f l` is zero.

In characteristic `p` the `p ^ k`-th power of a polynomial `f` is `∑ m, (coeff m f) ^ p ^ k * X ^ (p ^ k • m)`, so its coefficient at `p ^ k • m` is `(coeff m f) ^ p ^ k` and it has no other monomials. Suppose that some `f l` is not zero, and choose `l₀` with `p ^ d l₀ * deg (f l₀)` largest and a monomial `m₀` of `f l₀` of largest degree. At `n = p ^ d l₀ • m₀` the lower terms `α l i * f l ^ p ^ i` with `i < d l` have no coefficient, since `f l` has no constant term and so has positive degree. The coefficient of the additive polynomial at `n` is then `∑ l, α l (d l) * y l ^ p ^ d l` for the vector `y` of coefficients of the `f l` at `n / p ^ d l`, which is not zero since `y l₀ = coeff m₀ (f l₀)`. This contradicts anisotropy.

## Main results

* `Singularity.Wound.coeff_pow_char_pow`: the coefficients of `f ^ p ^ k` in characteristic `p`, through `Singularity.Wound.divCoeff`.
* `Singularity.Wound.coeff_additivePolyEval`: the coefficients of an additive polynomial in high degree come from its principal part.
* `Singularity.Wound.anisotropicKernelConstant`: the input `AnisotropicKernelConstant p` holds.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPolynomial

universe u

namespace Singularity

namespace Wound

section Coeff

variable {σ K : Type*} [CommRing K] {p : ℕ} [Fact p.Prime] [CharP K p]

/-- In characteristic `p`, the `p ^ k`-th power of a polynomial is the sum of the `p ^ k`-th
powers of its terms. -/
theorem pow_char_pow_eq_sum_monomial (f : MvPolynomial σ K) (k : ℕ) :
    f ^ p ^ k = ∑ m ∈ f.support, monomial (p ^ k • m) (f.coeff m ^ p ^ k) := by
  conv_lhs => rw [f.as_sum]
  rw [sum_pow_char_pow]
  simp only [monomial_pow]

omit [CommRing K] [CharP K p] in
/-- Multiplication of exponents by `p ^ k` is injective. -/
theorem pow_smul_injective (k : ℕ) {a b : σ →₀ ℕ} (h : p ^ k • a = p ^ k • b) : a = b := by
  have hp : p.Prime := Fact.out
  ext s
  have := DFunLike.congr_fun h s
  simp only [Finsupp.smul_apply, smul_eq_mul] at this
  exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos k) this

/-- The coefficient of `f ^ p ^ k` at `p ^ k • m` is `(coeff m f) ^ p ^ k`. -/
theorem coeff_smul_pow_char_pow (f : MvPolynomial σ K) (k : ℕ) (m : σ →₀ ℕ) :
    (f ^ p ^ k).coeff (p ^ k • m) = f.coeff m ^ p ^ k := by
  have hp : p.Prime := Fact.out
  classical
  rw [pow_char_pow_eq_sum_monomial, coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_eq_single m]
  · simp
  · intro b _ hb
    exact ite_eq_right_iff.mpr fun h => absurd (pow_smul_injective k h) hb
  · intro hm
    rw [notMem_support_iff.mp hm, zero_pow (pow_ne_zero _ hp.ne_zero)]
    simp

/-- The polynomial `f ^ p ^ k` has no monomial outside `p ^ k • (σ →₀ ℕ)`. -/
theorem coeff_pow_char_pow_eq_zero (f : MvPolynomial σ K) (k : ℕ) (n : σ →₀ ℕ)
    (hn : ∀ m, p ^ k • m ≠ n) : (f ^ p ^ k).coeff n = 0 := by
  classical
  rw [pow_char_pow_eq_sum_monomial, coeff_sum]
  refine Finset.sum_eq_zero fun m _ => ?_
  rw [coeff_monomial]
  exact ite_eq_right_iff.mpr fun h => absurd h (hn m)

/-- The coefficient of `f` at `n / p ^ k`, and `0` when `n` is not of the form `p ^ k • m`. -/
noncomputable def divCoeff (p k : ℕ) (f : MvPolynomial σ K) (n : σ →₀ ℕ) : K :=
  open Classical in if h : ∃ m, p ^ k • m = n then f.coeff h.choose else 0

omit [CharP K p] in
theorem divCoeff_smul (f : MvPolynomial σ K) (k : ℕ) (m : σ →₀ ℕ) :
    divCoeff p k f (p ^ k • m) = f.coeff m := by
  have hex : ∃ m', p ^ k • m' = p ^ k • m := ⟨m, rfl⟩
  rw [divCoeff, dite_eq_left hex, pow_smul_injective _ hex.choose_spec]

/-- The coefficient of `f ^ p ^ k` at `n` is `divCoeff p k f n ^ p ^ k`. -/
theorem coeff_pow_char_pow (f : MvPolynomial σ K) (k : ℕ) (n : σ →₀ ℕ) :
    (f ^ p ^ k).coeff n = divCoeff p k f n ^ p ^ k := by
  have hp : p.Prime := Fact.out
  by_cases h : ∃ m, p ^ k • m = n
  · obtain ⟨m, rfl⟩ := h
    rw [divCoeff_smul, coeff_smul_pow_char_pow]
  · rw [coeff_pow_char_pow_eq_zero _ _ _ fun m hm => h ⟨m, hm⟩, divCoeff, dite_eq_right h,
      zero_pow (pow_ne_zero _ hp.ne_zero)]

end Coeff

/-- A polynomial without constant term is zero or has positive total degree. -/
theorem one_le_totalDegree {σ K : Type*} [CommRing K] {f : MvPolynomial σ K}
    (hc : constantCoeff f = 0) (hf : f ≠ 0) : 1 ≤ totalDegree f := by
  by_contra h0
  apply hf
  rw [totalDegree_eq_zero_iff_eq_C.mp (show totalDegree f = 0 by omega), ← constantCoeff_eq, hc,
    map_zero]

/-- **Top coefficients of an additive polynomial.** If the `f l` have no constant term and
`p ^ d l * deg (f l) ≤ M`, the coefficient of `∑ l, ∑ i ≤ d l, α l i * f l ^ p ^ i` at a monomial of
degree at least `M` comes from the principal part only. -/
theorem coeff_additivePolyEval {p : ℕ} [Fact p.Prime] {κ σ : Type*} [Field κ] [CharP κ p] {r : ℕ}
    (d : Fin r → ℕ) (α : Fin r → ℕ → κ) (f : Fin r → MvPolynomial σ κ)
    (hc : ∀ l, constantCoeff (f l) = 0) (M : ℕ) (hM : ∀ l, p ^ d l * totalDegree (f l) ≤ M)
    (n : σ →₀ ℕ) (hn : M ≤ n.degree) :
    (additivePolyEval p d α f).coeff n = ∑ l, α l (d l) * divCoeff p (d l) (f l) n ^ p ^ d l := by
  have hp : p.Prime := Fact.out
  rw [additivePolyEval, coeff_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [coeff_sum, Finset.sum_range_succ, Finset.sum_eq_zero, zero_add, algebraMap_eq, coeff_C_mul,
    coeff_pow_char_pow]
  intro i hi
  rw [algebraMap_eq, coeff_C_mul]
  by_cases hfl : f l = 0
  · simp [hfl, zero_pow (pow_ne_zero _ hp.ne_zero)]
  rw [coeff_eq_zero_of_totalDegree_lt, mul_zero]
  refine lt_of_lt_of_le ?_ (hn.trans_eq (Finsupp.degree_apply n))
  calc totalDegree (f l ^ p ^ i) ≤ p ^ i * totalDegree (f l) := totalDegree_pow _ _
    _ < p ^ d l * totalDegree (f l) :=
      Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right hp.one_lt (Finset.mem_range.mp hi))
        (one_le_totalDegree (hc l) hfl)
    _ ≤ M := hM l

/-- **The input `AnisotropicKernelConstant p` holds.** Polynomials without constant term at which
an additive polynomial with anisotropic principal part vanishes are zero. -/
theorem anisotropicKernelConstant {p : ℕ} [Fact p.Prime] : AnisotropicKernelConstant.{u} p := by
  intro κ _ _ r d α hα σ f hf hc
  have hp : p.Prime := Fact.out
  by_contra hne
  obtain ⟨l₁, hl₁⟩ := Function.ne_iff.mp hne
  obtain ⟨l₀, -, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun l => p ^ d l * totalDegree (f l)) ⟨l₁, Finset.mem_univ _⟩
  have hl₀ : f l₀ ≠ 0 := by
    intro h0
    have h1 := hmax l₁ (Finset.mem_univ _)
    rw [h0, totalDegree_zero, mul_zero] at h1
    have h2 := one_le_totalDegree (hc l₁) hl₁
    have h3 : 0 < p ^ d l₁ := pow_pos hp.pos _
    have := Nat.mul_le_mul h3 h2
    omega
  obtain ⟨m₀, hm₀, hdeg⟩ := Finset.exists_mem_eq_sup (f l₀).support
    (Finset.nonempty_iff_ne_empty.mpr fun h => hl₀ (support_eq_empty.mp h))
    fun s => s.sum fun _ e => e
  have hndeg : p ^ d l₀ * totalDegree (f l₀) ≤ (p ^ d l₀ • m₀).degree := by
    rw [map_nsmul, smul_eq_mul, totalDegree, hdeg]
    rfl
  have h : (additivePolyEval p d α f).coeff (p ^ d l₀ • m₀) = 0 := by simp [hf]
  rw [coeff_additivePolyEval d α f hc _ (fun l => hmax l (Finset.mem_univ _)) _ hndeg] at h
  have h0 := congrFun (hα _ h) l₀
  rw [divCoeff_smul, Pi.zero_apply] at h0
  exact (mem_support_iff.mp hm₀) h0

end Wound

end Singularity
