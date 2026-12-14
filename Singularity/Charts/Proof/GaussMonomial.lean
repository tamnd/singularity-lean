/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.Chart.Monomial

/-!
# Polynomials in a Gauss tuple are monomials

Item DA-b of the proof of Statement C: the form in several variables of Step 7 of the proof of Proposition 13.2.4 of Volume 10 (`Monomialization.isMonomial_aeval_of_isGaussTuple` for one variable).

Let `u = (u_1, …, u_d)` be a Gauss tuple over `F` with radii `|u_b|`, and `P ≠ 0` a polynomial over `F`. The Gauss property gives a term `P_{m₀} u^{m₀}` of largest absolute value with `|P(u)| = |P_{m₀} u^{m₀}|`. Then `P(u) = P_{m₀} u^{m₀} Σ` with `Σ = Σ_m P_m u^m / P_{m₀} u^{m₀}`. If every quotient of two terms of absolute value at most `1` lies in the ring `R` of a chart, `Σ` lies in `R` and has absolute value `1`, so it is a unit of `R`; if moreover the term `P_{m₀} u^{m₀}` is a monomial, so is `P(u)`.

## Main results

* `Charts.isMonomial_aeval_of_isGaussTuple_fin`: a polynomial in a Gauss tuple whose terms are monomials, with quotients of absolute value at most `1` in `R`, is a monomial.
-/

universe u

namespace Singularity.Charts

open Monomialization

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- **Polynomials in a Gauss tuple are monomials.** Let `u` be a Gauss tuple over `F` with radii `|u_b|`, and `P ≠ 0` a polynomial over `F`. If, in a chart `C` whose model has absolute values at most `1`, every term `P_m u^m` is a monomial and every quotient of two terms of absolute value at most `1` lies in `R_C`, then `P(u)` is a monomial of `C`. -/
theorem isMonomial_aeval_of_isGaussTuple_fin {F : IntermediateField k (HahnSeries ℝ κ)}
    {C : Chart k κ} {d : ℕ} {u : Fin d → HahnSeries ℝ κ}
    (hG : IsGaussTuple F u fun b => absVal (u b)) (hu : ∀ b, u b ≠ 0)
    (hB : ∀ b ∈ C.model, absVal b ≤ 1) (hz : ∀ i, C.z i ≠ 0)
    {P : MvPolynomial (Fin d) F} (hP : P ≠ 0)
    (hmon : ∀ m ∈ P.support,
      IsMonomial C ((P.coeff m : HahnSeries ℝ κ) * ∏ b, u b ^ m b))
    (hdiv : ∀ m ∈ P.support, ∀ m' ∈ P.support,
      absVal (((P.coeff m : HahnSeries ℝ κ) * ∏ b, u b ^ m b) /
        ((P.coeff m' : HahnSeries ℝ κ) * ∏ b, u b ^ m' b)) ≤ 1 →
      ((P.coeff m : HahnSeries ℝ κ) * ∏ b, u b ^ m b) /
        ((P.coeff m' : HahnSeries ℝ κ) * ∏ b, u b ^ m' b) ∈ C.ring) :
    IsMonomial C (MvPolynomial.aeval u P) := by
  set t : (Fin d →₀ ℕ) → HahnSeries ℝ κ :=
    fun m => (P.coeff m : HahnSeries ℝ κ) * ∏ b, u b ^ m b with ht
  have habs : ∀ m, absVal (t m) =
      absVal (P.coeff m : HahnSeries ℝ κ) * m.prod fun b e => absVal (u b) ^ e := by
    intro m
    rw [Finsupp.prod_fintype _ _ fun _ => pow_zero _, ht, map_mul, map_prod]
    simp only [map_pow]
  obtain ⟨m₀, hm₀, hmax⟩ := Finset.exists_mem_eq_sup P.support
    (MvPolynomial.support_nonempty.2 hP)
    fun m => absVal (P.coeff m : HahnSeries ℝ κ) * m.prod fun b e => absVal (u b) ^ e
  have hG' := hG P
  have hφ : absVal (MvPolynomial.aeval u P) = absVal (t m₀) := by
    rw [hG', hmax, habs]
  have hle : ∀ m ∈ P.support, absVal (t m) ≤ absVal (MvPolynomial.aeval u P) := by
    intro m hm
    rw [habs, hG']
    exact Finset.le_sup (f := fun m => absVal (P.coeff m : HahnSeries ℝ κ) *
      m.prod fun b e => absVal (u b) ^ e) hm
  have hφ0 : t m₀ ≠ 0 :=
    mul_ne_zero (by simpa using MvPolynomial.mem_support_iff.1 hm₀)
      (Finset.prod_ne_zero_iff.2 fun b _ => pow_ne_zero _ (hu b))
  have hsum : MvPolynomial.aeval u P = t m₀ * ∑ m ∈ P.support, t m / t m₀ := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [mul_div_cancel₀ _ hφ0]
    rfl
  have hsumR : ∑ m ∈ P.support, t m / t m₀ ∈ C.ring := by
    refine sum_mem fun m hm => ?_
    have h1 : absVal (t m / t m₀) ≤ 1 := by
      rw [map_div₀]
      exact div_le_one_of_le₀ ((hle m hm).trans_eq hφ) zero_le
    simp only [ht] at h1 ⊢
    exact hdiv m hm m₀ hm₀ h1
  have hsum1 : absVal (∑ m ∈ P.support, t m / t m₀) = 1 := by
    have h := congrArg absVal hsum
    rw [map_mul, hφ] at h
    exact (mul_eq_left₀ ((Valuation.ne_zero_iff _).2 hφ0)).1 h.symm
  rw [hsum]
  exact isMonomial_mul hz (hmon m₀ hm₀)
    (isMonomial_of_isUnitIn ((isUnitIn_localRing_iff hB).2 ⟨hsumR, hsum1⟩))

end Singularity.Charts
