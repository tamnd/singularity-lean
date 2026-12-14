/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Letter.Additive.ParamCompare

/-!
# The top row test of a parametrization

Statement C, issue #1435 (R1 block B3.3). Let `Θ` be a map from `ι → κ` to a group with
`Θ (s + t) = Θ s * Θ t`, and let `(P, Q)` be a parametrization of a map `f : κ → G` by `Θ`, so
`f (P t) = Θ (Q t)` for every `t`, with `deg Q l ≤ deg P` for every `l`. Its top row is the vector
of the coefficients of the `Q l` at the degree of `P`. Here `κ` is algebraically closed of
characteristic `p`.

* `coeff_additiveComp_monomial_add`: the coefficient of `c X^D ∘ q` at `D + n` is
  `c * (q.coeff n) ^ p ^ D`.
* `sum_topRow_pow_eq_zero_iff`: when no nonzero vector of p-polynomials has all its values in the
  kernel of `Θ`, the sum of the `c l * q l ^ p ^ D` over the top row `q` vanishes for one
  parametrization of `f` exactly when it vanishes for any other. So the test does not depend on
  the choice of the parametrization.
* `det_of_pow_pow`: raising every entry of a matrix to the power `p ^ D` raises its determinant
  to the same power.
-/

namespace Singularity.Charts.Letter

open Polynomial

universe v w w'

section TopRow

variable (p : ℕ) {κ : Type v} [Field κ] [hp : Fact p.Prime]

/-- The coefficient of `c X^D ∘ q` at `D + n` is `c * (q.coeff n) ^ p ^ D`. -/
theorem coeff_additiveComp_monomial_add (D n : ℕ) (c : κ) (q : κ[X]) :
    (additiveComp p (monomial D c) q).coeff (D + n) = c * q.coeff n ^ p ^ D := by
  rw [additiveComp, sum_monomial_index _ _ (by simp [Polynomial.sum_def]), Polynomial.sum_def,
    finsetSum_coeff, Finset.sum_eq_single n (fun j _ hj => by
      rw [coeff_monomial]; exact ite_eq_right (by omega)) (fun hn => by
      rw [notMem_support_iff.1 hn, coeff_monomial_same,
        zero_pow (pow_ne_zero _ hp.out.ne_zero), mul_zero]), coeff_monomial_same]

variable {ι : Type w} [Fintype ι]

private theorem coeff_sum_topRow (Q : ι → κ[X]) (c : ι → κ) (D n : ℕ) :
    (∑ l, additiveComp p (monomial D (c l)) (Q l)).coeff (D + n) =
      ∑ l, c l * (Q l).coeff n ^ p ^ D := by
  rw [finsetSum_coeff]
  simp only [coeff_additiveComp_monomial_add]

omit hp in
private theorem coeff_eq_zero_iff_of_natDegree_le {Y : κ[X]} {n : ℕ} (h : Y.natDegree ≤ n) :
    Y.coeff n = 0 ↔ Y = 0 ∨ Y.natDegree ≠ n := by
  refine ⟨fun h0 => ?_, ?_⟩
  · by_contra! hY
    exact leadingCoeff_ne_zero.2 hY.1 (by rw [leadingCoeff, hY.2, h0])
  · rintro (rfl | hn)
    · rw [coeff_zero]
    · exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_ne h hn)

variable [CharP κ p]

private theorem natDegree_sum_topRow_le {Q : ι → κ[X]} {n : ℕ} (hd : ∀ l, (Q l).natDegree ≤ n)
    (c : ι → κ) (D : ℕ) : (∑ l, additiveComp p (monomial D (c l)) (Q l)).natDegree ≤ D + n :=
  natDegree_sum_le_of_forall_le _ _ fun l _ => (natDegree_additiveComp_le p _ _).trans (by
    have := natDegree_monomial_le (c l) (m := D)
    have := hd l
    omega)

variable [IsAlgClosed κ] {G : Type w'} [Group G] {Θ : (ι → κ) → G}
  (hadd : ∀ s t, Θ (s + t) = Θ s * Θ t)
  (hN : ∀ R : ι → κ[X], (∀ t, Θ (fun l => additivePolyEval p (R l) t) = 1) → R = 0)
  {f : κ → G} {P P' : κ[X]} {Q Q' : ι → κ[X]} (hP : P ≠ 0) (hP' : P' ≠ 0)
  (hf : ∀ t, f (additivePolyEval p P t) = Θ fun l => additivePolyEval p (Q l) t)
  (hf' : ∀ t, f (additivePolyEval p P' t) = Θ fun l => additivePolyEval p (Q' l) t)
  (hd : ∀ l, (Q l).natDegree ≤ P.natDegree) (hd' : ∀ l, (Q' l).natDegree ≤ P'.natDegree)
include hadd hN hP hP' hf hf' hd hd'

/-- The top row test does not depend on the parametrization. For two parametrizations `(P, Q)`
and `(P', Q')` of the same map by `Θ`, each with `deg Q l ≤ deg P`, the sum of the
`c l * (Q l).coeff (deg P) ^ p ^ D` vanishes exactly when the same sum for `(P', Q')` does. With
`X = ∑ l, c l X^D ∘ Q l`, the sum is the coefficient of `X` at `D + deg P`, the top one allowed by
the degree bound, and the degrees of `X` and of its analogue `X'` differ by `deg P - deg P'`. -/
theorem sum_topRow_pow_eq_zero_iff (c : ι → κ) (D : ℕ) :
    ∑ l, c l * (Q l).coeff P.natDegree ^ p ^ D = 0 ↔
      ∑ l, c l * (Q' l).coeff P'.natDegree ^ p ^ D = 0 := by
  obtain ⟨h0, hdeg⟩ := natDegree_sum_additiveComp_add_eq p hadd hN hP hP' hf hf'
    fun l => monomial D (c l)
  rw [← coeff_sum_topRow p Q, ← coeff_sum_topRow p Q',
    coeff_eq_zero_iff_of_natDegree_le (natDegree_sum_topRow_le p hd c D),
    coeff_eq_zero_iff_of_natDegree_le (natDegree_sum_topRow_le p hd' c D), h0]
  by_cases hz : ∑ l, additiveComp p (monomial D (c l)) (Q' l) = 0
  · simp only [hz, true_or]
  · have := hdeg fun h => hz (h0.1 h)
    simp only [hz, false_or]
    omega

omit [IsAlgClosed κ] hadd hN hP hP' hf hf' hd hd'

/-- Raising every entry of a matrix to the power `p ^ D` raises its determinant to the same
power. -/
theorem det_of_pow_pow [DecidableEq ι] (M : Matrix ι ι κ) (D : ℕ) :
    (Matrix.of fun i l => M i l ^ p ^ D).det = M.det ^ p ^ D := by
  have := RingHom.map_det (iterateFrobenius κ p D) M
  rw [iterateFrobenius_def] at this
  rw [this]
  congr 1

end TopRow

end Singularity.Charts.Letter
