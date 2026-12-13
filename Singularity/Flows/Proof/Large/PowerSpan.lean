/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.FieldTheory.Perfect
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Power spans and dehomogenization of polynomials over a perfect field

Step T-D of item F33 of the plan for Statement F (issue #1434), part Lat1 of the solution lattice. Over a perfect field `κ` of
characteristic `p`, every polynomial `r` in `e` variables is a combination `∑_J X^J c_J^{p^d}`, with `J` running over
the exponents below `p^d` and each `c_J` of total degree at most `deg r / p^d`. To move total-degree bounds between
`κ[X_1, …, X_e]` and homogeneous polynomials in one more variable, this file also sets up dehomogenization, which sends
the extra variable to `1`.

## Main definitions

* `Singularity.LargeField.dehomogenize`: the `κ`-algebra map `κ[X_none, X_i] → κ[X_i]` sending `X_none` to `1`.

## Main results

* `Singularity.LargeField.exists_eq_sum_X_pow_mul_pow`: the decomposition `r = ∑_J X^J c_J^{p^d}` with the
  total-degree bound.
* `Singularity.LargeField.totalDegree_dehomogenize_le`: dehomogenization does not raise the total degree.
* `Singularity.LargeField.exists_isHomogeneous_dehomogenize_eq`: a polynomial of total degree at most `n` is the
  dehomogenization of a homogeneous polynomial of degree `n`.
* `Singularity.LargeField.homogeneousComponent_mul_of_isHomogeneous`: the homogeneous components of a product with a
  homogeneous polynomial.
-/

open MvPolynomial

namespace Singularity

namespace LargeField

section PowerSpan

variable {κ : Type*} [Field κ] {p : ℕ} [Fact p.Prime] [CharP κ p] [PerfectRing κ p] {e : ℕ}

private theorem totalDegree_C_mul_prod_X_pow_le (a : κ) (k : Fin e → ℕ) :
    (C a * ∏ i, (X i : MvPolynomial (Fin e) κ) ^ k i).totalDegree ≤ ∑ i, k i := by
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (totalDegree_pow _ _).trans ?_
  rw [totalDegree_X, mul_one]

/-- **A monomial in the `p ^ d`-power span.** Over a perfect field, `a X^s` is `X^J c^{p^d}` for the exponent
`J = s mod p^d`, with `c` of total degree at most `deg s / p^d`. -/
theorem exists_monomial_eq_sum_X_pow_mul_pow (d : ℕ) (s : Fin e →₀ ℕ) (a : κ) :
    ∃ c : (Fin e → Fin (p ^ d)) → MvPolynomial (Fin e) κ,
      monomial s a = ∑ J, (∏ k, X k ^ (J k : ℕ)) * c J ^ p ^ d ∧
        ∀ J, (c J).totalDegree ≤ s.degree / p ^ d := by
  classical
  have hp : p.Prime := Fact.out
  have hq : 0 < p ^ d := pow_pos hp.pos d
  have hroot : ((iterateFrobeniusEquiv κ p d).symm a) ^ p ^ d = a := by
    have := (iterateFrobeniusEquiv κ p d).apply_symm_apply a
    rwa [iterateFrobeniusEquiv_def] at this
  let β : Fin e → Fin (p ^ d) := fun k => ⟨s k % p ^ d, Nat.mod_lt _ hq⟩
  let Q : MvPolynomial (Fin e) κ :=
    C ((iterateFrobeniusEquiv κ p d).symm a) * ∏ k, X k ^ (s k / p ^ d)
  refine ⟨fun J => if J = β then Q else 0, ?_, fun J => ?_⟩
  · have hterm : ∀ J : Fin e → Fin (p ^ d),
        (∏ k, X k ^ (J k : ℕ)) * (if J = β then Q else 0) ^ p ^ d =
          if J = β then (∏ k, X k ^ (β k : ℕ)) * Q ^ p ^ d else 0 := by
      intro J
      split_ifs with h
      · rw [h]
      · rw [zero_pow (pow_ne_zero _ hp.ne_zero), mul_zero]
    rw [Finset.sum_congr rfl fun J _ => hterm J]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have hQ : Q ^ p ^ d = C a * ∏ k, X k ^ (p ^ d * (s k / p ^ d)) := by
      simp only [Q]
      rw [mul_pow, ← C_pow, hroot, ← Finset.prod_pow]
      congr 1
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [← pow_mul, mul_comm]
    rw [hQ, monomial_eq, Finsupp.prod_fintype _ _ fun i => pow_zero _, mul_left_comm,
      ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [← pow_add]
    congr 1
    exact (Nat.mod_add_div (s k) (p ^ d)).symm
  · dsimp only
    split_ifs
    · refine (totalDegree_C_mul_prod_X_pow_le _ _).trans ?_
      rw [Finsupp.degree_eq_sum, Nat.le_div_iff_mul_le hq, Finset.sum_mul]
      exact Finset.sum_le_sum fun k _ => Nat.div_mul_le_self _ _
    · simp

/-- **Lat1: the `p ^ d`-power span.** Over a perfect field `κ` of characteristic `p`, every polynomial `r` in `e`
variables is `∑_J X^J c_J^{p^d}`, the sum over the exponents `J` below `p ^ d`, with every `c_J` of total degree at
most `deg r / p^d`. -/
theorem exists_eq_sum_X_pow_mul_pow (d : ℕ) (r : MvPolynomial (Fin e) κ) :
    ∃ c : (Fin e → Fin (p ^ d)) → MvPolynomial (Fin e) κ,
      r = ∑ J, (∏ k, X k ^ (J k : ℕ)) * c J ^ p ^ d ∧
        ∀ J, (c J).totalDegree ≤ r.totalDegree / p ^ d := by
  classical
  choose c hc hcd using fun s => exists_monomial_eq_sum_X_pow_mul_pow (p := p) d s (r.coeff s)
  refine ⟨fun J => ∑ s ∈ r.support, c s J, ?_, fun J => ?_⟩
  · conv_lhs => rw [r.as_sum]
    simp_rw [sum_pow_char_pow, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun s _ => hc s
  · exact totalDegree_finsetSum_le fun s hs =>
      (hcd s J).trans (Nat.div_le_div_right (le_totalDegree hs))

end PowerSpan

section Dehomogenize

variable {κ : Type*} [Field κ] {σ τ : Type*}

/-- Substituting polynomials of total degree at most `1` does not raise the total degree. -/
theorem totalDegree_aeval_le_of_totalDegree_le_one (g : σ → MvPolynomial τ κ)
    (hg : ∀ i, (g i).totalDegree ≤ 1) (P : MvPolynomial σ κ) :
    (aeval g P).totalDegree ≤ P.totalDegree := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine totalDegree_finsetSum_le fun s hs => ?_
  rw [aeval_monomial, algebraMap_eq]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine le_trans ?_ (le_totalDegree hs)
  rw [Finsupp.prod, Finsupp.sum]
  refine (totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (totalDegree_pow _ _).trans ?_
  simpa using Nat.mul_le_mul_left (s i) (hg i)

variable (σ) in
/-- **Dehomogenization.** The `κ`-algebra map `κ[X_none, X_i] → κ[X_i]` sending the extra variable `X_none` to `1`. -/
noncomputable def dehomogenize : MvPolynomial (Option σ) κ →ₐ[κ] MvPolynomial σ κ :=
  aeval fun o => o.elim 1 X

theorem dehomogenize_X_none : dehomogenize σ (X none : MvPolynomial (Option σ) κ) = 1 := by
  rw [dehomogenize, aeval_X]
  rfl

theorem dehomogenize_rename_some (q : MvPolynomial σ κ) : dehomogenize σ (rename some q) = q := by
  rw [dehomogenize, aeval_rename]
  exact aeval_X_left_apply q

/-- Dehomogenization does not raise the total degree. -/
theorem totalDegree_dehomogenize_le (P : MvPolynomial (Option σ) κ) :
    (dehomogenize σ P).totalDegree ≤ P.totalDegree := by
  rw [dehomogenize]
  refine totalDegree_aeval_le_of_totalDegree_le_one _ (fun o => ?_) P
  cases o with
  | none => simp
  | some i => simp [totalDegree_X]

/-- **Homogenization.** A polynomial of total degree at most `n` is the dehomogenization of a homogeneous polynomial
of degree `n`. -/
theorem exists_isHomogeneous_dehomogenize_eq (q : MvPolynomial σ κ) {n : ℕ} (hq : q.totalDegree ≤ n) :
    ∃ Q : MvPolynomial (Option σ) κ, Q.IsHomogeneous n ∧ dehomogenize σ Q = q := by
  classical
  refine ⟨∑ s ∈ q.support, X none ^ (n - s.degree) * rename some (monomial s (q.coeff s)), ?_, ?_⟩
  · refine IsHomogeneous.sum _ _ _ fun s hs => ?_
    have hs' : s.degree ≤ n := (le_totalDegree hs).trans hq
    have h := (isHomogeneous_X_pow (R := κ) (none : Option σ) (n - s.degree)).mul
      ((isHomogeneous_monomial (d := s) (q.coeff s) rfl).rename_isHomogeneous (f := some))
    rwa [Nat.sub_add_cancel hs'] at h
  · rw [map_sum]
    conv_rhs => rw [q.as_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_mul, map_pow, dehomogenize_X_none, one_pow, one_mul, dehomogenize_rename_some]

/-- The homogeneous component of degree `M` of `c * g`, for `g` homogeneous of degree `k`, is the component of
degree `M - k` of `c` times `g` when `k ≤ M`, and `0` otherwise. -/
theorem homogeneousComponent_mul_of_isHomogeneous (c g : MvPolynomial σ κ) {k : ℕ} (M : ℕ)
    (hg : g.IsHomogeneous k) :
    homogeneousComponent M (c * g) = if k ≤ M then homogeneousComponent (M - k) c * g else 0 := by
  classical
  conv_lhs => rw [← sum_homogeneousComponent c, Finset.sum_mul, map_sum]
  have hterm : ∀ i, homogeneousComponent M (homogeneousComponent i c * g) =
      if M = i + k then homogeneousComponent i c * g else 0 := fun i =>
    homogeneousComponent_of_mem ((homogeneousComponent_isHomogeneous i c).mul hg)
  rw [Finset.sum_congr rfl fun i _ => hterm i]
  split_ifs with hkM
  · rw [Finset.sum_eq_single (M - k)]
    · rw [ite_eq_left (by omega)]
    · intro i _ hi
      rw [ite_eq_right (by omega)]
    · intro hmem
      rw [Finset.mem_range, not_lt] at hmem
      have h0 : homogeneousComponent (M - k) c = 0 := by
        apply homogeneousComponent_eq_zero
        omega
      rw [ite_eq_left (by omega), h0, zero_mul]
  · exact Finset.sum_eq_zero fun i _ => ite_eq_right (by omega)

end Dehomogenize

end LargeField

end Singularity
