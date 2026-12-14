/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.MvPowerSeries.Substitution
import Mathlib.RingTheory.MvPowerSeries.Derivative
import Mathlib.RingTheory.MvPowerSeries.Trunc
import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# The chain rule for the substitution of power series

For power series `a_l` without constant terms over a commutative ring, the partial derivatives of a substitution `f(a)` satisfy `∂_i f(a) = ∑_l (∂_l f)(a) ∂_i a_l`. The rule was proved for the log-Jacobian ideal in the completion `k[[x]]` (`Singularity/Invariant/LogJacobianCompletion.lean`), and it also gives the chain rule for the Jacobian determinant of an Artin-Schreier tower, step Q6d of Lemma Q of the plan for Statement F (issue #1434). This file holds it on its own so that both can use it.

## Main results

* `Singularity.order_le_order_subst`: a substitution of power series without constant terms does not lower the order.
* `Singularity.pderiv_aeval_series_eq_sum`: the chain rule for a polynomial `P`.
* `Singularity.pderiv_subst`: the chain rule `∂_i f(a) = ∑_l (∂_l f)(a) ∂_i a_l` for power series `a_l` without constant terms.
-/

open MvPowerSeries
open scoped Matrix

namespace Singularity

/-! ### The chain rule for the substitution of power series -/

section Chain

variable {σ k : Type*} [CommRing k] [Fintype σ]

omit [Fintype σ] in
/-- If `f` has order at least `n + 1`, then `∂_i f` has order at least `n`. -/
theorem natCast_le_order_pderiv {n : ℕ} {f : MvPowerSeries σ k}
    (h : ((n + 1 : ℕ) : ℕ∞) ≤ f.order) (i : σ) : (n : ℕ∞) ≤ (pderiv i f).order := by
  refine nat_le_order fun d hd => ?_
  have hd' : (d + Finsupp.single i 1).degree < n + 1 := by
    rw [map_add, Finsupp.degree_single]
    omega
  rw [coeff_pderiv, coeff_of_lt_order (lt_of_lt_of_le (by exact_mod_cast hd') h), zero_mul]

/-- A substitution of power series without constant terms does not lower the order. -/
theorem order_le_order_subst {a : σ → MvPowerSeries σ k} (ha : ∀ i, constantCoeff (a i) = 0)
    (f : MvPowerSeries σ k) : f.order ≤ (subst a f).order := by
  have h1 : (1 : ℕ∞) ≤ ⨅ i, (a i).order :=
    le_iInf fun i => one_le_order_iff_constCoeff_eq_zero.mpr (ha i)
  calc f.order = 1 * f.order := (one_mul _).symm
    _ ≤ (⨅ i, (a i).order) * f.order := mul_le_mul' h1 le_rfl
    _ ≤ (subst a f).order := le_order_subst (hasSubst_of_constantCoeff_zero ha) f

/-- The chain rule for the evaluation of a polynomial at power series:
`∂_i P(a) = ∑_l (∂_l P)(a) ∂_i a_l`. -/
theorem pderiv_aeval_series_eq_sum (a : σ → MvPowerSeries σ k) (i : σ) (P : MvPolynomial σ k) :
    pderiv i (MvPolynomial.aeval a P) =
      ∑ l, MvPolynomial.aeval a (MvPolynomial.pderiv l P) * pderiv i (a l) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [Derivation.map_algebraMap]
  | add P Q hP hQ => simp only [map_add, hP, hQ, add_mul, Finset.sum_add_distrib]
  | mul_X P m hP =>
    have hX : ∑ l, MvPolynomial.aeval a
        (MvPolynomial.pderiv l (MvPolynomial.X m : MvPolynomial σ k)) * pderiv i (a l) =
          pderiv i (a m) := by
      rw [Finset.sum_eq_single m (fun (l : σ) _ (hl : l ≠ m) => by
          rw [MvPolynomial.pderiv_X_of_ne (Ne.symm hl), map_zero, zero_mul])
        (fun h => absurd (Finset.mem_univ m) h), MvPolynomial.pderiv_X_self, map_one, one_mul]
    have e : ∀ l, MvPolynomial.aeval a (MvPolynomial.pderiv l (P * MvPolynomial.X m)) *
        pderiv i (a l) = MvPolynomial.aeval a (MvPolynomial.pderiv l P) * pderiv i (a l) * a m +
          MvPolynomial.aeval a P * (MvPolynomial.aeval a (MvPolynomial.pderiv l
            (MvPolynomial.X m : MvPolynomial σ k)) * pderiv i (a l)) := fun l => by
      rw [MvPolynomial.pderiv_mul, map_add, map_mul, map_mul, MvPolynomial.aeval_X]
      ring
    rw [Finset.sum_congr rfl fun l _ => e l, Finset.sum_add_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum, hX, ← hP, map_mul, MvPolynomial.aeval_X, Derivation.leibniz, smul_eq_mul,
      smul_eq_mul]
    ring

/-- **The chain rule in `k[[x]]`.** For power series `a_l` without constant terms,
`∂_i f(a) = ∑_l (∂_l f)(a) ∂_i a_l`. The proof compares the coefficients of degree `e`: the
truncation `P` of `f` at the degree `|e| + 2` is a polynomial, and the rest `f - P` does not
change these coefficients. -/
theorem pderiv_subst {a : σ → MvPowerSeries σ k} (ha : ∀ l, constantCoeff (a l) = 0) (i : σ)
    (f : MvPowerSeries σ k) :
    pderiv i (subst a f) = ∑ l, subst a (pderiv l f) * pderiv i (a l) := by
  have hS := hasSubst_of_constantCoeff_zero ha
  ext e
  set N := e.degree + 2 with hN
  set P : MvPolynomial σ k := truncTotal N f with hP
  have hr : ((N : ℕ) : ℕ∞) ≤ (f - (P : MvPowerSeries σ k)).order := nat_le_order fun d hd => by
    rw [map_sub, MvPolynomial.coeff_coe, hP, coeff_truncTotal _ hd, sub_self]
  have hpoly : pderiv i (subst a (P : MvPowerSeries σ k)) =
      ∑ l, subst a (pderiv l (P : MvPowerSeries σ k)) * pderiv i (a l) := by
    rw [subst_coe, pderiv_aeval_series_eq_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [pderiv_coe, subst_coe]
  have h1 : coeff e (pderiv i (subst a (f - (P : MvPowerSeries σ k)))) = 0 := by
    rw [coeff_pderiv, coeff_of_lt_order, zero_mul]
    refine lt_of_lt_of_le ?_ (hr.trans (order_le_order_subst ha _))
    have : (e + Finsupp.single i 1).degree < N := by
      rw [map_add, Finsupp.degree_single]
      omega
    exact_mod_cast this
  have h2 : ∀ l, coeff e (subst a (pderiv l (f - (P : MvPowerSeries σ k))) * pderiv i (a l)) =
      0 := fun l => by
    apply coeff_of_lt_order
    have h3 : ((e.degree + 1 : ℕ) : ℕ∞) ≤
        (subst a (pderiv l (f - (P : MvPowerSeries σ k)))).order :=
      (natCast_le_order_pderiv hr l).trans (order_le_order_subst ha _)
    refine lt_of_lt_of_le ?_ (h3.trans (le_self_add.trans le_order_mul))
    exact_mod_cast Nat.lt_succ_self _
  have hlin : ∀ g h : MvPowerSeries σ k,
      pderiv i (subst a (g + h)) - ∑ l, subst a (pderiv l (g + h)) * pderiv i (a l) =
        (pderiv i (subst a g) - ∑ l, subst a (pderiv l g) * pderiv i (a l)) +
          (pderiv i (subst a h) - ∑ l, subst a (pderiv l h) * pderiv i (a l)) := by
    intro g h
    simp only [subst_add hS, map_add, add_mul, Finset.sum_add_distrib]
    ring
  rw [← sub_eq_zero, ← map_sub]
  have hf : f = (P : MvPowerSeries σ k) + (f - (P : MvPowerSeries σ k)) := (add_sub_cancel _ _).symm
  rw [hf, hlin, hpoly, sub_self, zero_add, map_sub, h1, map_sum,
    Finset.sum_eq_zero fun l _ => h2 l, sub_self]

end Chain

end Singularity
