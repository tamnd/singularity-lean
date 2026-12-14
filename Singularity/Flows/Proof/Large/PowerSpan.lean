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

This file is part Lat1 of the solution lattice in step T-D of item F33 of the plan for Statement F (issue #1434).

Let `κ` be a perfect field of characteristic `p` and `q = p ^ d`. Write each exponent `s k` of a monomial as
`s k % q + q * (s k / q)`. Since every element of `κ` has a `q`-th root, `a X^s` is then `X^j b^q` with
`j k = s k % q < q` and `b` a monomial of degree at most `deg s / q`. Adding up the monomials of a polynomial `r`,
grouped by the remainder exponent `j`, gives `r = ∑_j X^j c_j^q` with `deg c_j ≤ deg r / q`. The sum is built one
monomial at a time, so the `q`-th power is additive at every step.

The second half compares total degrees in `κ[X_1, …, X_e]` with homogeneous polynomials in one more variable
`X_none`. Dehomogenization substitutes `1` for `X_none`. A polynomial of total degree at most `n` lifts to a
homogeneous one of degree `n` by multiplying its homogeneous component of degree `i` by `X_none ^ (n - i)`.

## Main definitions

* `Singularity.LargeField.dehomogenize`: the `κ`-algebra map `κ[X_none, X_i] → κ[X_i]` with `X_none ↦ 1`.

## Main results

* `Singularity.LargeField.exists_eq_sum_X_pow_mul_pow`: `r = ∑_j X^j c_j^q` with `deg c_j ≤ deg r / q`.
* `Singularity.LargeField.totalDegree_dehomogenize_le`: dehomogenization does not raise the total degree.
* `Singularity.LargeField.exists_isHomogeneous_dehomogenize_eq`: a polynomial of total degree at most `n` is the
  dehomogenization of a homogeneous polynomial of degree `n`.
* `Singularity.LargeField.homogeneousComponent_mul_of_isHomogeneous`: a homogeneous component of a product with a
  homogeneous factor.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPolynomial

namespace Singularity.LargeField

section Frobenius

variable {κ : Type*} [Field κ] {p : ℕ} [Fact p.Prime] [CharP κ p] [PerfectRing κ p] {e : ℕ}

/-- A product of powers of all the variables is a monomial with coefficient `1`. -/
private theorem prod_X_pow_eq_monomial_one (j : Fin e → ℕ) :
    (∏ k, X k ^ j k : MvPolynomial (Fin e) κ) = monomial (Finsupp.equivFunOnFinite.symm j) 1 := by
  rw [monomial_eq, C_1, one_mul, Finsupp.prod_fintype _ _ fun k => pow_zero _]
  rfl

/-- **A monomial in the `p ^ d`-power span.** Over a perfect field, `a X^s` is `X^j b^(p^d)` for the remainder
exponent `j = s mod p^d`, where `b` is a monomial of total degree at most `deg s / p^d`; all other terms vanish. -/
theorem exists_monomial_eq_sum_X_pow_mul_pow (d : ℕ) (s : Fin e →₀ ℕ) (a : κ) :
    ∃ c : (Fin e → Fin (p ^ d)) → MvPolynomial (Fin e) κ, monomial s a =
      ∑ J, (∏ k, X k ^ (J k : ℕ)) * c J ^ p ^ d ∧ ∀ J, (c J).totalDegree ≤ s.degree / p ^ d := by
  have hp : p.Prime := Fact.out
  have hpd : 0 < p ^ d := pow_pos hp.pos d
  let j : Fin e → Fin (p ^ d) := fun k => ⟨s k % p ^ d, Nat.mod_lt _ hpd⟩
  let t : Fin e →₀ ℕ := Finsupp.equivFunOnFinite.symm fun k => s k / p ^ d
  let b : κ := (iterateFrobeniusEquiv κ p d).symm a
  have hb : b ^ p ^ d = a := (iterateFrobeniusEquiv κ p d).apply_symm_apply a
  refine ⟨Pi.single j (monomial t b), ?_, fun J => ?_⟩
  · have hrest : ∀ J ∈ Finset.univ, J ≠ j →
        (∏ k, X k ^ (J k : ℕ)) *
          (Pi.single j (monomial t b) : (Fin e → Fin (p ^ d)) → MvPolynomial (Fin e) κ) J ^ p ^ d = 0 :=
      fun J _ hJ => by rw [Pi.single_eq_of_ne hJ, zero_pow hpd.ne', mul_zero]
    rw [Finset.sum_eq_single j hrest (fun h => absurd (Finset.mem_univ j) h), Pi.single_eq_same,
      monomial_pow, hb, prod_X_pow_eq_monomial_one fun k => (j k : ℕ), monomial_mul_monomial, one_mul]
    have hs : s = Finsupp.equivFunOnFinite.symm (fun k => (j k : ℕ)) + p ^ d • t := by
      ext k
      simp [j, t, Nat.mod_add_div]
    rw [← hs]
  · rcases eq_or_ne J j with rfl | hJ
    · rw [Pi.single_eq_same]
      refine (totalDegree_monomial_le _ _).trans ?_
      show t.degree ≤ _
      rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum, Nat.le_div_iff_mul_le hpd, Finset.sum_mul]
      exact Finset.sum_le_sum fun k _ => Nat.div_mul_le_self _ _
    · rw [Pi.single_eq_of_ne hJ, totalDegree_zero]
      exact Nat.zero_le _

/-- **Lat1: the `p ^ d`-power span.** Over a perfect field `κ` of characteristic `p`, every polynomial `r` in `e`
variables is `∑_J X^J c_J^{p^d}`, the sum over the exponents `J` below `p ^ d`, with every `c_J` of total degree at
most `deg r / p^d`. -/
theorem exists_eq_sum_X_pow_mul_pow (d : ℕ) (r : MvPolynomial (Fin e) κ) :
    ∃ c : (Fin e → Fin (p ^ d)) → MvPolynomial (Fin e) κ, r =
      ∑ J, (∏ k, X k ^ (J k : ℕ)) * c J ^ p ^ d ∧ ∀ J, (c J).totalDegree ≤ r.totalDegree / p ^ d := by
  classical
  have hp : p.Prime := Fact.out
  -- the partial sums of the monomials of `r` over any set of exponents of degree at most `deg r`
  suffices H : ∀ S : Finset (Fin e →₀ ℕ), (∀ s ∈ S, s.degree ≤ r.totalDegree) →
      ∃ c : (Fin e → Fin (p ^ d)) → MvPolynomial (Fin e) κ, ∑ s ∈ S, monomial s (r.coeff s) =
        ∑ J, (∏ k, X k ^ (J k : ℕ)) * c J ^ p ^ d ∧ ∀ J, (c J).totalDegree ≤ r.totalDegree / p ^ d by
    obtain ⟨c, hc, hcd⟩ := H r.support fun s hs => le_totalDegree hs
    exact ⟨c, r.as_sum.trans hc, hcd⟩
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro _
    refine ⟨0, ?_, fun J => by simp⟩
    simp [hp.ne_zero]
  | @insert s S hs ih =>
    intro hS
    obtain ⟨c, hc, hcd⟩ := ih fun s' hs' => hS s' (Finset.mem_insert_of_mem hs')
    obtain ⟨c', hc', hcd'⟩ := exists_monomial_eq_sum_X_pow_mul_pow (p := p) d s (r.coeff s)
    refine ⟨c' + c, ?_, fun J => (totalDegree_add _ _).trans (max_le ?_ (hcd J))⟩
    · rw [Finset.sum_insert hs, hc, hc', ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun J _ => ?_
      rw [Pi.add_apply, add_pow_char_pow, mul_add]
    · exact (hcd' J).trans (Nat.div_le_div_right (hS s (Finset.mem_insert_self s S)))

end Frobenius

section Homogenization

variable {κ : Type*} [Field κ] {σ τ : Type*}

/-- Substituting polynomials of total degree at most `1` does not raise the total degree. -/
theorem totalDegree_aeval_le_of_totalDegree_le_one (g : σ → MvPolynomial τ κ)
    (hg : ∀ i, (g i).totalDegree ≤ 1) (P : MvPolynomial σ κ) :
    (aeval g P).totalDegree ≤ P.totalDegree := by
  -- expand `aeval g P` as a sum over the support of `P`
  rw [aeval_def, eval₂_eq]
  refine totalDegree_finsetSum_le fun s hs => (totalDegree_mul _ _).trans ?_
  rw [algebraMap_eq, totalDegree_C, zero_add]
  have hdeg : ∑ i ∈ s.support, (g i ^ s i).totalDegree ≤ s.degree :=
    Finset.sum_le_sum fun i _ => (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (s i) (hg i))
  exact ((totalDegree_finsetProd _ _).trans hdeg).trans (le_totalDegree hs)

variable (σ) in
/-- **Dehomogenization.** The `κ`-algebra map `κ[X_none, X_i] → κ[X_i]` sending the extra variable `X_none` to `1`. -/
noncomputable def dehomogenize : MvPolynomial (Option σ) κ →ₐ[κ] MvPolynomial σ κ :=
  aeval fun o : Option σ => Option.elim o 1 X

theorem dehomogenize_X_none : dehomogenize σ (X none : MvPolynomial (Option σ) κ) = 1 :=
  aeval_X _ _

theorem dehomogenize_rename_some (q : MvPolynomial σ κ) : dehomogenize σ (rename some q) = q :=
  (aeval_rename _ _ _).trans (aeval_X_left_apply q)

/-- Dehomogenization does not raise the total degree. -/
theorem totalDegree_dehomogenize_le (P : MvPolynomial (Option σ) κ) :
    (dehomogenize σ P).totalDegree ≤ P.totalDegree :=
  totalDegree_aeval_le_of_totalDegree_le_one _ (fun o => by cases o <;> simp [totalDegree_X]) P

/-- **Homogenization.** A polynomial of total degree at most `n` is the dehomogenization of a homogeneous polynomial
of degree `n`: multiply its homogeneous component of degree `i` by `X_none ^ (n - i)`. -/
theorem exists_isHomogeneous_dehomogenize_eq (q : MvPolynomial σ κ) {n : ℕ} (hq : q.totalDegree ≤ n) :
    ∃ Q : MvPolynomial (Option σ) κ, Q.IsHomogeneous n ∧ dehomogenize σ Q = q := by
  refine ⟨∑ i ∈ Finset.range (n + 1), X none ^ (n - i) * rename some (homogeneousComponent i q), ?_, ?_⟩
  · refine IsHomogeneous.sum _ _ _ fun i hi => ?_
    have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have h := (isHomogeneous_X_pow (R := κ) (none : Option σ) (n - i)).mul
      ((homogeneousComponent_isHomogeneous i q).rename_isHomogeneous (f := some))
    rwa [Nat.sub_add_cancel hin] at h
  · simp only [map_sum, map_mul, map_pow, dehomogenize_X_none, one_pow, one_mul, dehomogenize_rename_some]
    -- the components of degree above `deg q` vanish
    have hsub : ∑ i ∈ Finset.range (q.totalDegree + 1), homogeneousComponent i q =
        ∑ i ∈ Finset.range (n + 1), homogeneousComponent i q := by
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun i _ hi => ?_
      apply homogeneousComponent_eq_zero
      simp only [Finset.mem_range, not_lt] at hi
      omega
    rw [← hsub, sum_homogeneousComponent q]

/-- The homogeneous component of degree `M` of `c * g`, for `g` homogeneous of degree `k`, is the component of
degree `M - k` of `c` times `g` when `k ≤ M`, and `0` otherwise. -/
theorem homogeneousComponent_mul_of_isHomogeneous (c g : MvPolynomial σ κ) {k : ℕ} (M : ℕ)
    (hg : g.IsHomogeneous k) :
    homogeneousComponent M (c * g) = if k ≤ M then homogeneousComponent (M - k) c * g else 0 := by
  classical
  -- the component of degree `i` of `c` times `g` is homogeneous of degree `i + k`
  have hi : ∀ i, homogeneousComponent M (homogeneousComponent i c * g) =
      if M = i + k then homogeneousComponent i c * g else 0 := fun i =>
    homogeneousComponent_of_mem ((homogeneousComponent_isHomogeneous i c).mul hg)
  nth_rw 1 [← sum_homogeneousComponent c]
  rw [Finset.sum_mul, map_sum, Finset.sum_congr rfl fun i _ => hi i]
  by_cases hkM : k ≤ M
  · rw [ite_eq_left hkM]
    have hj : ∀ i, (if M = i + k then homogeneousComponent i c * g else 0) =
        if i = M - k then homogeneousComponent (M - k) c * g else 0 := fun i => by
      by_cases hiM : i = M - k
      · subst hiM
        rw [ite_eq_left (by omega), ite_eq_left rfl]
      · rw [ite_eq_right (by omega), ite_eq_right hiM]
    simp only [hj, Finset.sum_ite_eq', Finset.mem_range]
    split_ifs with hlt
    · rfl
    · rw [homogeneousComponent_eq_zero, zero_mul]
      omega
  · rw [ite_eq_right hkM]
    exact Finset.sum_eq_zero fun i _ => ite_eq_right (by omega)

end Homogenization

end Singularity.LargeField
