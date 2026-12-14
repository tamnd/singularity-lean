/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Letter.Additive.Defs
import Singularity.Flows.Additive

/-!
# Evaluating p-polynomials

Statement C, issue #1435 (R1 block B3.3). The value `additivePolyEval p a x` of the p-polynomial
with coefficient list `a` is the sum of the `aₙ x ^ p ^ n`. It is linear in `a`, and in
characteristic `p` it is additive in `x`. The polynomial `additivePolyToPoly p a`, the sum of the
`aₙ X ^ p ^ n`, has this value at `x`; the polynomials of this form are exactly the p-polynomials
of `Singularity.IsPPolynomial`.

* `additivePolyEval_add_left`, `additivePolyEval_smul_left` and `additivePolyEvalLinear`: linearity
  in the coefficient list.
* `additivePolyEval_X_pow_mul` and `additivePolyEval_map`: shifting the list and mapping it.
* `additivePolyToPoly`, `eval_additivePolyToPoly`, `natDegree_additivePolyToPoly` and
  `isPPolynomial_iff_exists_additivePolyToPoly`: the polynomial of a coefficient list.
* `additivePolyEval_add_right` and `additivePolyAddHom`: additivity in characteristic `p`.
* `finite_setOf_additivePolyEval_eq`, `additivePolyEval_ext` and `additivePolyEval_surjective`:
  fibres are finite, values determine the list over an infinite field, and over an algebraically
  closed field a nonzero list gives a surjective map.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

namespace Singularity.Charts.Letter

open Set Polynomial

universe v w

section Field

variable (p : ℕ) {κ : Type v} [Field κ]

theorem additivePolyEval_eq_sum (a : κ[X]) (x : κ) :
    additivePolyEval p a x = a.sum fun n c => c * x ^ p ^ n :=
  rfl

@[simp] theorem additivePolyEval_zero_left (x : κ) : additivePolyEval p 0 x = 0 := by
  simp [additivePolyEval]

theorem additivePolyEval_add_left (a b : κ[X]) (x : κ) :
    additivePolyEval p (a + b) x = additivePolyEval p a x + additivePolyEval p b x := by
  simp only [additivePolyEval_eq_sum]
  exact sum_add_index a b _ (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _

theorem additivePolyEval_smul_left (c : κ) (a : κ[X]) (x : κ) :
    additivePolyEval p (c • a) x = c * additivePolyEval p a x := by
  simp only [additivePolyEval_eq_sum]
  rw [sum_smul_index _ _ _ fun _ => zero_mul _, Polynomial.sum, Polynomial.sum, Finset.mul_sum]
  simp only [mul_assoc]

/-- Evaluation at `x`, as a linear map of the coefficient list. -/
noncomputable def additivePolyEvalLinear (x : κ) : κ[X] →ₗ[κ] κ where
  toFun a := additivePolyEval p a x
  map_add' a b := additivePolyEval_add_left p a b x
  map_smul' c a := additivePolyEval_smul_left p c a x

@[simp] theorem additivePolyEvalLinear_apply (x : κ) (a : κ[X]) :
    additivePolyEvalLinear p x a = additivePolyEval p a x :=
  rfl

theorem additivePolyEval_neg_left (a : κ[X]) (x : κ) :
    additivePolyEval p (-a) x = -additivePolyEval p a x :=
  map_neg (additivePolyEvalLinear p x) a

theorem additivePolyEval_sub_left (a b : κ[X]) (x : κ) :
    additivePolyEval p (a - b) x = additivePolyEval p a x - additivePolyEval p b x :=
  map_sub (additivePolyEvalLinear p x) a b

theorem additivePolyEval_sum_left {α : Type w} (s : Finset α) (a : α → κ[X]) (x : κ) :
    additivePolyEval p (∑ i ∈ s, a i) x = ∑ i ∈ s, additivePolyEval p (a i) x :=
  map_sum (additivePolyEvalLinear p x) a s

theorem additivePolyEval_monomial (n : ℕ) (c x : κ) :
    additivePolyEval p (monomial n c) x = c * x ^ p ^ n := by
  rw [additivePolyEval_eq_sum, sum_monomial_index c _ (zero_mul _)]

theorem additivePolyEval_C (c x : κ) : additivePolyEval p (C c) x = c * x := by
  rw [← monomial_zero_left, additivePolyEval_monomial, pow_zero, pow_one]

theorem additivePolyEval_C_mul (c : κ) (a : κ[X]) (x : κ) :
    additivePolyEval p (C c * a) x = c * additivePolyEval p a x := by
  rw [C_mul', additivePolyEval_smul_left]

/-- Multiplying the coefficient list by `X ^ k` precomposes with `x ↦ x ^ p ^ k`. -/
theorem additivePolyEval_X_pow_mul (k : ℕ) (a : κ[X]) (x : κ) :
    additivePolyEval p (X ^ k * a) x = additivePolyEval p a (x ^ p ^ k) := by
  induction a using Polynomial.induction_on' with
  | add a b ha hb =>
    rw [mul_add, additivePolyEval_add_left, additivePolyEval_add_left, ha, hb]
  | monomial n c =>
    rw [X_pow_mul_monomial, additivePolyEval_monomial, additivePolyEval_monomial, ← pow_mul,
      ← pow_add, add_comm k n]

theorem additivePolyEval_map {κ' : Type w} [Field κ'] (f : κ →+* κ') (a : κ[X]) (x : κ) :
    additivePolyEval p (a.map f) (f x) = f (additivePolyEval p a x) := by
  induction a using Polynomial.induction_on' with
  | add a b ha hb =>
    rw [Polynomial.map_add, additivePolyEval_add_left, additivePolyEval_add_left, ha, hb, map_add]
  | monomial n c =>
    rw [map_monomial, additivePolyEval_monomial, additivePolyEval_monomial, map_mul, map_pow]

/-- The p-polynomial with coefficient list `a`, as a polynomial: the sum of the `aₙ X ^ p ^ n`. -/
noncomputable def additivePolyToPoly (a : κ[X]) : κ[X] :=
  a.sum fun n c => monomial (p ^ n) c

theorem eval_additivePolyToPoly (a : κ[X]) (x : κ) :
    (additivePolyToPoly p a).eval x = additivePolyEval p a x := by
  simp only [additivePolyToPoly, Polynomial.sum, eval_finsetSum, eval_monomial, additivePolyEval]

theorem coeff_additivePolyToPoly (a : κ[X]) (m : ℕ) :
    (additivePolyToPoly p a).coeff m = ∑ n ∈ a.support, if p ^ n = m then a.coeff n else 0 := by
  simp only [additivePolyToPoly, Polynomial.sum, finsetSum_coeff, coeff_monomial]

theorem additivePolyToPoly_add (a b : κ[X]) :
    additivePolyToPoly p (a + b) = additivePolyToPoly p a + additivePolyToPoly p b :=
  sum_add_index a b _ (fun _ => monomial_zero_right _) fun _ _ _ => map_add _ _ _

/-- The polynomial of a coefficient list is a p-polynomial. -/
theorem isPPolynomial_additivePolyToPoly (a : κ[X]) : IsPPolynomial p (additivePolyToPoly p a) := by
  intro m hm
  rw [coeff_additivePolyToPoly] at hm
  obtain ⟨n, -, hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  by_contra h
  exact hn (ite_eq_right fun e => h ⟨n, e.symm⟩)

variable [hp : Fact p.Prime]

theorem additivePolyEval_zero_right (a : κ[X]) : additivePolyEval p a 0 = 0 :=
  Finset.sum_eq_zero fun n _ => by rw [zero_pow (pow_ne_zero n hp.out.ne_zero), mul_zero]

theorem coeff_additivePolyToPoly_pow (a : κ[X]) (i : ℕ) :
    (additivePolyToPoly p a).coeff (p ^ i) = a.coeff i := by
  have hinj : ∀ n, p ^ n = p ^ i ↔ n = i := fun n => (Nat.pow_right_injective hp.out.two_le).eq_iff
  simp only [coeff_additivePolyToPoly, hinj, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · exact (notMem_support_iff.1 h).symm

theorem natDegree_additivePolyToPoly {a : κ[X]} (ha : a ≠ 0) :
    (additivePolyToPoly p a).natDegree = p ^ a.natDegree := by
  refine natDegree_eq_of_le_of_coeff_ne_zero (natDegree_le_iff_coeff_eq_zero.2 fun m hm => ?_)
    (by rwa [coeff_additivePolyToPoly_pow, ← leadingCoeff, leadingCoeff_ne_zero])
  rw [coeff_additivePolyToPoly]
  refine Finset.sum_eq_zero fun n hn => ite_eq_right fun e => ?_
  have := le_natDegree_of_mem_supp n hn
  have := Nat.pow_le_pow_right hp.out.pos this
  omega

theorem leadingCoeff_additivePolyToPoly (a : κ[X]) :
    (additivePolyToPoly p a).leadingCoeff = a.leadingCoeff := by
  obtain rfl | ha := eq_or_ne a 0
  · simp [additivePolyToPoly]
  rw [leadingCoeff, natDegree_additivePolyToPoly p ha, coeff_additivePolyToPoly_pow, leadingCoeff]

theorem additivePolyToPoly_eq_zero_iff {a : κ[X]} : additivePolyToPoly p a = 0 ↔ a = 0 := by
  refine ⟨fun h => ?_, fun h => by simp [h, additivePolyToPoly]⟩
  ext i
  rw [← coeff_additivePolyToPoly_pow p a i, h, coeff_zero, coeff_zero]

/-- The p-polynomials are exactly the polynomials of coefficient lists. -/
theorem isPPolynomial_iff_exists_additivePolyToPoly {A : κ[X]} :
    IsPPolynomial p A ↔ ∃ a : κ[X], additivePolyToPoly p a = A := by
  refine ⟨fun hA => ?_, fun ⟨a, ha⟩ => ha ▸ isPPolynomial_additivePolyToPoly p a⟩
  refine ⟨∑ i ∈ Finset.range (A.natDegree + 1), monomial i (A.coeff (p ^ i)), ?_⟩
  ext m
  by_cases hm : ∃ j, m = p ^ j
  · obtain ⟨j, rfl⟩ := hm
    rw [coeff_additivePolyToPoly_pow, finsetSum_coeff]
    simp only [coeff_monomial, Finset.sum_ite_eq', Finset.mem_range]
    split_ifs with hj
    · rfl
    · refine (coeff_eq_zero_of_natDegree_lt ?_).symm
      have : j < p ^ j := Nat.lt_pow_self hp.out.one_lt
      omega
  · rw [coeff_additivePolyToPoly,
      Finset.sum_eq_zero fun n _ => ite_eq_right fun e => hm ⟨n, e.symm⟩]
    by_contra h
    exact hm (hA m (Ne.symm h))

theorem finite_setOf_additivePolyEval_eq {a : κ[X]} (ha : a ≠ 0) (y : κ) :
    {x | additivePolyEval p a x = y}.Finite := by
  have h0 : additivePolyToPoly p a - C y ≠ 0 := fun h => by
    have := congrArg natDegree h
    rw [natDegree_sub_C, natDegree_additivePolyToPoly p ha, natDegree_zero] at this
    exact pow_ne_zero _ hp.out.ne_zero this
  refine (finite_setOfPred_isRoot h0).subset fun x (hx : additivePolyEval p a x = y) => ?_
  show IsRoot _ x
  rw [IsRoot, eval_sub, eval_C, eval_additivePolyToPoly, hx, sub_self]

theorem eq_zero_of_forall_additivePolyEval_eq_zero [Infinite κ] {a : κ[X]}
    (h : ∀ x, additivePolyEval p a x = 0) : a = 0 := by
  by_contra ha
  refine infinite_univ (finite_setOf_additivePolyEval_eq p ha 0 |>.subset fun x _ => ?_)
  exact h x

theorem additivePolyEval_ext [Infinite κ] {a b : κ[X]}
    (h : ∀ x, additivePolyEval p a x = additivePolyEval p b x) : a = b :=
  sub_eq_zero.1 (eq_zero_of_forall_additivePolyEval_eq_zero p fun x => by
    rw [additivePolyEval_sub_left, h, sub_self])

theorem additivePolyEval_surjective [IsAlgClosed κ] {a : κ[X]} (ha : a ≠ 0) :
    Function.Surjective (additivePolyEval p a) := by
  intro y
  have hdeg : 0 < degree (additivePolyToPoly p a) := by
    rw [degree_eq_natDegree ((additivePolyToPoly_eq_zero_iff p).not.2 ha),
      natDegree_additivePolyToPoly p ha, Nat.cast_pos]
    exact pow_pos hp.out.pos _
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root (additivePolyToPoly p a - C y)
    (by rw [degree_sub_C hdeg]; exact hdeg.ne')
  refine ⟨x, ?_⟩
  rwa [IsRoot, eval_sub, eval_C, eval_additivePolyToPoly, sub_eq_zero] at hx

variable [CharP κ p]

theorem additivePolyEval_add_right (a : κ[X]) (x y : κ) :
    additivePolyEval p a (x + y) = additivePolyEval p a x + additivePolyEval p a y := by
  simp only [additivePolyEval, add_pow_char_pow, mul_add, Finset.sum_add_distrib]

/-- Evaluation of a coefficient list in characteristic `p`, as an additive map. -/
noncomputable def additivePolyAddHom (a : κ[X]) : κ →+ κ :=
  AddMonoidHom.mk' (additivePolyEval p a) (additivePolyEval_add_right p a)

@[simp] theorem additivePolyAddHom_apply (a : κ[X]) (x : κ) :
    additivePolyAddHom p a x = additivePolyEval p a x :=
  rfl

theorem additivePolyEval_neg_right (a : κ[X]) (x : κ) :
    additivePolyEval p a (-x) = -additivePolyEval p a x :=
  map_neg (additivePolyAddHom p a) x

theorem additivePolyEval_sub_right (a : κ[X]) (x y : κ) :
    additivePolyEval p a (x - y) = additivePolyEval p a x - additivePolyEval p a y :=
  map_sub (additivePolyAddHom p a) x y

theorem additivePolyEval_sum_right {α : Type w} (s : Finset α) (a : κ[X]) (x : α → κ) :
    additivePolyEval p a (∑ i ∈ s, x i) = ∑ i ∈ s, additivePolyEval p a (x i) :=
  map_sum (additivePolyAddHom p a) x s

end Field

end Singularity.Charts.Letter
