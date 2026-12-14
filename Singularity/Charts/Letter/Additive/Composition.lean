/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Letter.Additive.PolyEval

/-!
# Composing p-polynomials, and evaluating characters

Statement C, issue #1435 (R1 block B3.3). The composite of the p-polynomials with coefficient lists
`a` and `b` has the coefficient list `additiveComp p a b`, the sum of the
`aᵢ bⱼ ^ p ^ i X ^ (i + j)`. In characteristic `p` its polynomial is the composite of the two
polynomials, so its value is the composite of the values, its degree is the sum of the degrees,
and composition is associative and additive on both sides.

The second part collects the algebra of a character `characterEval p χ`: it is linear in `χ`,
additive in the point in characteristic `p`, and commutes with composition on the left.

* `additivePolyToPoly_additiveComp` and `additivePolyEval_additiveComp`: the composite.
* `additiveComp_assoc`, `additiveComp_add_left` and `additiveComp_add_right`: the algebra.
* `leadingCoeff_additiveComp` and `natDegree_additiveComp`: the leading coefficient and degree.
* `characterEval_add_left`, `characterEval_add_right`, `characterAddHom` and
  `characterEval_additiveComp`: characters.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

namespace Singularity.Charts.Letter

open Set Polynomial

universe v w

section Comp

variable (p : ℕ) {κ : Type v} [Field κ]

/-- The coefficient list of the composite of the p-polynomials with lists `a` and `b`: the sum of
the `aᵢ bⱼ ^ p ^ i X ^ (i + j)`. -/
noncomputable def additiveComp (a b : κ[X]) : κ[X] :=
  a.sum fun i c => b.sum fun j d => monomial (i + j) (c * d ^ p ^ i)

/-- The polynomial of a coefficient list, as an additive map. -/
noncomputable def additivePolyToPolyAddHom : κ[X] →+ κ[X] :=
  AddMonoidHom.mk' (additivePolyToPoly p) (additivePolyToPoly_add p)

@[simp] theorem additivePolyToPolyAddHom_apply (a : κ[X]) :
    additivePolyToPolyAddHom p a = additivePolyToPoly p a :=
  rfl

theorem additivePolyToPoly_monomial (n : ℕ) (c : κ) :
    additivePolyToPoly p (monomial n c) = monomial (p ^ n) c :=
  sum_monomial_index c _ (monomial_zero_right _)

/-- Substituting `P` into the polynomial of `a` gives the sum of the `aᵢ P ^ p ^ i`. -/
theorem additivePolyToPoly_comp (a P : κ[X]) :
    (additivePolyToPoly p a).comp P = ∑ i ∈ a.support, C (a.coeff i) * P ^ p ^ i := by
  simp only [additivePolyToPoly, Polynomial.sum, sum_comp, monomial_comp]

@[simp] theorem additiveComp_zero_left (b : κ[X]) : additiveComp p 0 b = 0 := by
  simp [additiveComp]

@[simp] theorem additiveComp_zero_right (a : κ[X]) : additiveComp p a 0 = 0 := by
  simp [additiveComp, Polynomial.sum]

variable [hp : Fact p.Prime]

theorem additivePolyToPoly_injective : Function.Injective (additivePolyToPoly (κ := κ) p) :=
  fun a b h => Polynomial.ext fun i => by
    rw [← coeff_additivePolyToPoly_pow p a i, h, coeff_additivePolyToPoly_pow]

variable [CharP κ p]

/-- The polynomial of the composite list is the composite of the two polynomials. -/
theorem additivePolyToPoly_additiveComp (a b : κ[X]) :
    additivePolyToPoly p (additiveComp p a b) =
      (additivePolyToPoly p a).comp (additivePolyToPoly p b) := by
  have hb : additivePolyToPoly p b = ∑ j ∈ b.support, monomial (p ^ j) (b.coeff j) := rfl
  rw [additivePolyToPoly_comp, hb]
  simp only [sum_pow_char_pow, monomial_pow, Finset.mul_sum, C_mul_monomial]
  change additivePolyToPolyAddHom p (∑ i ∈ a.support, ∑ j ∈ b.support, _) = _
  simp only [map_sum, additivePolyToPolyAddHom_apply, additivePolyToPoly_monomial]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [pow_add, mul_comm (p ^ i) (p ^ j)]

/-- The value of the composite list is the composite of the values. -/
theorem additivePolyEval_additiveComp (a b : κ[X]) (x : κ) :
    additivePolyEval p (additiveComp p a b) x = additivePolyEval p a (additivePolyEval p b x) := by
  rw [← eval_additivePolyToPoly, additivePolyToPoly_additiveComp, eval_comp,
    eval_additivePolyToPoly, eval_additivePolyToPoly]

theorem additiveComp_assoc (a b c : κ[X]) :
    additiveComp p (additiveComp p a b) c = additiveComp p a (additiveComp p b c) :=
  additivePolyToPoly_injective p (by simp only [additivePolyToPoly_additiveComp, comp_assoc])

theorem additiveComp_add_left (a b c : κ[X]) :
    additiveComp p (a + b) c = additiveComp p a c + additiveComp p b c :=
  additivePolyToPoly_injective p (by
    simp only [additivePolyToPoly_additiveComp, additivePolyToPoly_add, add_comp])

/-- Substitution into the polynomial of a list is additive. -/
theorem additivePolyToPoly_comp_add (a P Q : κ[X]) :
    (additivePolyToPoly p a).comp (P + Q) =
      (additivePolyToPoly p a).comp P + (additivePolyToPoly p a).comp Q := by
  simp only [additivePolyToPoly_comp, add_pow_char_pow, mul_add, Finset.sum_add_distrib]

theorem additiveComp_add_right (a b c : κ[X]) :
    additiveComp p a (b + c) = additiveComp p a b + additiveComp p a c :=
  additivePolyToPoly_injective p (by
    simp only [additivePolyToPoly_additiveComp, additivePolyToPoly_add,
      additivePolyToPoly_comp_add])

theorem leadingCoeff_additiveComp (a b : κ[X]) :
    (additiveComp p a b).leadingCoeff = a.leadingCoeff * b.leadingCoeff ^ p ^ a.natDegree := by
  obtain rfl | hb := eq_or_ne b 0
  · rw [additiveComp_zero_right, leadingCoeff_zero, zero_pow (pow_ne_zero _ hp.out.ne_zero),
      mul_zero]
  obtain rfl | ha := eq_or_ne a 0
  · rw [additiveComp_zero_left, leadingCoeff_zero, zero_mul]
  rw [← leadingCoeff_additivePolyToPoly p (additiveComp p a b), additivePolyToPoly_additiveComp,
    leadingCoeff_comp ?_, leadingCoeff_additivePolyToPoly, leadingCoeff_additivePolyToPoly,
    natDegree_additivePolyToPoly p ha]
  rw [natDegree_additivePolyToPoly p hb]
  exact pow_ne_zero _ hp.out.ne_zero

theorem additiveComp_ne_zero {a b : κ[X]} (ha : a ≠ 0) (hb : b ≠ 0) : additiveComp p a b ≠ 0 := by
  rw [← leadingCoeff_ne_zero, leadingCoeff_additiveComp]
  exact mul_ne_zero (leadingCoeff_ne_zero.2 ha) (pow_ne_zero _ (leadingCoeff_ne_zero.2 hb))

theorem natDegree_additiveComp {a b : κ[X]} (ha : a ≠ 0) (hb : b ≠ 0) :
    (additiveComp p a b).natDegree = a.natDegree + b.natDegree := by
  refine Nat.pow_right_injective hp.out.two_le ?_
  show p ^ _ = p ^ _
  rw [← natDegree_additivePolyToPoly p (additiveComp_ne_zero p ha hb),
    additivePolyToPoly_additiveComp, natDegree_comp, natDegree_additivePolyToPoly p ha,
    natDegree_additivePolyToPoly p hb, pow_add]

theorem natDegree_additiveComp_le (a b : κ[X]) :
    (additiveComp p a b).natDegree ≤ a.natDegree + b.natDegree := by
  obtain rfl | ha := eq_or_ne a 0
  · simp
  obtain rfl | hb := eq_or_ne b 0
  · simp
  exact (natDegree_additiveComp p ha hb).le

end Comp

section Characters

variable (p : ℕ) {κ : Type v} [Field κ] {ι : Type w} [Fintype ι]

@[simp] theorem characterEval_zero_left (z : ι → κ) : characterEval p 0 z = 0 := by
  simp [characterEval]

theorem characterEval_add_left (χ ψ : ι → κ[X]) (z : ι → κ) :
    characterEval p (χ + ψ) z = characterEval p χ z + characterEval p ψ z := by
  simp only [characterEval, Pi.add_apply, additivePolyEval_add_left, Finset.sum_add_distrib]

theorem characterEval_smul_left (c : κ) (χ : ι → κ[X]) (z : ι → κ) :
    characterEval p (c • χ) z = c * characterEval p χ z := by
  simp only [characterEval, Pi.smul_apply, additivePolyEval_smul_left, Finset.mul_sum]

theorem characterEval_single_left [DecidableEq ι] (i : ι) (a : κ[X]) (z : ι → κ) :
    characterEval p (Pi.single i a) z = additivePolyEval p a (z i) := by
  rw [characterEval, Finset.sum_eq_single i (fun j _ hj => by
    rw [Pi.single_eq_of_ne hj, additivePolyEval_zero_left]) fun h => absurd (Finset.mem_univ i) h,
    Pi.single_eq_same]

theorem characterEval_map {κ' : Type w} [Field κ'] (f : κ →+* κ') (χ : ι → κ[X]) (z : ι → κ) :
    characterEval p (fun i => (χ i).map f) (fun i => f (z i)) = f (characterEval p χ z) := by
  simp only [characterEval, additivePolyEval_map, map_sum]

theorem characterDegree_C (c : ι → κ) : characterDegree (fun i => C (c i)) = 0 := by
  simp [characterDegree]

variable [hp : Fact p.Prime]

@[simp] theorem characterEval_zero_right (χ : ι → κ[X]) : characterEval p χ 0 = 0 := by
  simp only [characterEval, Pi.zero_apply, additivePolyEval_zero_right, Finset.sum_const_zero]

theorem characterEval_single_right [DecidableEq ι] (χ : ι → κ[X]) (i : ι) (t : κ) :
    characterEval p χ (Pi.single i t) = additivePolyEval p (χ i) t := by
  rw [characterEval, Finset.sum_eq_single i (fun j _ hj => by
    rw [Pi.single_eq_of_ne hj, additivePolyEval_zero_right]) fun h => absurd (Finset.mem_univ i) h,
    Pi.single_eq_same]

variable [CharP κ p]

theorem characterEval_add_right (χ : ι → κ[X]) (x y : ι → κ) :
    characterEval p χ (x + y) = characterEval p χ x + characterEval p χ y := by
  simp only [characterEval, Pi.add_apply, additivePolyEval_add_right, Finset.sum_add_distrib]

/-- A character in characteristic `p`, as an additive map. -/
noncomputable def characterAddHom (χ : ι → κ[X]) : (ι → κ) →+ κ :=
  AddMonoidHom.mk' (characterEval p χ) (characterEval_add_right p χ)

@[simp] theorem characterAddHom_apply (χ : ι → κ[X]) (z : ι → κ) :
    characterAddHom p χ z = characterEval p χ z :=
  rfl

theorem characterEval_neg_right (χ : ι → κ[X]) (x : ι → κ) :
    characterEval p χ (-x) = -characterEval p χ x :=
  map_neg (characterAddHom p χ) x

theorem characterEval_sub_right (χ : ι → κ[X]) (x y : ι → κ) :
    characterEval p χ (x - y) = characterEval p χ x - characterEval p χ y :=
  map_sub (characterAddHom p χ) x y

/-- Composing every coordinate of a character with `a` composes its value with `a`. -/
theorem characterEval_additiveComp (a : κ[X]) (χ : ι → κ[X]) (z : ι → κ) :
    characterEval p (fun i => additiveComp p a (χ i)) z =
      additivePolyEval p a (characterEval p χ z) := by
  simp only [characterEval, additivePolyEval_additiveComp, additivePolyEval_sum_right]

end Characters

end Singularity.Charts.Letter
