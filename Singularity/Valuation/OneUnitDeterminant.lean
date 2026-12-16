/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Valuation.Basic

/-!
# A weighted perturbation of the identity matrix has a one-unit determinant

Let `R` be a commutative ring, let `v` be a valuation on `R` with values in a linearly ordered commutative group with zero `Γ₀`, and let `A` be a square matrix over `R`. An element `u` of `R` is a one-unit for `v` if `v (u - 1) < 1`. Let `c i` be units of `Γ₀`, one for each index `i`. These are the weights. This file proves: if `v (A i j) < c i / c j` for all `i` and `j`, then the determinant of `1 + A` is a one-unit. So `v (1 + A).det = 1`, and `(1 + A).det ≠ 0`. Over a field, the matrix `1 + A` is invertible. The case `c = 1` is the case `v (A i j) < 1` for all entries.

The statement is used for the Jacobian matrix of a change of generators that is near to the identity. There, the entry `(i, j)` has a bound that depends on a weight of the row and a weight of the column. The product of the bounds of `A i j` and `A j i` is `1`. So an entry `A i j` can have a value `≥ 1` if the entry `A j i` has a small value.

The valuations are multiplicative, as in the other files of the repository. So the condition `v (A i j) < c i / c j` is the additive condition `ν(a_{ij}) > γ_i - γ_j`.

## Main results

* `Singularity.map_eq_one_of_sub_one_lt_one`: a one-unit has value `1`.
* `Singularity.map_mul_sub_one_lt_one` and `Singularity.map_prod_sub_one_lt_one`: a product of one-units is a one-unit.
* `Singularity.valuation_one_add_apply_le`: under the weight hypothesis, `v ((1 + A) i j) ≤ c i / c j` for all `i` and `j`.
* `Singularity.valuation_prod_perm_lt_one`: for a permutation `σ ≠ 1`, the term `∏ i, (1 + A) (σ i) i` of the Leibniz formula has a value `< 1`.
* `Singularity.valuation_prod_diag_sub_one_lt_one`: the product of the diagonal entries of `1 + A` is a one-unit.
* `Singularity.valuation_det_one_add_sub_one_lt_one`: the main result, `v ((1 + A).det - 1) < 1`.
* `Singularity.valuation_det_one_add_eq_one`, `Singularity.det_one_add_ne_zero` and `Singularity.isUnit_one_add_of_valuation_lt`: the determinant has value `1`, it is not zero, and over a field the matrix `1 + A` is a unit.
* `Singularity.valuation_det_one_add_sub_one_lt_one_of_lt_one`, `Singularity.valuation_det_one_add_eq_one_of_lt_one`, `Singularity.det_one_add_ne_zero_of_lt_one` and `Singularity.isUnit_one_add_of_valuation_lt_one`: the same results with no weights, for `v (A i j) < 1`.

## The proof

The Leibniz formula gives `(1 + A).det = ∑ σ, sign σ • ∏ i, (1 + A) (σ i) i`. Each entry has `v ((1 + A) i j) ≤ c i / c j`. For `i ≠ j` this is the hypothesis, and the inequality is strict. For `i = j` the entry is `1 + A i i`, and `v (A i i) < c i / c i = 1`, so the value is `1`. For a permutation `σ`, the product `∏ i, c (σ i) / c i` is `1`, because `σ` permutes the factors. If `σ ≠ 1`, then `σ i ≠ i` for some `i`, so one factor has a strict bound, and the term of `σ` has a value `< 1`. The sign is `1` or `-1`, so it does not change the value. The term of `σ = 1` is the product of the diagonal entries `1 + A i i`. Each of them is a one-unit, and a product of one-units is a one-unit, because `x y - 1 = x (y - 1) + (x - 1)` and `v x ≤ 1`. So `(1 + A).det - 1` is the sum of a one-unit minus `1` and of terms with value `< 1`, and the ultrametric inequality gives the result.

## What is not proved

* The module has no statement on derivations. It does not compute a Jacobian matrix, and it does not prove that a change of generators has a Jacobian matrix of this form.
* The module has no statement on henselizations or on henselian rings. Over a ring that is not a field, the file does not prove that `(1 + A).det` is a unit. This needs more hypotheses, for example that `R` is a valuation ring of `v`.
* Local uniformization in characteristic `p` in dimension 4 or more is open. This file does not prove it.

## References

* N. Bourbaki, Commutative Algebra, Chapter VI, Section 3 (the ultrametric inequality for valuations).
* A. J. Engler and A. Prestel, Valued Fields, Springer (2005), Section 2.1.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

namespace Singularity

section OneUnits

variable {R Γ₀ : Type*} [Ring R] [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation R Γ₀)

/-- A one-unit has value `1`: if `v (x - 1) < 1`, then `v x = 1`. -/
theorem map_eq_one_of_sub_one_lt_one {x : R} (hx : v (x - 1) < 1) : v x = 1 := by
  simpa using v.map_one_add_of_lt hx

/-- A product of two one-units is a one-unit: if `v (x - 1) < 1` and `v (y - 1) < 1`, then `v (x * y - 1) < 1`. -/
theorem map_mul_sub_one_lt_one {x y : R} (hx : v (x - 1) < 1) (hy : v (y - 1) < 1) :
    v (x * y - 1) < 1 := by
  have h : x * y - 1 = x * (y - 1) + (x - 1) := by rw [mul_sub, mul_one, sub_add_sub_cancel]
  rw [h]
  refine v.map_add_lt ?_ hx
  rw [map_mul, map_eq_one_of_sub_one_lt_one v hx, one_mul]
  exact hy

/-- A finite product of one-units is a one-unit: if `v (f i - 1) < 1` for each `i ∈ s`, then `v (∏ i ∈ s, f i - 1) < 1`. -/
theorem map_prod_sub_one_lt_one {R ι : Type*} [CommRing R] (v : Valuation R Γ₀)
    {s : Finset ι} {f : ι → R} (hf : ∀ i ∈ s, v (f i - 1) < 1) : v (∏ i ∈ s, f i - 1) < 1 :=
  Finset.prod_induction f (fun x => v (x - 1) < 1) (fun _ _ => map_mul_sub_one_lt_one v)
    (by simp) hf

end OneUnits

section Weights

variable {Γ₀ n : Type*} [LinearOrderedCommGroupWithZero Γ₀] [Fintype n]

/-- For a permutation `σ` and weights `c`, the product `∏ i, c (σ i) / c i` is `1`. -/
theorem prod_weight_perm_eq_one (c : n → Γ₀ˣ) (σ : Equiv.Perm n) :
    ∏ i, (c (σ i) : Γ₀) / c i = 1 := by
  rw [Finset.prod_div_distrib, Equiv.prod_comp σ (fun i => (c i : Γ₀))]
  exact div_self (Finset.prod_ne_zero_iff.2 fun i _ => (c i).ne_zero)

/-- A strict bound for a finite product in `Γ₀`: if `f i ≤ g i` for each `i ∈ s`, the inequality is strict for some `i ∈ s`, and no `g i` is zero, then `∏ i ∈ s, f i < ∏ i ∈ s, g i`. -/
theorem prod_lt_prod_of_ne_zero {ι : Type*} {s : Finset ι} {f g : ι → Γ₀}
    (hg : ∀ i ∈ s, g i ≠ 0) (hfg : ∀ i ∈ s, f i ≤ g i) (hlt : ∃ i ∈ s, f i < g i) :
    ∏ i ∈ s, f i < ∏ i ∈ s, g i := by
  by_cases hf : ∀ i ∈ s, f i ≠ 0
  · exact Finset.prod_lt_prod₀ (fun i hi => zero_lt_iff.2 (hf i hi)) hfg hlt
  obtain ⟨i, hi, hfi⟩ : ∃ i ∈ s, f i = 0 := by simpa using hf
  rw [Finset.prod_eq_zero hi hfi]
  exact Finset.prod_pos fun j hj => zero_lt_iff.2 (hg j hj)

end Weights

section Matrix

variable {R Γ₀ n : Type*} [CommRing R] [LinearOrderedCommGroupWithZero Γ₀] [Fintype n]
  [DecidableEq n] {v : Valuation R Γ₀} {A : Matrix n n R} {c : n → Γ₀ˣ}

omit [Fintype n] in
/-- Under the weight hypothesis `v (A i j) < c i / c j`, an entry of `1 + A` off the diagonal has `v ((1 + A) i j) < c i / c j`. -/
theorem valuation_one_add_apply_lt (hA : ∀ i j, v (A i j) < (c i : Γ₀) / c j) {i j : n}
    (hij : i ≠ j) : v ((1 + A) i j) < (c i : Γ₀) / c j := by
  rw [Matrix.add_apply, Matrix.one_apply_ne hij, zero_add]
  exact hA i j

omit [Fintype n] in
/-- Under the weight hypothesis `v (A i j) < c i / c j`, each entry of `1 + A` has `v ((1 + A) i j) ≤ c i / c j`. On the diagonal the value is `1`. -/
theorem valuation_one_add_apply_le (hA : ∀ i j, v (A i j) < (c i : Γ₀) / c j) (i j : n) :
    v ((1 + A) i j) ≤ (c i : Γ₀) / c j := by
  rcases eq_or_ne i j with rfl | hij
  · have h := hA i i
    rw [div_self (c i).ne_zero] at h ⊢
    rw [Matrix.add_apply, Matrix.one_apply_eq, v.map_one_add_of_lt h]
  · exact (valuation_one_add_apply_lt hA hij).le

/-- Under the weight hypothesis `v (A i j) < c i / c j`, the term `∏ i, (1 + A) (σ i) i` of the Leibniz formula for a permutation `σ ≠ 1` has a value `< 1`. -/
theorem valuation_prod_perm_lt_one (hA : ∀ i j, v (A i j) < (c i : Γ₀) / c j)
    {σ : Equiv.Perm n} (hσ : σ ≠ 1) : v (∏ i, (1 + A) (σ i) i) < 1 := by
  obtain ⟨i, hi⟩ : ∃ i, σ i ≠ i := by
    by_contra h
    exact hσ (Equiv.ext fun i => by simpa using not_exists.1 h i)
  rw [map_prod, ← prod_weight_perm_eq_one c σ]
  refine prod_lt_prod_of_ne_zero (fun j _ => div_ne_zero (c (σ j)).ne_zero (c j).ne_zero)
    (fun j _ => valuation_one_add_apply_le hA (σ j) j) ⟨i, Finset.mem_univ i, ?_⟩
  exact valuation_one_add_apply_lt hA hi

/-- Under the weight hypothesis `v (A i j) < c i / c j`, the product of the diagonal entries of `1 + A` is a one-unit. -/
theorem valuation_prod_diag_sub_one_lt_one (hA : ∀ i j, v (A i j) < (c i : Γ₀) / c j) :
    v (∏ i, (1 + A) i i - 1) < 1 := by
  refine map_prod_sub_one_lt_one v fun i _ => ?_
  have h := hA i i
  rw [div_self (c i).ne_zero] at h
  rwa [Matrix.add_apply, Matrix.one_apply_eq, add_sub_cancel_left]

/-- The main result. Let `c` be weights in `Γ₀ˣ` and let `v (A i j) < c i / c j` for all `i` and `j`. Then the determinant of `1 + A` is a one-unit: `v ((1 + A).det - 1) < 1`. -/
theorem valuation_det_one_add_sub_one_lt_one (hA : ∀ i j, v (A i j) < (c i : Γ₀) / c j) :
    v ((1 + A).det - 1) < 1 := by
  rw [Matrix.det_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ 1)]
  simp only [Equiv.Perm.sign_one, one_smul, Equiv.Perm.one_apply]
  rw [add_sub_right_comm]
  refine v.map_add_lt (valuation_prod_diag_sub_one_lt_one hA) (v.map_sum_lt one_ne_zero ?_)
  intro σ hσ
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
  · rw [h, one_smul]
    exact valuation_prod_perm_lt_one hA (Finset.ne_of_mem_erase hσ)
  · rw [h, Units.neg_smul, one_smul, Valuation.map_neg]
    exact valuation_prod_perm_lt_one hA (Finset.ne_of_mem_erase hσ)

/-- Under the weight hypothesis `v (A i j) < c i / c j`, the determinant of `1 + A` has value `1`. -/
theorem valuation_det_one_add_eq_one (hA : ∀ i j, v (A i j) < (c i : Γ₀) / c j) :
    v (1 + A).det = 1 :=
  map_eq_one_of_sub_one_lt_one v (valuation_det_one_add_sub_one_lt_one hA)

/-- Under the weight hypothesis `v (A i j) < c i / c j`, the determinant of `1 + A` is not zero. -/
theorem det_one_add_ne_zero (hA : ∀ i j, v (A i j) < (c i : Γ₀) / c j) : (1 + A).det ≠ 0 := by
  intro h
  have h1 := valuation_det_one_add_eq_one hA
  rw [h, map_zero] at h1
  exact zero_ne_one h1

/-- Over a field, under the weight hypothesis `v (A i j) < c i / c j`, the matrix `1 + A` is a unit. -/
theorem isUnit_one_add_of_valuation_lt {K : Type*} [Field K] {v : Valuation K Γ₀}
    {A : Matrix n n K} (hA : ∀ i j, v (A i j) < (c i : Γ₀) / c j) : IsUnit (1 + A) :=
  (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 (det_one_add_ne_zero hA))

omit [Fintype n] [DecidableEq n] in
/-- The case with no weights of the hypothesis: the condition `v (A i j) < 1` for all `i` and `j` is the weight hypothesis for the weights `c = 1`. -/
theorem weight_hyp_one_of_lt_one (hA : ∀ i j, v (A i j) < 1) :
    ∀ i j, v (A i j) < ((1 : n → Γ₀ˣ) i : Γ₀) / ((1 : n → Γ₀ˣ) j : Γ₀) := by
  intro i j
  simpa using hA i j

/-- The case with no weights. If `v (A i j) < 1` for all `i` and `j`, then the determinant of `1 + A` is a one-unit. -/
theorem valuation_det_one_add_sub_one_lt_one_of_lt_one (hA : ∀ i j, v (A i j) < 1) :
    v ((1 + A).det - 1) < 1 :=
  valuation_det_one_add_sub_one_lt_one (weight_hyp_one_of_lt_one hA)

/-- The case with no weights. If `v (A i j) < 1` for all `i` and `j`, then the determinant of `1 + A` has value `1`. -/
theorem valuation_det_one_add_eq_one_of_lt_one (hA : ∀ i j, v (A i j) < 1) :
    v (1 + A).det = 1 :=
  valuation_det_one_add_eq_one (weight_hyp_one_of_lt_one hA)

/-- The case with no weights. If `v (A i j) < 1` for all `i` and `j`, then the determinant of `1 + A` is not zero. -/
theorem det_one_add_ne_zero_of_lt_one (hA : ∀ i j, v (A i j) < 1) : (1 + A).det ≠ 0 :=
  det_one_add_ne_zero (weight_hyp_one_of_lt_one hA)

/-- The case with no weights over a field. If `v (A i j) < 1` for all `i` and `j`, then the matrix `1 + A` is a unit. -/
theorem isUnit_one_add_of_valuation_lt_one {K : Type*} [Field K] {v : Valuation K Γ₀}
    {A : Matrix n n K} (hA : ∀ i j, v (A i j) < 1) : IsUnit (1 + A) :=
  isUnit_one_add_of_valuation_lt (weight_hyp_one_of_lt_one hA)

end Matrix

end Singularity
