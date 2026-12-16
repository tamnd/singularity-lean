/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Model.VirtualBase

/-!
# Bounded representations of monomials by virtual coordinates

Item F41 of the plan for Statement F (issue #1434), tensor norm, part 1. Let
`Φ : F → P[[X]]` be virtual coordinates over `η : F → P` for an absolute value `w` of `P`. By
definition every variable `X_m` agrees in the box `p^N` with a combination `∑_s a_s Φ(h_s)` whose
terms satisfy `|a_s| |η(h_s)| ≤ c`, for any `c > 1`. This file shows the same for every monomial
`X^J`, with the bound `c^|J|`.

We work in the monoid algebra `P[F]`, where `Φ` extends to a map of `P`-algebras
(`Singularity.Model.linExt`). An element `y = ∑_h y_h [h]` has weight at most `C` when
`|y_h| |η(h)| ≤ C` for every `h`. Since `w` is non-archimedean and `η` is multiplicative, weights
add up under sums by the maximum and multiply under products. The monomial `X^J` agrees in the box
with `Φ` of the product of the representatives of the `X_m`, because agreement in the box is
preserved by products (`Singularity.Model.boxEq_linExt_aeval`).

## Main definitions

* `Singularity.Model.WeightLE w η C y`: every term `y_h [h]` of `y ∈ P[F]` has
  `|y_h| |η(h)| ≤ C`.

## Main results

* `Singularity.Model.WeightLE.mul`: weights multiply under products.
* `Singularity.Model.IsVirtualCoordinates.valuation_coeff_linExt_le`: every coefficient of `Φ(y)`
  is at most the weight of `y`.
* `Singularity.Model.IsVirtualCoordinates.exists_weightLE_monomial`: the monomial `X^J` agrees in
  the box `p^N` with `Φ(y)` for some `y` of weight at most `c^|J|`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

noncomputable section

namespace Singularity

open MvPowerSeries NNReal

namespace Model

section Weight

variable {k F P : Type*} [Field k] [Field F] [Field P] [Algebra k F] [Algebra k P]
  {w : Valuation P ℝ≥0} {η : F →ₐ[k] P} {C C' : ℝ≥0} {x y : MonoidAlgebra P F}

variable (w η) in
/-- The element `y = ∑_h y_h [h]` of the monoid algebra `P[F]` has weight at most `C`: every term
satisfies `|y_h| |η(h)| ≤ C`. -/
def WeightLE (C : ℝ≥0) (y : MonoidAlgebra P F) : Prop :=
  ∀ h, w (y.coeff h) * w (η h) ≤ C

theorem WeightLE.mono (hy : WeightLE w η C y) (hC : C ≤ C') : WeightLE w η C' y :=
  fun h => (hy h).trans hC

/-- A single term `a [h]` has weight `|a| |η(h)|`. -/
theorem weightLE_single {h : F} {a : P} (ha : w a * w (η h) ≤ C) :
    WeightLE w η C (MonoidAlgebra.single h a) := by
  classical
  intro m
  rw [MonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs with hm
  · rwa [← hm]
  · rw [map_zero, zero_mul]
    positivity

theorem weightLE_one : WeightLE w η 1 (1 : MonoidAlgebra P F) := by
  rw [MonoidAlgebra.one_def]
  exact weightLE_single (by simp)

theorem WeightLE.add (hx : WeightLE w η C x) (hy : WeightLE w η C y) :
    WeightLE w η C (x + y) := fun m => by
  rw [MonoidAlgebra.coeff_add, Finsupp.add_apply, ← map_mul w, add_mul]
  exact w.map_add_le (by rw [map_mul]; exact hx m) (by rw [map_mul]; exact hy m)

theorem WeightLE.sum {ι : Type*} {s : Finset ι} {f : ι → MonoidAlgebra P F}
    (hf : ∀ i ∈ s, WeightLE w η C (f i)) : WeightLE w η C (∑ i ∈ s, f i) := fun m => by
  rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, ← map_mul w, Finset.sum_mul]
  exact w.map_sum_le fun i hi => by rw [map_mul]; exact hf i hi m

/-- The element `∑_s a_s [h_s]` has weight at most `C` when every `|a_s| |η(h_s)|` is. -/
theorem weightLE_sum_single {r : ℕ} (h : Fin r → F) (a : Fin r → P)
    (ha : ∀ s, w (a s) * w (η (h s)) ≤ C) :
    WeightLE w η C (∑ s, MonoidAlgebra.single (h s) (a s)) :=
  WeightLE.sum fun s _ => weightLE_single (ha s)

/-- **Weights multiply.** The term of `x y` at `h` collects the products `x_a y_b` with `a b = h`,
and `|x_a y_b| |η(h)| = |x_a| |η(a)| |y_b| |η(b)|`. -/
theorem WeightLE.mul (hx : WeightLE w η C x) (hy : WeightLE w η C' y) :
    WeightLE w η (C * C') (x * y) := fun m => by
  classical
  rw [← map_mul w]
  simp only [MonoidAlgebra.coeff_mul, Finsupp.sum, Finset.sum_mul]
  refine w.map_sum_le fun m₁ _ => w.map_sum_le fun m₂ _ => ?_
  split_ifs with hm
  · subst hm
    simp only [map_mul]
    rw [mul_mul_mul_comm]
    exact mul_le_mul' (hx m₁) (hy m₂)
  · rw [zero_mul, map_zero]
    positivity

theorem WeightLE.pow (hy : WeightLE w η C y) (e : ℕ) : WeightLE w η (C ^ e) (y ^ e) := by
  induction e with
  | zero =>
    rw [pow_zero, pow_zero]
    exact weightLE_one
  | succ e ih =>
    rw [pow_succ, pow_succ]
    exact ih.mul hy

theorem WeightLE.prod {ι : Type*} {s : Finset ι} {D : ι → ℝ≥0} {f : ι → MonoidAlgebra P F}
    (hf : ∀ i ∈ s, WeightLE w η (D i) (f i)) :
    WeightLE w η (∏ i ∈ s, D i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.prod_empty]
    exact weightLE_one
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).mul
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

end Weight

section Virtual

variable {k F P : Type*} [Field k] [Field F] [Field P] [Algebra k F] [Algebra k P] {p : ℕ}
  {w : Valuation P ℝ≥0} {σ : Type*}

/-- The extension of `Φ` to the monoid algebra, term by term. -/
theorem linExt_eq_sum (Φ : F →ₐ[k] MvPowerSeries σ P) (y : MonoidAlgebra P F) :
    linExt Φ y = y.coeff.sum fun h a => a • Φ h :=
  MonoidAlgebra.lift_apply _ _

namespace IsVirtualCoordinates

variable {η : F →ₐ[k] P} {Φ : F →ₐ[k] MvPowerSeries σ P} {C : ℝ≥0}

/-- Every coefficient of `Φ(y)` is at most the weight of `y`. -/
theorem valuation_coeff_linExt_le (hΦ : IsVirtualCoordinates p w η Φ)
    {y : MonoidAlgebra P F} (hy : WeightLE w η C y) (u : σ →₀ ℕ) :
    w (coeff u (linExt Φ y)) ≤ C := by
  rw [linExt_eq_sum, Finsupp.sum, map_sum]
  refine w.map_sum_le fun h _ => ?_
  rw [coeff_smul, map_mul]
  exact (mul_le_mul' le_rfl (hΦ.valuation_coeff_le h u)).trans (hy h)

/-- **Bounded representations of monomials.** For `c > 1` the monomial `X^J` agrees in the box
`p^N` with `Φ(y)` for some `y ∈ P[F]` of weight at most `c^|J|`: take the product of the
representatives of the variables given by the virtual coordinates. -/
theorem exists_weightLE_monomial (hΦ : IsVirtualCoordinates p w η Φ) (N : ℕ) {c : ℝ≥0}
    (hc : 1 < c) (J : σ →₀ ℕ) :
    ∃ y : MonoidAlgebra P F, WeightLE w η (c ^ J.degree) y ∧
      BoxEq (p ^ N) (monomial J (1 : P)) (linExt Φ y) := by
  classical
  choose r h a ha hbox using fun i => hΦ.exists_boxEq_X N i hc
  refine ⟨MvPolynomial.aeval (fun i => ∑ s, MonoidAlgebra.single (h i s) (a i s))
    (MvPolynomial.monomial J (1 : P)), ?_, ?_⟩
  · rw [MvPolynomial.aeval_monomial, map_one, one_mul, Finsupp.prod, Finsupp.degree_apply,
      ← Finset.prod_pow_eq_pow_sum]
    exact WeightLE.prod fun i _ => (weightLE_sum_single (h i) (a i) (ha i)).pow (J i)
  · have hX : ∀ i, BoxEq (p ^ N) ((MvPolynomial.X i : MvPolynomial σ P) : MvPowerSeries σ P)
        (linExt Φ (∑ s, MonoidAlgebra.single (h i s) (a i s))) := fun i => by
      rw [MvPolynomial.coe_X]
      exact (hbox i).symm
    have hJ := boxEq_linExt_aeval (y := fun i => ∑ s, MonoidAlgebra.single (h i s) (a i s)) hX
      (MvPolynomial.monomial J (1 : P))
    rwa [MvPolynomial.coe_monomial] at hJ

end IsVirtualCoordinates

end Virtual

end Model

end Singularity
