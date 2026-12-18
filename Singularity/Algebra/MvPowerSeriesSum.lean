/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.MvPowerSeries.Substitution

/-!
# Power series in two families of variables

Let `R` be a commutative semiring and let `σ` and `τ` be two index types. A power series in the
variables `X_i` for `i : σ ⊕ τ` is the same thing as a power series in the variables indexed by
`τ` whose coefficients are power series in the variables indexed by `σ`. The exponent of a
monomial on `σ ⊕ τ` splits as a pair of exponents by `Finsupp.sumFinsuppEquivProdFinsupp`, and
the coefficient of `X^E` in the flat series is the coefficient of `X^{E.1}` in the coefficient of
`X^{E.2}` of the nested series.

This file builds the algebra equivalence

  `joinAlgEquiv σ τ R : R[[σ]][[τ]] ≃ₐ[R] R[[σ ⊕ τ]]`,

and records that it sends the inner variable `X_i` to `X (Sum.inl i)` and the outer variable
`X_j` to `X (Sum.inr j)`. Mathlib has the renaming, option and `Fin` successor equivalences for
multivariate power series, but not this one.

It is used for the composition law of a coordinate ball (item PC.9 of the plan for Statement P):
applying the structure map of a ball twice gives a nested series, and the law is stated for the
flat series in the doubled variables.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries Finsupp

namespace Singularity.Algebra

variable {σ τ R : Type*} [CommSemiring R]

theorem sumFinsuppEquivProdFinsupp_add (A B : σ ⊕ τ →₀ ℕ) :
    sumFinsuppEquivProdFinsupp (A + B) =
      sumFinsuppEquivProdFinsupp A + sumFinsuppEquivProdFinsupp B := by
  ext x <;> simp

/-- The flat series of a nested series: the coefficient of `X^E` is the coefficient of
`X^{E.1}` in the coefficient of `X^{E.2}`, where `E` splits as `(E.1, E.2)`. -/
noncomputable def joinFun (p : MvPowerSeries τ (MvPowerSeries σ R)) : MvPowerSeries (σ ⊕ τ) R :=
  fun E => coeff (sumFinsuppEquivProdFinsupp E).1 (coeff (sumFinsuppEquivProdFinsupp E).2 p)

theorem coeff_joinFun (p : MvPowerSeries τ (MvPowerSeries σ R)) (E : σ ⊕ τ →₀ ℕ) :
    coeff E (joinFun p) =
      coeff (sumFinsuppEquivProdFinsupp E).1 (coeff (sumFinsuppEquivProdFinsupp E).2 p) :=
  rfl

/-- The nested series of a flat series, inverse to `joinFun`. -/
noncomputable def splitFun (f : MvPowerSeries (σ ⊕ τ) R) : MvPowerSeries τ (MvPowerSeries σ R) :=
  fun y x => coeff (sumFinsuppEquivProdFinsupp.symm (x, y)) f

theorem coeff_coeff_splitFun (f : MvPowerSeries (σ ⊕ τ) R) (x : σ →₀ ℕ) (y : τ →₀ ℕ) :
    coeff x (coeff y (splitFun f)) = coeff (sumFinsuppEquivProdFinsupp.symm (x, y)) f :=
  rfl

theorem joinFun_mul (p p' : MvPowerSeries τ (MvPowerSeries σ R)) :
    joinFun (p * p') = joinFun p * joinFun p' := by
  classical
  ext E
  simp only [coeff_joinFun, coeff_mul, map_sum]
  rw [Finset.sum_sigma']
  refine Finset.sum_nbij'
    (fun x => (sumFinsuppEquivProdFinsupp.symm (x.2.1, x.1.1),
      sumFinsuppEquivProdFinsupp.symm (x.2.2, x.1.2)))
    (fun AB => ⟨((sumFinsuppEquivProdFinsupp AB.1).2, (sumFinsuppEquivProdFinsupp AB.2).2),
      ((sumFinsuppEquivProdFinsupp AB.1).1, (sumFinsuppEquivProdFinsupp AB.2).1)⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨⟨a, b⟩, ⟨u, v⟩⟩ h
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at h
    simp only [Finset.mem_antidiagonal]
    apply sumFinsuppEquivProdFinsupp.injective
    rw [sumFinsuppEquivProdFinsupp_add, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
      Prod.mk_add_mk, h.1, h.2]
  · rintro ⟨A, B⟩ h
    simp only [Finset.mem_antidiagonal] at h
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal, ← h, sumFinsuppEquivProdFinsupp_add,
      Prod.fst_add, Prod.snd_add, and_self]
  · rintro ⟨⟨a, b⟩, ⟨u, v⟩⟩ _
    simp
  · rintro ⟨A, B⟩ _
    simp
  · rintro ⟨⟨a, b⟩, ⟨u, v⟩⟩ _
    simp

theorem joinFun_monomial (x : σ →₀ ℕ) (y : τ →₀ ℕ) (r : R) :
    joinFun (monomial y (monomial x r)) = monomial (sumFinsuppEquivProdFinsupp.symm (x, y)) r := by
  classical
  ext E
  rw [coeff_joinFun, coeff_monomial, coeff_monomial]
  by_cases hy : (sumFinsuppEquivProdFinsupp E).2 = y
  · by_cases hx : (sumFinsuppEquivProdFinsupp E).1 = x
    · rw [ite_eq_left hy, coeff_monomial, ite_eq_left hx, ite_eq_left]
      rw [← hx, ← hy, Prod.mk.eta, Equiv.symm_apply_apply]
    · rw [ite_eq_left hy, coeff_monomial, ite_eq_right hx, ite_eq_right]
      rintro rfl
      simp at hx
  · rw [ite_eq_right hy, map_zero, ite_eq_right]
    rintro rfl
    simp at hy

variable (σ τ R) in
/-- The flattening `R[[σ]][[τ]] → R[[σ ⊕ τ]]` as an algebra map. -/
noncomputable def joinAlgHom :
    MvPowerSeries τ (MvPowerSeries σ R) →ₐ[R] MvPowerSeries (σ ⊕ τ) R where
  toFun := joinFun
  map_one' := by
    rw [← monomial_zero_one (σ := τ), ← monomial_zero_one (σ := σ), joinFun_monomial]
    simp
  map_mul' := joinFun_mul
  map_zero' := by ext E; simp [coeff_joinFun]
  map_add' p p' := by ext E; simp [coeff_joinFun]
  commutes' r := by
    simp only [MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
    rw [← monomial_zero_eq_C_apply, ← monomial_zero_eq_C_apply, ← monomial_zero_eq_C_apply,
      joinFun_monomial]
    simp

variable (σ τ R) in
/-- The algebra equivalence `R[[σ]][[τ]] ≃ₐ[R] R[[σ ⊕ τ]]` between nested and flat power
series. -/
noncomputable def joinAlgEquiv :
    MvPowerSeries τ (MvPowerSeries σ R) ≃ₐ[R] MvPowerSeries (σ ⊕ τ) R :=
  { joinAlgHom σ τ R with
    invFun := splitFun
    left_inv := fun p => by
      ext y x
      rw [coeff_coeff_splitFun]
      change coeff _ (joinFun p) = _
      rw [coeff_joinFun, Equiv.apply_symm_apply]
    right_inv := fun f => by
      ext E
      change coeff _ (joinFun (splitFun f)) = _
      rw [coeff_joinFun, coeff_coeff_splitFun, Prod.mk.eta, Equiv.symm_apply_apply] }

@[simp]
theorem joinAlgEquiv_toAlgHom : (joinAlgEquiv σ τ R : _ →ₐ[R] _) = joinAlgHom σ τ R :=
  rfl

theorem coeff_joinAlgHom (p : MvPowerSeries τ (MvPowerSeries σ R)) (x : σ →₀ ℕ) (y : τ →₀ ℕ) :
    coeff (sumFinsuppEquivProdFinsupp.symm (x, y)) (joinAlgHom σ τ R p) = coeff x (coeff y p) := by
  change coeff _ (joinFun p) = _
  rw [coeff_joinFun, Equiv.apply_symm_apply]

theorem joinAlgHom_monomial (x : σ →₀ ℕ) (y : τ →₀ ℕ) (r : R) :
    joinAlgHom σ τ R (monomial y (monomial x r)) =
      monomial (sumFinsuppEquivProdFinsupp.symm (x, y)) r :=
  joinFun_monomial x y r

theorem joinAlgHom_C (r : R) : joinAlgHom σ τ R (C (C r)) = C r := by
  simpa [MvPowerSeries.algebraMap_apply] using (joinAlgHom σ τ R).commutes r

theorem joinAlgHom_C_X (i : σ) : joinAlgHom σ τ R (C (X i)) = X (Sum.inl i) := by
  rw [← monomial_zero_eq_C_apply, X, joinAlgHom_monomial, X]
  congr 1
  ext (j | j)
  simp

theorem joinAlgHom_X (j : τ) : joinAlgHom σ τ R (X j) = X (Sum.inr j) := by
  rw [X, ← monomial_zero_one (σ := σ), joinAlgHom_monomial, X]
  congr 1
  ext (i | i)
  simp

end Singularity.Algebra
