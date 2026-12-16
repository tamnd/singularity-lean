/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.BallLaw
import Singularity.Charts.Proof.BallPushProduct

/-!
# The coefficients of the law of a ball

The law of a coordinate ball (`Charts.IsCoordinateBall.coeff_coeff_eq`, item PC.9 of #1432) writes the coefficient of `X^x` in `q` of the coefficient of `X^y` in `q(f)` as the coefficient of `X^x X′^y` in `q(f)` at the law `X_i + X′_i + [ε_i] X_i X′_i`. The law is a polynomial with integer coefficients and no constant term (`Charts.lawPoly`), so its `g`-th power has integer coefficients that vanish in degree below `|g|`. Hence the coefficient of `X^E` of `q(f)` at the law is a finite sum `Σ_{|g| ≤ |E|} coeff_g q(f) · n_{g,E}` with integers `n_{g,E}` (`Charts.coeff_subst_lawVars`). Then `h^|E|` clears its denominators when `h` clears those of `q` on `R`: the coefficients of `q(f)` for `f ∈ R` are fractions of `R` with the power `|y|` of `h` (`Charts.IsCoordinateBall.isBallFraction_coeff`), which is what the push of a push needs.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal MvPowerSeries

universe u

namespace Singularity.Charts

section Poly

variable {d : ℕ}

/-- The law of the ball as a polynomial with integer coefficients in the variables `X = X_inl` and `X′ = X_inr`. -/
noncomputable def lawPoly (ε : Fin d → Bool) : Fin d → MvPolynomial (Fin d ⊕ Fin d) ℤ :=
  ballLaw ε (fun i => MvPolynomial.X (Sum.inl i)) fun i => MvPolynomial.X (Sum.inr i)

/-- The power `Π_i lawPoly_i^(g_i)` of the law. -/
noncomputable def lawPolyPow (ε : Fin d → Bool) (g : Fin d →₀ ℕ) : MvPolynomial (Fin d ⊕ Fin d) ℤ :=
  g.prod fun i n => lawPoly ε i ^ n

/-- A polynomial whose coefficients vanish in degree below `n`. -/
def VanishesBelow {σ : Type*} (p : MvPolynomial σ ℤ) (n : ℕ) : Prop :=
  ∀ E : σ →₀ ℕ, E.degree < n → p.coeff E = 0

theorem VanishesBelow.mul {σ : Type*} {p p' : MvPolynomial σ ℤ} {n n' : ℕ}
    (hp : VanishesBelow p n) (hp' : VanishesBelow p' n') : VanishesBelow (p * p') (n + n') := by
  classical
  intro E hE
  rw [MvPolynomial.coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  rcases lt_or_ge x.1.degree n with h | h
  · rw [hp _ h, zero_mul]
  · have : x.2.degree < n' := by
      have := map_add Finsupp.degree x.1 x.2
      rw [hx] at this
      omega
    rw [hp' _ this, mul_zero]

theorem vanishesBelow_one {σ : Type*} : VanishesBelow (1 : MvPolynomial σ ℤ) 0 :=
  fun _ h => absurd h (Nat.not_lt_zero _)

theorem VanishesBelow.pow {σ : Type*} {p : MvPolynomial σ ℤ} {n : ℕ} (hp : VanishesBelow p n)
    (j : ℕ) : VanishesBelow (p ^ j) (n * j) := by
  induction j with
  | zero => simpa using vanishesBelow_one
  | succ j ih => rw [pow_succ, mul_add, mul_one]; exact ih.mul hp

theorem vanishesBelow_lawPoly (ε : Fin d → Bool) (i : Fin d) : VanishesBelow (lawPoly ε i) 1 := by
  classical
  intro E hE
  have hE0 : E = 0 := by
    rw [Nat.lt_one_iff, Finsupp.degree_eq_zero_iff] at hE
    exact hE
  subst hE0
  simp only [lawPoly, ballLaw]
  split_ifs <;> simp [← MvPolynomial.constantCoeff_eq]

theorem vanishesBelow_lawPolyPow (ε : Fin d → Bool) (g : Fin d →₀ ℕ) :
    VanishesBelow (lawPolyPow ε g) g.degree := by
  classical
  unfold lawPolyPow Finsupp.prod
  rw [Finsupp.degree_apply]
  induction g.support using Finset.induction_on with
  | empty => exact vanishesBelow_one
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    simpa [one_mul] using ((vanishesBelow_lawPoly ε i).pow (g i)).mul ih

end Poly

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {L : IntermediateField k (HahnSeries ℝ κ)} {d : ℕ} {ξ : Fin d → L} {ε : Fin d → Bool}
  {q : L →ₐ[k] MvPowerSeries (Fin d) L}

theorem lawVars_eq (i : Fin d) :
    lawVars L ε i = MvPowerSeries.map (Int.castRingHom L) (lawPoly ε i : MvPowerSeries _ ℤ) := by
  simp only [lawVars, lawPoly, ballLaw]
  split_ifs <;> simp only [MvPolynomial.coe_add, MvPolynomial.coe_mul, MvPolynomial.coe_X,
    MvPolynomial.coe_zero, map_add, map_mul, map_zero, MvPowerSeries.map_X]

theorem prod_lawVars_eq (g : Fin d →₀ ℕ) :
    (g.prod fun i n => lawVars L ε i ^ n) =
      MvPowerSeries.map (Int.castRingHom L) (lawPolyPow ε g : MvPowerSeries _ ℤ) := by
  simp only [lawPolyPow, lawVars_eq, ← map_pow, ← map_finsuppProd,
    ← MvPolynomial.coeToMvPowerSeries.ringHom_apply]

/-- The coefficient of `X^E` of a series at the law is the finite sum `Σ_{|g| ≤ |E|} coeff_g F · n_{g,E}`. -/
theorem coeff_subst_lawVars (F : MvPowerSeries (Fin d) L) (E : Fin d ⊕ Fin d →₀ ℕ) :
    coeff E (subst (lawVars L ε) F) = ∑ g ∈ (Finsupp.finite_of_degree_le E.degree).toFinset,
      coeff g F * ((lawPolyPow ε g).coeff E : L) := by
  rw [coeff_subst hasSubst_lawVars, finsum_eq_sum_of_support_subset]
  · refine Finset.sum_congr rfl fun g _ => ?_
    rw [prod_lawVars_eq, coeff_map, MvPolynomial.coeff_coe, smul_eq_mul, eq_intCast]
  · intro g hg
    rw [Function.mem_support] at hg
    rw [Finset.mem_coe, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    by_contra hlt
    refine hg ?_
    rw [prod_lawVars_eq, coeff_map, MvPolynomial.coeff_coe,
      vanishesBelow_lawPolyPow ε g E (not_le.1 hlt), map_zero, smul_zero]

variable {R : Subalgebra k (HahnSeries ℝ κ)} {hRL : R ≤ L.toSubalgebra} {h : R}

/-- The coefficients of `q(f)` for `f ∈ R` are fractions: `h^(|x|+|y|)` clears the denominators of the coefficient of `X^x` of `q` of the coefficient of `X^y` of `q(f)`. -/
theorem IsCoordinateBall.isBallFraction_coeff (hq : IsCoordinateBall ξ ε q)
    [Algebra.IsSeparable (IntermediateField.adjoin k (Set.range ξ)) L]
    (hh : IsBallDenominator R hRL q h) (f : R) (y : Fin d →₀ ℕ) :
    IsBallFraction R q h (coeff y (q ⟨f, hRL f.2⟩)) y.degree := by
  intro x
  rw [hq.coeff_coeff_eq, coeff_subst_lawVars, AddSubmonoidClass.coe_finsetSum, Finset.mul_sum]
  generalize hEdef : Finsupp.sumFinsuppEquivProdFinsupp.symm (x, y) = E
  have hE : E.degree = x.degree + y.degree := by
    rw [← hEdef]
    simp only [Finsupp.degree_eq_sum, Fintype.sum_sum_type,
      Finsupp.sumFinsuppEquivProdFinsupp_symm_inl, Finsupp.sumFinsuppEquivProdFinsupp_symm_inr]
  rw [← hE]
  refine Subalgebra.sum_mem _ fun g hg => ?_
  rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hg
  have : (h : HahnSeries ℝ κ) ^ E.degree *
      ((coeff g (q ⟨f, hRL f.2⟩) * ((lawPolyPow ε g).coeff E : L) : L) : HahnSeries ℝ κ) =
      ((h : HahnSeries ℝ κ) ^ g.degree * ((coeff g (q ⟨f, hRL f.2⟩) : L) : HahnSeries ℝ κ)) *
        ((h : HahnSeries ℝ κ) ^ (E.degree - g.degree) * ((lawPolyPow ε g).coeff E : HahnSeries ℝ κ)) := by
    rw [MulMemClass.coe_mul, SubringClass.coe_intCast, mul_mul_mul_comm, ← pow_add,
      Nat.add_sub_cancel' hg]
  rw [this]
  exact Subalgebra.mul_mem _ (hh f g)
    (Subalgebra.mul_mem _ (Subalgebra.pow_mem _ h.2 _) (Subalgebra.intCast_mem _ _))

/-- The push form of `IsCoordinateBall.isBallFraction_coeff`: with `E = (x, y)`, `π` of the cleared coefficient is `Σ_g π(h^|g| coeff_g q(f)) · π(h)^(|E|-|g|) · n_{g,E}`. -/
theorem IsCoordinateBall.map_isBallFraction_coeff (hq : IsCoordinateBall ξ ε q)
    [Algebra.IsSeparable (IntermediateField.adjoin k (Set.range ξ)) L]
    (hh : IsBallDenominator R hRL q h) (π : R →ₐ[k] HahnSeries ℝ κ) (f : R)
    (x y : Fin d →₀ ℕ) :
    π ⟨_, hq.isBallFraction_coeff hh f y x⟩ =
      ∑ g ∈ (Finsupp.finite_of_degree_le
          (Finsupp.sumFinsuppEquivProdFinsupp.symm (x, y)).degree).toFinset,
        π ⟨_, hh f g⟩ * π h ^ ((Finsupp.sumFinsuppEquivProdFinsupp.symm (x, y)).degree -
          g.degree) * ((lawPolyPow ε g).coeff (Finsupp.sumFinsuppEquivProdFinsupp.symm (x, y)) :
            HahnSeries ℝ κ) := by
  generalize hEdef : Finsupp.sumFinsuppEquivProdFinsupp.symm (x, y) = E
  have hE : E.degree = x.degree + y.degree := by
    rw [← hEdef]
    simp only [Finsupp.degree_eq_sum, Fintype.sum_sum_type,
      Finsupp.sumFinsuppEquivProdFinsupp_symm_inl, Finsupp.sumFinsuppEquivProdFinsupp_symm_inr]
  have key : (⟨_, hq.isBallFraction_coeff hh f y x⟩ : R) =
      ∑ g ∈ (Finsupp.finite_of_degree_le E.degree).toFinset,
        ⟨_, hh f g⟩ * h ^ (E.degree - g.degree) * ((lawPolyPow ε g).coeff E : R) := by
    refine Subtype.ext ?_
    simp only [AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul, SubmonoidClass.coe_pow,
      SubringClass.coe_intCast]
    rw [hq.coeff_coeff_eq, hEdef, coeff_subst_lawVars, AddSubmonoidClass.coe_finsetSum,
      Finset.mul_sum, ← hE]
    refine Finset.sum_congr rfl fun g hg => ?_
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hg
    rw [MulMemClass.coe_mul, SubringClass.coe_intCast]
    conv_lhs => rw [← Nat.add_sub_cancel' hg, pow_add]
    ring
  rw [key, map_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [map_mul, map_mul, map_pow, map_intCast]

end Singularity.Charts
