/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Level.Isometric.TaylorSum
import Singularity.Flows.Proof.Polydisc.NormValuation
import Singularity.Flows.Proof.Tate.Translation

/-!
# Taylor bounds and a Newton step on the closed unit polydisc

For the proof of Statement F (issue #1434), let `K` be a complete ultrametric normed field and
`F = (F_1, ..., F_j)` a family of restricted series in `j` variables whose coefficients have norm
at most `M ≥ 1`. Near a point `a` of the closed unit polydisc, `F(a + h)` agrees with
`F(a) + J(a) h` up to `M ‖h‖²`, where `J(a)` is the matrix of partial derivatives at `a`. If
`‖det J(a)‖ ≥ c > 0`, the Newton step `a - J(a)⁻¹ F(a)` moves by at most `M^j / c ‖F(a)‖`, and at
the new point the values of `F` are at most `M` times the square of that move.

## Main definitions

* `Singularity.Tate.valuesAt`: the values `F_i(a)` of a family at a point.
* `Singularity.Tate.jacobianAt`: the matrix `(∂F_i/∂X_k)(a)`.
* `Singularity.Tate.newtonStep`: the Newton step `a - J(a)⁻¹ F(a)`.

## Main results

* `Singularity.Tate.eval_translateAlgHom`: `f(X + b)` takes the value `f(b + h)` at `h`.
* `Singularity.Tate.norm_eval_add_sub_le`: the Taylor estimate
  `‖f(a + h) - f(a) - ∑_k (∂f/∂X_k)(a) h_k‖ ≤ M ‖h‖²`.
* `Singularity.Tate.norm_inv_apply_le`: the entries of `A⁻¹` are at most `M^j / c`.
* `Singularity.Tate.norm_newtonStep_sub_le`: the size of a Newton step.
* `Singularity.Tate.norm_valuesAt_newtonStep_le`: the quadratic estimate after a Newton step.

## Proof

Evaluation at `h` after translation by `b` and evaluation at `b + h` are `K`-algebra maps on the
Tate algebra that agree on the variables, so on polynomials, and are bounded by coefficient bounds;
by density they agree. In `T = f(X + a)` the constant term is therefore `f(a)`, and the coefficient
of `X_k` is `(∂f/∂X_k)(a)`. The truncation of `T` below degree `2` is the linear polynomial with these
coefficients. The rest has no coefficients below degree `2` and none above `M`, so at `h` its terms
are at most `M ‖h‖^{|u|} ≤ M ‖h‖²`. By Cramer's rule `A⁻¹ = (det A)⁻¹ adj A`, and the adjugate is
bounded through the norm valuation. The step `δ` solves `J(a) δ = -F(a)`, which cancels the linear
part of `F(a + δ)` and leaves the Taylor remainder.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries

noncomputable section

namespace Singularity.Tate

open Polydisc

open scoped Matrix

variable {K : Type*} [NormedField K] [IsUltrametricDist K] {j : ℕ}

omit [IsUltrametricDist K] in
/-- `‖h^u‖ ≤ ‖h‖^{|u|}`, with the sup norm of the point `h`. -/
theorem norm_monomialValue_le_pow (h : Fin j → K) (u : Fin j →₀ ℕ) :
    ‖Polydisc.monomialValue h u‖ ≤ ‖h‖ ^ u.degree := by
  have hx : h ∈ polydisc fun _ => ‖h‖ := mem_polydisc.2 fun i => norm_le_pi_norm h i
  refine (norm_monomialValue_le hx u).trans_eq ?_
  simp only [Finsupp.prod]
  rw [Finset.prod_pow_eq_pow_sum, Finsupp.degree_apply]

section Newton

variable (F : Fin j → MvPowerSeries (Fin j) K) (a : Fin j → K)

/-- The values `F_i(a)` of a family of series at a point. -/
def valuesAt : Fin j → K :=
  fun i => eval a (F i)

/-- The **Jacobian matrix** `(∂F_i/∂X_k)(a)` of a family of series at a point. -/
def jacobianAt : Matrix (Fin j) (Fin j) K :=
  Matrix.of fun i k => eval a (pderiv k (F i))

/-- The **Newton step** `a - J(a)⁻¹ F(a)` for the family `F` at the point `a`. -/
def newtonStep : Fin j → K :=
  a - (jacobianAt F a)⁻¹ *ᵥ valuesAt F a

variable {F a} {M c : ℝ}

/-- **Cramer bound.** If the entries of `A` have norm at most `M ≥ 1` and `‖det A‖ ≥ c > 0`, then
the entries of `A⁻¹` have norm at most `M^j / c`. -/
theorem norm_inv_apply_le {A : Matrix (Fin j) (Fin j) K} (hM1 : 1 ≤ M) (hA : ∀ i k, ‖A i k‖ ≤ M)
    (hc : 0 < c) (hdet : c ≤ ‖A.det‖) (i k : Fin j) : ‖A⁻¹ i k‖ ≤ M ^ j / c := by
  lift M to NNReal using zero_le_one.trans hM1
  have hadj : ‖A.adjugate i k‖ ≤ (M : ℝ) ^ j := by
    have h := Model.valuation_adjugate_le (v := NormedField.valuation) A (c := M)
      (by exact_mod_cast hM1) (fun i k => NormValuation.valuation_le_iff.2 (hA i k)) i k
    exact_mod_cast NormValuation.valuation_le_iff.1 h
  rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv, norm_mul, norm_inv,
    div_eq_inv_mul]
  exact mul_le_mul (inv_anti₀ hc hdet) hadj (norm_nonneg _) (inv_nonneg.2 hc.le)

/-- On the closed unit polydisc the entries of the Jacobian matrix are at most the coefficient
bound. -/
theorem norm_jacobianAt_le (hF : ∀ i, IsRestrictedSeries (F i))
    (hM : ∀ i u, ‖coeff u (F i)‖ ≤ M) (ha : ∀ i, ‖a i‖ ≤ 1) (i k : Fin j) :
    ‖jacobianAt F a i k‖ ≤ M := by
  have hB := IsRestrictedSeries.isBoundedSeries (hF i)
  rw [jacobianAt, Matrix.of_apply]
  exact (norm_eval_le_supNorm ha (isBoundedSeries_pderiv hB k)).trans
    ((supNorm_pderiv_le hB k).trans (supNorm_le ((norm_nonneg _).trans (hM i 0)) (hM i)))

/-- **Size of a Newton step.** The step moves by at most `M^j / c` times the size of the values. -/
theorem norm_newtonStep_sub_le (hF : ∀ i, IsRestrictedSeries (F i))
    (hM : ∀ i u, ‖coeff u (F i)‖ ≤ M) (hM1 : 1 ≤ M) (ha : ∀ i, ‖a i‖ ≤ 1) (hc : 0 < c)
    (hdet : c ≤ ‖(jacobianAt F a).det‖) :
    ‖newtonStep F a - a‖ ≤ M ^ j / c * ‖valuesAt F a‖ := by
  have hL : 0 ≤ M ^ j / c := div_nonneg (pow_nonneg (zero_le_one.trans hM1) j) hc.le
  rw [newtonStep, sub_sub_cancel_left, norm_neg]
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hL (norm_nonneg _))).2 fun i => ?_
  simp only [Matrix.mulVec, dotProduct]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hL (norm_nonneg _))
    fun k _ => ?_
  rw [norm_mul]
  exact mul_le_mul (norm_inv_apply_le hM1 (norm_jacobianAt_le hF hM ha) hc hdet i k)
    (norm_le_pi_norm _ k) (norm_nonneg _) hL

end Newton

variable [CompleteSpace K]

section Taylor

/-- **Value of a translate.** For `b` and `h` in the closed unit polydisc, `f(X + b)` takes the
value `f(b + h)` at `h`. -/
theorem eval_translateAlgHom {b h : Fin j → K} (hb : ∀ i, ‖b i‖ ≤ 1) (hh : ∀ i, ‖h i‖ ≤ 1)
    (f : tateAlgebra K (Fin j)) :
    eval h (translateAlgHom b hb f : MvPowerSeries (Fin j) K) = eval (b + h) f := by
  have hbh : ∀ i, ‖(b + h) i‖ ≤ 1 := fun i =>
    (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hb i) (hh i))
  -- both maps send `X_i` to `b_i + h_i`, so they agree on polynomials
  have hpoly : ((evalAlgHom h hh).comp (translateAlgHom b hb)).comp (coeAlgHom K _) =
      (evalAlgHom (b + h) hbh).comp (coeAlgHom K _) := by
    refine MvPolynomial.algHom_ext fun i => ?_
    show eval h (translateAlgHom b hb (coeAlgHom K _ (MvPolynomial.X i)) :
        MvPowerSeries (Fin j) K) = eval (b + h) (coeAlgHom K _ (MvPolynomial.X i) :
        MvPowerSeries (Fin j) K)
    rw [translateAlgHom_coe, MvPolynomial.aeval_X, translate_eq_coe, coe_coeAlgHom, eval_coe,
      eval_coe]
    simp only [map_add, MvPolynomial.eval_X, MvPolynomial.eval_C, Pi.add_apply]
    exact add_comm _ _
  refine sub_eq_zero.1 (eq_zero_of_forall_coe (G := fun f => evalAlgHom h hh
    (translateAlgHom b hb f) - evalAlgHom (b + h) hbh f) (fun f g => ?_)
    (fun p => sub_eq_zero.2 (DFunLike.congr_fun hpoly p)) (fun f ε hε hf => ?_) f)
  · simp only [map_add]
    ring
  · rw [sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · exact (norm_evalAlgHom_le h hh _).trans ((supNorm_translateAlgHom hb f).le.trans
        (supNorm_le hε hf))
    · exact (norm_neg _).trans_le ((norm_evalAlgHom_le _ hbh f).trans (supNorm_le hε hf))

variable {f : MvPowerSeries (Fin j) K} {M : ℝ}

/-- **Taylor estimate.** Let `f` be restricted with coefficients of norm at most `M`, let `a` lie in
the closed unit polydisc and let `‖h‖ ≤ 1`. Then `f(a + h)` differs from
`f(a) + ∑_k (∂f/∂X_k)(a) h_k` by at most `M ‖h‖²`. -/
theorem norm_eval_add_sub_le (hf : IsRestrictedSeries f) (hM : ∀ u, ‖coeff u f‖ ≤ M)
    {a h : Fin j → K} (ha : ∀ i, ‖a i‖ ≤ 1) (hh : ‖h‖ ≤ 1) :
    ‖eval (a + h) f - eval a f - ∑ k, eval a (pderiv k f) * h k‖ ≤ M * ‖h‖ ^ 2 := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hh' : ∀ i, ‖h i‖ ≤ 1 := fun i => (norm_le_pi_norm h i).trans hh
  -- facts about the translate `T = f(X + a)`
  have hval : eval (a + h) f = eval h (translateAlgHom a ha ⟨f, hf⟩ : MvPowerSeries (Fin j) K) :=
    (eval_translateAlgHom ha hh' ⟨f, hf⟩).symm
  have h0 : coeff 0 (translateAlgHom a ha ⟨f, hf⟩ : MvPowerSeries (Fin j) K) = eval a f := by
    have h0' := eval_translateAlgHom (h := 0) ha (fun _ => by simp) ⟨f, hf⟩
    rwa [eval_zero_point, add_zero, ← coeff_zero_eq_constantCoeff_apply] at h0'
  have h1 : ∀ k, coeff (Finsupp.single k 1) (translateAlgHom a ha ⟨f, hf⟩ :
      MvPowerSeries (Fin j) K) = eval a (pderiv k f) := fun k =>
    coeff_single_translateAlgHom ha k ⟨f, hf⟩
  have hTM : ∀ u, ‖coeff u (translateAlgHom a ha ⟨f, hf⟩ : MvPowerSeries (Fin j) K)‖ ≤ M :=
    norm_coeff_compAlgHom_le _ _ hM0 hM
  have hT : IsRestrictedSeries (translateAlgHom a ha ⟨f, hf⟩ : MvPowerSeries (Fin j) K) :=
    (translateAlgHom a ha ⟨f, hf⟩).2
  generalize (translateAlgHom a ha ⟨f, hf⟩ : MvPowerSeries (Fin j) K) = T at hval h0 h1 hTM hT
  -- below degree `2` the exponents are `0` and the single variables
  have htrunc : truncTotal 2 T = MvPolynomial.C (coeff 0 T) +
      ∑ k, MvPolynomial.C (coeff (Finsupp.single k 1) T) * MvPolynomial.X k := by
    ext u
    rw [coeff_truncTotal_eq_ite]
    by_cases hu : u.degree < 2
    · rw [ite_eq_left hu]
      rcases eq_or_ne u 0 with rfl | hu0
      · simp [MvPolynomial.coeff_X]
      · obtain ⟨m, rfl⟩ := Model.eq_single_of_degree_eq_one (d := u)
          (by have := (Finsupp.degree_eq_zero_iff u).not.2 hu0; omega)
        simp [MvPolynomial.coeff_X, (Finsupp.single_ne_zero.2 one_ne_zero).symm,
          Finsupp.single_left_inj one_ne_zero]
    · rw [ite_eq_right hu]
      have hu0 : (0 : Fin j →₀ ℕ) ≠ u := by rintro rfl; simp at hu
      have hus : ∀ k, Finsupp.single k 1 ≠ u := by rintro k rfl; simp at hu
      simp [MvPolynomial.coeff_X, hu0, hus]
  have hP : eval h (truncTotal 2 T : MvPowerSeries (Fin j) K) =
      coeff 0 T + ∑ k, coeff (Finsupp.single k 1) T * h k := by
    rw [eval_coe, htrunc]
    simp only [map_add, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
  have hsplit : eval h T = eval h (truncTotal 2 T : MvPowerSeries (Fin j) K) +
      eval h (T - (truncTotal 2 T : MvPowerSeries (Fin j) K)) := by
    rw [eval_sub one_radius_pos hT (isGaussRestricted_coe _) (mem_polydisc.2 hh')]
    ring
  -- the remainder has no terms below degree `2` and coefficients at most `M`
  have hR := isCoeffBoundedPow_sub_truncTotal (ρ := 0) hM0 le_rfl hTM 2
  rw [hval, hsplit, hP, h0]
  simp only [h1]
  rw [show ∀ x s r : K, x + s + r - x - s = r from fun _ _ _ => by ring]
  unfold eval
  refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (mul_nonneg hM0 (sq_nonneg _))
    fun u => ?_
  have hu := hR u
  rw [evalTerm, norm_mul]
  rcases lt_or_ge u.degree 2 with h2 | h2
  · rw [zero_pow (by omega), mul_zero] at hu
    exact (mul_le_mul_of_nonneg_right hu (norm_nonneg _)).trans
      (by rw [zero_mul]; exact mul_nonneg hM0 (sq_nonneg _))
  · rw [Nat.sub_eq_zero_of_le h2, pow_zero, mul_one] at hu
    exact mul_le_mul hu ((norm_monomialValue_le_pow h u).trans
      (pow_le_pow_of_le_one (norm_nonneg _) hh h2)) (norm_nonneg _) hM0

end Taylor

section Quadratic

variable {F : Fin j → MvPowerSeries (Fin j) K} {a : Fin j → K} {M c : ℝ}

/-- **Quadratic estimate.** If a Newton step moves by at most `1`, the values at the new point are
at most `M` times the square of the move. -/
theorem norm_valuesAt_newtonStep_le (hF : ∀ i, IsRestrictedSeries (F i))
    (hM : ∀ i u, ‖coeff u (F i)‖ ≤ M) (hM1 : 1 ≤ M) (ha : ∀ i, ‖a i‖ ≤ 1) (hc : 0 < c)
    (hdet : c ≤ ‖(jacobianAt F a).det‖) (hstep : ‖newtonStep F a - a‖ ≤ 1) :
    ‖valuesAt F (newtonStep F a)‖ ≤ M * ‖newtonStep F a - a‖ ^ 2 := by
  have hunit : IsUnit (jacobianAt F a).det :=
    isUnit_iff_ne_zero.2 (norm_pos_iff.1 (hc.trans_le hdet))
  -- the step `δ` solves `J(a) δ = -F(a)`
  have hlin : jacobianAt F a *ᵥ (newtonStep F a - a) = -valuesAt F a := by
    rw [newtonStep, sub_sub_cancel_left, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (zero_le_one.trans hM1) (sq_nonneg _))).2
    fun i => ?_
  have hT := norm_eval_add_sub_le (hF i) (hM i) ha hstep
  have hi := congrFun hlin i
  simp only [Matrix.mulVec, dotProduct, jacobianAt, Matrix.of_apply, Pi.neg_apply, valuesAt] at hi
  rw [add_sub_cancel, hi, sub_neg_eq_add, sub_add_cancel] at hT
  exact hT

end Quadratic

end Singularity.Tate
