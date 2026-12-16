/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Level.DeckDefs
import Singularity.Flows.Proof.Wound.PthRootChart

/-!
# Integral bounds for the formal inverse

Part of item F25 of the plan for Statement F (issue #1434), the first step of the inverse function
theorem for families of integral series. Let `f` be a family of series over a field `P` with a real
valuation `w`, with integral coefficients and constant terms `0`, whose linear part has a nonzero
determinant `J`. The formal inverse `s` of `f` (item F8) then has coefficients bounded by
`|s_u| |J|^(2|u|) ≤ |J|`: the series `s(J² X)` is `J` times a series with integral coefficients.

The proof works on the polydisc of radius `|J|²`. There the linear substitution of the inverse
matrix `N` of the linear part has norm at most `|J|`, since `|N_ab| |J| ≤ 1` by the adjugate
formula.
The terms of order at least `2` of `f` have norm at most `|J|²` on the polydisc of radius `|J|`, so
`e = f(NX) - X` has norm at most `|J|²` and its formal inverse also has norm at most `|J|²`. The
inverse of `f` is the substitution of the inverse of `e` into `NX`, of norm at most `|J|`.

## Main definitions

* `Singularity.Polydisc.linearCoeffMatrix`: the matrix of the linear coefficients of a family.

## Main results

* `Singularity.Polydisc.valuation_inv_apply_le`: the entries of the inverse of an integral matrix
  are at most `|det|⁻¹`.
* `Singularity.Polydisc.gaussNorm_le_sq_of_two_le_order`: an integral series of order at least `2`
  has norm at most `ρ²` on the polydisc of radius `ρ ≤ 1`.
* `Singularity.Polydisc.exists_integralInverse`: the integral bound for the formal inverse.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal

namespace Singularity.Polydisc

section LinearPart

variable {A σ : Type*} [CommRing A] [Fintype σ]

/-- The matrix of the linear coefficients of a family `f`: its entry `(a, b)` is the coefficient
of `X_b` in `f_a`. -/
noncomputable def linearCoeffMatrix (f : σ → MvPowerSeries σ A) : Matrix σ σ A :=
  Matrix.of fun a b => coeff (Finsupp.single b 1) (f a)

/-- A family without constant terms differs from the linear substitution of its linear part by
terms of order at least `2`. -/
theorem two_le_order_sub_linearSubst_linearCoeffMatrix {f : σ → MvPowerSeries σ A}
    (h0 : ∀ a, constantCoeff (f a) = 0) (a : σ) :
    2 ≤ (f a - linearSubst (linearCoeffMatrix f) a).order := by
  have h := two_le_order_sub_linear (f a)
  rwa [h0, map_zero, sub_zero] at h

end LinearPart

variable {P σ : Type*} [Field P] {w : Valuation P ℝ≥0}

section ConstantRadius

/-- On the polydisc of constant radius `c` the term of exponent `t` is `|f_t| c^|t|`. -/
theorem gaussTerm_const (c : ℝ≥0) (f : MvPowerSeries σ P) (t : σ →₀ ℕ) :
    gaussTerm (seminormOfValuation w (RingHom.id P)) (fun _ => (c : ℝ)) f t =
      (w (coeff t f) * c ^ t.degree : ℝ≥0) := by
  have h := gaussTerm_mul_radius (seminormOfValuation w (RingHom.id P)) c 1 f t
  simp only [Pi.one_apply, mul_one, gaussTerm_one] at h
  rw [h]
  push_cast
  ring

/-- Bounds `|f_t| c^|t| ≤ B` give the norm bound `B` on the polydisc of radius `c`. -/
theorem gaussNorm_const_le {f : MvPowerSeries σ P} {c B : ℝ≥0}
    (h : ∀ t, w (coeff t f) * c ^ t.degree ≤ B) :
    IsGaussBounded (seminormOfValuation w (RingHom.id P)) (fun _ => (c : ℝ)) f ∧
      gaussNorm (seminormOfValuation w (RingHom.id P)) (fun _ => (c : ℝ)) f ≤ B := by
  have h' : ∀ t, gaussTerm (seminormOfValuation w (RingHom.id P)) (fun _ => (c : ℝ)) f t ≤ B :=
    fun t => by
      rw [gaussTerm_const]
      exact_mod_cast h t
  exact ⟨⟨(B : ℝ), h'⟩, gaussNorm_le_of_forall_le B.coe_nonneg h'⟩

/-- An integral series of order at least `2` has norm at most `ρ²` on the polydisc of radius
`ρ ≤ 1`. -/
theorem gaussNorm_le_sq_of_two_le_order {g : MvPowerSeries σ P} (hg : HasIntegralCoeffs w g)
    (h2 : 2 ≤ g.order) {ρ : ℝ≥0} (hρ : ρ ≤ 1) :
    IsGaussBounded (seminormOfValuation w (RingHom.id P)) (fun _ => (ρ : ℝ)) g ∧
      gaussNorm (seminormOfValuation w (RingHom.id P)) (fun _ => (ρ : ℝ)) g ≤ (ρ ^ 2 : ℝ≥0) := by
  refine gaussNorm_const_le fun t => ?_
  by_cases ht : t.degree < 2
  · rw [coeff_eq_zero_of_le_order (k := 2) (by exact_mod_cast h2) ht, map_zero, zero_mul]
    exact zero_le
  · calc w (coeff t g) * ρ ^ t.degree ≤ 1 * ρ ^ 2 :=
          mul_le_mul' (hg t) (pow_le_pow_of_le_one zero_le hρ (by omega))
      _ = ρ ^ 2 := one_mul _

end ConstantRadius

variable [Fintype σ] [DecidableEq σ]

/-- The entries of the inverse of a matrix with integral entries are at most `|det|⁻¹`: the
entries of the adjugate are determinants of integral matrices. -/
theorem valuation_inv_apply_le {M : Matrix σ σ P} (hM : ∀ a b, w (M a b) ≤ 1)
    (hdet : M.det ≠ 0) (a b : σ) : w (M⁻¹ a b) * w M.det ≤ 1 := by
  have hadj : w (M.adjugate a b) ≤ 1 := by
    rw [Matrix.adjugate_apply]
    refine LineFlows.valuation_det_le_one w fun l k => ?_
    rw [Matrix.updateRow_apply]
    split_ifs
    · rw [Pi.single_apply]
      split_ifs <;> simp
    · exact hM l k
  rwa [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv', map_mul, map_inv₀,
    mul_right_comm, inv_mul_cancel₀ ((map_ne_zero w).2 hdet), one_mul]

/-- An integral family minus the linear substitution of its linear part is integral. -/
theorem hasIntegralCoeffs_sub_linearSubst {f : σ → MvPowerSeries σ P}
    (hf : ∀ a, HasIntegralCoeffs w (f a)) (a : σ) :
    HasIntegralCoeffs w (f a - linearSubst (linearCoeffMatrix f) a) := fun t => by
  rw [map_sub, linearSubst, map_sum]
  refine w.map_sub_le (hf a t) (w.map_sum_le fun k _ => ?_)
  rw [map_smul, smul_eq_mul, map_mul]
  exact mul_le_one' (hf a (Finsupp.single k 1)) (LineFlows.valuation_coeff_X_le_one w k t)

/-- **Integral bounds for the formal inverse.** A family `f` with integral coefficients, constant
terms `0` and a linear part of nonzero determinant `J` has a two sided inverse `s` for
substitution, with constant terms `0` and `|s_u| |J|^(2|u|) ≤ |J|`. -/
theorem exists_integralInverse {f : σ → MvPowerSeries σ P}
    (hf : ∀ a, HasIntegralCoeffs w (f a)) (h0 : ∀ a, constantCoeff (f a) = 0)
    (hJ : (linearCoeffMatrix f).det ≠ 0) :
    ∃ s : σ → MvPowerSeries σ P,
      (∀ a, constantCoeff (s a) = 0) ∧ (∀ a, subst s (f a) = X a) ∧
        (∀ a, subst f (s a) = X a) ∧
        ∀ a u, w (coeff u (s a)) * w (linearCoeffMatrix f).det ^ (2 * u.degree) ≤
          w (linearCoeffMatrix f).det := by
  set M := linearCoeffMatrix f with hM_def
  set j := w M.det with hj_def
  have hj0 : 0 < j := pos_iff_ne_zero.2 ((map_ne_zero w).2 hJ)
  have hMi : ∀ a b, w (M a b) ≤ 1 := fun a b => hf a (Finsupp.single b 1)
  have hj1 : j ≤ 1 := LineFlows.valuation_det_le_one w hMi
  have hu : IsUnit M.det := isUnit_iff_ne_zero.2 hJ
  set N := M⁻¹ with hN_def
  have hMN : M * N = 1 := Matrix.mul_nonsing_inv M hu
  have hg : ∀ a, 2 ≤ (f a - linearSubst M a).order :=
    two_le_order_sub_linearSubst_linearCoeffMatrix h0
  obtain ⟨hs0, hsf, hfs⟩ := inverseLinear_spec hMN (Matrix.nonsing_inv_mul M hu) hg
  refine ⟨inverseLinear N f, hs0, hsf, hfs, fun a u => ?_⟩
  have hv := isNonarchimedean_seminormOfValuation w
  set r : σ → ℝ := fun _ => ((j ^ 2 : ℝ≥0) : ℝ) with hr_def
  have hr : ∀ i, 0 < r i := fun _ => NNReal.coe_pos.2 (pow_pos hj0 2)
  -- the linear substitution of `N` has norm at most `|J|` on the polydisc of radius `|J|²`
  have hA : ∀ i, IsGaussBounded (seminormOfValuation w (RingHom.id P)) r (linearSubst N i) ∧
      gaussNorm (seminormOfValuation w (RingHom.id P)) r (linearSubst N i) ≤ j :=
    fun i => gaussNorm_const_le fun t => by
      have hc : 0 < (j ^ 2) ^ t.degree := pow_pos (pow_pos hj0 2) _
      rw [← le_div_iff₀ hc, linearSubst, map_sum]
      refine w.map_sum_le fun k _ => ?_
      rw [le_div_iff₀ hc, map_smul, smul_eq_mul, map_mul, coeff_X]
      split_ifs with ht
      · rw [ht, map_one, mul_one, Finsupp.degree_single, pow_one, sq, ← mul_assoc]
        exact mul_le_of_le_one_left zero_le (valuation_inv_apply_le hMi hJ i k)
      · simp
  have hAr : ∀ i, gaussNorm (seminormOfValuation w (RingHom.id P)) r (linearSubst N i) ≤
      (fun _ => (j : ℝ)) i := fun i => (hA i).2
  -- `e = f(NX) - X` is the substitution of `NX` into the terms of order at least `2`
  set e : σ → MvPowerSeries σ P := fun i => subst (linearSubst N) (f i) - X i with he_def
  have he : ∀ i, e i = subst (linearSubst N) (f i - linearSubst M i) := fun i => by
    rw [subst_sub (hasSubst_linearSubst N), subst_linearSubst_linearSubst, hMN, linearSubst_one]
  have he2 : ∀ i, 2 ≤ (e i).order := fun i => by
    rw [he]
    exact two_le_order_subst (constantCoeff_linearSubst N) (hg i)
  have hB := fun i =>
    gaussNorm_le_sq_of_two_le_order (hasIntegralCoeffs_sub_linearSubst hf i) (hg i) hj1
  have heb : ∀ i, IsGaussBounded (seminormOfValuation w (RingHom.id P)) r (e i) := fun i => by
    rw [he]
    exact (hB i).1.subst hv hr (hasSubst_linearSubst N) (fun k => (hA k).1) hAr
  have hen : ∀ i, gaussNorm (seminormOfValuation w (RingHom.id P)) r (e i) ≤ r i := fun i => by
    rw [he]
    exact (gaussNorm_subst_le hv hr (hasSubst_linearSubst N) (fun k => (hA k).1) hAr
      (hB i).1).trans (hB i).2
  -- the inverse of `e` has norm at most `|J|²`, and `s = (NX)(e⁻¹)` has norm at most `|J|`
  have hD := gaussNorm_inverse_le hv hr he2 heb hen
  have hE := gaussTerm_subst_le hv hr (hasSubst_inverse he2) (fun k => (hD k).1)
    (fun k => (hD k).2) (hA a).1 u
  change gaussTerm _ r (inverseLinear N f a) u ≤ _ at hE
  rw [hr_def, gaussTerm_const] at hE
  rw [pow_mul]
  exact_mod_cast hE.trans (hA a).2

end Singularity.Polydisc
