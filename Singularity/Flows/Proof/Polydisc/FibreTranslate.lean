/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Level.Isometric.GenericTranslate
import Singularity.Flows.Proof.Level.OrderPCoordsAt
import Singularity.Flows.Proof.Level.OrderPInvariants
import Singularity.Flows.Proof.Level.SupValue
import Singularity.Flows.Proof.Level.TowerQuotient

/-!
# Jacobians and translations of fibres

This file is item R-W of the plan for the proof of Statement F (issue #1434). It collects the
facts about Jacobians, values and the translation `f ↦ f(X + a)` that the homogeneity of
universal fibres uses. The absolute value of the field `P` is a real valuation `w`.

* The Jacobian does not see constants added to a family, the determinant of the linear part
  commutes with ring maps of coefficients, and for a substitution without constant terms it is
  multiplicative.
* A series of constant absolute value has a value of that absolute value at every point of the
  open unit polydisc. Over a large field, bounds on the values of a bounded series bound its
  coefficients.
* The translate `f(X + a) = comp w (pointShift a) f` at a point `a` of the open unit polydisc has
  constant term `f(a)` and, in characteristic `p` over a perfect field, the coefficient
  `(∂_b f)(a)` at `X_b`. So the linear part of the translate of a family `F` has determinant the
  value at `a` of the Jacobian of `F`. A substitution `τ` without constant terms turns
  `f(X + a)` into `f(τ + a)`.

## Main results

* `Singularity.Polydisc.jacobian_add_C` and `Singularity.Polydisc.det_coeff_single_subst`.
* `Singularity.Polydisc.HasConstantNorm.valuation_valueAt` and
  `Singularity.Polydisc.hasConstantNorm_of_forall_valueAt`.
* `Singularity.Polydisc.subst_comp_pointShift` and
  `Singularity.Polydisc.coeff_single_comp_pointShift`.
* `Singularity.Polydisc.det_coeff_single_comp_pointShift`: the linear part of a translate.

## Proof

The translate `f(X + a)` and the translate `Σ_I (D^(I) f)(a) X^I` at the value map `ψ_a` are ring
maps on bounded series with the same constant terms, the values at `a`, and the same images
`X_i + a_i` of the variables, so they agree. The coefficient at `X_b` of the second is the value
of `D^(e_b) f = ∂_b f`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal

noncomputable section

namespace Singularity

namespace Polydisc

section Jacobian

variable {σ R : Type*} [Fintype σ] [CommSemiring R]

/-- The divided derivative of order `e_b` is the partial derivative `∂_b`. -/
theorem hasseDeriv_single_one_eq_pderiv [DecidableEq σ] (b : σ) (f : MvPowerSeries σ R) :
    hasseDeriv (Finsupp.single b 1) f = pderiv b f := by
  ext J
  rw [coeff_hasseDeriv, coeff_pderiv, Finset.prod_eq_single b]
  · simp [mul_comm]
  · intro s _ hs
    simp [Ne.symm hs]
  · simp

variable {P Q : Type*} [Field P] [CommRing Q] {j : ℕ}

/-- Adding constants to a family does not change its Jacobian. -/
theorem jacobian_add_C (τ : Fin j → MvPowerSeries (Fin j) P) (a : Fin j → P) :
    jacobian (fun m => τ m + C (a m)) = jacobian τ := by
  simp only [jacobian, map_add, pderiv_C, add_zero]

/-- The determinant of the linear part commutes with a ring map of the coefficients. -/
theorem det_coeff_single_map (g : P →+* Q) (τ : Fin j → MvPowerSeries (Fin j) P) :
    Matrix.det (Matrix.of fun a b => coeff (Finsupp.single b 1) (map g (τ a))) =
      g (Matrix.det (Matrix.of fun a b => coeff (Finsupp.single b 1) (τ a))) := by
  rw [RingHom.map_det]
  congr 1
  ext a b

/-- For a family `τ` without constant terms, the linear part of `F(τ)` has the product of the
determinants of the linear parts of `F` and `τ` as its determinant. -/
theorem det_coeff_single_subst {τ : Fin j → MvPowerSeries (Fin j) P}
    (hτ : ∀ l, constantCoeff (τ l) = 0) (F : Fin j → MvPowerSeries (Fin j) P) :
    Matrix.det (Matrix.of fun a b => coeff (Finsupp.single b 1) (subst τ (F a))) =
      Matrix.det (Matrix.of fun a b => coeff (Finsupp.single b 1) (F a)) *
        Matrix.det (Matrix.of fun a b => coeff (Finsupp.single b 1) (τ a)) := by
  refine (constantCoeff_jacobian fun m => subst τ (F m)).symm.trans ?_
  rw [jacobian_subst hτ, map_mul, constantCoeff_subst_of_constantCoeff_zero
    (hasSubst_of_constantCoeff_zero hτ) hτ, constantCoeff_jacobian, constantCoeff_jacobian]

end Jacobian

section Values

variable {k P : Type*} [Field k] [Field P] [Algebra k P] {w : Valuation P ℝ≥0} {j : ℕ}

/-- A series of constant absolute value has, at every point of the open unit polydisc, a value
with the absolute value of its constant term. -/
theorem HasConstantNorm.valuation_valueAt (hsc : IsSphericallyComplete w)
    {f : MvPowerSeries (Fin j) P} (hf : HasConstantNorm w f) {z : Fin j → P}
    (hz : InOpenUnitPolydisc w z) : w (valueAt w z f) = w (constantCoeff f) := by
  obtain ⟨r, hr, hzr⟩ := hz.exists_le
  have hpos : 0 < w (constantCoeff f) := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff w).2 hf.1)
  exact Valuation.map_eq_of_sub_lt w
    (((hasValueAt_valueAt hsc hf.2 hz).valuation_sub_constantCoeff_le hf.2 hr.le hzr).trans_lt
      (mul_lt_of_lt_one_right hpos hr))

/-- Over a large field, a bound on the values of a bounded series at the points of the open unit
polydisc bounds all its coefficients. -/
theorem valuation_coeff_le_of_forall_valueAt (hP : IsLargeValuedField k w)
    {f : MvPowerSeries (Fin j) P} (hf : IsUnitBounded w f) {c : ℝ≥0}
    (h : ∀ z, InOpenUnitPolydisc w z → w (valueAt w z f) ≤ c) (u : Fin j →₀ ℕ) :
    w (coeff u f) ≤ c := by
  have hN : unitNorm w f ≤ c := unitNorm_le_of_forall_hasValueAt hP hf fun z hz y hy => by
    rw [← hy.valueAt_eq]
    exact_mod_cast h z hz
  exact_mod_cast (hf.valuation_coeff_le u).trans hN

/-- Over a large field, a bounded series with nonzero constant term whose values on the open unit
polydisc are bounded by its constant term has constant absolute value. -/
theorem hasConstantNorm_of_forall_valueAt (hP : IsLargeValuedField k w)
    {f : MvPowerSeries (Fin j) P} (hf : IsUnitBounded w f) (h0 : constantCoeff f ≠ 0)
    (h : ∀ z, InOpenUnitPolydisc w z → w (valueAt w z f) ≤ w (constantCoeff f)) :
    HasConstantNorm w f :=
  ⟨h0, valuation_coeff_le_of_forall_valueAt hP hf h⟩

end Values

section Translate

variable {P : Type*} [Field P] {w : Valuation P ℝ≥0} {j : ℕ} (hsc : IsSphericallyComplete w)
  {a : Fin j → P}

include hsc

/-- The constant term of the translate `f(X + a)` is the value `f(a)`. -/
theorem constantCoeff_comp_pointShift (ha : InOpenUnitPolydisc w a)
    {f : MvPowerSeries (Fin j) P} (hf : IsUnitBounded w f) :
    constantCoeff (comp w (pointShift a) f) = valueAt w a f := by
  have h := isUnitPolydiscAutomorphism_pointShift ha
  rw [constantCoeff_comp hsc h.1 h.2.1 hf]
  congr 1
  funext m
  simp [pointShift]

/-- A substitution `τ` of integral series without constant terms turns the translate `f(X + a)`
into `f(τ + a)`. -/
theorem subst_comp_pointShift (ha : InOpenUnitPolydisc w a) {τ : Fin j → MvPowerSeries (Fin j) P}
    (hτ : ∀ l, HasIntegralCoeffs w (τ l)) (hτ0 : ∀ l, constantCoeff (τ l) = 0)
    {f : MvPowerSeries (Fin j) P} (hf : IsUnitBounded w f) :
    subst τ (comp w (pointShift a) f) = comp w (fun m => τ m + C (a m)) f := by
  have h := isUnitPolydiscAutomorphism_pointShift ha
  have hτ0' : ∀ l, w (constantCoeff (τ l)) < 1 := fun l => by
    rw [hτ0 l, map_zero]
    exact zero_lt_one
  rw [← comp_eq_subst (w := w) hτ0, ← comp_compFamily hsc hτ hτ0' h.1 h.2.1 hf,
    compFamily_pointShift hsc hτ hτ0' a]

variable {p : ℕ} [Fact p.Prime] [CharP P p] [PerfectRing P p]

include p

/-- In characteristic `p` over a perfect field, the translate `f(X + a)` of a bounded series is the
translate at the point of values at `a`, whose coefficients are the values at `a` of the divided
derivatives of `f`. -/
theorem comp_pointShift_eq_translate (ha : InOpenUnitPolydisc w a)
    (f : unitBoundedSubring (Fin j) w) :
    comp w (pointShift a) f.1 =
      translate (valueRingHom hsc (unitBoundedSubring (Fin j) w).subtype (fun b => b.2) ha) f := by
  have h := isUnitPolydiscAutomorphism_pointShift ha
  let α : unitBoundedSubring (Fin j) w →+* MvPowerSeries (Fin j) P :=
    { toFun := fun g => comp w (pointShift a) g.1
      map_one' := comp_one _
      map_mul' := fun g g' => comp_mul hsc h.1 h.2.1 g.2 g'.2
      map_zero' := by simpa using comp_C hsc h.1 h.2.1 (0 : P)
      map_add' := fun g g' => comp_add hsc h.1 h.2.1 g.2 g'.2 }
  have hα := ringHom_unitBounded_ext (p := p) (α := α)
    (β := translate (valueRingHom hsc (unitBoundedSubring (Fin j) w).subtype (fun b => b.2) ha))
    (fun g => by
      rw [constantCoeff_translate]
      exact constantCoeff_comp_pointShift hsc ha g.2)
    (fun i => by
      rw [translate_X]
      show comp w (pointShift a) (X i) = _
      rw [comp_X_apply]
      show X i + C (a i) = _
      rw [add_comm]
      congr 2
      exact ((hasValueAt_X a i).valueAt_eq).symm)
  exact DFunLike.congr_fun hα f

/-- In characteristic `p` over a perfect field, the coefficient of `X_b` in the translate
`f(X + a)` of a bounded series is the value `(∂_b f)(a)`. -/
theorem coeff_single_comp_pointShift (ha : InOpenUnitPolydisc w a)
    {f : MvPowerSeries (Fin j) P} (hf : IsUnitBounded w f) (b : Fin j) :
    coeff (Finsupp.single b 1) (comp w (pointShift a) f) = valueAt w a (pderiv b f) := by
  rw [comp_pointShift_eq_translate (p := p) hsc ha ⟨f, hf⟩, coeff_translate]
  show valueAt w a (hasseDeriv (Finsupp.single b 1) f) = _
  rw [hasseDeriv_single_one_eq_pderiv]

/-- In characteristic `p` over a perfect field, the linear part of the translate `F(X + a)` of a
family with bounded coefficients has determinant the value at `a` of the Jacobian of `F`. -/
theorem det_coeff_single_comp_pointShift (ha : InOpenUnitPolydisc w a)
    {F : Fin j → MvPowerSeries (Fin j) P} {B : ℝ≥0} (hB : ∀ m u, w (coeff u (F m)) ≤ B) :
    Matrix.det (Matrix.of fun l b => coeff (Finsupp.single b 1) (comp w (pointShift a) (F l))) =
      valueAt w a (jacobian F) := by
  rw [valueAt_jacobian hsc hB ha]
  congr 1
  ext l b
  exact coeff_single_comp_pointShift (p := p) hsc ha (isUnitBounded_of_le (hB l)) b

/-- In characteristic `p` over a perfect field, when the Jacobian of `F` has constant absolute
value, the linear part of every translate `F(X + a)` has a determinant of that absolute value. -/
theorem valuation_det_coeff_single_comp_pointShift (ha : InOpenUnitPolydisc w a)
    {F : Fin j → MvPowerSeries (Fin j) P} {B : ℝ≥0} (hB : ∀ m u, w (coeff u (F m)) ≤ B)
    (hJ : HasConstantNorm w (jacobian F)) :
    w (Matrix.det (Matrix.of fun l b =>
      coeff (Finsupp.single b 1) (comp w (pointShift a) (F l)))) =
        w (constantCoeff (jacobian F)) := by
  rw [det_coeff_single_comp_pointShift (p := p) hsc ha hB, valueAt_jacobian hsc hB ha]
  exact valuation_valueAt_jacobian hsc hB hJ ha

end Translate

end Polydisc

end Singularity
