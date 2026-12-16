/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Level.Isometric.FullHullJacobian

/-!
# The chart of the full hull

This file is part (b) of step F26-3 of item F26 of the plan for Statement F (issue #1434), towards
the step `Singularity.Model.ExistsCountableFullHull` (paragraph *The inputs at one level.* of the
subsection "The descent on levels" of Section 19.3). For `a ∈ K` with `0 < |a| < 1` it gives a
power `λ = η'(a^N)` and restricted series `lift` in `n - j` new variables `Y`, with small
coefficients and no constant terms, which solve the equations `base_i = 0` of the quotient
coordinates and turn the Taylor series of the remaining members of the state frame into
`η'(t_(j + m)) + λ Y_m`.

## Main results

* `Singularity.Model.LevelTower.TaylorData.subst_chartLift_chartF`: the series `chartLift l`
  turn the chart map `F` into the vector `(0, l Y)`.
* `Singularity.Model.LevelTower.TaylorData.exists_lift`: the chart, with coefficients at most
  `|a|`, bounded on the polydisc of radius `2` with norm at most `|a|`, hence restricted.

## Proof

Let `M` be the linear part of the chart map `F` (invertible by
`Singularity.Model.LevelTower.TaylorData.det_linF_ne_zero`) and `M⁻¹` its inverse. The series
`M⁻¹ F` are `X + e` with `e` of order at least `2`, so the formal inverse function theorem (item F8)
gives an inverse `G` with `(M⁻¹ F)(G) = X`, that is `F(G) = M X`. The coefficients of `F` are
bounded, so those of `e` are at most a constant `K`, and on the polydisc of a radius `r ≤ 1` with
`K r ≤ 1` the series `e` have norm at most `K r^2 ≤ r`. Item F8 then bounds `G` by `r` on that
polydisc.

Put `w = M⁻¹ (0, l Y)`, which is linear in `Y`, and `lift = G(w)`. Then
`F(lift) = M w = (0, l Y)`. For `l = η'(a^N)` with `N` large, `w` has norm at most `r` on the
polydisc of radius `2`, so `lift` is bounded there by `r ≤ |a|`. A series bounded on the polydisc
of radius `2` is restricted on the unit polydisc.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal Singularity.Algebra

open scoped Matrix

noncomputable section

universe u

namespace Singularity

namespace Model

open Polydisc Hull PowerSeriesModel

variable {k K P : Type u} [Field k] [Field K] [Field P] [Algebra k K] [Algebra k P] {p : ℕ}
  {w : Valuation P ℝ≥0} {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ}

namespace LevelTower

variable {S : PowerSeriesModel p w η t j} {hj : j ≤ n} {W : Fin j → MvPowerSeries (Fin j) P}
  {E : BigIsometricExtension k w} [ExpChar E.Q p] {L : LevelTower S hj W E}

namespace TaylorData

variable (Y : L.TaylorData)

/-- The tangent variable of the member `t_(j + m)` of the state frame. -/
def fibVar (m : Fin (n - j)) : Fin n ⊕ Fin 0 :=
  Sum.inl ⟨j + m, Nat.add_lt_of_lt_sub' m.2⟩

theorem fibVar_injective : Function.Injective (@fibVar n j) := fun m m' he => by
  have h := congrArg Fin.val (Sum.inl.inj he)
  simp only at h
  exact Fin.ext (by omega)

theorem baseVar_ne_fibVar (i : Fin j) (m : Fin (n - j)) : baseVar hj i ≠ fibVar m := by
  intro he
  have h := congrArg Fin.val (Sum.inl.inj he)
  simp only [Fin.val_castLE] at h
  have := i.2
  omega

theorem chartF_fibVar (m : Fin (n - j)) : Y.chartF (fibVar m) = Y.δ (fibVar m) :=
  Y.chartF_of_le _ (by simp [fibVar])

theorem taylor_t_fibVar (m : Fin (n - j)) :
    Y.taylor ⟨L.η' (t ⟨j + m, by have := m.2; omega⟩), L.map_mem_KK _⟩ =
      C (L.η' (t ⟨j + m, by have := m.2; omega⟩)) + Y.chartF (fibVar m) := by
  rw [Y.chartF_fibVar]
  exact Y.taylorK_t _

/-- Each row of the chart map is `taylor(x) - x` for some `x ∈ KK`. -/
theorem exists_chartF_eq (c : Fin n ⊕ Fin 0) :
    ∃ x : L.KK, Y.chartF c = Y.taylor x - C (x : E.Q) := by
  rw [chartF]
  split_ifs
  · exact ⟨_, Y.base_eq _⟩
  · exact ⟨⟨L.η' (t _), L.map_mem_KK _⟩, rfl⟩

/-- The coefficients of the chart map are bounded. -/
theorem exists_valuation_coeff_chartF_le :
    ∃ B : ℝ≥0, ∀ c u, E.val (coeff u (Y.chartF c)) ≤ B := by
  choose x hx using Y.exists_chartF_eq
  refine ⟨∑ c, E.val (x c : E.Q), fun c u => ?_⟩
  rw [hx c, map_sub]
  refine (E.val.map_sub_le (Y.valuation_coeff_taylor_le (x c) u) ?_).trans
    (Finset.single_le_sum (f := fun c => E.val (x c : E.Q)) (fun _ _ => zero_le)
      (Finset.mem_univ c))
  rw [coeff_C]
  split_ifs <;> simp

/-- A bound for the absolute values of the entries of the inverse of the linear part. -/
def invSum : ℝ≥0 :=
  ∑ b, ∑ c, E.val (Y.linF⁻¹ b c)

theorem valuation_linF_inv_le (b c : Fin n ⊕ Fin 0) : E.val (Y.linF⁻¹ b c) ≤ Y.invSum :=
  (Finset.single_le_sum (f := fun c => E.val (Y.linF⁻¹ b c)) (fun _ _ => zero_le)
      (Finset.mem_univ c)).trans
    (Finset.single_le_sum (f := fun b => ∑ c, E.val (Y.linF⁻¹ b c)) (fun _ _ => zero_le)
      (Finset.mem_univ b))

/-- The chart map normalized by the inverse of its linear part, without its linear part. -/
def chartE (b : Fin n ⊕ Fin 0) : MvPowerSeries (Fin n ⊕ Fin 0) E.Q :=
  ∑ c, Y.linF⁻¹ b c • Y.chartF c - X b

/-- The inverse of the normalized chart map, from the formal inverse function theorem. -/
def chartG : Fin n ⊕ Fin 0 → MvPowerSeries (Fin n ⊕ Fin 0) E.Q :=
  Polydisc.inverse Y.chartE

/-- The linear series `w = M⁻¹ (0, l Y)` in the new variables `Y`. -/
def chartW (l : E.Q) (b : Fin n ⊕ Fin 0) : MvPowerSeries (Fin (n - j)) E.Q :=
  ∑ m, (l * Y.linF⁻¹ b (fibVar m)) • X m

/-- The chart `G(w)`. -/
def chartLift (l : E.Q) (b : Fin n ⊕ Fin 0) : MvPowerSeries (Fin (n - j)) E.Q :=
  subst (Y.chartW l) (Y.chartG b)

theorem two_le_order_chartE (hdet : Y.linF.det ≠ 0) (b : Fin n ⊕ Fin 0) :
    2 ≤ (Y.chartE b).order := by
  classical
  have hu : IsUnit Y.linF.det := isUnit_iff_ne_zero.2 hdet
  have h := Polydisc.two_le_order_sub_linear (∑ c, Y.linF⁻¹ b c • Y.chartF c)
  have h0 : constantCoeff (∑ c, Y.linF⁻¹ b c • Y.chartF c) = 0 := by
    simp [constantCoeff_smul, constantCoeff_chartF]
  have hk : ∀ k, coeff (Finsupp.single k 1) (∑ c, Y.linF⁻¹ b c • Y.chartF c) =
      (1 : Matrix (Fin n ⊕ Fin 0) (Fin n ⊕ Fin 0) E.Q) b k := by
    intro k
    rw [← Matrix.nonsing_inv_mul _ hu, Matrix.mul_apply]
    simp [linF]
  have h1 : ∑ k, coeff (Finsupp.single k 1) (∑ c, Y.linF⁻¹ b c • Y.chartF c) •
      (X k : MvPowerSeries (Fin n ⊕ Fin 0) E.Q) = X b := by
    simp only [hk, Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
  rw [h0, map_zero, sub_zero, h1] at h
  exact h

/-- **The chart map after its inverse** is its linear part: `F(G) = M X`. -/
theorem subst_chartG_chartF (hdet : Y.linF.det ≠ 0) (c : Fin n ⊕ Fin 0) :
    subst Y.chartG (Y.chartF c) = linearSubst Y.linF c := by
  classical
  have hu : IsUnit Y.linF.det := isUnit_iff_ne_zero.2 hdet
  have he := Y.two_le_order_chartE hdet
  have hs : HasSubst Y.chartG := hasSubst_inverse he
  have hH : ∀ b, subst Y.chartG (∑ d, Y.linF⁻¹ b d • Y.chartF d) = X b := fun b => by
    have h := subst_inverse he b
    have hX : X b + Y.chartE b = ∑ d, Y.linF⁻¹ b d • Y.chartF d := by
      rw [chartE]
      ring
    rw [hX] at h
    exact h
  have hF : ∑ b, Y.linF c b • ∑ d, Y.linF⁻¹ b d • Y.chartF d = Y.chartF c := by
    simp_rw [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_smul, ← Matrix.mul_apply, Matrix.mul_nonsing_inv _ hu, Matrix.one_apply]
    simp
  rw [← hF, ← coe_substAlgHom hs, map_sum, linearSubst]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_smul, coe_substAlgHom hs, hH b]

theorem constantCoeff_chartW (l : E.Q) (b : Fin n ⊕ Fin 0) :
    constantCoeff (Y.chartW l b) = 0 := by
  simp [chartW]

theorem hasSubst_chartW (l : E.Q) : HasSubst (Y.chartW l) :=
  hasSubst_of_constantCoeff_zero (Y.constantCoeff_chartW l)

theorem constantCoeff_chartLift (hdet : Y.linF.det ≠ 0) (l : E.Q) (b : Fin n ⊕ Fin 0) :
    constantCoeff (Y.chartLift l b) = 0 :=
  constantCoeff_subst_eq_zero (Y.hasSubst_chartW l) (Y.constantCoeff_chartW l)
    (constantCoeff_inverse (Y.two_le_order_chartE hdet) b)

/-- **The chart solves the chart equations**: `F(lift) = (0, l Y)`. -/
theorem subst_chartLift_chartF (hdet : Y.linF.det ≠ 0) (l : E.Q) (c : Fin n ⊕ Fin 0) :
    subst (Y.chartLift l) (Y.chartF c) =
      ∑ m, (l * (1 : Matrix (Fin n ⊕ Fin 0) (Fin n ⊕ Fin 0) E.Q) c (fibVar m)) • X m := by
  classical
  have hu : IsUnit Y.linF.det := isUnit_iff_ne_zero.2 hdet
  have hs : HasSubst Y.chartG := hasSubst_inverse (Y.two_le_order_chartE hdet)
  have hw := Y.hasSubst_chartW l
  have hl : Y.chartLift l = fun b => subst (Y.chartW l) (Y.chartG b) := rfl
  rw [hl, ← subst_comp_subst_apply hs hw, Y.subst_chartG_chartF hdet, ← coe_substAlgHom hw,
    linearSubst, map_sum]
  simp only [map_smul, substAlgHom_X, chartW, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← Finset.sum_smul, ← Matrix.mul_nonsing_inv _ hu, Matrix.mul_apply, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun b _ => by ring

theorem subst_chartLift_base (hdet : Y.linF.det ≠ 0) (l : E.Q) (i : Fin j) :
    subst (Y.chartLift l) (Y.base i) = 0 := by
  rw [← Y.chartF_baseVar i, Y.subst_chartLift_chartF hdet]
  simp [baseVar_ne_fibVar]

theorem subst_chartLift_fibVar (hdet : Y.linF.det ≠ 0) (l : E.Q) (m : Fin (n - j)) :
    subst (Y.chartLift l) (Y.chartF (fibVar m)) = C l * X m := by
  rw [Y.subst_chartLift_chartF hdet]
  simp [Matrix.one_apply, fibVar_injective.eq_iff, smul_eq_C_mul]

/-- The term of exponent `u` on the polydisc of constant radius `ρ`. -/
theorem gaussTerm_const {τ : Type} (ρ : ℝ) (f : MvPowerSeries τ E.Q) (u : τ →₀ ℕ) :
    gaussTerm (seminormOfValuation E.val (RingHom.id E.Q)) (fun _ => ρ) f u =
      E.val (coeff u f) * ρ ^ u.degree := by
  have h := gaussTerm_mul_radius (seminormOfValuation E.val (RingHom.id E.Q)) ρ 1 f u
  simp only [Pi.one_apply, mul_one] at h
  rw [h, gaussTerm_one, mul_comm]

/-- On the polydisc of radius `ρ ≤ 1` the terms of `e` are at most `K ρ^2`. -/
theorem gaussTerm_chartE_le (hdet : Y.linF.det ≠ 0) {B : ℝ≥0}
    (hB : ∀ c u, E.val (coeff u (Y.chartF c)) ≤ B) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (b : Fin n ⊕ Fin 0) (u : (Fin n ⊕ Fin 0) →₀ ℕ) :
    gaussTerm (seminormOfValuation E.val (RingHom.id E.Q)) (fun _ => ρ) (Y.chartE b) u ≤
      ((Y.invSum * B : ℝ≥0) : ℝ) * ρ ^ 2 := by
  classical
  rw [gaussTerm_const]
  by_cases hu : u.degree < 2
  · rw [coeff_eq_zero_of_le_order (by exact_mod_cast Y.two_le_order_chartE hdet b) hu]
    simp only [map_zero, NNReal.coe_zero, zero_mul]
    positivity
  · have hne : u ≠ Finsupp.single b 1 := fun he => hu (by simp [he])
    have hc : coeff u (Y.chartE b) = ∑ c, Y.linF⁻¹ b c * coeff u (Y.chartF c) := by
      simp [chartE, coeff_X, hne]
    have hv : E.val (coeff u (Y.chartE b)) ≤ Y.invSum * B := by
      rw [hc]
      refine E.val.map_sum_le fun c _ => ?_
      rw [map_mul]
      exact mul_le_mul' (Y.valuation_linF_inv_le b c) (hB c u)
    have hp : ρ ^ u.degree ≤ ρ ^ 2 := pow_le_pow_of_le_one hρ0 hρ1 (by omega)
    exact mul_le_mul (by exact_mod_cast hv) hp (pow_nonneg hρ0 _) (NNReal.coe_nonneg _)

variable [CharP K p] {v : Valuation K ℝ≥0} {s : ℕ} {κ : QuotientKind}
  {β : Fin j → MvPowerSeries (Fin j) P}

/-- **The chart of the full hull** (part (b) of step F26-3). For `a ∈ K` with `0 < |a| < 1` there
are `N` and series `lift` without constant terms, bounded by `|a|` on the polydisc of radius `2`
(hence restricted, with coefficients at most `|a|`), with `base(lift) = 0` and
`taylor(η'(t_(j + m)))(lift) = η'(t_(j + m)) + η'(a^N) Y_m`. -/
theorem exists_lift (hS : IsLevelModel k p v w η t s j hj κ S W β) (a : K) (ha0 : 0 < v a)
    (ha1 : v a < 1) :
    ∃ (N : ℕ) (lift : Fin n ⊕ Fin 0 → MvPowerSeries (Fin (n - j)) E.Q),
      (∀ i, IsUnitRestricted E.val (lift i)) ∧ (∀ i u, E.val (coeff u (lift i)) ≤ v a) ∧
      (∀ i, IsGaussBounded (seminormOfValuation E.val (RingHom.id E.Q)) (fun _ => 2) (lift i) ∧
        gaussNorm (seminormOfValuation E.val (RingHom.id E.Q)) (fun _ => 2) (lift i) ≤ v a) ∧
      (∀ i, constantCoeff (lift i) = 0) ∧ (∀ i, subst lift (Y.base i) = 0) ∧
      ∀ m : Fin (n - j), subst lift (Y.taylor ⟨L.η' (t ⟨j + m, by have := m.2; omega⟩),
        L.map_mem_KK _⟩) = C (L.η' (t ⟨j + m, by have := m.2; omega⟩)) + C (L.η' (a ^ N)) * X m := by
  classical
  have hdet := Y.det_linF_ne_zero_of_isLevelModel hS
  have he := Y.two_le_order_chartE hdet
  obtain ⟨B, hB⟩ := Y.exists_valuation_coeff_chartF_le
  have hv := isNonarchimedean_seminormOfValuation E.val
  have hK : 0 ≤ ((Y.invSum * B : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
  -- the radius `r` of the polydisc for the inverse function theorem
  obtain ⟨r, hr, hra, hKr⟩ : ∃ r : ℝ, 0 < r ∧ r ≤ v a ∧ ((Y.invSum * B : ℝ≥0) : ℝ) * r ≤ 1 := by
    refine ⟨min (v a : ℝ) (1 / (((Y.invSum * B : ℝ≥0) : ℝ) + 1)),
      lt_min (by exact_mod_cast ha0) (by positivity), min_le_left _ _, ?_⟩
    have h1 := min_le_right (v a : ℝ) (1 / (((Y.invSum * B : ℝ≥0) : ℝ) + 1))
    have h2 : ((Y.invSum * B : ℝ≥0) : ℝ) * (1 / (((Y.invSum * B : ℝ≥0) : ℝ) + 1)) ≤ 1 := by
      rw [mul_one_div, div_le_one (by positivity)]
      linarith
    exact (mul_le_mul_of_nonneg_left h1 hK).trans h2
  have hr1 : r ≤ 1 := hra.trans (by exact_mod_cast ha1.le)
  have hEb : ∀ b, IsGaussBounded (seminormOfValuation E.val (RingHom.id E.Q)) (fun _ => r)
      (Y.chartE b) := fun b => ⟨_, Y.gaussTerm_chartE_le hdet hB hr.le hr1 b⟩
  have hEle : ∀ b, gaussNorm (seminormOfValuation E.val (RingHom.id E.Q)) (fun _ => r)
      (Y.chartE b) ≤ r := fun b =>
    gaussNorm_le_of_forall_le hr.le fun u =>
      (Y.gaussTerm_chartE_le hdet hB hr.le hr1 b u).trans (by nlinarith)
  have hG := gaussNorm_inverse_le hv (fun _ => hr) he hEb hEle
  -- the power `l = η'(a^N)`
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one
    (show 0 < r / 2 / ((Y.invSum : ℝ) + 1) by positivity)
    (show (v a : ℝ) < 1 by exact_mod_cast ha1)
  set l := L.η' (a ^ N) with hl_def
  have hl : (E.val l : ℝ) = (v a : ℝ) ^ N := by
    rw [hl_def, L.valuation_η', hS.valuation_η, map_pow, NNReal.coe_pow]
  have hl2 : 2 * ((E.val l : ℝ) * Y.invSum) ≤ r := by
    rw [hl]
    rw [lt_div_iff₀ (by positivity)] at hN
    nlinarith [pow_nonneg (NNReal.coe_nonneg (v a)) N, NNReal.coe_nonneg Y.invSum]
  -- the linear series `w` on the polydisc of radius `2`
  have hWc : ∀ b u, E.val (coeff u (Y.chartW l b)) ≤ E.val l * Y.invSum := fun b u => by
    rw [chartW, map_sum]
    refine E.val.map_sum_le fun m _ => ?_
    rw [map_smul, smul_eq_mul, coeff_X]
    split_ifs
    · rw [mul_one, map_mul]
      exact mul_le_mul' le_rfl (Y.valuation_linF_inv_le _ _)
    · rw [mul_zero, map_zero]
      exact zero_le
  have hWt : ∀ b u, gaussTerm (seminormOfValuation E.val (RingHom.id E.Q)) (fun _ => 2)
      (Y.chartW l b) u ≤ r := fun b u => by
    rw [gaussTerm_const]
    by_cases hu : ∃ m, u = Finsupp.single m 1
    · obtain ⟨m, rfl⟩ := hu
      simp only [Finsupp.degree_single, pow_one]
      have := (NNReal.coe_le_coe.2 (hWc b (Finsupp.single m 1))).trans_eq (NNReal.coe_mul _ _)
      linarith
    · have h0 : coeff u (Y.chartW l b) = 0 := by
        simp only [not_exists] at hu
        simp [chartW, coeff_X, hu]
      rw [h0]
      simp only [map_zero, NNReal.coe_zero, zero_mul]
      exact hr.le
  have hWb : ∀ b, IsGaussBounded (seminormOfValuation E.val (RingHom.id E.Q)) (fun _ => 2)
      (Y.chartW l b) := fun b => ⟨r, hWt b⟩
  have hWle : ∀ b, gaussNorm (seminormOfValuation E.val (RingHom.id E.Q)) (fun _ => 2)
      (Y.chartW l b) ≤ r := fun b => gaussNorm_le_of_forall_le hr.le (hWt b)
  -- the chart on the polydisc of radius `2`
  have hLb : ∀ b, IsGaussBounded (seminormOfValuation E.val (RingHom.id E.Q)) (fun _ => 2)
      (Y.chartLift l b) := fun b =>
    IsGaussBounded.subst (r := fun _ => r) hv (fun _ => two_pos) (Y.hasSubst_chartW l) hWb hWle
      (hG b).1
  have hLle : ∀ b, gaussNorm (seminormOfValuation E.val (RingHom.id E.Q)) (fun _ => 2)
      (Y.chartLift l b) ≤ v a := fun b =>
    ((gaussNorm_subst_le (r := fun _ => r) hv (fun _ => two_pos) (Y.hasSubst_chartW l) hWb hWle
      (hG b).1).trans
      (hG b).2).trans hra
  have hL0 := Y.constantCoeff_chartLift hdet l
  have hLs : HasSubst (Y.chartLift l) := hasSubst_of_constantCoeff_zero hL0
  refine ⟨N, Y.chartLift l, fun b => ?_, fun b u => ?_, fun b => ⟨hLb b, hLle b⟩, hL0,
    Y.subst_chartLift_base hdet l, fun m => ?_⟩
  · have h := (hLb b).isGaussRestricted_mul_radius (s := 1 / 2) (by norm_num) (by norm_num)
    have h2 : (fun _ : Fin (n - j) => (1 / 2 : ℝ) * 2) = 1 := by
      funext
      norm_num
    rw [h2] at h
    exact h
  · have h := ((hLb b).gaussTerm_le u).trans (hLle b)
    rw [gaussTerm_const] at h
    have h1 : (1 : ℝ) ≤ 2 ^ u.degree := one_le_pow₀ (by norm_num)
    have h3 : (E.val (coeff u (Y.chartLift l b)) : ℝ) ≤ v a := by
      nlinarith [NNReal.coe_nonneg (E.val (coeff u (Y.chartLift l b)))]
    exact_mod_cast h3
  · rw [Y.taylor_t_fibVar, subst_add hLs, subst_C, Y.subst_chartLift_fibVar hdet]

end TaylorData

end LevelTower

end Model

end Singularity
