/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Taylor
import Singularity.Flows.Proof.Level.Evaluation
import Singularity.Flows.Proof.Level.IsometricDefs
import Singularity.Flows.Proof.Level.Isometric.SupField
import Singularity.Flows.Proof.Polydisc.AlgHomExt

/-!
# The hull series of a chart

This file is the first part of step F26-3d of item F26 of the plan for Statement F (issue #1434),
in the route of the full hull (Step 3 of that route). The chart of step F26-3b is recorded as the
structure `Singularity.Model.LevelTower.TaylorData.HullChart`: series `lift` in the `n - j` hull
variables, without constant terms, with coefficients at most `ρ < 1` and Gauss norm at most `ρ` at
radius `2`, which kill the base series and send the Taylor series of `t_(j+m)` to
`η'(t_(j+m)) + λ X_m` for `λ = η'(a^N) ≠ 0`.

The hull series are `ex(h) = taylor(η'(h))(lift)`. This file proves the properties of these series
that the hull asks for, except homogeneity.

## Main results

* `Singularity.Model.LevelTower.TaylorData.HullChart.expand`: the map `h ↦ taylor(η'(h))(lift)`, as
  a `k`-algebra map of `K`.
* `Singularity.Model.LevelTower.TaylorData.HullChart.isUnitRestricted_ex` and
  `Singularity.Model.LevelTower.TaylorData.HullChart.valuation_coeff_ex_lt`: the hull series are
  restricted, and their nonconstant coefficients are below `|η'(h)|`.
* `Singularity.Model.LevelTower.TaylorData.HullChart.ex_of_mem`: on the base field the hull series
  are constant.
* `Singularity.Model.LevelTower.TaylorData.HullChart.X_mem_span_sub`: every hull variable is a
  combination of the nonconstant parts `ex(h) - η'(h)`.
* `Singularity.Model.LevelTower.TaylorData.HullChart.unitNorm_invariant`: an isometry fixing
  `η'(K)` preserves the sup norms of the combinations of the hull series.

## Proof

The coefficient bounds come from the Gauss norm of `lift` at radius `2`: the substitution gives
`|coeff_u ex(h)| 2^|u| ≤ |η'(h)|`. On the base field the Taylor series is a substitution of the base
series, which `lift` kills. The variable `X_m` is `λ⁻¹ (ex(t_(j+m)) - η'(t_(j+m)))`. An isometry `g`
fixing `η'(K)` fixes `η'(t_i)` and `λ`, so `g` applied to the coefficients of `ex` agrees with `ex`
on the separating transcendence basis `t` and on constant terms, hence everywhere by
`Singularity.Polydisc.algHom_ext_of_isSeparable`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal

noncomputable section

universe u

namespace Singularity

namespace Model

open Polydisc Hull PowerSeriesModel

variable {k K P : Type u} [Field k] [Field K] [Field P] [Algebra k K] [Algebra k P] {p : ℕ}
  {v : Valuation K ℝ≥0} {w : Valuation P ℝ≥0} {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K}
  {s j : ℕ} {hj : j ≤ n} {κ : QuotientKind} {S : PowerSeriesModel p w η t j}
  {W β : Fin j → MvPowerSeries (Fin j) P}

namespace LevelTower

variable {E : BigIsometricExtension k w} [ExpChar E.Q p] {L : LevelTower S hj W E}

namespace TaylorData

variable (Y : L.TaylorData)

/-- The data of the chart of step F26-3b. -/
structure HullChart (Y : L.TaylorData) where
  a : K
  N : ℕ
  lift : Fin n ⊕ Fin 0 → MvPowerSeries (Fin (n - j)) E.Q
  ρ : ℝ≥0
  ρ_lt_one : ρ < 1
  a_ne_zero : a ≠ 0
  isUnitRestricted_lift : ∀ i, IsUnitRestricted E.val (lift i)
  valuation_coeff_lift_le : ∀ i u, E.val (coeff u (lift i)) ≤ ρ
  isGaussBounded_lift : ∀ i,
    IsGaussBounded (seminormOfValuation E.val (RingHom.id E.Q)) (fun _ => 2) (lift i) ∧
      gaussNorm (seminormOfValuation E.val (RingHom.id E.Q)) (fun _ => 2) (lift i) ≤ ρ
  constantCoeff_lift : ∀ i, constantCoeff (lift i) = 0
  subst_lift_base : ∀ i, subst lift (Y.base i) = 0
  subst_lift_fib : ∀ m : Fin (n - j),
    subst lift (Y.taylor ⟨L.η' (t ⟨j + m, by have := m.2; omega⟩), L.map_mem_KK _⟩) =
      C (L.η' (t ⟨j + m, by have := m.2; omega⟩)) + C (L.η' (a ^ N)) * X m

namespace HullChart

variable {Y} (D : Y.HullChart)

theorem hasSubst_lift : HasSubst D.lift :=
  hasSubst_of_constantCoeff_zero D.constantCoeff_lift

/-- The hull series of the chart, `h ↦ taylor(η'(h))(lift)`, as a `k`-algebra map of `K`. -/
def expand : K →ₐ[k] MvPowerSeries (Fin (n - j)) E.Q :=
  ((substAlgHom D.hasSubst_lift).restrictScalars k).comp
    (((substAlgHom (R := E.Q) (hasSubst_of_constantCoeff_zero (σ := Fin n)
      fun m => constantCoeff_X (R := E.Q) (Sum.inl m : Fin n ⊕ Fin 0))).restrictScalars k).comp Y.Φ)

theorem expand_apply (h : K) :
    D.expand h = subst D.lift (Y.taylor ⟨L.η' h, L.map_mem_KK h⟩) := by
  simp [expand, Y.taylor_map]

/-- The hull series on the top field. -/
def ex : (⊤ : IntermediateField k K) →ₐ[k] MvPowerSeries (Fin (n - j)) E.Q :=
  D.expand.comp (⊤ : IntermediateField k K).val

theorem ex_apply (h : (⊤ : IntermediateField k K)) :
    D.ex h = subst D.lift (Y.taylor ⟨L.η' h, L.map_mem_KK h⟩) :=
  D.expand_apply h

theorem constantCoeff_expand (h : K) : constantCoeff (D.expand h) = L.η' h := by
  rw [expand_apply, constantCoeff_subst_of_constantCoeff_zero D.hasSubst_lift D.constantCoeff_lift,
    Y.constantCoeff_taylor]

theorem constantCoeff_ex (h : (⊤ : IntermediateField k K)) :
    constantCoeff (D.ex h) = L.η' h :=
  D.constantCoeff_expand h

/-- The terms at radius `2` of a hull series are at most `|η'(h)|`. -/
theorem gaussTerm_expand_le (h : K) (u : Fin (n - j) →₀ ℕ) :
    gaussTerm (seminormOfValuation E.val (RingHom.id E.Q)) (fun _ => 2) (D.expand h) u ≤
      E.val (L.η' h) := by
  have hb : ∀ x : L.KK, ∀ t, (E.val (coeff t (Y.taylor x)) : ℝ) ≤ E.val (x : E.Q) := fun x t => by
    exact_mod_cast Y.valuation_coeff_taylor_le x t
  rw [expand_apply]
  refine (gaussTerm_subst_le (isNonarchimedean_seminormOfValuation E.val) (fun _ => two_pos)
    D.hasSubst_lift (fun i => (D.isGaussBounded_lift i).1) (r := 1)
    (fun i => ((D.isGaussBounded_lift i).2.trans (by exact_mod_cast D.ρ_lt_one.le)))
    (isUnitBounded_of_forall (hb _)) u).trans ?_
  exact unitNorm_le_of_forall (NNReal.coe_nonneg _) (hb _)

/-- The coefficient of exponent `u` of a hull series is at most `|η'(h)| / 2^|u|`. -/
theorem valuation_coeff_expand_mul_le (h : K) (u : Fin (n - j) →₀ ℕ) :
    (E.val (coeff u (D.expand h)) : ℝ) * 2 ^ u.degree ≤ E.val (L.η' h) := by
  have h2 : (fun _ : Fin (n - j) => (2 : ℝ)) = fun i => 2 * (1 : Fin (n - j) → ℝ) i := by
    funext; simp
  have := D.gaussTerm_expand_le h u
  rw [h2, gaussTerm_mul_radius, gaussTerm_one] at this
  linarith

theorem valuation_coeff_expand_le (h : K) (u : Fin (n - j) →₀ ℕ) :
    E.val (coeff u (D.expand h)) ≤ E.val (L.η' h) := by
  have := D.valuation_coeff_expand_mul_le h u
  have h1 : (1 : ℝ) ≤ 2 ^ u.degree := one_le_pow₀ one_le_two
  have h0 : (0 : ℝ) ≤ E.val (coeff u (D.expand h)) := NNReal.coe_nonneg _
  exact_mod_cast (by nlinarith : (E.val (coeff u (D.expand h)) : ℝ) ≤ E.val (L.η' h))

theorem isUnitRestricted_expand (h : K) : IsUnitRestricted E.val (D.expand h) := by
  have hb : IsGaussBounded (seminormOfValuation E.val (RingHom.id E.Q)) (fun _ => 2)
      (D.expand h) := ⟨_, D.gaussTerm_expand_le h⟩
  have := hb.isGaussRestricted_mul_radius (s := 1 / 2) (by norm_num) (by norm_num)
  show IsGaussRestricted _ 1 _
  convert this using 2
  norm_num

theorem isUnitRestricted_ex (h : (⊤ : IntermediateField k K)) : IsUnitRestricted E.val (D.ex h) :=
  D.isUnitRestricted_expand h

/-- The nonconstant coefficients of a hull series are below `|η'(h)|`. -/
theorem valuation_coeff_ex_lt (h : (⊤ : IntermediateField k K)) (hh : h ≠ 0)
    (u : Fin (n - j) →₀ ℕ) (hu : u ≠ 0) : E.val (coeff u (D.ex h)) < E.val (L.η' h) := by
  have hne : L.η' h ≠ 0 := (map_ne_zero L.η').2 fun h0 => hh (Subtype.ext h0)
  have hpos : (0 : ℝ) < E.val (L.η' h) := by
    exact_mod_cast (Valuation.pos_iff E.val).2 hne
  have hdeg : u.degree ≠ 0 := fun h0 => hu ((Finsupp.degree_eq_zero_iff u).1 h0)
  have h2 : (2 : ℝ) ≤ 2 ^ u.degree := le_self_pow₀ one_le_two hdeg
  have := D.valuation_coeff_expand_mul_le h u
  have h0 : (0 : ℝ) ≤ E.val (coeff u (D.expand h)) := NNReal.coe_nonneg _
  change E.val (coeff u (D.expand h)) < E.val (L.η' h)
  exact_mod_cast (by nlinarith : (E.val (coeff u (D.expand h)) : ℝ) < E.val (L.η' h))

/-- On the base field the hull series are constant. -/
theorem expand_of_mem (h : K) (hh : h ∈ baseField k t j) : D.expand h = C (L.η' h) := by
  have hx := L.map_mem_K' h hh
  have hbase : HasSubst Y.base := hasSubst_of_constantCoeff_zero fun i => by
    rw [Y.base_eq, map_sub, Y.constantCoeff_taylor, constantCoeff_C, sub_self]
  have h0 : (fun i => subst D.lift (Y.base i)) = 0 := funext D.subst_lift_base
  rw [expand_apply, show (⟨L.η' h, L.map_mem_KK h⟩ : L.KK) = ⟨_, L.K'_le hx⟩ from rfl,
    Y.taylor_eq_subst_base ⟨L.η' h, hx⟩, subst_comp_subst_apply hbase D.hasSubst_lift, h0,
    subst_zero_eq_C_constantCoeff, Y.constantCoeff_tay']
  simp

theorem ex_of_mem (h : (⊤ : IntermediateField k K)) (hh : (h : K) ∈ baseField k t j) :
    D.ex h = C (L.η' h) :=
  D.expand_of_mem h hh

/-- The hull series of `t_(j+m)` is `η'(t_(j+m)) + λ X_m`. -/
theorem expand_fib (m : Fin (n - j)) :
    D.expand (t ⟨j + m, by have := m.2; omega⟩) =
      C (L.η' (t ⟨j + m, by have := m.2; omega⟩)) + C (L.η' (D.a ^ D.N)) * X m := by
  rw [expand_apply]
  exact D.subst_lift_fib m

theorem η'_ne_zero : L.η' (D.a ^ D.N) ≠ 0 :=
  (map_ne_zero L.η').2 (pow_ne_zero _ D.a_ne_zero)

/-- The hull variable `X_m` is `λ⁻¹ (ex(t_(j+m)) - η'(t_(j+m)))`. -/
theorem X_eq (m : Fin (n - j)) :
    (X m : MvPowerSeries (Fin (n - j)) E.Q) = (L.η' (D.a ^ D.N))⁻¹ •
      (D.expand (t ⟨j + m, by have := m.2; omega⟩) -
        C (L.η' (t ⟨j + m, by have := m.2; omega⟩))) := by
  rw [expand_fib, add_sub_cancel_left, smul_eq_C_mul, ← mul_assoc, ← map_mul,
    inv_mul_cancel₀ D.η'_ne_zero, map_one, one_mul]

/-- Every hull variable is a combination of the nonconstant parts `ex(h) - η'(h)`. -/
theorem X_mem_span_sub (m : Fin (n - j)) :
    (X m : MvPowerSeries (Fin (n - j)) E.Q) ∈ Submodule.span E.Q
      (Set.range fun h : (⊤ : IntermediateField k K) => D.ex h - C (L.η' (h : K))) := by
  rw [D.X_eq m]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨_, trivial⟩, rfl⟩)

/-- Every hull variable is a combination of the hull series. -/
theorem X_mem_span (m : Fin (n - j)) :
    (X m : MvPowerSeries (Fin (n - j)) E.Q) ∈ Submodule.span E.Q (Set.range D.ex) := by
  have hC : ∀ x : E.Q, (C x : MvPowerSeries (Fin (n - j)) E.Q) = x • D.ex 1 := fun x => by
    rw [map_one, smul_eq_C_mul, mul_one]
  rw [D.X_eq m, hC]
  exact Submodule.smul_mem _ _ (Submodule.sub_mem _
    (Submodule.subset_span ⟨⟨_, trivial⟩, rfl⟩)
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)))

/-- An automorphism fixing `η'(K)` fixes the coefficients of the hull series. -/
theorem map_map_expand (hS : IsLevelModel k p v w η t s j hj κ S W β)
    (E' : BigIsometricExtension k E.val) (g : E'.Q ≃ₐ[k] E'.Q)
    (hg : ∀ h : K, g (E'.i (L.η' h)) = E'.i (L.η' h)) (h : K) :
    MvPowerSeries.map (g : E'.Q →+* E'.Q) (MvPowerSeries.map (E'.i : E.Q →+* E'.Q) (D.expand h)) =
      MvPowerSeries.map (E'.i : E.Q →+* E'.Q) (D.expand h) := by
  have := hS.stateFrame.isSeparable
  have hext : (mapAlgHom ((g : E'.Q →ₐ[k] E'.Q).comp E'.i)).comp D.expand =
      (mapAlgHom E'.i).comp D.expand := by
    refine algHom_ext_of_isSeparable t _ _ (fun x => ?_) (fun i => ?_)
    · simp [mapAlgHom_apply, constantCoeff_map, constantCoeff_expand, hg]
    · by_cases hi : (i : ℕ) < j
      · have hmem : t i ∈ baseField k t j :=
          IntermediateField.subset_adjoin k _ ⟨i, hi, rfl⟩
        simp [mapAlgHom_apply, D.expand_of_mem _ hmem, hg]
      · obtain ⟨m, hm⟩ : ∃ m : Fin (n - j), i = ⟨j + m, by have := m.2; omega⟩ :=
          ⟨⟨i - j, by omega⟩, Fin.ext (by simp; omega)⟩
        rw [hm]
        simp [mapAlgHom_apply, D.expand_fib, hg]
  ext u
  simpa [mapAlgHom_apply, coeff_map] using congrArg (coeff u) (DFunLike.congr_fun hext h)

/-- **Invariance.** An isometry fixing `η'(K)` preserves the sup norms of the combinations of the
hull series. -/
theorem unitNorm_invariant (hS : IsLevelModel k p v w η t s j hj κ S W β)
    (E' : BigIsometricExtension k E.val) (g : E'.Q ≃ₐ[k] E'.Q)
    (hg : IsIsometryFixing E'.val
      (Set.range fun h : (⊤ : IntermediateField k K) => E'.i (L.η' h)) g)
    (r : ℕ) (c : Fin r → E'.Q) (h : Fin r → (⊤ : IntermediateField k K)) :
    unitNorm E'.val (∑ l, g (c l) • MvPowerSeries.map (E'.i : E.Q →+* E'.Q) (D.ex (h l))) =
      unitNorm E'.val (∑ l, c l • MvPowerSeries.map (E'.i : E.Q →+* E'.Q) (D.ex (h l))) := by
  have hfix : ∀ h : K, g (E'.i (L.η' h)) = E'.i (L.η' h) := fun h =>
    hg.2 _ ⟨⟨h, trivial⟩, rfl⟩
  have hsum : ∑ l, g (c l) • MvPowerSeries.map (E'.i : E.Q →+* E'.Q) (D.ex (h l)) =
      MvPowerSeries.map (g : E'.Q →+* E'.Q)
        (∑ l, c l • MvPowerSeries.map (E'.i : E.Q →+* E'.Q) (D.ex (h l))) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [smul_eq_C_mul, smul_eq_C_mul, map_mul, map_C, ex, AlgHom.comp_apply,
      D.map_map_expand hS E' g hfix]
    rfl
  rw [hsum, unitNorm_map (g : E'.Q →+* E'.Q) hg.1]

end HullChart

end TaylorData

end LevelTower

end Model

end Singularity
