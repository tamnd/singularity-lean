/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Level.Isometric.Automorphism
import Singularity.Flows.Proof.Level.Isometric.Projection

/-!
# The Jacobian of the full hull chart

This file is part (a) of step F26-3 of item F26 of the plan for Statement F (issue #1434), towards
the step `Singularity.Model.ExistsCountableFullHull` (paragraph *The inputs at one level.* of the
subsection "The descent on levels" of Section 19.3). The full hull is built from a chart in the
tangent variables, which solves the equations `base_i = 0` of the quotient coordinates and turns
the Taylor series of the remaining members `t_(j + m)` of the state frame into `η'(t_(j + m))`
plus a multiple of a new variable. The chart comes from the formal inverse function theorem, and
this file proves that the linear part needed there is invertible.

## Main results

* `Singularity.Model.LevelTower.TaylorData.det_coeff_taylor_η't_ne_zero`: the linear parts of the
  Taylor series of `η'(t_m)` form an invertible matrix.
* `Singularity.Model.LevelTower.TaylorData.chartF`: the chart map, the series `base_i` for the
  first `j` tangent variables and `δ_m = taylor(η'(t_m)) - η'(t_m)` for the others.
* `Singularity.Model.LevelTower.TaylorData.det_linF_ne_zero`: the linear part of the chart map is
  invertible.
* `Singularity.Model.LevelTower.TaylorData.linearIndependent_linBase`: the linear parts of the
  base series `base_i` are linearly independent, so they have rank `j`.
* `Singularity.Model.LevelTower.TaylorData.det_linF_ne_zero_of_isLevelModel` and
  `Singularity.Model.LevelTower.TaylorData.det_coeff_taylor_η't_ne_zero_of_isLevelModel`: the
  same for a model at a level.

## Proof

The invertibility of the linear part of `δ` is
`Singularity.Model.LevelTower.TaylorData.det_linδ_ne_zero` (part (a) of step F26-8). Since `δ_m`
and the Taylor series of `η'(t_m)` differ by a constant, their linear parts agree, and the matrix
in the variables `Fin n` is a reindexing of that matrix.

For `m < j` the element `η'(t_m)` lies in the field `K'` of the quotient coordinates, and the
Taylor series of `K'` are the substitution of the base series `base` into the Taylor map `tay'` of
`K'`. Since `base` has no constant terms, the linear part of `δ_m` is a combination of the linear
parts of the `base_i`. So a vector killed by the linear part of the chart map is also killed by
the linear part of `δ`, and is `0`. The rows `base_i` of the chart map are rows of an invertible
matrix, hence linearly independent.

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

/-- The tangent variable of the base member `t_i`, `i < j`. -/
def baseVar (h : j ≤ n) (i : Fin j) : Fin n ⊕ Fin 0 :=
  Sum.inl (Fin.castLE h i)

theorem baseVar_injective (h : j ≤ n) : Function.Injective (baseVar h) := fun _ _ he =>
  Fin.castLE_injective h (Sum.inl_injective he)

/-- The chart map: the base series `base_i` for the first `j` tangent variables, and
`δ_m = taylor(η'(t_m)) - η'(t_m)` for the others. -/
def chartF (a : Fin n ⊕ Fin 0) : MvPowerSeries (Fin n ⊕ Fin 0) E.Q :=
  if h : ((Equiv.sumEmpty (Fin n) (Fin 0) a : Fin n) : ℕ) < j then Y.base ⟨_, h⟩ else Y.δ a

theorem chartF_baseVar (i : Fin j) : Y.chartF (baseVar hj i) = Y.base i := by
  have h : ((Equiv.sumEmpty (Fin n) (Fin 0) (baseVar hj i) : Fin n) : ℕ) < j := by
    simp [baseVar]
  rw [chartF, dite_eq_left h]
  exact congrArg Y.base (Fin.ext (by simp [baseVar]))

theorem chartF_of_le (a : Fin n ⊕ Fin 0)
    (h : j ≤ ((Equiv.sumEmpty (Fin n) (Fin 0) a : Fin n) : ℕ)) : Y.chartF a = Y.δ a := by
  have h' : ¬((Equiv.sumEmpty (Fin n) (Fin 0) a : Fin n) : ℕ) < j := by omega
  rw [chartF, dite_eq_right h']

theorem constantCoeff_chartF (a : Fin n ⊕ Fin 0) : constantCoeff (Y.chartF a) = 0 := by
  rw [chartF]
  split_ifs
  · exact Y.constantCoeff_base _
  · exact Y.constantCoeff_δ a

/-- The linear part of the chart map. -/
def linF : Matrix (Fin n ⊕ Fin 0) (Fin n ⊕ Fin 0) E.Q :=
  Matrix.of fun a b => coeff (Finsupp.single b 1) (Y.chartF a)

/-- The linear parts of the base series `base_i`. -/
def linBase : Matrix (Fin j) (Fin n ⊕ Fin 0) E.Q :=
  Matrix.of fun i b => coeff (Finsupp.single b 1) (Y.base i)

theorem linF_baseVar (i : Fin j) : Y.linF (baseVar hj i) = Y.linBase i := by
  ext b
  simp [linF, linBase, chartF_baseVar]

/-- For `m < j` the linear part of `δ_m` is a combination of the linear parts of the base series,
with the linear coefficients of `tay'(η'(t_m))`. -/
theorem coeff_δ_eq_sum (m : Fin n) (hm : (m : ℕ) < j) (b : Fin n ⊕ Fin 0) :
    coeff (Finsupp.single b 1) (Y.δ ((Equiv.sumEmpty (Fin n) (Fin 0)).symm m)) =
      ∑ i, coeff (Finsupp.single i 1) (Y.tay' ⟨L.η' (t m), L.η'_t_mem_K' ⟨m, hm⟩⟩) *
        coeff (Finsupp.single b 1) (Y.base i) := by
  have h : Y.taylorK (t m) = subst Y.base (Y.tay' ⟨L.η' (t m), L.η'_t_mem_K' ⟨m, hm⟩⟩) :=
    Y.taylor_eq_subst_base ⟨L.η' (t m), L.η'_t_mem_K' ⟨m, hm⟩⟩
  rw [δ, Equiv.apply_symm_apply, h, map_sub, coeff_C,
    ite_eq_right (Finsupp.single_ne_zero.2 one_ne_zero), sub_zero,
    Polydisc.coeff_single_subst Y.constantCoeff_base]

variable [hp : Fact p.Prime] [CharP K p] {v : Valuation K ℝ≥0} {s : ℕ}

/-- **The Jacobian of the Taylor series of the state frame.** The linear parts of the Taylor
series of `η'(t_m)` form an invertible matrix. -/
theorem det_coeff_taylor_η't_ne_zero [CharP P p] [PerfectRing P p] (hS : StateFrame k p v t s) :
    (Matrix.of fun m l : Fin n =>
      coeff (Finsupp.single (Sum.inl l) 1) (Y.taylor ⟨L.η' (t m), L.map_mem_KK _⟩)).det ≠ 0 := by
  have h := Y.det_linδ_ne_zero hS
  rw [← Matrix.det_reindex_self (Equiv.sumEmpty (Fin n) (Fin 0))] at h
  convert h using 2
  ext m l
  simp [Matrix.reindex_apply, linδ, δ, taylorK_apply, coeff_C]

/-- **The linear part of the chart map is invertible.** -/
theorem det_linF_ne_zero [CharP P p] [PerfectRing P p] (hS : StateFrame k p v t s) :
    Y.linF.det ≠ 0 := by
  classical
  intro hdet
  obtain ⟨d, hd0, hd⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  refine Y.det_linδ_ne_zero hS (Matrix.exists_mulVec_eq_zero_iff.1 ⟨d, hd0, funext fun a => ?_⟩)
  have hF : ∀ a, ∑ b, coeff (Finsupp.single b 1) (Y.chartF a) * d b = 0 := fun a => by
    simpa [Matrix.mulVec, dotProduct, linF] using congrFun hd a
  simp only [Matrix.mulVec, dotProduct, linδ, Matrix.of_apply, Pi.zero_apply]
  by_cases h : ((Equiv.sumEmpty (Fin n) (Fin 0) a : Fin n) : ℕ) < j
  · rw [← (Equiv.sumEmpty (Fin n) (Fin 0)).symm_apply_apply a]
    simp only [Y.coeff_δ_eq_sum _ h, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    simp only [mul_assoc, ← Finset.mul_sum]
    have hi := hF (baseVar hj i)
    rw [chartF_baseVar] at hi
    rw [hi, mul_zero]
  · simpa [Y.chartF_of_le a (by omega)] using hF a

/-- **The base rows have rank `j`.** The linear parts of the base series are linearly
independent. -/
theorem linearIndependent_linBase [CharP P p] [PerfectRing P p] (hS : StateFrame k p v t s) :
    LinearIndependent E.Q fun i => Y.linBase i := by
  have h := (Matrix.linearIndependent_rows_of_det_ne_zero (Y.det_linF_ne_zero hS)).comp _
    (baseVar_injective hj)
  convert h using 1
  funext i
  exact (Y.linF_baseVar i).symm

end TaylorData

end LevelTower

namespace LevelTower.TaylorData

variable {S : PowerSeriesModel p w η t j} {hj : j ≤ n} {W : Fin j → MvPowerSeries (Fin j) P}
  {E : BigIsometricExtension k w} [ExpChar E.Q p] {L : LevelTower S hj W E} (Y : L.TaylorData)
  [CharP K p] {v : Valuation K ℝ≥0} {s : ℕ} {κ : QuotientKind} {β : Fin j → MvPowerSeries (Fin j) P}

/-- **The Jacobian of the Taylor series of the state frame** (part (a) of step F26-3), for a model
at a level. The exponent `p` is prime, and the large field `P` is algebraically closed of
characteristic `p`, hence perfect. -/
theorem det_coeff_taylor_η't_ne_zero_of_isLevelModel
    (hS : IsLevelModel k p v w η t s j hj κ S W β) :
    (Matrix.of fun m l : Fin n =>
      coeff (Finsupp.single (Sum.inl l) 1) (Y.taylor ⟨L.η' (t m), L.map_mem_KK _⟩)).det ≠ 0 := by
  have hp : Fact p.Prime :=
    ⟨(expChar_is_prime_or_one E.Q p).resolve_right (CharP.char_ne_one (R := K) p)⟩
  have : CharP P p := charP_of_injective_ringHom (f := η.toRingHom) η.toRingHom.injective p
  have : ExpChar P p := (expChar_prime_iff (R := P) hp.out).mpr inferInstance
  have := hS.isLarge.isAlgClosed
  have : PerfectRing P p := PerfectField.toPerfectRing p
  exact Y.det_coeff_taylor_η't_ne_zero hS.stateFrame

/-- **The linear part of the chart map is invertible** (part (a) of step F26-3), for a model at a
level. -/
theorem det_linF_ne_zero_of_isLevelModel (hS : IsLevelModel k p v w η t s j hj κ S W β) :
    Y.linF.det ≠ 0 := by
  have hp : Fact p.Prime :=
    ⟨(expChar_is_prime_or_one E.Q p).resolve_right (CharP.char_ne_one (R := K) p)⟩
  have : CharP P p := charP_of_injective_ringHom (f := η.toRingHom) η.toRingHom.injective p
  have : ExpChar P p := (expChar_prime_iff (R := P) hp.out).mpr inferInstance
  have := hS.isLarge.isAlgClosed
  have : PerfectRing P p := PerfectField.toPerfectRing p
  exact Y.det_linF_ne_zero hS.stateFrame

/-- **The base rows have rank `j`** (part (a) of step F26-3), for a model at a level. -/
theorem linearIndependent_linBase_of_isLevelModel
    (hS : IsLevelModel k p v w η t s j hj κ S W β) :
    LinearIndependent E.Q fun i => Y.linBase i := by
  have hp : Fact p.Prime :=
    ⟨(expChar_is_prime_or_one E.Q p).resolve_right (CharP.char_ne_one (R := K) p)⟩
  have : CharP P p := charP_of_injective_ringHom (f := η.toRingHom) η.toRingHom.injective p
  have : ExpChar P p := (expChar_prime_iff (R := P) hp.out).mpr inferInstance
  have := hS.isLarge.isAlgClosed
  have : PerfectRing P p := PerfectField.toPerfectRing p
  exact Y.linearIndependent_linBase hS.stateFrame

end LevelTower.TaylorData

end Model

end Singularity
