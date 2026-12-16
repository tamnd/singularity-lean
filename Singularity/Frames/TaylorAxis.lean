/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Control.LogTaylorSplit
import Singularity.Frames.DirectionData
import Singularity.Statements.CubeFrame

/-!
# The axes of a log Taylor map

This file is part of item PC.9 of Statement P on issue #1432 (Volume 10, Proposition 7.11(a), used in Step 6 of the proof of Theorem 7.12). Let `τ : R → R⟦N⟧` be a map with constant coefficient the identity on a domain `R` with fraction field `K`, such as a log Taylor map. Its axis along a variable `X_l` is the translation `K → K⟦T⟧` with `T`-coefficients `coeff_{n l} τ(f)` on `R`; it extends to `K` since the image of `f ≠ 0` has the unit constant coefficient `f`.

* If the coordinates `ξ_j` of a chart `D` of `K` come from `R`, with `τ(ξ_j) = ξ_j + n_j X_(v_j)` for distinct variables `v_j` and `n_j` the unit of size of `ξ_j`, the axis along `v_i` is the coordinate translation of `D` along `ξ_i`.
* At a point `u` of an integral scheme, if `τ` is the only log Taylor map of a log chart at the centre and `Bs_τ(J, m) ≤ c` fails for an ideal `J` with `|f|_u ≤ c` on `J`, then some axis of `τ` moves `u` at radius `m`. Otherwise every axis is bounded at radius `m`, and so is `τ` (`TaylorSplit.le_of_forall_single`).

## Main results

* `Singularity.TaylorSplit.axis`: the axis along `X_l`, on the fraction field.
* `Singularity.TaylorSplit.isTranslation_axis`: the axis is a coordinate translation.
* `Singularity.TaylorSplit.exists_axis_movesAt`: some axis moves the point.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry MvPowerSeries

universe u

namespace Singularity.TaylorSplit

section Axis

variable {σ : Type*} {R : Type*} [CommRing R] [IsDomain R] {K : Type*} [Field K] [Algebra R K]
  [IsFractionRing R K]

/-- The axis along `X_l` of `τ` on `R`, with values in `K⟦T⟧`. -/
noncomputable def axisAux (τ : R →+* MvPowerSeries σ R) (l : σ) : R →+* PowerSeries K :=
  (PowerSeries.map (algebraMap R K)).comp ((keepVar l).comp τ)

omit [IsDomain R] [IsFractionRing R K] in
theorem coeff_axisAux (τ : R →+* MvPowerSeries σ R) (l : σ) (f : R) (n : ℕ) :
    PowerSeries.coeff n (axisAux (K := K) τ l f) =
      algebraMap R K (coeff (Finsupp.single l n) (τ f)) := by
  rw [axisAux, RingHom.comp_apply, PowerSeries.coeff_map, RingHom.comp_apply, coeff_keepVar]

theorem isUnit_axisAux {τ : R →+* MvPowerSeries σ R} (hτ : ∀ f, constantCoeff (τ f) = f)
    (l : σ) (f : nonZeroDivisors R) : IsUnit (axisAux (K := K) τ l f) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    coeff_axisAux, Finsupp.single_zero, coeff_zero_eq_constantCoeff_apply, hτ]
  exact (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors f.2).isUnit

/-- The axis along `X_l` of `τ`: the translation `K → K⟦T⟧` with `T`-coefficients `coeff_{n l} τ(f)` on `R`. -/
noncomputable def axis (τ : R →+* MvPowerSeries σ R) (hτ : ∀ f, constantCoeff (τ f) = f)
    (l : σ) : K →+* PowerSeries K :=
  IsLocalization.lift (M := nonZeroDivisors R) (isUnit_axisAux hτ l)

variable {τ : R →+* MvPowerSeries σ R} (hτ : ∀ f, constantCoeff (τ f) = f)

theorem axis_algebraMap (l : σ) (f : R) :
    axis τ hτ l (algebraMap R K f) = axisAux τ l f :=
  IsLocalization.lift_eq _ f

theorem coeff_axis_algebraMap (l : σ) (f : R) (n : ℕ) :
    PowerSeries.coeff n (axis τ hτ l (algebraMap R K f)) =
      algebraMap R K (coeff (Finsupp.single l n) (τ f)) := by
  rw [axis_algebraMap, coeff_axisAux]

theorem constantCoeff_axis (l : σ) (q : K) : PowerSeries.constantCoeff (axis τ hτ l q) = q := by
  have : PowerSeries.constantCoeff.comp (axis (K := K) τ hτ l) = RingHom.id K :=
    IsLocalization.ringHom_ext (nonZeroDivisors R) (RingHom.ext fun f => by
      simp only [RingHom.comp_apply, RingHom.id_apply]
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_axis_algebraMap,
        Finsupp.single_zero, coeff_zero_eq_constantCoeff_apply, hτ])
  exact RingHom.congr_fun this q

/-- **The axis is a coordinate translation.** If the coordinates `ξ_j` of a chart `D` of `K` are the images of `c_j ∈ R`, with `τ(c_j) = c_j + n_j X_(v_j)` for distinct variables `v_j` and `n_j` mapping to the unit of size of `ξ_j`, then the axis along `v_i` is the coordinate translation of `D` along `ξ_i`. -/
theorem isTranslation_axis [DecidableEq σ] (D : RingChart K) (v : Fin D.d → σ)
    (hv : Function.Injective v) (c n : Fin D.d → R) (hc : ∀ j, D.coord j = algebraMap R K (c j))
    (hn : ∀ j, D.normalizer j = algebraMap R K (n j))
    (hτc : ∀ j, τ (c j) = C (c j) + C (n j) * X (v j)) (i : Fin D.d) :
    D.IsTranslation i (axis τ hτ (v i)) where
  constantCoeff_eq := constantCoeff_axis hτ (v i)
  map_self := by
    rw [hc, hn, axis_algebraMap, axisAux, RingHom.comp_apply, RingHom.comp_apply, hτc, map_add,
      map_mul, keepVar_C, keepVar_C, keepVar_X, ite_eq_left rfl, map_add, map_mul, PowerSeries.map_C,
      PowerSeries.map_C, PowerSeries.map_X]
  map_other j hj := by
    rw [hc, axis_algebraMap, axisAux, RingHom.comp_apply, RingHom.comp_apply, hτc, map_add,
      map_mul, keepVar_C, keepVar_C, keepVar_X, ite_eq_right (hv.ne hj), mul_zero, add_zero,
      PowerSeries.map_C]

end Axis

section Moves

variable {X : Scheme.{u}} [IsIntegral X]

/-- **Proposition 7.11(a) at a point.** Let `u` be a point of `X` with centre `y`, `τ` the only log Taylor map of a log chart `C` at `y` and lifts `b` of a `p`-basis, and `J` an ideal at `y` with `|f|_u ≤ c` for `f ∈ J`. If `Bs_τ(J, m) ≤ c` fails at `u` for some `m > 0`, then some axis of `τ` moves `u` at radius `m`. -/
theorem exists_axis_movesAt {u : BethPoint X} {y : X} (hu : u.centre = y)
    {P : Ideal (X.presheaf.stalk y)} {C : LogChart (X.presheaf.stalk y) P} {s : ℕ}
    {b : Fin s → X.presheaf.stalk y}
    {τ : X.presheaf.stalk y →+* MvPowerSeries (Fin C.rank ⊕ Fin C.dim ⊕ Fin s) (X.presheaf.stalk y)}
    (hτ : IsLogTaylorMap C b τ) (huniq : ∀ τ', IsLogTaylorMap C b τ' → τ' = τ)
    {J : Ideal (X.presheaf.stalk y)} {m c : ℝ} (hm : 0 < m)
    (hc : ∀ f ∈ J, u.seminorm ((X.presheaf.stalkCongr (.of_eq hu.symm)).hom.hom f) ≤ c)
    (h : ¬ BallSupLE τ J u hu m c) :
    ∃ l, u.MovesAt (axis (K := X.functionField) τ hτ.constantCoeff_eq l) m := by
  subst hu
  simp only [BallSupLE, TopCat.Presheaf.stalkCongr_hom, TopCat.Presheaf.stalkSpecializes_refl,
    CommRingCat.id_apply] at h hc
  by_contra hno
  refine h fun f hf d => (le_of_forall_single hτ huniq (⇑u.seminorm) hm.le (fun l e g he => ?_) d
    f).trans (hc f hf)
  have hl : ¬ u.MovesAt (axis (K := X.functionField) τ hτ.constantCoeff_eq l) m := fun hl =>
    hno ⟨l, hl⟩
  simp only [BethPoint.MovesAt, not_exists, not_and, not_not] at hl
  have hn := hl g e he
  unfold BethPoint.NormLE at hn
  obtain ⟨a, b', hb, hab, hle⟩ := hn
  rw [coeff_axis_algebraMap, ← map_mul] at hab
  rw [← IsFractionRing.injective _ X.functionField hab, map_mul] at hle
  rw [← le_div_iff₀ (pow_pos hm e)]
  exact le_of_mul_le_mul_right hle hb

end Moves

end Singularity.TaylorSplit
