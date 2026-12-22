/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Level.BaseJacobian
import Singularity.Flows.Proof.Polydisc.RescaleUnique

/-!
# The gap series of the base members at a level

This file is step 4 of the residue points of item F41 of the plan for Statement F (issue #1434).
Let `Y` be level data at level `j` over a state frame, with base members `v_m = η(t_m)`, `m < j`,
in the base field `K'`. The gap series of `v_m` is its Taylor series minus its constant term,
`G_m = tay'(v_m) - v_m`, read with coefficients in `K'` through the Taylor map of the `p`-basis `u`.
For `π ∈ K'` with `|π| < 1` we rescale it to `G_m(π X)`.

The Jacobian determinant of the rescaled family has absolute value `|π|^j |d|` at every point of
the closed unit polydisc, where `d ≠ 0` is the constant term of the Jacobian of the factorisation
`β` of the base map. Indeed `G_m` and `β_m = tay'(v_m)` differ by a constant, so they have the
same partial derivatives. Rescaling multiplies each partial derivative by `π` and moves the point
`x` to `π x`, which lies in the open unit polydisc. There the Jacobian of `β`, which has constant
absolute value `|d|`, keeps the absolute value `|d|`. The coefficients of `G_m(π X)` at `u` are at
most `|π|^|u| |v_m|`, so they tend to `0`.

## Main definitions

* `Singularity.Model.LevelData.gapSeries`: the gap series `G_m` with coefficients in `K'`.
* `Singularity.Model.LevelData.scaledGap`: the rescaled gap series `G_m(π X)`.

## Main results

* `Singularity.Model.LevelData.map_gapSeries`: over `P` the gap series is `β_m - v_m`.
* `Singularity.Model.LevelData.valuation_coeff_map_scaledGap_le`: the coefficient bound
  `|π|^|u| |v_m|`.
* `Singularity.Model.LevelData.valuation_det_valueAt_pderiv_scaledGap`: the Jacobian determinant of
  the rescaled family has absolute value `|π|^j |d|` on the closed unit polydisc.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal

universe u

namespace Singularity.Model

open Polydisc Hull PowerSeriesModel

variable {k K P : Type u} [Field k] [Field K] [Field P] [Algebra k K] [Algebra k P] {p : ℕ}
  [ExpChar P p] {w : Valuation P ℝ≥0} {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ}
  {hj : j ≤ n} {κ : QuotientKind}

namespace LevelData

variable (Y : LevelData p w η t j hj κ)

/-- The coefficients of `β_m - v_m` are at most `|v_m|`. -/
theorem valuation_coeff_β_sub_le (m : Fin j) (u : Fin j →₀ ℕ) :
    w (coeff u (Y.β m - C (η (t (Fin.castLE hj m))))) ≤ w (η (t (Fin.castLE hj m))) := by
  rw [map_sub]
  refine (w.map_sub _ _).trans (max_le ?_ ?_)
  · rw [Y.β_eq m (Y.map_t_mem_K' m)]
    exact Y.valuation_coeff_tay'_le _ u
  · rw [coeff_C]
    split_ifs
    · exact le_rfl
    · rw [map_zero]
      exact zero_le

variable [hp : Fact p.Prime] [CharP P p] [CharP Y.T.K' p]

/-- The gap series `G_m = tay'(v_m) - v_m` of the base member `v_m = η(t_m)`, with coefficients in
`K'`: the Taylor series of `v_m` for the `p`-basis `u` minus its constant term. -/
noncomputable def gapSeries (m : Fin j) : MvPowerSeries (Fin j) Y.T.K' :=
  Y.T.isOrthonormalPBasis_u.1.1.isRingPBasis.taylor (Y.baseK' m) - C (Y.baseK' m)

omit [CharP P p] in
/-- The gap series has constant term `0`. -/
theorem constantCoeff_gapSeries (m : Fin j) : constantCoeff (Y.gapSeries m) = 0 := by
  rw [gapSeries, map_sub, IsRingPBasis.taylor_constantCoeff, constantCoeff_C, sub_self]

/-- Over `P` the gap series is `β_m - v_m`. -/
theorem map_gapSeries (m : Fin j) :
    map Y.T.K'.subtype (Y.gapSeries m) = Y.β m - C (η (t (Fin.castLE hj m))) := by
  rw [gapSeries, map_sub, map_C, Y.β_eq m (Y.map_t_mem_K' m), Y.tay'_eq_taylorMap_u]
  rfl

/-- The rescaled gap series `G_m(π X)`. -/
noncomputable def scaledGap (π : Y.T.K') (m : Fin j) : MvPowerSeries (Fin j) Y.T.K' :=
  rescale (fun _ => π) (Y.gapSeries m)

/-- Over `P` the rescaled gap series is `(β_m - v_m)(π X)`. -/
theorem map_scaledGap (π : Y.T.K') (m : Fin j) :
    map Y.T.K'.subtype (Y.scaledGap π m) =
      rescale (fun _ => (π : P)) (Y.β m - C (η (t (Fin.castLE hj m)))) := by
  rw [← Y.map_gapSeries]
  ext u
  rw [coeff_map, scaledGap, coeff_rescale, coeff_rescale, coeff_map, prod_const_pow,
    prod_const_pow, map_mul, map_pow]
  rfl

/-- **Coefficients of the rescaled gap series.** The coefficient of `G_m(π X)` at `u` has
absolute value at most `|π|^|u| |v_m|`. -/
theorem valuation_coeff_map_scaledGap_le (π : Y.T.K') (m : Fin j) (u : Fin j →₀ ℕ) :
    w (coeff u (map Y.T.K'.subtype (Y.scaledGap π m))) ≤
      w (π : P) ^ u.degree * w (η (t (Fin.castLE hj m))) := by
  rw [Y.map_scaledGap, coeff_rescale, prod_const_pow, map_mul, map_pow]
  exact mul_le_mul_of_nonneg_left (Y.valuation_coeff_β_sub_le m u) zero_le

/-- Over a state frame the constant term of the Jacobian of `β` is nonzero. -/
theorem valuation_constantCoeff_jacobian_β_pos [CharP K p] [CharP Y.P₀ p] [PerfectRing Y.P₀ p]
    {v : Valuation K ℝ≥0} {s : ℕ} (hS : StateFrame k p v t s) :
    0 < w (constantCoeff (jacobian Y.β)) :=
  pos_iff_ne_zero.2 ((Valuation.ne_zero_iff w).2 (Y.hasConstantNorm_jacobian_β hS).1)

/-- **The Jacobian of the rescaled gap series.** Over a state frame, for `π ∈ K'` with
`|π| < 1`, the determinant of the matrix of the values at `x` of the partial derivatives of
`G_m(π X)` has absolute value `|π|^j |d|` at every point `x` of the closed unit polydisc, where `d`
is the constant term of the Jacobian of `β`. -/
theorem valuation_det_valueAt_pderiv_scaledGap [CharP K p] [CharP Y.P₀ p] [PerfectRing Y.P₀ p]
    {v : Valuation K ℝ≥0} {s : ℕ} (hS : StateFrame k p v t s) {π : Y.T.K'}
    (hπ : w (π : P) < 1) {x : Fin j → P} (hx : ∀ i, w (x i) ≤ 1) :
    w (Matrix.of fun a b => valueAt w x (pderiv b (map Y.T.K'.subtype (Y.scaledGap π a)))).det =
      w (π : P) ^ j * w (constantCoeff (jacobian Y.β)) := by
  have hsc : IsSphericallyComplete w := Y.T.isLarge.isSphericallyComplete
  have hz : InOpenUnitPolydisc w ((π : P) • x) := fun i => by
    rw [Pi.smul_apply, smul_eq_mul, map_mul]
    exact (mul_le_of_le_one_right zero_le (hx i)).trans_lt hπ
  set B : ℝ≥0 := Finset.univ.sup fun m : Fin j => w (η (t (Fin.castLE hj m)))
  have hB : ∀ m u, w (coeff u (Y.β m)) ≤ B := fun m u => by
    rw [Y.β_eq m (Y.map_t_mem_K' m)]
    exact (Y.valuation_coeff_tay'_le _ u).trans
      (Finset.le_sup (f := fun m : Fin j => w (η (t (Fin.castLE hj m)))) (Finset.mem_univ m))
  have hent : ∀ a b, valueAt w x (pderiv b (map Y.T.K'.subtype (Y.scaledGap π a))) =
      (π : P) * valueAt w ((π : P) • x) (pderiv b (Y.β a)) := fun a b => by
    have hv := hasValueAt_valueAt hsc (valuation_coeff_pderiv_le (hB a) b) hz
    rw [Y.map_scaledGap, pderiv_rescale, map_sub, pderiv_C, sub_zero]
    exact ((hasValueAt_rescale_iff.2 hv).C_mul (π : P)).valueAt_eq
  have hM : (Matrix.of fun a b => valueAt w x (pderiv b (map Y.T.K'.subtype (Y.scaledGap π a)))) =
      (π : P) • Matrix.of fun a b => valueAt w ((π : P) • x) (pderiv b (Y.β a)) := by
    ext a b
    rw [Matrix.of_apply, hent, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  rw [hM, Matrix.det_smul, Fintype.card_fin, map_mul, map_pow,
    valuation_valueAt_jacobian hsc hB (Y.hasConstantNorm_jacobian_β hS) hz]

end LevelData

end Singularity.Model
