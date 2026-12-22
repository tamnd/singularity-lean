/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Action.GapZeros
import Singularity.Flows.Proof.Action.GoodPointGap
import Singularity.Flows.Proof.Wound.TangentResidue

/-!
# The scaled gap point and the lift of its field

This file is step 6 of the residue points of item F41 of the plan for Statement F (issue #1434).
Let `y` be a good point with point data at `z₀`, `ρ = ρ_z` the value of the Taylor map of the
tangent polydisc at `z = (z₀, ())`, `δ` the gap shift and `π ∈ P₀` with `|δ_i| ≤ |π| < 1`. The
point `a = δ/π` is a zero of `ρ(G_m(π X))`, so its coordinates are separable over `E' = ρ(KK)`.
As `P` is algebraically closed, the inverse of `ρ` extends from `E'` to `L = E'(a)`.

## Main definitions

* `Singularity.Model.LevelData.gapField`: the field `E' = ρ_z(KK)`.
* `Singularity.Model.LevelData.gapRoot`: the point `a = δ/π`.
* `Singularity.Model.LevelData.branchField`: the field `L = E'(a)`.
* `Singularity.Model.LevelData.branchLift`: a ring map `τ : L → P` with `τ ∘ ρ_z = id` on `KK`.

## Main results

* `Singularity.Model.LevelData.isValuedClosed_gapField`: `E'` is closed.
* `Singularity.Model.LevelData.hasValueAt_gapRoot_scaledGap`: `ρ(G_m(π X))` vanishes at `a`.
* `Singularity.Model.LevelData.isSeparable_gapRoot`: the `a_i` are separable over `E'`.
* `Singularity.Model.LevelData.finiteDimensional_branchField`: `L` is finite over `E'`.
* `Singularity.Model.LevelData.branchLift_taylorValueAt`: `τ(ρ_z(x)) = x` for `x ∈ KK`.

## Proof

`KK` is complete and `ρ_z` is an isometry, so `E'` is closed. On `K'` the map `ρ_z` is `ρ_b` and
fixes `π`, so `ρ(G_m(π X))(a) = ρ_b(G_m)(δ) = 0`, and `ρ_z` keeps the coefficient bounds.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal

universe u

namespace Singularity

namespace Model

open Polydisc Hull Arc PowerSeriesModel

/-- A ring map from a field into an algebraically closed field extends along an algebraic
extension. -/
private noncomputable def liftAlong {F S M : Type*} [Field F] [Field S] [Field M] [Algebra F S]
    (_ : IsAlgClosed M) (_ : Algebra.IsAlgebraic F S) (φ : F →+* M) : S →+* M :=
  letI := φ.toAlgebra
  (IsAlgClosed.lift : S →ₐ[F] M).toRingHom

private theorem liftAlong_algebraMap {F S M : Type*} [Field F] [Field S] [Field M] [Algebra F S]
    (hM : IsAlgClosed M) (hA : Algebra.IsAlgebraic F S) (φ : F →+* M) (x : F) :
    liftAlong hM hA φ (algebraMap F S x) = φ x := by
  let _ := φ.toAlgebra
  exact (IsAlgClosed.lift : S →ₐ[F] M).commutes x

variable {k K P : Type u} [Field k] [Field K] [Field P] [Algebra k K] [Algebra k P] {p : ℕ}
  [ExpChar P p] {w : Valuation P ℝ≥0} {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ}
  {hj : j ≤ n} {κ : QuotientKind}

namespace LevelData

variable (Y : LevelData p w η t j hj κ) {y : Y.T.adjoinClosureSubring →+* P}
  {z₀ : Fin n → P} {z : Fin n ⊕ Fin 0 → P}

/-- `E' = ρ_z(KK)`: the image of `KK` under the value `ρ_z` of the Taylor map at `z`. -/
def gapField (hz : InOpenUnitPolydisc w z) : Subfield P :=
  (Y.taylorValueAt hz).fieldRange

/-- **`E'` is closed.** It is the image of the complete field `KK` under the isometry `ρ_z`. -/
theorem isValuedClosed_gapField (hz : InOpenUnitPolydisc w z) :
    IsValuedClosed w (Y.gapField hz : Set P) := by
  have h := Y.T.isLarge
  let _ := h.normedField
  have : CompleteSpace P := h.completeSpace
  have hd : ∀ a b : P, dist a b = (w (a - b) : ℝ) := h.dist_eq
  have : CompleteSpace Y.T.KK := by
    refine IsComplete.completeSpace_coe (IsClosed.isComplete ?_)
    rw [← closure_subset_iff_isClosed, ← h.valuedClosure_eq_closure]
    exact Y.T.isValuedClosed
  have hiso : Isometry fun x : Y.T.KK => Y.taylorValueAt hz x := by
    refine Isometry.of_dist_eq fun a b => ?_
    change dist (Y.taylorValueAt hz a) (Y.taylorValueAt hz b) = dist (a : P) (b : P)
    rw [hd, hd, ← map_sub, Y.valuation_taylorValueAt hz]
    rfl
  change valuedClosure w _ ⊆ _
  rw [h.valuedClosure_eq_closure, closure_subset_iff_isClosed, gapField, RingHom.coe_fieldRange]
  exact hiso.isClosedEmbedding.isClosed_range

/-- `a = δ/π`: the gap shift scaled down by `π`. -/
def gapRoot (y : Y.T.adjoinClosureSubring →+* P) (z₀ : Fin n → P) (π : Y.T.K') : Fin j → P :=
  fun i => Y.gapShift y z₀ i / π

/-- `L = E'(a)`. -/
def branchField (hz : InOpenUnitPolydisc w z) (y : Y.T.adjoinClosureSubring →+* P)
    (z₀ : Fin n → P) (π : Y.T.K') : IntermediateField (Y.gapField hz) P :=
  IntermediateField.adjoin (Y.gapField hz) (Set.range (Y.gapRoot y z₀ π))

/-- `|a_i| ≤ 1` when `|δ_i| ≤ |π|`. -/
theorem valuation_gapRoot_le {π : Y.T.K'} (hδ : ∀ i, w (Y.gapShift y z₀ i) ≤ w (π : P))
    (i : Fin j) : w (Y.gapRoot y z₀ π i) ≤ 1 := by
  rw [gapRoot, map_div₀]
  exact div_le_one_of_le₀ (hδ i) zero_le

/-- **The lift `τ`.** A ring map `L → P` that undoes `ρ_z` on `E'`, from the algebraic closedness
of `P`. -/
noncomputable def branchLift (hz : InOpenUnitPolydisc w z) {π : Y.T.K'}
    (hA : Algebra.IsAlgebraic (Y.gapField hz) (Y.branchField hz y z₀ π)) :
    Y.branchField hz y z₀ π →+* P :=
  liftAlong Y.T.isLarge.isAlgClosed hA
    (Y.T.KK.subtype.comp (Y.taylorValueAt hz).rangeRestrictFieldEquiv.symm.toRingHom)

/-- **`τ ∘ ρ_z = id` on `KK`.** -/
theorem branchLift_taylorValueAt (hz : InOpenUnitPolydisc w z) {π : Y.T.K'}
    (hA : Algebra.IsAlgebraic (Y.gapField hz) (Y.branchField hz y z₀ π)) (x : Y.T.KK) :
    Y.branchLift hz hA (algebraMap (Y.gapField hz) (Y.branchField hz y z₀ π)
      ⟨Y.taylorValueAt hz x, (Y.taylorValueAt hz).mem_fieldRange_self x⟩) = x := by
  rw [branchLift, liftAlong_algebraMap]
  exact congrArg Subtype.val ((Y.taylorValueAt hz).rangeRestrictFieldEquiv.symm_apply_apply x)

variable [Fact p.Prime] [CharP P p] [CharP Y.T.K' p]

section Isometric

variable (φ : Y.T.K' →+* P) (hφ : ∀ c, w (φ c) = w (c : P))

omit [Fact p.Prime] [CharP P p] [CharP Y.T.K' p] in
include hφ in
/-- An isometric `φ` keeps the absolute values of the coefficients of a series over `K'`. -/
private theorem valuation_coeff_map_of_isometric (F : MvPowerSeries (Fin j) Y.T.K')
    (u : Fin j →₀ ℕ) : w (coeff u (map φ F)) = w (coeff u (map Y.T.K'.subtype F)) := by
  rw [coeff_map, coeff_map]
  exact hφ _

omit [CharP P p] in
/-- `φ(G_m(π X)) = φ(G_m)(π X)` when `φ(π) = π`. -/
private theorem map_scaledGap_of_eq {π : Y.T.K'} (hφπ : φ π = π) (m : Fin j) :
    map φ (Y.scaledGap π m) = rescale (fun _ => (π : P)) (map φ (Y.gapSeries m)) := by
  ext u
  rw [coeff_map, scaledGap, coeff_rescale, coeff_rescale, coeff_map, Polydisc.prod_const_pow,
    Polydisc.prod_const_pow, map_mul, map_pow, hφπ]

omit [Fact p.Prime] [CharP P p] [CharP Y.T.K' p] in
/-- The Jacobian of a family mapped along a ring map is the image of the Jacobian. -/
private theorem jacobian_map (G : Fin j → MvPowerSeries (Fin j) Y.T.K') :
    jacobian (fun a => map φ (G a)) = map φ (Matrix.of fun a b => pderiv b (G a)).det := by
  rw [jacobian, RingHom.map_det]
  congr 1
  ext a b
  simp [Tate.pderiv_map]

include hφ in
/-- **The Jacobian of `φ(G_m(π X))`.** For an isometric `φ` fixing `π`, its determinant at a point
of the closed unit polydisc has absolute value `|π|^j |d|`. -/
private theorem valuation_det_valueAt_pderiv_map_scaledGap [CharP K p] [CharP Y.P₀ p]
    [PerfectRing Y.P₀ p] {v : Valuation K ℝ≥0} {s : ℕ} (hS : StateFrame k p v t s)
    {π : Y.T.K'} (hφπ : φ π = π) (hπ : w (π : P) < 1) {x : Fin j → P}
    (hx : ∀ i, w (x i) ≤ 1) :
    w (Matrix.of fun a b => valueAt w x (pderiv b (map φ (Y.scaledGap π a)))).det =
      w (π : P) ^ j * w (constantCoeff (jacobian Y.β)) := by
  set G : Fin j → MvPowerSeries (Fin j) Y.T.K' :=
    fun a => Y.T.isOrthonormalPBasis_u.1.1.isRingPBasis.taylor (Y.baseK' a)
  have hsc : IsSphericallyComplete w := Y.T.isLarge.isSphericallyComplete
  have hc := Y.valuation_coeff_map_of_isometric φ hφ
  have hβ' : ∀ a, Y.β a = map Y.T.K'.subtype (G a) := fun a => by
    rw [Y.β_eq a (Y.map_t_mem_K' a), Y.tay'_eq_taylorMap_u]
    rfl
  have hz : InOpenUnitPolydisc w ((π : P) • x) := fun i => by
    rw [Pi.smul_apply, smul_eq_mul, map_mul]
    exact (mul_le_of_le_one_right zero_le (hx i)).trans_lt hπ
  set B : ℝ≥0 := Finset.univ.sup fun m : Fin j => w (η (t (Fin.castLE hj m)))
  have hB : ∀ m u, w (coeff u (map φ (G m))) ≤ B := fun m u => by
    rw [hc, ← hβ', Y.β_eq m (Y.map_t_mem_K' m)]
    exact (Y.valuation_coeff_tay'_le _ u).trans
      (Finset.le_sup (f := fun m : Fin j => w (η (t (Fin.castLE hj m)))) (Finset.mem_univ m))
  have hJ := Y.hasConstantNorm_jacobian_β hS
  rw [funext hβ', jacobian_map] at hJ ⊢
  have hJ' : HasConstantNorm w (jacobian fun a => map φ (G a)) := by
    rw [jacobian_map]
    refine ⟨fun h0 => hJ.1 ?_, fun u => ?_⟩
    · rw [← coeff_zero_eq_constantCoeff_apply] at h0 ⊢
      rw [← Valuation.zero_iff w, ← hc, h0, map_zero]
    · rw [← coeff_zero_eq_constantCoeff_apply, hc, hc, coeff_zero_eq_constantCoeff_apply]
      exact hJ.2 u
  have hM : (Matrix.of fun a b => valueAt w x (pderiv b (map φ (Y.scaledGap π a)))) =
      (π : P) • Matrix.of fun a b => valueAt w ((π : P) • x) (pderiv b (map φ (G a))) := by
    ext a b
    have hv := hasValueAt_valueAt hsc (valuation_coeff_pderiv_le (hB a) b) hz
    rw [Matrix.of_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
      Y.map_scaledGap_of_eq φ hφπ, pderiv_rescale, gapSeries, map_sub, map_C, map_sub, pderiv_C,
      sub_zero]
    exact ((Polydisc.hasValueAt_rescale_iff.2 hv).C_mul (π : P)).valueAt_eq
  rw [hM, Matrix.det_smul, Fintype.card_fin, map_mul, map_pow,
    valuation_valueAt_jacobian hsc hB hJ' hz, jacobian_map, ← coeff_zero_eq_constantCoeff_apply,
    ← coeff_zero_eq_constantCoeff_apply, hc]

end Isometric

omit [CharP P p] [CharP Y.T.K' p] in
/-- `ρ_z` fixes `π ∈ P₀`. -/
private theorem taylorValueAt_of_mem_P₀ (hz : InOpenUnitPolydisc w z) {π : Y.T.K'}
    (hπP : (π : P) ∈ Y.T.P₀) : (Y.taylorValueAt hz).comp (Subfield.inclusion Y.T.K'_le) π = π := by
  rw [RingHom.comp_apply, taylorValueAt_apply,
    Y.T.taylor_of_mem_P₀ (Subfield.inclusion Y.T.K'_le π) hπP]
  exact valueAt_C _ _

/-- **The gap equation in gap series form.** `ρ(G_m)` vanishes at `δ`. -/
private theorem hasValueAt_gapShift_gapSeries
    (hy : IsBoundedCloseToInclusion w Y.T.K' Y.T.adjoinClosureSubring y) (hP : Y.HasPData y z₀)
    (m : Fin j) :
    HasValueAt w (Y.gapShift y z₀) (map ((Y.taylorValueAt (inOpenUnitPolydisc_tangentPoint
      hP.1)).comp (Subfield.inclusion Y.T.K'_le)) (Y.gapSeries m)) 0 := by
  have hρ : (Y.taylorValueAt (inOpenUnitPolydisc_tangentPoint hP.1)).comp
      (Subfield.inclusion Y.T.K'_le) = Y.tay'ValueAt (Y.inOpenUnitPolydisc_baseValue hP.1) :=
    RingHom.ext fun g => Y.taylorValueAt_K' hP.1 g
  have hv := hasValueAt_valueAt Y.T.isLarge.isSphericallyComplete
    (f := map (Y.tay'ValueAt (Y.inOpenUnitPolydisc_baseValue hP.1))
      (Y.T.isOrthonormalPBasis_u.1.1.isRingPBasis.taylor (Y.baseK' m)))
    (B := w (Y.baseK' m : P)) (fun u => by
      rw [coeff_map, ← hρ, RingHom.comp_apply, Y.valuation_taylorValueAt]
      have h := Y.valuation_coeff_tay'_le (Y.baseK' m) u
      rw [Y.tay'_eq_taylorMap_u, IsRingPBasis.coeff_taylorMap] at h
      exact h) (Y.inOpenUnitPolydisc_gapShift hy hP.1)
  rw [show valueAt w (Y.gapShift y z₀) (map (Y.tay'ValueAt (Y.inOpenUnitPolydisc_baseValue hP.1))
      (Y.T.isOrthonormalPBasis_u.1.1.isRingPBasis.taylor (Y.baseK' m))) =
      Y.tay'ValueAt (Y.inOpenUnitPolydisc_baseValue hP.1) (Y.baseK' m) from
    Y.gap_equation hy hP m] at hv
  rw [hρ, gapSeries, map_sub, map_C]
  simpa only [sub_self] using
    hv.sub_C (Y.tay'ValueAt (Y.inOpenUnitPolydisc_baseValue hP.1) (Y.baseK' m))

/-- **`a` is a zero.** For `π ∈ P₀`, the series `ρ_z(G_m(π X))` vanishes at `a = δ/π`. -/
theorem hasValueAt_gapRoot_scaledGap
    (hy : IsBoundedCloseToInclusion w Y.T.K' Y.T.adjoinClosureSubring y) (hP : Y.HasPData y z₀)
    {π : Y.T.K'} (hπP : (π : P) ∈ Y.T.P₀) (hπ0 : (π : P) ≠ 0) (m : Fin j) :
    HasValueAt w (Y.gapRoot y z₀ π) (map ((Y.taylorValueAt (inOpenUnitPolydisc_tangentPoint
      hP.1)).comp (Subfield.inclusion Y.T.K'_le)) (Y.scaledGap π m)) 0 := by
  rw [Y.map_scaledGap_of_eq _ (Y.taylorValueAt_of_mem_P₀ _ hπP), Polydisc.hasValueAt_rescale_iff,
    show (π : P) • Y.gapRoot y z₀ π = Y.gapShift y z₀ from funext fun i => mul_div_cancel₀ _ hπ0]
  exact Y.hasValueAt_gapShift_gapSeries hy hP m

section Branch

variable [CharP K p] [CharP Y.P₀ p] [PerfectRing Y.P₀ p] {v : Valuation K ℝ≥0} {s : ℕ}
  (hS : StateFrame k p v t s) (hy : IsBoundedCloseToInclusion w Y.T.K' Y.T.adjoinClosureSubring y)
  (hP : Y.HasPData y z₀) {π : Y.T.K'} (hπP : (π : P) ∈ Y.T.P₀) (hπ0 : (π : P) ≠ 0)
  (hπ : w (π : P) < 1) (hδ : ∀ i, w (Y.gapShift y z₀ i) ≤ w (π : P))
include hS hy hP hπP hπ0 hπ hδ

/-- **The coordinates of `a` are separable over `E'`.** -/
theorem isSeparable_gapRoot (i : Fin j) :
    IsSeparable (Y.gapField (inOpenUnitPolydisc_tangentPoint hP.1)) (Y.gapRoot y z₀ π i) := by
  have hz := inOpenUnitPolydisc_tangentPoint hP.1
  have hφ : ∀ c : Y.T.K', w ((Y.taylorValueAt hz).comp (Subfield.inclusion Y.T.K'_le) c) =
      w (c : P) := fun c => Y.valuation_taylorValueAt hz _
  let ψ : Y.T.K' →+* Y.gapField hz :=
    (Y.taylorValueAt hz).rangeRestrictField.comp (Subfield.inclusion Y.T.K'_le)
  have hmap : ∀ m, map (Y.gapField hz).subtype (map ψ (Y.scaledGap π m)) =
      map ((Y.taylorValueAt hz).comp (Subfield.inclusion Y.T.K'_le)) (Y.scaledGap π m) :=
    fun _ => by ext u; simp only [coeff_map]; rfl
  have h := Y.T.isLarge.finite_and_isSeparable_of_le_valuation_det (Y.isValuedClosed_gapField hz)
    (f := fun m => map ψ (Y.scaledGap π m)) hπ
    (fun m => ⟨w (η (t (Fin.castLE hj m))), fun u => by
      have h1 := Y.valuation_coeff_map_scaledGap_le π m u
      rwa [← Y.valuation_coeff_map_of_isometric _ hφ, mul_comm] at h1⟩)
    (mul_pos (pow_pos (pos_iff_ne_zero.2 ((Valuation.ne_zero_iff w).2 hπ0)) j)
      (Y.valuation_constantCoeff_jacobian_β_pos hS))
    fun x hx => by
      simp only [hmap]
      exact (Y.valuation_det_valueAt_pderiv_map_scaledGap _ hφ hS
        (Y.taylorValueAt_of_mem_P₀ hz hπP) hπ hx).ge
  simp only [hmap] at h
  exact h.2 _ (Y.valuation_gapRoot_le hδ)
    (fun m => (Y.hasValueAt_gapRoot_scaledGap hy hP hπP hπ0 m).valueAt_eq) i

/-- **`L` is finite over `E'`.** -/
theorem finiteDimensional_branchField :
    FiniteDimensional (Y.gapField (inOpenUnitPolydisc_tangentPoint hP.1))
      (Y.branchField (inOpenUnitPolydisc_tangentPoint hP.1) y z₀ π) :=
  IntermediateField.finiteDimensional_adjoin fun _ ⟨i, hi⟩ =>
    hi ▸ (Y.isSeparable_gapRoot hS hy hP hπP hπ0 hπ hδ i).isIntegral

end Branch

end LevelData

end Model

end Singularity
