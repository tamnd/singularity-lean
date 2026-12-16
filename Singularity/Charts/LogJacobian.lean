/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.ChartPBasis
import Singularity.Charts.MonomialChart

/-!
# Logarithmic Jacobians of dominating charts

Proposition 20.4.7(a) of Volume 10 of the handbook. Let `C'` be a regular local chart of `L` that dominates a regular local chart `C` (Definition 20.1.6). Every entry `n'_m ∂'_m(ξ_l) / n_l` of the logarithmic Jacobian matrix of `C` with respect to `C'` lies in the ring `R'` of `C'`, so the logarithmic Jacobian lies in `R'` and has absolute value at most `1`.

The proof follows the book. The log-dual derivations `d_m = n'_m ∂'_m` of `C'` map `R'` into `R'` (Lemma 13.3.6, `Monomialization.IsRegularLocalChart.logDual_mem`), and `R ⊆ R'` because `C'` has monomial denominators over `R`. For a coordinate `ξ_l` that is not monomial, `n_l = 1` and the entry is `d_m(ξ_l)`. For a monomial coordinate `z_i = e z'^a`, with `e` a unit of `R'`, the logarithmic derivative is additive, so `d_m(z_i) / z_i = d_m(e) / e + a_m`, where `a_m` is the exponent of `z'_m` when `ξ'_m = z'_m` is monomial and `0` otherwise. The book works with monomial charts; only regularity is used.

## Main results

* `Charts.logDual_div_eq_of_isMonomial`: `d_m(f) / f = d_m(e) / e + a_m` for a monomial `f = e z'^a` of `C'`.
* `Charts.Chart.Dominates.logJacobian_mem`: the entries of the logarithmic Jacobian matrix lie in `R'`.
* `Charts.Chart.Dominates.det_logJacobian_mem`, `Charts.Chart.Dominates.absVal_det_le_one`: the logarithmic Jacobian lies in `R'`, and `|logJac(C, C')| ≤ 1`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

universe u

namespace Singularity.Charts

open Monomialization.IsRegularLocalChart

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {L : IntermediateField k (HahnSeries ℝ κ)} {C C' : Chart k κ}

/-- **Proposition 20.4.7(a)**, the logarithmic derivative of a monomial. If `f = e z'^a` is a monomial of a regular local chart `C'` of `L`, with `e` a unit of `R'` and `a ∈ ℤ^r`, then `d_m(f) / f = d_m(e) / e + a_m` for the log-dual derivation `d_m` of `C'`, where `a_m` is `0` unless `ξ'_m` is a monomial coordinate. Clear the negative exponents: `f z'^b = e z'^c` with `b, c ∈ ℕ^r` and `c - b = a`, and apply `d_m(z'^c) = c_m z'^c`. -/
theorem logDual_div_eq_of_isMonomial (hC' : IsRegularLocalChart L C') (m : C'.Idx) {f : L}
    (hf0 : f ≠ 0) {e : HahnSeries ℝ κ} (he : IsUnitIn C'.ring e) {a : Fin C'.r → ℤ}
    (hf : (f : HahnSeries ℝ κ) = e * ∏ i, C'.z i ^ a i) :
    f⁻¹ * logDual hC' m f = (ofAmbient L e)⁻¹ * logDual hC' m (ofAmbient L e) +
      Sum.elim (fun i => (a i : L)) (fun _ => 0) m := by
  have heL : e ∈ L := hC'.model.localRing_subset he.1
  set u : L := ofAmbient L e with hu
  have hue : (u : HahnSeries ℝ κ) = e := by rw [hu, ofAmbient_of_mem heL]
  have hu0 : u ≠ 0 := fun h => he.2.1 (by rw [← hue, h, IntermediateField.coe_zero])
  set P : (Fin C'.r → ℕ) → L := fun n => ∏ i, coordIn hC' (.inl i) ^ n i with hP
  have hPcoe : ∀ n, (P n : HahnSeries ℝ κ) = ∏ i, C'.z i ^ n i := fun n => by
    simp only [hP, IntermediateField.coe_prod, IntermediateField.coe_pow, coordIn_inl]
  have hP0 : ∀ n, P n ≠ 0 := fun n => Finset.prod_ne_zero_iff.2 fun i _ =>
    pow_ne_zero _ fun h => hC'.z_ne_zero i (by rw [← coordIn_inl hC', h, IntermediateField.coe_zero])
  set b : Fin C'.r → ℕ := fun i => (-a i).toNat
  set c : Fin C'.r → ℕ := fun i => (a i).toNat
  have hrel : f * P b = u * P c := by
    apply Subtype.ext
    rw [IntermediateField.coe_mul, IntermediateField.coe_mul, hf, hue, hPcoe, hPcoe, mul_assoc,
      ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (hC'.z_ne_zero i)]
    congr 1
    simp only [b, c]
    omega
  have hD := congrArg (logDual hC' m) hrel
  rw [Derivation.leibniz, Derivation.leibniz, hP, logDual_monomial, logDual_monomial, ← hP,
    smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul] at hD
  have hs : Sum.elim (fun i => (a i : L)) (fun _ => 0) m =
      Sum.elim (fun i => (c i : L)) (fun _ => 0) m -
        Sum.elim (fun i => (b i : L)) (fun _ => 0) m := by
    rcases m with i | i
    · simp only [Sum.elim_inl, b, c]
      have h := congrArg (Int.cast : ℤ → L) (Int.toNat_sub_toNat_neg (a i))
      push_cast at h
      exact h.symm
    · simp
  rw [hs]
  apply mul_left_cancel₀ (mul_ne_zero hf0 (hP0 b))
  have hf' : f * f⁻¹ = 1 := mul_inv_cancel₀ hf0
  have hu' : u * u⁻¹ = 1 := mul_inv_cancel₀ hu0
  linear_combination (P b * logDual hC' m f) * hf' + hD -
    (u⁻¹ * logDual hC' m u + Sum.elim (fun i => (c i : L)) (fun _ => 0) m) * hrel -
    (P c * logDual hC' m u) * hu'

namespace Chart.Dominates

/-- **Proposition 20.4.7(a)**. If a regular local chart `C'` of `L` dominates a regular local chart `C`, every entry `n'_m ∂'_m(ξ_l) / n_l` of the logarithmic Jacobian matrix of `C` with respect to `C'` lies in the ring `R'` of `C'`. For a non-monomial coordinate it is `d_m(ξ_l)` with `ξ_l ∈ R ⊆ R'`; for a monomial coordinate `z_l = e z'^a` it is `d_m(e) / e + a_m` (`Charts.logDual_div_eq_of_isMonomial`). -/
theorem logJacobian_mem (hC : IsRegularLocalChart L C) (hC' : IsRegularLocalChart L C')
    (hd : C'.Dominates C) (l : C.Idx) (m : C'.Idx) :
    (((ofAmbient L (C.normalizer l))⁻¹ * logDual hC' m (ofAmbient L (C.coord l)) : L) :
      HahnSeries ℝ κ) ∈ C'.ring := by
  have hR : ∀ f ∈ C.ring, f ∈ C'.ring := fun f hf => hd.1.1 hf
  rcases l with i | l
  · obtain ⟨e, he, a, hz⟩ := hd.2 i
    have hz0 : coordIn hC (.inl i) ≠ 0 := fun h =>
      hC.z_ne_zero i (by rw [← coordIn_inl hC, h, IntermediateField.coe_zero])
    rw [ofAmbient_normalizer hC, ofAmbient_coord hC,
      show normalizerIn hC (.inl i) = coordIn hC (.inl i) from rfl,
      logDual_div_eq_of_isMonomial hC' m hz0 he hz, IntermediateField.coe_add,
      IntermediateField.coe_mul]
    have heL : e ∈ L := hC'.model.localRing_subset he.1
    refine add_mem (mul_mem ?_ ?_) ?_
    · rw [ofAmbient_of_mem heL, IntermediateField.coe_inv]
      exact he.2.2
    · exact logDual_mem hC' m (by rw [ofAmbient_of_mem heL]; exact he.1)
    · rcases m with j | j
      · rw [Sum.elim_inl, SubringClass.coe_intCast]
        exact intCast_mem _ _
      · rw [Sum.elim_inr, IntermediateField.coe_zero]
        exact zero_mem _
  · rw [ofAmbient_normalizer hC, show normalizerIn hC (.inr l) = 1 from rfl, inv_one, one_mul,
      ofAmbient_coord hC]
    exact logDual_mem hC' m (hR _ (by
      rw [coe_coordIn]
      exact Monomialization.IsRegularLocalChart.coord_mem hC _))

/-- **Proposition 20.4.7(a)**: the logarithmic Jacobian `det (n'_m ∂'_m(ξ_l) / n_l)` of `C` with respect to a dominating chart `C'` lies in the ring `R'` of `C'`, as a determinant of a matrix over `R'`. -/
theorem det_logJacobian_mem (hC : IsRegularLocalChart L C) (hC' : IsRegularLocalChart L C')
    (hd : C'.Dominates C) (e : C.Idx ≃ C'.Idx) :
    (((Matrix.of fun l m => (ofAmbient L (C.normalizer l))⁻¹ *
      logDual hC' (e m) (ofAmbient L (C.coord l))).det : L) : HahnSeries ℝ κ) ∈ C'.ring := by
  rw [Matrix.det_apply', IntermediateField.coe_sum]
  refine sum_mem fun σ _ => ?_
  rw [IntermediateField.coe_mul, SubringClass.coe_intCast, IntermediateField.coe_prod]
  simp only [Matrix.of_apply]
  exact mul_mem (intCast_mem _ _) (prod_mem fun l _ => logJacobian_mem hC hC' hd _ _)

/-- **Proposition 20.4.7(a)**: `|logJac(C, C')| ≤ 1` when the regular local chart `C'` of `L` dominates the regular local chart `C`, for every bijection of the coordinates and every logarithmic Jacobian matrix in the sense of `Charts.IsLogJacobianMatrix`. -/
theorem absVal_det_le_one (hC : IsRegularLocalChart L C) (hC' : IsRegularLocalChart L C')
    (hd : C'.Dominates C) {e : C.Idx ≃ C'.Idx} {M : Matrix C.Idx C.Idx L}
    (hM : IsLogJacobianMatrix L C C' e M) : absVal ((M.det : L) : HahnSeries ℝ κ) ≤ 1 := by
  rw [hM.eq_logDual hC']
  exact hC'.model.absVal_le_one (det_logJacobian_mem hC hC' hd e)

end Chart.Dominates

end Singularity.Charts
