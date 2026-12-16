/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.CorankZeroValues
import Singularity.Charts.HahnModel
import Singularity.Charts.LogJacobian

/-!
# The logarithmic Jacobian in corank zero is a unit

Step 2 of the proof of Proposition 20.4.7(b) of Volume 10 of the handbook. Let `C = (R; z; ; w)` and `C' = (R'; z'; ; w')` be monomial charts of `L` with no non-monomial coordinates, and let `C'` dominate `C`, so `z_i = e_i z'^{α_i}` with `e_i` a unit of `R'`. Then `|logJac(C, C')| = 1`.

The proof follows the book. Reduce the matrix `J = (n'_m ∂'_m(ξ_l) / n_l)` of Proposition 20.4.7(a) to residues. For a monomial index `m`, `d'_m = z'_m ∂'_m` maps `R'` into the elements of absolute value less than `1`, so the row of `z_i` is `α_i` in the monomial columns and the row of `w_l` is `0` there. Write `J̄` for the residues of the rows of `w` in the columns of `w'`. By Step 1 (`Charts.IsMonomialChart.exists_absVal_eq_zpow`) `|z'_j| = |z^{γ_j}|`, and `γ α = 1` by (C2) for `C'`. Again by Step 1 (`Charts.IsMonomialChart.exists_absVal_sub_lt_one`) each `w'_n` is congruent to some `g_n ∈ R`; expanding `d'_m(g_n)` in the log-dual derivations of `C` gives a matrix `K` with `K J̄ = 1`. This is where the book uses that the `d w̄_l` form a basis of `Ω_{κ_L/k}`. A vector killed by the residue matrix is then `0`, so the residue of the determinant is not `0`.

## Main results

* `Charts.absVal_logDual_inl_lt_one`: for a monomial index, `|d_i(f)| < 1` for `f ∈ R`.
* `Charts.absVal_logDual_lt_one`: when `c = 0`, every `d_j` maps the maximal ideal `(z)` of `R` into the elements of absolute value less than `1`.
* `Charts.Chart.Dominates.absVal_det_eq_one`: `|logJac(C, C')| = 1` for monomial charts with `c = c' = 0`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open Finset

universe u

namespace Singularity.Charts

open Monomialization Monomialization.IsRegularLocalChart

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {L : IntermediateField k (HahnSeries ℝ κ)} {C C' : Chart k κ}

/-- For a monomial index `i` of a regular local chart, the log-dual derivation `d_i = z_i ∂/∂z_i` maps the ring `R` into the elements of absolute value less than `1`, since `∂/∂z_i` maps `R` into `R` (Lemma 13.3.6) and `|z_i| < 1`. -/
theorem absVal_logDual_inl_lt_one (hC : IsRegularLocalChart L C) (i : Fin C.r) {f : L}
    (hf : (f : HahnSeries ℝ κ) ∈ C.ring) :
    absVal ((logDual hC (.inl i) f : L) : HahnSeries ℝ κ) < 1 := by
  rw [logDual_apply, IntermediateField.coe_mul, map_mul]
  exact (mul_le_of_le_one_right' (hC.model.absVal_le_one (partialCoord_mem hC _ hf))).trans_lt
    (hC.absVal_z_lt_one i)

/-- If a regular local chart has `c = 0`, every log-dual derivation `d_j` maps the maximal ideal of `R` into the elements of absolute value less than `1`. By (C1) the maximal ideal is `(z)`, and `d_j(g z_i) = g d_j(z_i) + z_i d_j(g)` with `d_j(z_i) ∈ {0, z_i}`. -/
theorem absVal_logDual_lt_one (hC : IsRegularLocalChart L C) (hc : C.c = 0) (j : C.Idx) {f : L}
    (hf : (f : HahnSeries ℝ κ) ∈ C.ring) (hf1 : absVal (f : HahnSeries ℝ κ) < 1) :
    absVal ((logDual hC j f : L) : HahnSeries ℝ κ) < 1 := by
  have : IsEmpty (Fin C.c) := by rw [hc]; infer_instance
  obtain ⟨g, _h, hg, -, hfe⟩ := (hC.maximalIdeal _ hf).1 hf1
  rw [Finset.univ_eq_empty (α := Fin C.c), Finset.sum_empty, add_zero] at hfe
  let gL : Fin C.r → L := fun i => ⟨g i, hC.model.localRing_subset (hg i)⟩
  have hfL : f = ∑ i, gL i * coordIn hC (.inl i) := by
    apply Subtype.ext
    rw [hfe, IntermediateField.coe_sum]
    rfl
  rw [hfL, map_sum, IntermediateField.coe_sum]
  refine Valuation.map_sum_lt _ one_ne_zero fun i _ => ?_
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, IntermediateField.coe_add]
  refine Valuation.map_add_lt _ ?_ ?_
  · rw [IntermediateField.coe_mul, map_mul, logDual_coord]
    split_ifs
    · exact (mul_le_of_le_one_left' (hC.model.absVal_le_one (hg i))).trans_lt
        (hC.absVal_z_lt_one i)
    · rw [IntermediateField.coe_zero, map_zero, mul_zero]
      exact one_pos
  · rw [IntermediateField.coe_mul, map_mul]
    exact (mul_le_of_le_one_right'
      (hC.model.absVal_le_one (logDual_mem hC j (f := gL i) (hg i)))).trans_lt
      (hC.absVal_z_lt_one i)

namespace Chart.Dominates

/-- **Proposition 20.4.7(b)**, Step 2. If `C` and `C'` are monomial charts of `L` with no non-monomial coordinates (`c = c' = 0`) and `C'` dominates `C`, then `|logJac(C, C')| = 1` for every bijection of the coordinates and every logarithmic Jacobian matrix in the sense of `Charts.IsLogJacobianMatrix`. Modulo the elements of absolute value less than `1`, the matrix is block triangular, with the integer exponent matrix `α` of `z` in `z'` and the residue matrix `J̄` of the rows of `w` in the columns of `w'` on the diagonal. Both have left inverses by Step 1, so the residue of the determinant is not `0`. -/
theorem absVal_det_eq_one (hC : IsMonomialChart L C) (hC' : IsMonomialChart L C')
    (hc : C.c = 0) (hc' : C'.c = 0) (hd : C'.Dominates C) {e : C.Idx ≃ C'.Idx}
    {M : Matrix C.Idx C.Idx L} (hM : IsLogJacobianMatrix L C C' e M) :
    absVal ((M.det : L) : HahnSeries ℝ κ) = 1 := by
  have hR := hC.toIsRegularLocalChart
  have hR' := hC'.toIsRegularLocalChart
  have : IsEmpty (Fin C.c) := by rw [hc]; infer_instance
  have : IsEmpty (Fin C'.c) := by rw [hc']; infer_instance
  have hres1 : residue (1 : HahnSeries ℝ κ) = 1 := by simpa using residue_C (1 : κ)
  -- the entries `F l m = n'_m ∂'_m(ξ_l) / n_l` and their residues `G l m`
  obtain ⟨F, hF⟩ : ∃ F : C.Idx → C'.Idx → L, ∀ l m,
      F l m = (ofAmbient L (C.normalizer l))⁻¹ * logDual hR' m (ofAmbient L (C.coord l)) :=
    ⟨_, fun _ _ => rfl⟩
  have hF1 : ∀ l m, absVal (F l m : HahnSeries ℝ κ) ≤ 1 := fun l m => by
    rw [hF]
    exact hR'.model.absVal_le_one (logJacobian_mem hR hR' hd l m)
  obtain ⟨G, hG⟩ : ∃ G : C.Idx → C'.Idx → κ, ∀ l m,
      G l m = residue (F l m : HahnSeries ℝ κ) :=
    ⟨_, fun _ _ => rfl⟩
  -- the rows of `z`: `z_i = e_i z'^{α_i}`
  choose eu heu α hα using hd.2
  have hunit : ∀ i, absVal (eu i) = 1 := fun i =>
    ((isUnitIn_localRing_iff hC'.model.2.2.2).1 (heu i)).2
  have hG_zz : ∀ i j, G (.inl i) (.inl j) = α i j := fun i j => by
    have hz0 : coordIn hR (.inl i) ≠ 0 := fun h =>
      hC.z_ne_zero i (by rw [← coordIn_inl hR, h, IntermediateField.coe_zero])
    have heL : eu i ∈ L := hR'.model.localRing_subset (heu i).1
    have h0 : absVal (((ofAmbient L (eu i))⁻¹ * logDual hR' (.inl j) (ofAmbient L (eu i)) : L) :
        HahnSeries ℝ κ) < 1 := by
      rw [IntermediateField.coe_mul, map_mul, ofAmbient_of_mem heL, IntermediateField.coe_inv]
      exact (mul_le_of_le_one_left' (hR'.model.absVal_le_one (heu i).2.2)).trans_lt
        (absVal_logDual_inl_lt_one hR' j (heu i).1)
    rw [hG, hF, ofAmbient_normalizer hR, ofAmbient_coord hR,
      show normalizerIn hR (.inl i) = coordIn hR (.inl i) from rfl,
      logDual_div_eq_of_isMonomial hR' (.inl j) hz0 (heu i) (hα i), IntermediateField.coe_add,
      residue_add, residue_eq_zero_of_absVal_lt_one h0, zero_add, Sum.elim_inl,
      SubringClass.coe_intCast]
    simpa using residue_C ((α i j : ℤ) : κ)
  -- the rows of `w` vanish in the monomial columns
  have hG_wz : ∀ l j, G (.inr (.inr l)) (.inl j) = 0 := fun l j => by
    rw [hG, hF, ofAmbient_normalizer hR, show normalizerIn hR (.inr (.inr l)) = 1 from rfl,
      inv_one, one_mul, ofAmbient_coord hR]
    exact residue_eq_zero_of_absVal_lt_one (absVal_logDual_inl_lt_one hR' j
      (f := coordIn hR (.inr (.inr l))) (hd.1.1 (coord_mem hR (.inr (.inr l)))))
  -- Step 1 for `C`: `|z'_j| = |z^{γ_j}|`, and `γ α = 1` by (C2) for `C'`
  choose γ hγ using fun j => hC.exists_absVal_eq_zpow hc
    (hR'.model.localRing_subset (hR'.z_mem j)) (hC'.z_ne_zero j)
  have hinj : ∀ a b : Fin C'.r → ℤ,
      absVal (zMonomial C' a) = absVal (zMonomial C' b) → a = b := fun a b h => by
    simp only [absVal_of_ne_zero (zMonomial_ne_zero hC'.z_ne_zero _)] at h
    rw [Real.toNNReal_eq_toNNReal_iff (Real.exp_pos _).le (Real.exp_pos _).le, Real.exp_eq_exp,
      neg_inj, order_zMonomial hC'.z_ne_zero, order_zMonomial hC'.z_ne_zero] at h
    exact zOrder_injective hC'.order_linearIndependent h
  have hγα : ∀ j, ∑ i, γ j i • α i = Pi.single j 1 := fun j => by
    apply hinj
    rw [zMonomial_single, hγ j, zMonomial_sum hC'.z_ne_zero, map_prod, map_prod]
    refine prod_congr rfl fun i _ => ?_
    rw [zMonomial_zsmul, map_zpow₀, map_zpow₀, hα i, map_mul, hunit i, one_mul]
    rfl
  have hγακ : ∀ j j', ∑ i, (γ j i : κ) * α i j' = if j' = j then 1 else 0 := fun j j' => by
    have h := congrFun (hγα j) j'
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply] at h
    have h' := congrArg (Int.cast : ℤ → κ) h
    push_cast at h'
    exact h'
  -- Step 1 for `C`: `w'_n ≡ g_n` with `g_n ∈ R`, and the matrix `K` with `K J̄ = 1`
  choose g hgR hg using fun n => hC.exists_absVal_sub_lt_one hc
    (hR'.model.localRing_subset (hR'.w_mem n)) (hR'.model.absVal_le_one (hR'.w_mem n))
  let gL : Fin C'.s → L := fun n => ⟨g n, hR.model.localRing_subset (hgR n)⟩
  have hdg : ∀ n j, absVal ((logDual hR j (gL n) : L) : HahnSeries ℝ κ) ≤ 1 := fun n j =>
    hR.model.absVal_le_one (logDual_mem hR j (f := gL n) (hgR n))
  obtain ⟨K, hK⟩ : ∃ K : Fin C'.s → Fin C.s → κ, ∀ n l,
      K n l = residue ((logDual hR (.inr (.inr l)) (gL n) : L) : HahnSeries ℝ κ) :=
    ⟨_, fun _ _ => rfl⟩
  have hKJ : ∀ n m, ∑ l, K n l * G (.inr (.inr l)) m =
      residue ((logDual hR' m (coordIn hR' (.inr (.inr n))) : L) : HahnSeries ℝ κ) := by
    intro n m
    have hexp : logDual hR' m (gL n) = ∑ j, logDual hR j (gL n) * F j m := by
      rw [derivation_eq_sum_logDual hR (logDual hR' m) (gL n)]
      refine sum_congr rfl fun j _ => ?_
      rw [hF, ofAmbient_normalizer hR, ofAmbient_coord hR, smul_eq_mul]
      ring
    have hw : logDual hR' m (coordIn hR' (.inr (.inr n))) =
        logDual hR' m (gL n) + logDual hR' m (coordIn hR' (.inr (.inr n)) - gL n) := by
      rw [← map_add, add_sub_cancel]
    have hsmall : residue ((logDual hR' m (coordIn hR' (.inr (.inr n)) - gL n) : L) :
        HahnSeries ℝ κ) = 0 := by
      refine residue_eq_zero_of_absVal_lt_one (absVal_logDual_lt_one hR' hc' m ?_ ?_)
      · rw [AddSubgroupClass.coe_sub]
        exact sub_mem (hR'.w_mem n) (hd.1.1 (hgR n))
      · rw [AddSubgroupClass.coe_sub]
        exact hg n
    have hz : ∑ i : Fin C.r, residue ((logDual hR (.inl i) (gL n) * F (.inl i) m : L) :
        HahnSeries ℝ κ) = 0 := sum_eq_zero fun i _ => by
      rw [IntermediateField.coe_mul, residue_mul (hdg n _) (hF1 _ _),
        residue_eq_zero_of_absVal_lt_one (absVal_logDual_inl_lt_one hR i (hgR n)), zero_mul]
    rw [hw, IntermediateField.coe_add, residue_add, hsmall, add_zero, hexp,
      IntermediateField.coe_sum]
    show _ = (∑ j, ((logDual hR j (gL n) * F j m : L) : HahnSeries ℝ κ)).coeff 0
    rw [HahnSeries.coeff_sum]
    change _ = ∑ j, residue ((logDual hR j (gL n) * F j m : L) : HahnSeries ℝ κ)
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, hz, Finset.univ_eq_empty (α := Fin C.c),
      Finset.sum_empty,
      zero_add, zero_add]
    refine sum_congr rfl fun l _ => ?_
    rw [IntermediateField.coe_mul, residue_mul (hdg n _) (hF1 _ _), hK, hG]
  have hJ : ∀ n m, ∑ l, K n l * G (.inr (.inr l)) (.inr (.inr m)) = if n = m then 1 else 0 := by
    intro n m
    rw [hKJ, logDual_coord]
    simp only [Sum.inr.injEq]
    split_ifs
    · exact hres1
    · rw [IntermediateField.coe_zero]
      simpa using residue_C (0 : κ)
  -- a vector killed by the residue matrix is `0`
  have hdetG : (Matrix.of fun l m => G l (e m)).det ≠ 0 := by
    intro h0
    obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    apply hv0
    obtain ⟨u, hu⟩ : ∃ u : C'.Idx → κ, ∀ m, u m = v (e.symm m) := ⟨_, fun _ => rfl⟩
    have hrow : ∀ l, ∑ m, G l m * u m = 0 := fun l => by
      rw [← e.sum_comp]
      simpa [hu, Matrix.mulVec, dotProduct] using congrFun hv l
    have hrow_w : ∀ l, ∑ n, G (.inr (.inr l)) (.inr (.inr n)) * u (.inr (.inr n)) = 0 :=
      fun l => by simpa [Fintype.sum_sum_type, hG_wz] using hrow (.inr (.inr l))
    have hu_w : ∀ n, u (.inr (.inr n)) = 0 := fun n => by
      calc u (.inr (.inr n))
          = ∑ m, (if n = m then 1 else 0) * u (.inr (.inr m)) := by simp
        _ = ∑ m, (∑ l, K n l * G (.inr (.inr l)) (.inr (.inr m))) * u (.inr (.inr m)) := by
          simp only [hJ]
        _ = ∑ l, K n l * ∑ m, G (.inr (.inr l)) (.inr (.inr m)) * u (.inr (.inr m)) := by
          simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
          exact Finset.sum_comm
        _ = 0 := by simp [hrow_w]
    have hrow_z : ∀ i, ∑ j, (α i j : κ) * u (.inl j) = 0 := fun i => by
      simpa [Fintype.sum_sum_type, hG_zz, hu_w] using hrow (.inl i)
    have hu_z : ∀ j, u (.inl j) = 0 := fun j => by
      calc u (.inl j)
          = ∑ j', (if j' = j then 1 else 0) * u (.inl j') := by simp
        _ = ∑ j', (∑ i, (γ j i : κ) * α i j') * u (.inl j') := by simp only [hγακ]
        _ = ∑ i, (γ j i : κ) * ∑ j', (α i j' : κ) * u (.inl j') := by
          simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
          exact Finset.sum_comm
        _ = 0 := by simp [hrow_z]
    have hu0 : ∀ m, u m = 0 := by
      rintro (j | y | n)
      exacts [hu_z j, isEmptyElim y, hu_w n]
    funext m
    simpa [hu] using hu0 (e m)
  -- transfer to the valuation ring of `Ω` and take residues
  let Mo : Matrix C.Idx C.Idx (absVal (κ := κ)).integer :=
    Matrix.of fun l m => ⟨F l (e m), hF1 l (e m)⟩
  have hMo : ((M.det : L) : HahnSeries ℝ κ) = ((Mo.det : (absVal (κ := κ)).integer) :
      HahnSeries ℝ κ) := by
    rw [hM.eq_logDual hR']
    refine (RingHom.map_det (IntermediateField.val L).toRingHom _).trans
      (Eq.trans ?_ (RingHom.map_det (absVal (κ := κ)).integer.subtype Mo).symm)
    congr 1
    ext l m
    simp [Mo, hF]
  have hres : residueRingHom Mo.det ≠ 0 := by
    rw [RingHom.map_det]
    convert hdetG using 2
    ext l m
    simp [Mo, residueRingHom_apply, hG]
  rw [hMo]
  exact le_antisymm ((Valuation.mem_integer_iff _ _).1 Mo.det.2)
    (not_lt.1 fun h => hres (residueRingHom_eq_zero_iff.2 h))

end Chart.Dominates

end Singularity.Charts
