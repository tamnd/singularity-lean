/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.LogDualBound
import Singularity.Monomialization.Chart.Divisors

/-!
# The log Jacobian against a monomial chart is a monomial

Let `R₁` be a monomial chart of `L` and `C` a chart whose coordinates lie in `L`, whose monomial
coordinates are monomials of `R₁` and whose other coordinates lie in the ring `R₁` of `R₁`. Suppose
`C` has dual derivations `D_j` of `L`, with `D_j(ξ_i) = δ_{ij} n_i`, that preserve a set `T` over
which `R₁` has monomial denominators. Then the log Jacobian of `C` against `R₁` lies in `R₁` and is
a monomial of `R₁`.

* `Charts.IsLogJacobianMatrix.det_mem_and_isMonomial`: the statement above.

## The proof

The entries `M l m = n_l⁻¹ d'_m(ξ_l)` lie in `R₁`: for a monomial coordinate this is the
logarithmic derivative of a monomial, otherwise `n_l = 1` and `d'_m` maps `R₁` into itself. So
`det M ∈ R₁`. Write `N j m = D_j(ξ'_m) / n'_m`. Expanding `D_j` in the log duals of `R₁` at `ξ_l`
gives `M Nᵀ = 1`. For every coordinate `ξ'_m` pick a monomial `β_m ∈ T` with `ξ'_m β_m ∈ T`. Then
`β_m D_j(ξ'_m) = D_j(ξ'_m β_m) - ξ'_m D_j(β_m)` lies in `R₁`, so scaling the column `m` of `N`
by `β_m n'_m` gives a matrix `N'` over `R₁`. Now `det M · det N' = ∏_m β_m n'_m` is a monomial,
and a factor in `R₁` of a monomial is a monomial.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

universe u

namespace Singularity.Charts

open Monomialization Monomialization.IsRegularLocalChart

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {L : IntermediateField k (HahnSeries ℝ κ)}

/-- **The log Jacobian against a monomial chart is a monomial.** Let `R₁` be a monomial chart of
`L` and `C` a chart with coordinates in `L`, monomial coordinates that are monomials of `R₁` and
other coordinates in the ring of `R₁`. If `C` has dual derivations `D_j` of `L` that preserve a set
over which `R₁` has monomial denominators, then the log Jacobian of `C` against `R₁` lies in the
ring of `R₁` and is a monomial of `R₁`. -/
theorem IsLogJacobianMatrix.det_mem_and_isMonomial {C R₁ : Chart k κ}
    (hR₁ : IsMonomialChart L R₁) (hCL : ∀ l, C.coord l ∈ L) (hz : ∀ i, IsMonomial R₁ (C.z i))
    (hξ : ∀ j, C.coord (Sum.inr j) ∈ R₁.ring) (D : C.Idx → Derivation k L L)
    (hD : ∀ i j, D j (ofAmbient L (C.coord i)) =
      if i = j then ofAmbient L (C.normalizer i) else 0)
    {T : Set (HahnSeries ℝ κ)} (hT : HasMonomialDenominators R₁ T)
    (hDT : ∀ j (x : L), (x : HahnSeries ℝ κ) ∈ T → (D j x : HahnSeries ℝ κ) ∈ T)
    {e : C.Idx ≃ R₁.Idx} {M : Matrix C.Idx C.Idx L} (hM : IsLogJacobianMatrix L C R₁ e M) :
    ((M.det : L) : HahnSeries ℝ κ) ∈ R₁.ring ∧ IsMonomial R₁ ((M.det : L) : HahnSeries ℝ κ) := by
  classical
  have hR := hR₁.toIsRegularLocalChart
  have hz0 : ∀ i, C.z i ≠ 0 := fun i h => by
    obtain ⟨u, hu, a, ha⟩ := hz i
    rw [h] at ha
    exact mul_ne_zero hu.2.1 (Finset.prod_ne_zero_iff.2 fun j _ =>
      zpow_ne_zero _ (hR.z_ne_zero j)) ha.symm
  have hn1 : ∀ j, ofAmbient L (C.normalizer (Sum.inr j)) = 1 := fun j => by
    rw [show C.normalizer (Sum.inr j) = 1 from rfl, ofAmbient_of_mem (one_mem L)]
    rfl
  have hn0 : ∀ l, ofAmbient L (C.normalizer l) ≠ 0 := fun l h => by
    rcases l with i | j
    · have := congrArg (fun x : L => (x : HahnSeries ℝ κ)) h
      simp only [IntermediateField.coe_zero] at this
      rw [show C.normalizer (Sum.inl i) = C.coord (Sum.inl i) from rfl,
        ofAmbient_of_mem (hCL _)] at this
      exact hz0 i this
    · exact one_ne_zero ((hn1 j).symm.trans h)
  -- `M` is the matrix of the log duals of `R₁`, with entries in the ring of `R₁`
  have hMe := hM.eq_logDual hR
  have hMmem : ∀ l m, ((M l m : L) : HahnSeries ℝ κ) ∈ R₁.ring := fun l m => by
    rw [hMe, Matrix.of_apply]
    rcases l with i | j
    · have hzi : ofAmbient L (C.coord (Sum.inl i)) ≠ 0 := hn0 (Sum.inl i)
      have hzm : IsMonomial R₁ ((ofAmbient L (C.coord (Sum.inl i)) : L) : HahnSeries ℝ κ) := by
        rw [ofAmbient_of_mem (hCL _)]
        exact hz i
      exact logDual_div_mem_of_isMonomial hR (e m) hzi hzm
    · rw [hn1, inv_one, one_mul]
      exact logDual_mem hR (e m) (by rw [ofAmbient_of_mem (hCL _)]; exact hξ j)
  have hdetM := det_mem_of_forall_mem hMmem
  -- `N j m = D_j(ξ'_m) / n'_m` is the inverse transpose of `M`
  set N : Matrix C.Idx C.Idx L := Matrix.of fun j m =>
    D j (coordIn hR (e m)) * (normalizerIn hR (e m))⁻¹ with hNdef
  clear_value N
  have hMN : M * N.transpose = 1 := by
    refine Matrix.ext fun l j => ?_
    have hsum : ∑ m, M l m * N.transpose m j =
        (ofAmbient L (C.normalizer l))⁻¹ * D j (ofAmbient L (C.coord l)) := by
      rw [derivation_eq_sum_logDual hR (D j) (ofAmbient L (C.coord l)), ← Equiv.sum_comp e,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [hMe, Matrix.of_apply, Matrix.transpose_apply, hNdef, Matrix.of_apply, smul_eq_mul]
      ring
    rw [Matrix.mul_apply, hsum, hD l j, Matrix.one_apply]
    split_ifs with h
    · exact inv_mul_cancel₀ (hn0 l)
    · exact mul_zero _
  have hdet1 : M.det * N.det = 1 := by
    rw [← Matrix.det_transpose N, ← Matrix.det_mul, hMN, Matrix.det_one]
  -- monomial denominators for the coordinates of `R₁`
  have hβ : ∀ m, ∃ b ∈ T, IsMonomial R₁ b ∧ R₁.coord (e m) * b ∈ T := fun m =>
    hT.2 _ (Monomialization.IsRegularLocalChart.coord_mem hR _)
  choose β hβT hβm hβξ using hβ
  have hβL : ∀ m, β m ∈ L := fun m => hR.model.localRing_subset (hT.1 (hβT m))
  set b : C.Idx → L := fun m => ⟨β m, hβL m⟩ with hbdef
  set v : C.Idx → L := fun m => b m * normalizerIn hR (e m) with hvdef
  -- scaling the column `m` of `N` by `v m = β_m n'_m` gives a matrix over the ring of `R₁`
  set N' : Matrix C.Idx C.Idx L := Matrix.of fun j m => v m * N j m with hN'def
  clear_value N'
  have hN'mem : ∀ j m, ((N' j m : L) : HahnSeries ℝ κ) ∈ R₁.ring := fun j m => by
    have hent : N' j m = D j (coordIn hR (e m) * b m) - coordIn hR (e m) * D j (b m) := by
      have hn := normalizerIn_ne_zero hR (e m)
      rw [hN'def, Matrix.of_apply, hvdef, hNdef, Matrix.of_apply, Derivation.leibniz,
        smul_eq_mul, smul_eq_mul]
      calc b m * normalizerIn hR (e m) * (D j (coordIn hR (e m)) * (normalizerIn hR (e m))⁻¹)
          = b m * D j (coordIn hR (e m)) * (normalizerIn hR (e m) * (normalizerIn hR (e m))⁻¹) := by
            ring
        _ = _ := by rw [mul_inv_cancel₀ hn]; ring
    rw [hent, AddSubgroupClass.coe_sub, MulMemClass.coe_mul]
    exact sub_mem (hT.1 (hDT j _ (hβξ m)))
      (mul_mem (Monomialization.IsRegularLocalChart.coord_mem hR _) (hT.1 (hDT j _ (hβT m))))
  have hdetN' := det_mem_of_forall_mem hN'mem
  have hdetv : M.det * N'.det = ∏ m, v m := by
    rw [hN'def, Matrix.det_mul_row, mul_left_comm, hdet1, mul_one]
  -- `∏ v` is a monomial of `R₁`
  have hvm : IsMonomial R₁ ((∏ m, v m : L) : HahnSeries ℝ κ) := by
    rw [IntermediateField.coe_prod]
    refine isMonomial_prod hR.z_ne_zero _ fun m _ => ?_
    rw [hvdef, IntermediateField.coe_mul, coe_normalizerIn hR]
    refine isMonomial_mul hR.z_ne_zero (hβm m) ?_
    generalize e m = x
    rcases x with i | j
    · exact isMonomial_z i
    · exact isMonomial_one
  refine ⟨hdetM, isMonomial_of_mul_isMonomial hR₁ hdetM hdetN' ?_⟩
  rw [← MulMemClass.coe_mul, hdetv]
  exact hvm

end Singularity.Charts
