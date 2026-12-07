/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.Chart.Refinement

/-!
# Toric refinements are monomial charts

Lemma 20.3.3(a) of Volume 10 of the handbook, for the chart: a toric refinement `C' = (R'; z'; y; w')` of a monomial chart `C = (R; z; y; w)` of `L` is a monomial chart of `L`, with maximal ideal `(z', y)R'` and the residue field of `R`.

The proof is that of Proposition 13.2.2(b), which `Monomialization.isMonomialChart_refine` carries out for any new monomial coordinates `z'` that lie in `L`, are nonzero with `|z'_j| < 1` and independent orders, and make each `z_i` an element of the ideal `(z', y)` of `R'`. For a toric refinement with exponent matrix `M`:

* each `z_i = ∏_j z'_j ^ M_ij` has some `M_ij ≥ 1`, since `M` has no zero row, so `z_i ∈ z'_j R'`;
* `ord(z_i) = ∑_j M_ij ord(z'_j)`, and `M` is invertible over `ℤ`, so the orders of the `z'_j` are independent because those of the `z_i` are.

## Main results

* `Charts.IsToricRefinement.ne_zero`, in `Singularity.Charts.Stable`: the `z'_j` are nonzero.
* `Charts.IsToricRefinement.isInCoordIdeal_z`: each `z_i` lies in the ideal `(z', y)` of `R'`.
* `Charts.IsToricRefinement.order_linearIndependent`: (C2) for `C'`.
* `Charts.IsToricRefinement.exists_residue_eq`: `κ(R') = κ(R)`.
* `Charts.IsToricRefinement.isMonomialChart`: `C'` is a monomial chart of `L`.
-/

universe u

namespace Singularity

namespace Charts

open Monomialization

open scoped Matrix

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {L : IntermediateField k (HahnSeries ℝ κ)} {C : Chart k κ} {z' : Fin C.r → HahnSeries ℝ κ}
  {w' : Fin C.s → HahnSeries ℝ κ} {M : Matrix (Fin C.r) (Fin C.r) ℕ}

/-- Each monomial coordinate `z_i` of `C` lies in the ideal `(z', y)` of the ring `R'` of a toric refinement (proof of Lemma 20.3.3(a)): the row `i` of the exponent matrix is not zero, since its determinant is a unit, so `z_i = (z'_j ^ (M_ij - 1) ∏_{l ≠ j} z'_l ^ M_il) z'_j` for some `j` with `M_ij ≥ 1`. -/
theorem IsToricRefinement.isInCoordIdeal_z (hT : IsToricRefinement L C z' w' M) (i : Fin C.r) :
    IsInCoordIdeal (C.refine z' w') (C.z i) := by
  classical
  obtain ⟨j, hj⟩ : ∃ j, M i j ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    have hdet := hT.isUnit_det
    rw [Matrix.det_eq_zero_of_row_eq_zero i fun j => by simp [h j]] at hdet
    exact not_isUnit_zero hdet
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hj
  have hzR : ∀ l, z' l ∈ (C.refine z' w').ring := fun l =>
    mem_localRing_of_mem (z_mem_refine_model (C := C) (w' := w') l)
  have he : C.z i = (z' j ^ n * ∏ l ∈ Finset.univ.erase j, z' l ^ M i l) * z' j := by
    rw [hT.z_eq i, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), hn, pow_succ]
    ring
  rw [he]
  exact (Monomialization.isInCoordIdeal_z (C := C.refine z' w') j).mul_left (mul_mem_localRing
    (pow_mem_localRing (hzR j) n) (prod_mem_localRing _ fun l _ => pow_mem_localRing (hzR l) _))

/-- The orders of the new monomial coordinates of a toric refinement are linearly independent over `ℤ` when those of `z` are, which is (C2) for `C'` (proof of Lemma 20.3.3(a)). If `∑_j g_j ord(z'_j) = 0`, put `m = g M⁻¹`: then `∑_i m_i ord(z_i) = ∑_j (m M)_j ord(z'_j) = 0`, so `m = 0` and `g = m M = 0`. -/
theorem IsToricRefinement.order_linearIndependent (hT : IsToricRefinement L C z' w' M)
    (hz : ∀ i, C.z i ≠ 0) (hC : LinearIndependent ℤ fun i => (C.z i).order) :
    LinearIndependent ℤ fun j => (z' j).order := by
  classical
  have hz' := hT.ne_zero hz
  have hord : ∀ i, (C.z i).order = ∑ j, ((M i j : ℤ) : ℝ) * (z' j).order := by
    intro i
    have hzm : C.z i = zMonomial (C.refine z' w') fun j => (M i j : ℤ) := by
      rw [hT.z_eq i]
      simp only [zMonomial, zpow_natCast]
      rfl
    rw [hzm, order_zMonomial (C := C.refine z' w') hz']
    rfl
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have hg' : zOrder (C.refine z' w') g = 0 := by
    show ∑ j, (g j : ℝ) * (z' j).order = 0
    simpa [zsmul_eq_mul] using hg
  have hm : g ᵥ* (M.map (Nat.cast : ℕ → ℤ))⁻¹ ᵥ* M.map (Nat.cast : ℕ → ℤ) = g := by
    rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hT.isUnit_det, Matrix.vecMul_one]
  generalize g ᵥ* (M.map (Nat.cast : ℕ → ℤ))⁻¹ = m at hm
  have hC0 : zOrder C m = zOrder C 0 := by
    rw [map_zero, ← hg', ← hm]
    show ∑ l, (m l : ℝ) * (C.z l).order =
      ∑ j, ((m ᵥ* M.map (Nat.cast : ℕ → ℤ) : Fin C.r → ℤ) j : ℝ) * (z' j).order
    simp only [hord, Matrix.vecMul, dotProduct, Matrix.map_apply, Finset.mul_sum, Finset.sum_mul,
      Int.cast_sum, Int.cast_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring
  have hm0 := zOrder_injective hC hC0
  rw [hm0, Matrix.zero_vecMul] at hm
  rw [← hm]
  rfl

/-- The residue field of the ring `R'` of a toric refinement of a monomial chart is that of `R` (Lemma 20.3.3(a)): every element of `R'` has the residue of an element of `R`. The other inclusion holds since `R ⊆ R'` (`Charts.Chart.ring_subset_refine`). -/
theorem IsToricRefinement.exists_residue_eq (hC : IsMonomialChart L C)
    (hT : IsToricRefinement L C z' w' M) {f : HahnSeries ℝ κ} (hf : f ∈ (C.refine z' w').ring) :
    ∃ f₀ ∈ C.ring, residue f = residue f₀ :=
  exists_residue_eq_refine hC.model.2.2.2 hT.absVal_lt_one hC.absVal_y_lt_one hf

/-- Lemma 20.3.3(a) of Volume 10, the chart: a toric refinement `C.refine z' w'` of a monomial chart `C` of `L` is a monomial chart of `L`. In particular its maximal ideal is `(z', y)R'` (the field `maximalIdeal` of `Charts.IsRegularLocalChart`). -/
theorem IsToricRefinement.isMonomialChart (hC : IsMonomialChart L C)
    (hT : IsToricRefinement L C z' w' M) : IsMonomialChart L (C.refine z' w') :=
  isMonomialChart_refine hC hT.mem hT.absVal_lt_one (hT.ne_zero hC.z_ne_zero) hT.isInCoordIdeal_z
    (hT.order_linearIndependent hC.z_ne_zero hC.order_linearIndependent) hT.w_mem
    hT.residue_algebraicIndependent hT.residue_isSeparable

end Charts

end Singularity
