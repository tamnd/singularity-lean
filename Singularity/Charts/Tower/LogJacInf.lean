/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Bridge.Defs
import Singularity.Charts.Proof.LogJacBound
import Singularity.Charts.Tower.Defs

/-!
# The chart constant is positive and tends to `1`

Let `L` be a subfield of `HahnSeries ℝ κ` with local monomialization. The chart constant `Bridge.logJacInf L C` of a monomial chart `C` is the infimum of `|logJac(C, C')|` over the monomial charts `C'` of `L` that dominate `C`. This file shows that it grows along domination, that it is positive when `L` is full, and that it comes arbitrarily close to `1` on monomial charts that dominate a given one (Volume 10, Definition 20.1.6 and Proposition 20.4.7).

## Main results

* `Bridge.logJacInf_le_logJacInf`: if the monomial chart `C'` dominates the monomial chart `C`, then `logJacInf L C ≤ logJacInf L C'`.
* `Bridge.logJacInf_pos`: for a full field with local monomialization, `logJacInf L C > 0` for every monomial chart `C`.
* `Bridge.exists_dominates_lt_logJacInf`: for a full field with local monomialization and `θ < 1`, every monomial chart `C` is dominated by a monomial chart `C''` with `θ < logJacInf L C''`.
* `Bridge.exists_dominates_adapted_lt_logJacInf`: the same, with a given finite set among the adapted monomials of `C''`.

## The proof

Logarithmic Jacobian matrices compose (`Charts.IsLogJacobianMatrix.trans`), so `|logJac(C, D)| = |logJac(C, C')| |logJac(C', D)|`, and `|logJac(C', D)| ≤ 1` when `D` dominates `C'`. If `C'` dominates `C`, every monomial chart `D` that dominates `C'` dominates `C`, so `logJacInf L C ≤ |logJac(C, C')| |logJac(C', D)|`, which gives `logJacInf L C / |logJac(C, C')| ≤ logJacInf L C'`. Fullness gives a monomial chart `C₀` and `ε₀ > 0` with `ε₀ ≤ |logJac(C₀, D)|` for every monomial chart `D` that dominates `C₀`. For `C'` dominating `C`, take `D` dominating both `C'` and `C₀`: then `|logJac(C, C')| ≥ |logJac(C, D)| = |logJac(C, C₀)| |logJac(C₀, D)| ≥ |logJac(C, C₀)| ε₀ > 0`. For `0 < θ < 1`, the infimum `λ = logJacInf L C` is less than `λ / θ`, so some `C''` dominating `C` has `|logJac(C, C'')| < λ / θ`, and then `logJacInf L C'' ≥ λ / |logJac(C, C'')| > θ`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

universe u

namespace Singularity.Charts.Bridge

open Monomialization

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {L : IntermediateField k (HahnSeries ℝ κ)}

/-- The chart constant of `C` is at most `|logJac(C, C')|` for every monomial chart `C'` of `L` that dominates `C`. -/
theorem logJacInf_le_absVal_det {C C' : Chart k κ} (hC' : IsMonomialChart L C')
    (hd : C'.Dominates C) {e : C.Idx ≃ C'.Idx} {M : Matrix C.Idx C.Idx L}
    (hM : IsLogJacobianMatrix L C C' e M) :
    logJacInf L C ≤ absVal ((M.det : L) : HahnSeries ℝ κ) :=
  csInf_le (OrderBot.bddBelow _) ⟨C', e, M, hC', hd, hM, rfl⟩

/-- The absolute value of the determinant of the composed logarithmic Jacobian matrix is the product of the absolute values of the determinants. -/
theorem absVal_det_mul_submatrix {C C' : Chart k κ} (M₁ : Matrix C.Idx C.Idx L)
    (M₂ : Matrix C'.Idx C'.Idx L) (e : C.Idx ≃ C'.Idx) :
    absVal (((M₁ * M₂.submatrix e e).det : L) : HahnSeries ℝ κ) =
      absVal ((M₁.det : L) : HahnSeries ℝ κ) * absVal ((M₂.det : L) : HahnSeries ℝ κ) := by
  rw [Matrix.det_mul, Matrix.det_submatrix_equiv_self, MulMemClass.coe_mul, map_mul]

/-- The logarithmic Jacobian of a regular local chart with respect to another has positive absolute value. -/
theorem absVal_det_pos {C C' : Chart k κ} (hC : IsRegularLocalChart L C) {e : C.Idx ≃ C'.Idx}
    {M : Matrix C.Idx C.Idx L} (hM : IsLogJacobianMatrix L C C' e M) :
    0 < absVal ((M.det : L) : HahnSeries ℝ κ) := by
  refine pos_iff_ne_zero.2 fun h0 => hM.det_ne_zero hC ?_
  rw [Valuation.zero_iff] at h0
  exact_mod_cast h0

/-- The value `1 = |logJac(C, C)|` is in the set whose infimum is the chart constant of `C`. -/
theorem one_mem_logJacInf_set {C : Chart k κ} (hC : IsMonomialChart L C) :
    (1 : ℝ≥0) ∈ {x | ∃ (C' : Chart k κ) (e : C.Idx ≃ C'.Idx) (M : Matrix C.Idx C.Idx L),
      IsMonomialChart L C' ∧ C'.Dominates C ∧ IsLogJacobianMatrix L C C' e M ∧
        x = absVal ((M.det : L) : HahnSeries ℝ κ)} :=
  ⟨C, Equiv.refl _, 1, hC, C.dominates_self, isLogJacobianMatrix_refl L C, by simp⟩

/-- If the monomial chart `C'` dominates the monomial chart `C`, then `logJacInf L C / |logJac(C, C')| ≤ logJacInf L C'`: a monomial chart `D` that dominates `C'` dominates `C`, and `|logJac(C, D)| = |logJac(C, C')| |logJac(C', D)|`. -/
theorem logJacInf_div_le {C C' : Chart k κ} (hC : IsMonomialChart L C)
    (hC' : IsMonomialChart L C') (hd : C'.Dominates C) {e : C.Idx ≃ C'.Idx}
    {M : Matrix C.Idx C.Idx L} (hM : IsLogJacobianMatrix L C C' e M) :
    logJacInf L C / absVal ((M.det : L) : HahnSeries ℝ κ) ≤ logJacInf L C' := by
  refine le_csInf ⟨1, one_mem_logJacInf_set hC'⟩ ?_
  rintro _ ⟨D, e', M', hD, hdD, hM', rfl⟩
  rw [div_le_iff₀ (absVal_det_pos hC.toIsRegularLocalChart hM), mul_comm,
    ← absVal_det_mul_submatrix M M' e]
  exact logJacInf_le_absVal_det hD (hdD.trans_of_isMonomialChart hD hd) (hM.trans hM')

/-- **The chart constant grows along domination.** If the monomial chart `C'` of `L` dominates the monomial chart `C`, then `logJacInf L C ≤ logJacInf L C'`, since `|logJac(C, C')| ≤ 1`. -/
theorem logJacInf_le_logJacInf {C C' : Chart k κ} (hC : IsMonomialChart L C)
    (hC' : IsMonomialChart L C') (hd : C'.Dominates C) : logJacInf L C ≤ logJacInf L C' := by
  obtain ⟨e⟩ := hC.toIsRegularLocalChart.nonempty_idx_equiv hC'.toIsRegularLocalChart
  have hM := isLogJacobianMatrix_logDual (C := C) hC'.toIsRegularLocalChart e
  refine le_trans ?_ (logJacInf_div_le hC hC' hd hM)
  rw [le_div_iff₀ (absVal_det_pos hC.toIsRegularLocalChart hM)]
  exact mul_le_of_le_one_right zero_le
    (Chart.Dominates.absVal_det_le_one hC.toIsRegularLocalChart hC'.toIsRegularLocalChart hd hM)

/-- **The chart constant is positive** (Definition 20.1.6). If `L` is full and has local monomialization, then `logJacInf L C > 0` for every monomial chart `C` of `L`. With `C₀` and `ε₀` from fullness, every monomial chart `C'` dominating `C` has `|logJac(C, C')| ≥ |logJac(C, C₀)| ε₀`: take `D` dominating `C'` and `C₀`, and compare `logJac(C, D)` through `C'` and through `C₀`. -/
theorem logJacInf_pos (hLM : HasLM L) (hfull : IsFull L) {C : Chart k κ}
    (hC : IsMonomialChart L C) : 0 < logJacInf L C := by
  classical
  obtain ⟨C₀, hC₀, ε₀, hε₀, hfull⟩ := hfull
  obtain ⟨e₁⟩ := hC.toIsRegularLocalChart.nonempty_idx_equiv hC₀.toIsRegularLocalChart
  have hM₁ := isLogJacobianMatrix_logDual (C := C) hC₀.toIsRegularLocalChart e₁
  refine (mul_pos (absVal_det_pos hC.toIsRegularLocalChart hM₁) hε₀).trans_le
    (le_csInf ⟨1, one_mem_logJacInf_set hC⟩ ?_)
  rintro _ ⟨C', e, M, hC', hd, hM, rfl⟩
  obtain ⟨D, hD, hdC', hd₀, -⟩ := hLM.exists_dominates_dominates hC'.toIsRegularLocalChart
    hC₀.toIsRegularLocalChart ∅ (by simp)
  obtain ⟨e₂⟩ := hC'.toIsRegularLocalChart.nonempty_idx_equiv hD.toIsRegularLocalChart
  have hM₂ := isLogJacobianMatrix_logDual (C := C') hD.toIsRegularLocalChart e₂
  have hM₃ := isLogJacobianMatrix_logDual (C := C₀) hD.toIsRegularLocalChart
    (e₁.symm.trans (e.trans e₂))
  have hcomp := hM₁.trans hM₃
  rw [← Equiv.trans_assoc, Equiv.self_trans_symm, Equiv.refl_trans] at hcomp
  have heq := ((hM.trans hM₂).eq_logDual hD.toIsRegularLocalChart).trans
    (hcomp.eq_logDual hD.toIsRegularLocalChart).symm
  refine le_trans ?_ (mul_le_of_le_one_right zero_le (Chart.Dominates.absVal_det_le_one
    hC'.toIsRegularLocalChart hD.toIsRegularLocalChart hdC' hM₂))
  rw [← absVal_det_mul_submatrix M _ e, heq, absVal_det_mul_submatrix]
  exact mul_le_mul_of_nonneg_left (hfull D hD hd₀ _ _ hM₃) zero_le

/-- **The chart constant tends to `1`** (Proposition 20.4.7). If `L` is full and has local monomialization, `C` is a monomial chart of `L` and `θ < 1`, then some monomial chart `C''` of `L` dominates `C` and has `θ < logJacInf L C''`. -/
theorem exists_dominates_lt_logJacInf (hLM : HasLM L) (hfull : IsFull L) {C : Chart k κ}
    (hC : IsMonomialChart L C) {θ : ℝ≥0} (hθ : θ < 1) :
    ∃ C'' : Chart k κ, IsMonomialChart L C'' ∧ C''.Dominates C ∧ θ < logJacInf L C'' := by
  have hpos := logJacInf_pos hLM hfull hC
  rcases eq_zero_or_pos θ with rfl | hθ0
  · exact ⟨C, hC, C.dominates_self, hpos⟩
  have hlt : logJacInf L C < logJacInf L C / θ :=
    (lt_div_iff₀ hθ0).2 (mul_lt_of_lt_one_right hpos hθ)
  obtain ⟨_, ⟨C'', e, M, hC'', hd, hM, rfl⟩, hM'⟩ :=
    exists_lt_of_csInf_lt ⟨1, one_mem_logJacInf_set hC⟩ hlt
  refine ⟨C'', hC'', hd, lt_of_lt_of_le ?_ (logJacInf_div_le hC hC'' hd hM)⟩
  rw [lt_div_iff₀ (absVal_det_pos hC.toIsRegularLocalChart hM), mul_comm]
  exact (lt_div_iff₀ hθ0).1 hM'

/-- **The chart constant tends to `1`, with adapted monomials.** As `Bridge.exists_dominates_lt_logJacInf`, with every element of a given finite set of non-zero elements of `L` an adapted monomial of `C''`. -/
theorem exists_dominates_adapted_lt_logJacInf (hLM : HasLM L) (hfull : IsFull L)
    {C : Chart k κ} (hC : IsMonomialChart L C) {θ : ℝ≥0} (hθ : θ < 1)
    (Φ : Finset (HahnSeries ℝ κ)) (hΦ : ∀ φ ∈ Φ, φ ∈ L ∧ φ ≠ 0) :
    ∃ C'' : Chart k κ, IsMonomialChart L C'' ∧ C''.Dominates C ∧ (∀ φ ∈ Φ, IsAdapted C'' φ) ∧
      θ < logJacInf L C'' := by
  obtain ⟨C', hC', hd', hθ'⟩ := exists_dominates_lt_logJacInf hLM hfull hC hθ
  obtain ⟨C'', hC'', hd, -, had⟩ := hLM.exists_dominates_dominates hC'.toIsRegularLocalChart
    hC'.toIsRegularLocalChart Φ hΦ
  exact ⟨C'', hC'', hd.trans_of_isMonomialChart hC'' hd', had,
    hθ'.trans_le (logJacInf_le_logJacInf hC' hC'' hd)⟩

end Singularity.Charts.Bridge
