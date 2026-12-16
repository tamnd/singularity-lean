/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Bridge.Defs
import Singularity.Charts.Proof.LogJacBound

/-!
# A bound on the log-dual derivations of a regular local chart

Let `C` be a regular local chart of `L` with log-dual derivations `d_l = n_l ∂_l`. If `ε` bounds
from below the log Jacobians of `C` against the monomial charts that dominate `C` and are adapted
to a given element, then `|d_l h| ε ≤ |h|` for every `h ∈ L`. With local monomialization the chart
constant `logJacInf L C` is such a bound.

* `Charts.det_mem_of_forall_mem`, `Charts.adjugate_mem_of_forall_mem`: a matrix over `L` with
  entries in a subalgebra `R` of `Ω` has its determinant and its adjugate in `R`.
* `Charts.logDual_div_mem_of_isMonomial`, `Charts.absVal_logDual_le_of_isMonomial`: for a monomial
  `f` of a regular local chart `C'`, `f⁻¹ d'_m f` lies in `R'`, so `|d'_m f| ≤ |f|`.
* `Charts.IsRegularLocalChart.absVal_logDual_mul_le`: the bound `|d_l h| ε ≤ |h|`.
* `Charts.IsRegularLocalChart.absVal_logDual_mul_logJacInf_le`: the same with
  `ε = Bridge.logJacInf L C`
  when `L` has local monomialization.

## The proof

Take a monomial chart `C'` that dominates `C`, has `h` as an adapted monomial and has
`ε ≤ |det M|` for the log Jacobian `M` of `C` against `C'`. The derivation `∑_m (M⁻¹)_{m l} d'_m`
takes the value `δ_{il} n_i` on the coordinate `ξ_i`, so it is `d_l`. Hence
`d_l(h) det M = ∑_m adj(M)_{m l} d'_m(h)`. The entries of `M` lie in `R'`
(`Charts.Chart.Dominates.logJacobian_mem`), so the adjugate has entries of absolute value at most
`1`, and `|d'_m h| ≤ |h|` since `h` is a monomial of `C'`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

universe u

namespace Singularity.Charts

open Monomialization Monomialization.IsRegularLocalChart

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {L : IntermediateField k (HahnSeries ℝ κ)}

section Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Subalgebra k (HahnSeries ℝ κ)}

/-- The determinant of a matrix over `L` whose entries lie in a subalgebra `R` of `Ω` lies in
`R`. -/
theorem det_mem_of_forall_mem {M : Matrix ι ι L} (h : ∀ i j, ((M i j : L) : HahnSeries ℝ κ) ∈ R) :
    ((M.det : L) : HahnSeries ℝ κ) ∈ R := by
  rw [Matrix.det_apply', IntermediateField.coe_sum]
  refine sum_mem fun σ _ => ?_
  rw [IntermediateField.coe_mul, SubringClass.coe_intCast, IntermediateField.coe_prod]
  exact mul_mem (intCast_mem _ _) (prod_mem fun l _ => h _ _)

/-- The adjugate of a matrix over `L` whose entries lie in a subalgebra `R` of `Ω` has its
entries in `R`. -/
theorem adjugate_mem_of_forall_mem {M : Matrix ι ι L}
    (h : ∀ i j, ((M i j : L) : HahnSeries ℝ κ) ∈ R) (i j : ι) :
    ((M.adjugate i j : L) : HahnSeries ℝ κ) ∈ R := by
  rw [Matrix.adjugate_apply]
  refine det_mem_of_forall_mem fun a b => ?_
  by_cases ha : a = j
  · subst ha
    rw [Matrix.updateRow_self, Pi.single_apply]
    split_ifs
    · rw [IntermediateField.coe_one]
      exact one_mem _
    · rw [IntermediateField.coe_zero]
      exact zero_mem _
  · rw [Matrix.updateRow_ne ha]
    exact h a b

end Matrix

/-- For a monomial `f = e z'^a` of a regular local chart `C'`, the logarithmic derivative
`f⁻¹ d'_m f = e⁻¹ d'_m e + a_m` lies in the ring `R'` of `C'`. -/
theorem logDual_div_mem_of_isMonomial {C' : Chart k κ} (hC' : IsRegularLocalChart L C')
    (m : C'.Idx) {f : L} (hf0 : f ≠ 0) (hf : IsMonomial C' (f : HahnSeries ℝ κ)) :
    ((f⁻¹ * logDual hC' m f : L) : HahnSeries ℝ κ) ∈ C'.ring := by
  obtain ⟨e, he, a, hfe⟩ := hf
  have heL : e ∈ L := hC'.model.localRing_subset he.1
  rw [logDual_div_eq_of_isMonomial hC' m hf0 he hfe, IntermediateField.coe_add,
    IntermediateField.coe_mul]
  refine add_mem (mul_mem ?_ ?_) ?_
  · rw [ofAmbient_of_mem heL, IntermediateField.coe_inv]
    exact he.2.2
  · exact logDual_mem hC' m (by rw [ofAmbient_of_mem heL]; exact he.1)
  · rcases m with j | j
    · rw [Sum.elim_inl, SubringClass.coe_intCast]
      exact intCast_mem _ _
    · rw [Sum.elim_inr, IntermediateField.coe_zero]
      exact zero_mem _

/-- The log-dual derivations of a regular local chart `C'` do not increase the absolute value of a
monomial of `C'`. -/
theorem absVal_logDual_le_of_isMonomial {C' : Chart k κ} (hC' : IsRegularLocalChart L C')
    (m : C'.Idx) {f : L} (hf0 : f ≠ 0) (hf : IsMonomial C' (f : HahnSeries ℝ κ)) :
    absVal ((logDual hC' m f : L) : HahnSeries ℝ κ) ≤ absVal (f : HahnSeries ℝ κ) := by
  have h1 := hC'.model.absVal_le_one (logDual_div_mem_of_isMonomial hC' m hf0 hf)
  have hdec : logDual hC' m f = f * (f⁻¹ * logDual hC' m f) := by
    rw [← mul_assoc, mul_inv_cancel₀ hf0, one_mul]
  rw [hdec, IntermediateField.coe_mul, map_mul]
  exact (mul_le_mul_right h1 _).trans_eq (mul_one _)

/-- A sum of derivations, applied to an element. -/
private theorem derivation_sum_apply {ι : Type*} (s : Finset ι) (D : ι → Derivation k L L)
    (x : L) : (∑ i ∈ s, D i) x = ∑ i ∈ s, D i x :=
  (congrFun (map_sum Derivation.coeFnAddMonoidHom D s) x).trans (Finset.sum_apply _ _ _)

/-- **The log-dual derivations are bounded by `1/ε`.** Let `C` be a regular local chart of `L` and
`ε` a lower bound for the log Jacobians of `C` against the monomial charts of `L` that dominate `C`
and have any given finite set among their adapted monomials. Then `|d_l h| ε ≤ |h|` for the
log-dual derivation `d_l` of `C` and every `h ∈ L`. -/
theorem IsRegularLocalChart.absVal_logDual_mul_le {C : Chart k κ} (hC : IsRegularLocalChart L C)
    {ε : ℝ≥0}
    (hε : ∀ Φ : Finset (HahnSeries ℝ κ), (∀ φ ∈ Φ, φ ∈ L ∧ φ ≠ 0) → ∃ C' : Chart k κ,
      IsMonomialChart L C' ∧ C'.Dominates C ∧ (∀ φ ∈ Φ, IsAdapted C' φ) ∧
      ∀ (e : C.Idx ≃ C'.Idx) (M : Matrix C.Idx C.Idx L),
        IsLogJacobianMatrix L C C' e M → ε ≤ absVal ((M.det : L) : HahnSeries ℝ κ))
    (l : C.Idx) (h : L) :
    absVal ((logDual hC l h : L) : HahnSeries ℝ κ) * ε ≤ absVal (h : HahnSeries ℝ κ) := by
  by_cases h0 : h = 0
  · simp [h0]
  obtain ⟨C', hC', hd, had, hJ⟩ := hε {(h : HahnSeries ℝ κ)} (by
    simp only [Finset.mem_singleton, forall_eq]
    exact ⟨h.2, fun h' => h0 (Subtype.ext h')⟩)
  have hR' := hC'.toIsRegularLocalChart
  have hhm : IsMonomial C' (h : HahnSeries ℝ κ) := (had _ (Finset.mem_singleton_self _)).1
  obtain ⟨e⟩ := hC.nonempty_idx_equiv hR'
  set M : Matrix C.Idx C.Idx L := Matrix.of fun l m => (ofAmbient L (C.normalizer l))⁻¹ *
    logDual hR' (e m) (ofAmbient L (C.coord l)) with hMdef
  have hM : IsLogJacobianMatrix L C C' e M := isLogJacobianMatrix_logDual hR' e
  have hdet : M.det ≠ 0 := hM.det_ne_zero hC
  -- `d_l = ∑_m (M⁻¹)_{m l} d'_{e m}`
  have hsum : logDual hC l = ∑ m, M⁻¹ m l • logDual hR' (e m) := by
    refine (eq_logDual hC l _ fun i => ?_).symm
    have hent : ∀ m, logDual hR' (e m) (coordIn hC i) = normalizerIn hC i * M i m := fun m => by
      rw [hMdef, Matrix.of_apply, ofAmbient_normalizer hC, ofAmbient_coord hC, ← mul_assoc,
        mul_inv_cancel₀ (normalizerIn_ne_zero hC i), one_mul]
    rw [derivation_sum_apply]
    simp only [Derivation.smul_apply, smul_eq_mul, hent]
    calc ∑ m, M⁻¹ m l * (normalizerIn hC i * M i m)
        = normalizerIn hC i * (M * M⁻¹) i l := by
          rw [Matrix.mul_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun m _ => by ring
      _ = if i = l then normalizerIn hC i else 0 := by
          rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdet), Matrix.one_apply]
          split_ifs <;> simp
  -- `d_l(h) det M = ∑_m adj(M)_{m l} d'_{e m}(h)`
  have hkey : logDual hC l h * M.det = ∑ m, M.adjugate m l * logDual hR' (e m) h := by
    rw [hsum, derivation_sum_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Derivation.smul_apply, smul_eq_mul, Matrix.inv_def, Matrix.smul_apply, smul_eq_mul,
      Ring.inverse_eq_inv']
    field_simp
  have hadj : ∀ m, absVal ((M.adjugate m l : L) : HahnSeries ℝ κ) ≤ 1 := fun m =>
    hR'.model.absVal_le_one (adjugate_mem_of_forall_mem
      (fun a b => Chart.Dominates.logJacobian_mem hC hR' hd a (e b)) m l)
  calc absVal ((logDual hC l h : L) : HahnSeries ℝ κ) * ε
      ≤ absVal ((logDual hC l h : L) : HahnSeries ℝ κ) * absVal ((M.det : L) : HahnSeries ℝ κ) :=
        mul_le_mul_right (hJ e M hM) _
    _ = absVal (((logDual hC l h * M.det : L)) : HahnSeries ℝ κ) := by
        rw [IntermediateField.coe_mul, map_mul]
    _ ≤ absVal (h : HahnSeries ℝ κ) := by
        rw [hkey, IntermediateField.coe_sum]
        refine Valuation.map_sum_le _ fun m _ => ?_
        rw [IntermediateField.coe_mul, map_mul]
        exact (mul_le_mul' (hadj m) (absVal_logDual_le_of_isMonomial hR' (e m) h0 hhm)).trans_eq
          (one_mul _)

/-- **The log-dual derivations and the chart constant.** If `L` has local monomialization, then
`|d_l h| · logJacInf L C ≤ |h|` for every regular local chart `C` of `L`, every log-dual derivation
`d_l` of `C` and every `h ∈ L`. -/
theorem IsRegularLocalChart.absVal_logDual_mul_logJacInf_le (hLM : HasLM L) {C : Chart k κ}
    (hC : IsRegularLocalChart L C) (l : C.Idx) (h : L) :
    absVal ((logDual hC l h : L) : HahnSeries ℝ κ) * Bridge.logJacInf L C ≤
      absVal (h : HahnSeries ℝ κ) :=
  hC.absVal_logDual_mul_le (fun Φ hΦ => by
    obtain ⟨C', hC', hd, -, had⟩ := hLM.exists_dominates_dominates hC hC Φ hΦ
    exact ⟨C', hC', hd, had, fun e M hM =>
      csInf_le (OrderBot.bddBelow _) ⟨C', e, M, hC', hd, hM, rfl⟩⟩) l h

end Singularity.Charts
