/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.FieldTheory.SeparableDegree
import Singularity.Flows.Proof.Action.LevelCurve
import Singularity.Flows.Proof.Level.DeckPointSup
import Singularity.Flows.Proof.Level.TowerQuotient
import Singularity.Flows.Proof.PBasis.FibreConjugate
import Singularity.Flows.Proof.PBasis.FibreSeparation
import Singularity.Flows.Proof.PBasis.SeparatedBasis
import Singularity.Flows.Proof.Polydisc.SeparableZero

/-!
# The field of a point of the fibre through the origin

This file is part (v) of the first-break lemma M2 of item F25 of the plan for Statement F (issue
#1434). Let `b` be a point of the open unit polydisc on the fibre of the base map `β` of level data
through `0`. Then `H = K'(b)` is a finite separable closed extension of `K'`. If moreover every
nonzero point of that fibre has a coordinate of absolute value at least that of the largest
coordinate `b_{m₀} ≠ 0` of `b`, then the `p`-basis `u` of `K'` stays an orthonormal `p`-basis
of `H`.

## Main results

* `Singularity.Model.LevelData.adjoin_fibre`: `K'(b)` is finite, separable and closed over `K'`.
* `Singularity.Model.LevelData.algHom_eq_of_close_fibre`: embeddings of `K'(b)` over `K'` that are
  `ρ`-close on `b` agree.
* `Singularity.Model.LevelData.isOrthonormalPBasis_adjoin_fibre`: `u` is an orthonormal `p`-basis
  of `K'(b)`.

## Proof

The coefficients of `β` lie in the closed field `K'`, and the rescaled family
`s_m (β_m - β_m(0))` has integral coefficients, a Jacobian of constant absolute value and the zero
`b`, so `separable_adjoin_of_valueAt_eq_zero` applies. Embeddings over `K'` are isometric and send
`b` into the fibre through `0`, whose points are `ρ`-separated by Theorem H
(`LevelData.exists_le_sub_of_fibre`, over `P` itself as a big extension), which gives the
rigidity that `IsOrthonormalPBasis.adjoin_of_separated` needs.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by
Bhargav Bhatt and János Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See
NOTICE.md.
-/

open MvPowerSeries NNReal Singularity.Polydisc

universe u

noncomputable section

namespace Singularity

namespace Model

open Hull

variable {k K P : Type u} [Field k] [Field K] [Field P] [Algebra k K] [Algebra k P] {p : ℕ}
  [ExpChar P p] {w : Valuation P ℝ≥0} {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ}
  {hj : j ≤ n} {κ : QuotientKind} [Fact p.Prime] [CharP P p] (Y : LevelData p w η t j hj κ)
  {b : Fin j → P}

omit [Fact p.Prime] [CharP P p] in
private theorem LevelData.exists_valuation_K' : ∃ x ∈ Y.T.K', w x ≠ 0 ∧ w x ≠ 1 := by
  obtain ⟨x, hx, hxw⟩ := Y.T.exists_valuation_eq 2
  exact ⟨x, Y.T.P₀_le hx, by rw [hxw]; norm_num, by rw [hxw]; norm_num⟩

omit [Fact p.Prime] [CharP P p] in
private theorem LevelData.valuation_coeff_β_le (m : Fin j) (e : Fin j →₀ ℕ) :
    w (coeff e (Y.β m)) ≤ w (η (t (Fin.castLE hj m))) := by
  rw [Y.β_eq m (Y.map_t_mem_K' m)]
  exact Y.valuation_coeff_tay'_le _ e

/-- **The field of a fibre point.** For a point `b` of the open unit polydisc on the fibre of `β`
through `0`, the field `K'(b)` is finite, separable and closed over `K'`. -/
theorem LevelData.adjoin_fibre (hJ : HasConstantNorm w (jacobian Y.β))
    (hb : InOpenUnitPolydisc w b) (hfib : ∀ m, valueAt w b (Y.β m) = valueAt w 0 (Y.β m)) :
    FiniteDimensional Y.T.K' (IntermediateField.adjoin Y.T.K' (Set.range b)) ∧
      Algebra.IsSeparable Y.T.K' (IntermediateField.adjoin Y.T.K' (Set.range b)) ∧
      IsValuedClosed w
        ((IntermediateField.adjoin Y.T.K' (Set.range b) : IntermediateField Y.T.K' P) : Set P) := by
  classical
  have hP := Y.T.isLarge
  set x : Fin j → P := fun m => η (t (Fin.castLE hj m))
  set s : Fin j → P := fun m => if x m = 0 then 1 else (x m)⁻¹
  have hs0 : ∀ m, s m ≠ 0 := fun m => by
    simp only [s]
    split_ifs with h
    exacts [one_ne_zero, inv_ne_zero h]
  have hc : ∀ m, constantCoeff (Y.β m) ∈ Y.T.K' := fun m =>
    coeff_zero_eq_constantCoeff_apply (Y.β m) ▸ Y.coeff_β_mem m 0
  have hB : ∀ m e, w (coeff e (Y.β m - C (constantCoeff (Y.β m)))) ≤ w (x m) := fun m e => by
    rw [map_sub, coeff_C]
    split_ifs with he
    · rw [he, coeff_zero_eq_constantCoeff_apply, sub_self, map_zero]
      exact zero_le ..
    · rw [sub_zero]
      exact Y.valuation_coeff_β_le m e
  have hjac : jacobian (fun m => s m • (Y.β m - C (constantCoeff (Y.β m)))) =
      C (∏ m, s m) * jacobian Y.β := by
    rw [map_prod, jacobian, jacobian, ← Matrix.det_mul_column]
    congr 1
    ext m l
    simp [smul_eq_C_mul]
  refine separable_adjoin_of_valueAt_eq_zero hP.isSphericallyComplete hP.surjective
    Y.T.isValuedClosed_K' Y.exists_valuation_K'
    (f := fun m => s m • (Y.β m - C (constantCoeff (Y.β m)))) (fun m e => ?_) (fun m e => ?_) ?_
    hb fun m => ?_
  · rw [coeff_smul, map_sub, coeff_C]
    refine mul_mem ?_ (sub_mem (Y.coeff_β_mem m e) ?_)
    · simp only [s]
      split_ifs
      exacts [one_mem _, inv_mem (Y.map_t_mem_K' m)]
    · split_ifs
      exacts [hc m, zero_mem _]
  · rw [coeff_smul, map_mul]
    simp only [s]
    split_ifs with hx
    · rw [map_one, one_mul]
      exact (hB m e).trans (by rw [hx, map_zero]; exact zero_le ..)
    · calc w (x m)⁻¹ * w _ ≤ w (x m)⁻¹ * w (x m) :=
          mul_le_mul_of_nonneg_left (hB m e) (zero_le ..)
        _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hx, map_one]
  · rw [hjac]
    exact (hasConstantNorm_C (Finset.prod_ne_zero_iff.2 fun m _ => hs0 m)).mul hJ
  · have h := ((hasValueAt_valueAt hP.isSphericallyComplete (Y.valuation_coeff_β_le m) hb).sub_C
      (constantCoeff (Y.β m))).C_mul (s m)
    rw [hfib m, (hasValueAt_zero _).valueAt_eq, sub_self, mul_zero, ← smul_eq_C_mul] at h
    exact h.valueAt_eq

/-- **Rigidity of embeddings on a fibre point.** If every nonzero point of the fibre of `β`
through `0` has a coordinate of absolute value at least `ρ`, two embeddings of `K'(b)` over `K'`
that are `ρ`-close on `b` agree. -/
theorem LevelData.algHom_eq_of_close_fibre (hJ : HasConstantNorm w (jacobian Y.β))
    (hb : InOpenUnitPolydisc w b) (hfib : ∀ m, valueAt w b (Y.β m) = valueAt w 0 (Y.β m))
    {ρ : ℝ≥0} (hmin : ∀ y : Fin j → P, InOpenUnitPolydisc w y → y ≠ 0 →
      (∀ m, valueAt w y (Y.β m) = valueAt w 0 (Y.β m)) → ∃ m, ρ ≤ w (y m))
    (τ τ' : IntermediateField.adjoin Y.T.K' (Set.range b) →ₐ[Y.T.K'] P)
    (h : ∀ m, w (τ ⟨b m, IntermediateField.subset_adjoin _ _ ⟨m, rfl⟩⟩ -
      τ' ⟨b m, IntermediateField.subset_adjoin _ _ ⟨m, rfl⟩⟩) < ρ) : τ = τ' := by
  have hP := Y.T.isLarge
  have hsc := hP.isSphericallyComplete
  have := (Y.adjoin_fibre hJ hb hfib).1
  have : Algebra.IsAlgebraic Y.T.K' (IntermediateField.adjoin Y.T.K' (Set.range b)) :=
    Algebra.IsAlgebraic.of_finite _ _
  have hβ0 : ∀ m, valueAt w 0 (Y.β m) = constantCoeff (Y.β m) := fun m =>
    (hasValueAt_zero _).valueAt_eq
  refine algHom_eq_of_separated (Z := {x | InOpenUnitPolydisc w x ∧
    ∀ m, valueAt w x (Y.β m) = valueAt w 0 (Y.β m)}) (fun x hx y hy hxy => ?_) (fun σ => ?_) τ τ' h
  · by_contra hne
    obtain ⟨m, hm⟩ := Y.exists_le_sub_of_fibre (BigIsometricExtension.self hP) (ρ := ρ) hmin hy.1
      hx.1 (fun m => (hx.2 m).trans (hy.2 m).symm) hne
    exact (hxy m).not_ge hm
  · have hσ := algHom_mem_fibre σ (Polydisc.IsValuedClosed.valuation_algHom_apply
      Y.T.isValuedClosed_K' hsc Y.exists_valuation_K' σ) Y.coeff_β_mem
      (z := fun m => ⟨b m, IntermediateField.subset_adjoin _ _ ⟨m, rfl⟩⟩) hb fun m => by
        rw [← hβ0, ← hfib]
        exact hasValueAt_valueAt hsc (Y.valuation_coeff_β_le m) hb
    exact ⟨hσ.1, fun m => by rw [(hσ.2 m).valueAt_eq, hβ0]⟩

/-- **The `p`-basis of a fibre point field.** For a point `b` of the fibre of `β` through `0`
whose largest coordinate `b_{m₀} ≠ 0` bounds every nonzero point of that fibre from below, the
`p`-basis `u` of `K'` is an orthonormal `p`-basis of `K'(b)`. -/
theorem LevelData.isOrthonormalPBasis_adjoin_fibre (hJ : HasConstantNorm w (jacobian Y.β))
    (hb : InOpenUnitPolydisc w b) (hfib : ∀ m, valueAt w b (Y.β m) = valueAt w 0 (Y.β m))
    {m₀ : Fin j} (hm₀ : ∀ m, w (b m) ≤ w (b m₀)) (hb₀ : b m₀ ≠ 0)
    (hmin : ∀ y : Fin j → P, InOpenUnitPolydisc w y → y ≠ 0 →
      (∀ m, valueAt w y (Y.β m) = valueAt w 0 (Y.β m)) → ∃ m, w (b m₀) ≤ w (y m)) :
    IsOrthonormalPBasis p (w.comap (IntermediateField.adjoin Y.T.K' (Set.range b)).val.toRingHom)
      (algebraMap Y.T.K' (IntermediateField.adjoin Y.T.K' (Set.range b)) ∘ Y.T.u) := by
  have hP := Y.T.isLarge
  have := hP.isAlgClosed
  have := (Y.adjoin_fibre hJ hb hfib).2.1
  exact IsOrthonormalPBasis.adjoin_of_separated hP.isSphericallyComplete Y.T.isValuedClosed_K'
    Y.exists_valuation_K' hb₀ hm₀
    (fun m => IntermediateField.isSeparable_of_mem_isSeparable Y.T.K' P
      (IntermediateField.subset_adjoin Y.T.K' (Set.range b) ⟨m, rfl⟩))
    (Y.algHom_eq_of_close_fibre hJ hb hfib hmin) Y.T.isOrthonormalPBasis_u

end Model

end Singularity
