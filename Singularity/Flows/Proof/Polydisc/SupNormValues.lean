/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Level.SupValue
import Singularity.Flows.Proof.Polydisc.NormEval

/-!
# Sup norms from values, in the language of norms

For the proof of Statement F (issue #1434), let `K` be an ultrametric normed field that is a large
valued field for its norm valuation. The sup norm of a bounded series in finitely many variables is
then the supremum of the norms of its values on the open unit polydisc, and a bounded series that
vanishes there is `0`. Separately, over a complete ultrametric field a restricted series `ψ` with a
restricted inverse has `‖ψ(a)‖ = |ψ| = ‖ψ(0)‖` at every point `a` of the closed unit polydisc.

## Main results

* `Singularity.Polydisc.exists_lt_norm_eval`: below the sup norm there is the norm of a value at a
  point of the open unit polydisc.
* `Singularity.Polydisc.eq_zero_of_forall_eval_eq_zero`: a bounded series that vanishes on the open
  unit polydisc is `0`.
* `Singularity.Polydisc.supNorm_eq_iSup_norm_eval`: the sup norm is the supremum of the norms of
  the values on the open unit polydisc.
* `Singularity.Polydisc.norm_eval_eq_norm_constantCoeff`: a unit `ψ` of the restricted series has
  `‖ψ(a)‖ = ‖ψ(0)‖` on the closed unit polydisc.

## Proof

The first three results are the valuation statements of `Level/SupValue.lean` for the norm
valuation, translated by `unitNorm_valuation`, `isUnitBounded_valuation_iff`,
`inOpenUnitPolydisc_valuation_iff` and `valueAt_valuation`. For a unit `ψ` with inverse `φ`, both
`‖ψ(a)‖ ‖φ(a)‖` and `|ψ| |φ|` are `1`, while `‖ψ(a)‖ ≤ |ψ|` and `‖φ(a)‖ ≤ |φ|`, so both
inequalities are equalities.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries

noncomputable section

namespace Singularity.Polydisc

variable {K σ : Type*} [NormedField K] [IsUltrametricDist K]

section Large

variable {k : Type*} [Field k] [Algebra k K] [Fintype σ] {f : MvPowerSeries σ K}
  (hK : IsLargeValuedField k (NormedField.valuation (K := K)))
include hK

/-- **Sup norms are sups of values.** Over a large valued field, below the sup norm of a bounded
series in finitely many variables lies the norm of its value at a point of the open unit
polydisc. -/
theorem exists_lt_norm_eval (hf : IsBoundedSeries f) {M : ℝ} (hM : M < supNorm f) :
    ∃ z : σ → K, (∀ i, ‖z i‖ < 1) ∧ M < ‖eval z f‖ := by
  rw [← unitNorm_valuation] at hM
  obtain ⟨z, hz, y, hy, hMy⟩ :=
    exists_lt_valuation_hasValueAt hK (isUnitBounded_valuation_iff.2 hf) hM
  refine ⟨z, inOpenUnitPolydisc_valuation_iff.1 hz, ?_⟩
  rw [← valueAt_valuation, hy.valueAt_eq]
  rwa [NormedField.valuation_apply, coe_nnnorm] at hMy

/-- Over a large valued field, a bounded series in finitely many variables whose values on the open
unit polydisc are all `0` is `0`. -/
theorem eq_zero_of_forall_eval_eq_zero (hf : IsBoundedSeries f)
    (h : ∀ z : σ → K, (∀ i, ‖z i‖ < 1) → eval z f = 0) : f = 0 := by
  by_contra hne
  obtain ⟨u, hu⟩ : ∃ u, coeff u f ≠ 0 := by
    by_contra! h'
    exact hne (MvPowerSeries.ext fun u => by rw [h' u, map_zero])
  obtain ⟨z, hz, hlt⟩ :=
    exists_lt_norm_eval hK hf ((norm_pos_iff.2 hu).trans_le (norm_coeff_le_supNorm hf u))
  rw [h z hz, norm_zero] at hlt
  exact lt_irrefl _ hlt

/-- Over a large valued field, the sup norm of a bounded series in finitely many variables is the
supremum of the norms of its values at the points of the open unit polydisc. -/
theorem supNorm_eq_iSup_norm_eval (hf : IsBoundedSeries f) :
    supNorm f = ⨆ z : {z : σ → K // ∀ i, ‖z i‖ < 1}, ‖eval z.1 f‖ := by
  have hle : ∀ z : {z : σ → K // ∀ i, ‖z i‖ < 1}, ‖eval z.1 f‖ ≤ supNorm f := fun z =>
    norm_eval_le_supNorm (fun i => (z.2 i).le) hf
  have : Nonempty {z : σ → K // ∀ i, ‖z i‖ < 1} := ⟨⟨0, fun i => by simp⟩⟩
  refine le_antisymm (le_of_forall_lt fun c hc => ?_) (ciSup_le hle)
  obtain ⟨z, hz, hlt⟩ := exists_lt_norm_eval hK hf hc
  exact hlt.trans_le (le_ciSup ⟨supNorm f, Set.forall_mem_range.2 hle⟩ ⟨z, hz⟩)

end Large

section Unit

variable [CompleteSpace K] [Finite σ]

/-- If `ψ φ = 1` for restricted `ψ` and `φ`, then `‖ψ(a)‖ = |ψ|` at every point `a` of the closed
unit polydisc. -/
theorem norm_eval_eq_supNorm_of_mul_eq_one {ψ φ : MvPowerSeries σ K}
    (hψ : IsRestrictedSeries ψ) (hφ : IsRestrictedSeries φ) (h : ψ * φ = 1) {a : σ → K}
    (ha : ∀ i, ‖a i‖ ≤ 1) : ‖eval a ψ‖ = supNorm ψ := by
  have hψB := IsRestrictedSeries.isBoundedSeries hψ
  have hφB := IsRestrictedSeries.isBoundedSeries hφ
  have hval : ‖eval a ψ‖ * ‖eval a φ‖ = 1 := by
    rw [← norm_mul, ← eval_mul one_radius_pos hψ hφ (mem_polydisc.2 ha), h, eval_one, norm_one]
  have hsup : supNorm ψ * supNorm φ = 1 := by
    rw [← supNorm_mul hψB hφB, h, supNorm_one]
  have hpos : 0 < ‖eval a φ‖ := lt_of_le_of_ne (norm_nonneg _) fun h0 => by
    rw [← h0, mul_zero] at hval
    exact zero_ne_one hval
  refine le_antisymm (norm_eval_le_supNorm ha hψB) (le_of_mul_le_mul_right ?_ hpos)
  -- `|ψ| ‖φ(a)‖ ≤ |ψ| |φ| = 1 = ‖ψ(a)‖ ‖φ(a)‖`
  rw [hval, ← hsup]
  exact mul_le_mul_of_nonneg_left (norm_eval_le_supNorm ha hφB) (supNorm_nonneg ψ)

/-- **Values of units.** If `ψ φ = 1` for restricted `ψ` and `φ`, then at every point `b` of the
closed unit polydisc `‖ψ(b)‖` is the norm of the constant term of `ψ`. -/
theorem norm_eval_eq_norm_constantCoeff {ψ φ : MvPowerSeries σ K}
    (hψ : IsRestrictedSeries ψ) (hφ : IsRestrictedSeries φ) (h : ψ * φ = 1)
    {b : σ → K} (hb : ∀ i, ‖b i‖ ≤ 1) : ‖eval b ψ‖ = ‖constantCoeff ψ‖ := by
  rw [norm_eval_eq_supNorm_of_mul_eq_one hψ hφ h hb, ← eval_zero_point,
    norm_eval_eq_supNorm_of_mul_eq_one hψ hφ h fun i => by simp]

end Unit

end Singularity.Polydisc
