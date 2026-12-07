/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.HasseSchmidt

/-!
# The radius of a Hasse-Schmidt map

This file states Definition 18.3.2 of Volume 10. Let `v` be a rank one valuation of a field `K`, written multiplicatively, and `θ` a Hasse-Schmidt map of `K`. The radius of `θ` is

  `r(θ) = sup {Λ > 0 : |θ_m g| Λ^m ≤ |g| for all g ∈ K and m ≥ 0}`,

with `sup ∅ = 0`. It lies in `[0, ∞]`.

## Main definitions

* `Singularity.HasseSchmidtMap.IsIsometricAt v θ Λ`: `|θ_m g| Λ^m ≤ |g|` for all `g` and `m`, the condition of Definition 18.3.2.
* `Singularity.HasseSchmidtMap.radius v θ`: Definition 18.3.2, the radius `r(θ)`.

## Main results

* `Singularity.HasseSchmidtMap.IsIsometricAt.mono`: the set of Definition 18.3.2 is closed downwards.
* `Singularity.HasseSchmidtMap.radius_refl`: the identity has radius `∞`.
* `Singularity.IsApproximateFlow.radius_eq`: an approximate flow of radius `Λ` has radius `Λ` in the sense of Definition 18.3.2. Conditions (F1) and (F3) of Definition 18.3.4 give one direction of Lemma 18.3.5.
-/

open NNReal ENNReal

namespace Singularity

namespace HasseSchmidtMap

variable {K : Type*} [Field K] (v : Valuation K ℝ≥0) (θ : HasseSchmidtMap K)

/-- The condition of Definition 18.3.2 at `Λ`: `|θ_m g| Λ^m ≤ |g|` for all `g ∈ K` and `m ≥ 0`. -/
def IsIsometricAt (Λ : ℝ≥0) : Prop :=
  ∀ (g : K) (m : ℕ), v (θ.coeff m g) * Λ ^ m ≤ v g

/-- Definition 18.3.2, the radius `r(θ) = sup {Λ > 0 : |θ_m g| Λ^m ≤ |g| for all g and m}` of a Hasse-Schmidt map, with `sup ∅ = 0`. -/
noncomputable def radius : ℝ≥0∞ :=
  ⨆ (Λ : ℝ≥0) (_ : 0 < Λ) (_ : θ.IsIsometricAt v Λ), (Λ : ℝ≥0∞)

variable {v θ}

/-- The set of Definition 18.3.2 is closed downwards. -/
theorem IsIsometricAt.mono {Λ Λ' : ℝ≥0} (h : θ.IsIsometricAt v Λ) (hle : Λ' ≤ Λ) :
    θ.IsIsometricAt v Λ' := fun g m =>
  (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le hle m) zero_le).trans (h g m)

/-- Every `Λ` with `|θ_m g| Λ^m ≤ |g|` for all `g` and `m` is at most the radius. -/
theorem le_radius {Λ : ℝ≥0} (h : θ.IsIsometricAt v Λ) : (Λ : ℝ≥0∞) ≤ θ.radius v := by
  rcases eq_or_ne Λ 0 with rfl | hΛ
  · simp
  · exact le_iSup₂_of_le (f := fun Λ (_ : 0 < Λ) => ⨆ _ : θ.IsIsometricAt v Λ, (Λ : ℝ≥0∞)) Λ
      (pos_iff_ne_zero.2 hΛ) (le_iSup_of_le h le_rfl)

/-- The radius is at most `R` if every `Λ > 0` of the set of Definition 18.3.2 is at most `R`. -/
theorem radius_le {R : ℝ≥0∞} (h : ∀ Λ : ℝ≥0, 0 < Λ → θ.IsIsometricAt v Λ → (Λ : ℝ≥0∞) ≤ R) :
    θ.radius v ≤ R :=
  iSup₂_le fun Λ hΛ => iSup_le (h Λ hΛ)

variable (v) in
/-- The identity has radius `∞`: its coefficients `θ_m` with `m ≥ 1` are `0`. -/
theorem radius_refl : (refl K).radius v = ⊤ :=
  ENNReal.eq_top_of_forall_nnreal_le fun Λ => le_radius fun g m => by
    rw [refl_coeff]
    split_ifs with hm
    · simp [hm]
    · simp

end HasseSchmidtMap

/-- An approximate flow of radius `Λ` has radius `Λ` in the sense of Definition 18.3.2. By (F1), `Λ` lies in the set of the definition. By (F3), a larger `Λ'` does not: for `Λ < Λ₂ < Λ'` there are `g ≠ 0` and `m > 0` with `|g| ≤ |θ_m g| Λ₂^m < |θ_m g| Λ'^m`. -/
theorem IsApproximateFlow.radius_eq {K : Type*} [Field K] {v : Valuation K ℝ≥0}
    {θ : K →+* PowerSeries K} {Λ : ℝ≥0} (h : IsApproximateFlow v θ Λ) :
    h.toHasseSchmidtMap.radius v = Λ := by
  refine le_antisymm (HasseSchmidtMap.radius_le fun Λ' _ hΛ' => ?_) (HasseSchmidtMap.le_radius ?_)
  · refine ENNReal.coe_le_coe.2 (not_lt.1 fun hlt => ?_)
    obtain ⟨Λ₂, h₂, h₂'⟩ := exists_between hlt
    obtain ⟨g, hg, m, hm, hle⟩ := h.sharp Λ₂ h₂
    have hpos : 0 < v (PowerSeries.coeff m (θ g)) := by
      by_contra h0
      rw [not_lt, nonpos_iff_eq_zero] at h0
      rw [h0, zero_mul, nonpos_iff_eq_zero, map_eq_zero] at hle
      exact hg hle
    have := hΛ' g m
    have hlt' : Λ₂ ^ m < Λ' ^ m := pow_lt_pow_left₀ h₂' zero_le hm.ne'
    exact absurd this (not_le.2 (hle.trans_lt (mul_lt_mul_of_pos_left hlt' hpos)))
  · intro g m
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [pow_zero, mul_one, HasseSchmidtMap.coeff_zero_apply]
    rcases eq_or_ne g 0 with rfl | hg
    · simp
    exact (h.lt g hg m hm).le

end Singularity
