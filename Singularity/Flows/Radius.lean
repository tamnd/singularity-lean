/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Singularity.Flows.HasseSchmidt

/-!
# The radius of a Hasse-Schmidt map

This file states Definition 18.3.2 of Volume 10 and proves Lemmas 18.3.3 and 18.3.5. Let `v` be a rank one valuation of a field `K`, written multiplicatively, and `θ` a Hasse-Schmidt map of `K`. The radius of `θ` is

  `r(θ) = sup {Λ > 0 : |θ_m g| Λ^m ≤ |g| for all g ∈ K and m ≥ 0}`,

with `sup ∅ = 0`. It lies in `[0, ∞]`. By Lemma 18.3.3 it is `σ(θ)⁻¹`, where

  `σ(θ) = sup_{g ≠ 0, m ≥ 1} (|θ_m g| / |g|)^{1/m}`,

with `0⁻¹ = ∞` and `∞⁻¹ = 0`. By Lemma 18.3.5, conditions (F1) and (F3) of an approximate flow of radius `Λ` say exactly that the radius is `Λ` and that `σ(θ)` is not attained.

## Main definitions

* `Singularity.HasseSchmidtMap.IsIsometricAt v θ Λ`: `|θ_m g| Λ^m ≤ |g|` for all `g` and `m`, the condition of Definition 18.3.2.
* `Singularity.HasseSchmidtMap.radius v θ`: Definition 18.3.2, the radius `r(θ)`.
* `Singularity.HasseSchmidtMap.sigma v θ`: the quantity `σ(θ)` of Lemma 18.3.3.

## Main results

* `Singularity.HasseSchmidtMap.IsIsometricAt.mono`: the set of Definition 18.3.2 is closed downwards.
* `Singularity.HasseSchmidtMap.radius_refl`: the identity has radius `∞`.
* `Singularity.HasseSchmidtMap.radius_eq_of_ringEquiv`: an isomorphism that carries one absolute value and Hasse-Schmidt map to another preserves the radius.
* `Singularity.HasseSchmidtMap.isIsometricAt_iff`: Lemma 18.3.3, for `Λ > 0` the condition of Definition 18.3.2 holds at `Λ` if and only if `σ(θ) ≤ Λ⁻¹`.
* `Singularity.HasseSchmidtMap.radius_spec`: Lemma 18.3.3, `r(θ) = σ(θ)⁻¹`.
* `Singularity.HasseSchmidtMap.radius_eq_top_iff`: Lemma 18.3.3, the radius is `∞` exactly when `θ_m = 0` for all `m ≥ 1`.
* `Singularity.HasseSchmidtMap.isIsometricAt_radius`: Lemma 18.3.3, a positive finite radius belongs to the set of Definition 18.3.2.
* `Singularity.HasseSchmidtMap.isIsometricAt_of_le_radius`: Lemma 18.3.3, every `Λ > 0` up to the radius belongs to the set of Definition 18.3.2.
* `Singularity.HasseSchmidtMap.isApproxFlow_radius_iff`: Lemma 18.3.5, for `Λ > 0` conditions (F1) and (F3) of Definition 18.3.4 hold if and only if `r(θ) = Λ` and no pair `(g, m)` attains `σ(θ)`.
* `Singularity.IsApproximateFlow.radius_eq`: an approximate flow of radius `Λ` has radius `Λ` in the sense of Definition 18.3.2.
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

/-- The quantity `σ(θ) = sup_{g ≠ 0, m ≥ 1} (|θ_m g| / |g|)^{1/m}` of Lemma 18.3.3, in `[0, ∞]`. -/
noncomputable def sigma : ℝ≥0∞ :=
  ⨆ (g : K) (_ : g ≠ 0) (m : ℕ) (_ : 0 < m), (((v (θ.coeff m g) / v g) ^ (m : ℝ)⁻¹ : ℝ≥0) : ℝ≥0∞)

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

/-- For `Λ > 0`, `g ≠ 0` and `m ≥ 1`, `(|θ_m g| / |g|)^{1/m} ≤ Λ⁻¹` if and only if `|θ_m g| Λ^m ≤ |g|`. -/
theorem rpow_le_inv_iff {Λ : ℝ≥0} (hΛ : 0 < Λ) {g : K} (hg : g ≠ 0) {m : ℕ} (hm : 0 < m) :
    (v (θ.coeff m g) / v g) ^ (m : ℝ)⁻¹ ≤ Λ⁻¹ ↔ v (θ.coeff m g) * Λ ^ m ≤ v g := by
  rw [NNReal.rpow_inv_le_iff (Nat.cast_pos.2 hm), NNReal.rpow_natCast,
    div_le_iff₀ (pos_iff_ne_zero.2 ((v.ne_zero_iff).2 hg)), inv_pow,
    le_inv_mul_iff₀ (pow_pos hΛ m), mul_comm]

/-- For `Λ > 0`, `g ≠ 0` and `m ≥ 1`, `(|θ_m g| / |g|)^{1/m} < Λ⁻¹` if and only if `|θ_m g| Λ^m < |g|`. -/
theorem rpow_lt_inv_iff {Λ : ℝ≥0} (hΛ : 0 < Λ) {g : K} (hg : g ≠ 0) {m : ℕ} (hm : 0 < m) :
    (v (θ.coeff m g) / v g) ^ (m : ℝ)⁻¹ < Λ⁻¹ ↔ v (θ.coeff m g) * Λ ^ m < v g := by
  rw [NNReal.rpow_inv_lt_iff (Nat.cast_pos.2 hm), NNReal.rpow_natCast,
    div_lt_iff₀ (pos_iff_ne_zero.2 ((v.ne_zero_iff).2 hg)), inv_pow,
    lt_inv_mul_iff₀ (pow_pos hΛ m), mul_comm]

/-- Each `(|θ_m g| / |g|)^{1/m}` with `g ≠ 0` and `m ≥ 1` is at most `σ(θ)`. -/
theorem rpow_le_sigma {g : K} (hg : g ≠ 0) {m : ℕ} (hm : 0 < m) :
    (((v (θ.coeff m g) / v g) ^ (m : ℝ)⁻¹ : ℝ≥0) : ℝ≥0∞) ≤ θ.sigma v :=
  le_iSup_of_le g <| le_iSup_of_le hg <| le_iSup_of_le m <| le_iSup_of_le hm le_rfl

/-- **Lemma 18.3.3.** For `Λ > 0`, `|θ_m g| Λ^m ≤ |g|` holds for all `g` and `m` if and only if `σ(θ) ≤ Λ⁻¹`. So the set of Definition 18.3.2 is empty if `σ(θ) = ∞`, all of `(0, ∞)` if `σ(θ) = 0`, and `(0, σ(θ)⁻¹]` otherwise. -/
theorem isIsometricAt_iff {Λ : ℝ≥0} (hΛ : 0 < Λ) :
    θ.IsIsometricAt v Λ ↔ θ.sigma v ≤ (Λ : ℝ≥0∞)⁻¹ := by
  simp only [sigma, iSup_le_iff, ← ENNReal.coe_inv hΛ.ne', ENNReal.coe_le_coe]
  refine ⟨fun h g hg m hm => (rpow_le_inv_iff hΛ hg hm).2 (h g m), fun h g m => ?_⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [pow_zero, mul_one, coeff_zero_apply]
  rcases eq_or_ne g 0 with rfl | hg
  · simp
  exact (rpow_le_inv_iff hΛ hg hm).1 (h g hg m hm)

/-- **Lemma 18.3.3**, the radius: `r(θ) = σ(θ)⁻¹`, with `0⁻¹ = ∞` and `∞⁻¹ = 0`. -/
theorem radius_spec : θ.radius v = (θ.sigma v)⁻¹ := by
  refine le_antisymm (radius_le fun Λ hΛ h => ?_)
    (ENNReal.le_of_forall_pos_nnreal_lt fun Λ hΛ hlt => le_radius ?_)
  · exact ENNReal.le_inv_iff_le_inv.2 ((isIsometricAt_iff hΛ).1 h)
  · exact (isIsometricAt_iff hΛ).2 (ENNReal.le_inv_iff_le_inv.1 hlt.le)

/-- **Lemma 18.3.3**: every `Λ > 0` up to the radius belongs to the set of Definition 18.3.2. -/
theorem isIsometricAt_of_le_radius {Λ : ℝ≥0} (hΛ : 0 < Λ) (h : (Λ : ℝ≥0∞) ≤ θ.radius v) :
    θ.IsIsometricAt v Λ := by
  rw [radius_spec] at h
  exact (isIsometricAt_iff hΛ).2 (ENNReal.le_inv_iff_le_inv.1 h)

/-- **Lemma 18.3.3**, the case `S = (0, ∞)`: the radius is `∞` exactly when `θ_m = 0` for all `m ≥ 1`, that is when `θ` is the identity. -/
theorem radius_eq_top_iff : θ.radius v = ⊤ ↔ ∀ m, 0 < m → ∀ g, θ.coeff m g = 0 := by
  rw [radius_spec, ENNReal.inv_eq_top]
  simp only [sigma, ENNReal.iSup_eq_zero, ENNReal.coe_eq_zero]
  refine ⟨fun h m hm g => ?_, fun h g _ m hm => ?_⟩
  · rcases eq_or_ne g 0 with rfl | hg
    · exact map_zero _
    have h1 := h g hg m hm
    rw [NNReal.rpow_eq_zero_iff] at h1
    exact v.zero_iff.1 ((div_eq_zero_iff.1 h1.1).resolve_right ((v.ne_zero_iff).2 hg))
  · rw [h m hm g, map_zero, zero_div, NNReal.zero_rpow (inv_ne_zero (Nat.cast_ne_zero.2 hm.ne'))]

/-- **Lemma 18.3.3**: a positive finite radius is attained, in the sense that `|θ_m g| r(θ)^m ≤ |g|` for all `g` and `m`. -/
theorem isIsometricAt_radius (h0 : 0 < θ.radius v) (ht : θ.radius v ≠ ⊤) :
    θ.IsIsometricAt v (θ.radius v).toNNReal := by
  rw [isIsometricAt_iff (ENNReal.toNNReal_pos h0.ne' ht), ENNReal.coe_toNNReal ht, radius_spec,
    inv_inv]

variable (v) in
/-- The identity has radius `∞`: its coefficients `θ_m` with `m ≥ 1` are `0`. -/
theorem radius_refl : (refl K).radius v = ⊤ :=
  ENNReal.eq_top_of_forall_nnreal_le fun Λ => le_radius fun g m => by
    rw [refl_coeff]
    split_ifs with hm
    · simp [hm]
    · simp

/-- The radius does not change under an isomorphism: if a ring isomorphism `e : K → K'` carries the absolute value `v` to `v'` and the coefficients of `θ` to those of `θ'`, then `θ'` and `θ` have the same radius. -/
theorem radius_eq_of_ringEquiv {K' : Type*} [Field K'] {v' : Valuation K' ℝ≥0}
    {θ' : HasseSchmidtMap K'} (e : K ≃+* K') (hv : ∀ g, v' (e g) = v g)
    (hθ : ∀ m g, θ'.coeff m (e g) = e (θ.coeff m g)) : θ'.radius v' = θ.radius v := by
  have h : ∀ Λ, θ'.IsIsometricAt v' Λ ↔ θ.IsIsometricAt v Λ := fun Λ =>
    ⟨fun h g m => by simpa only [hθ, hv] using h (e g) m, fun h g m => by
      obtain ⟨g, rfl⟩ := e.surjective g
      simpa only [hθ, hv] using h g m⟩
  simp only [radius, h]

/-- **Lemma 18.3.5.** For `Λ > 0`, conditions (F1) and (F3) of Definition 18.3.4 hold if and only if the radius is `Λ` and no pair `(g, m)` with `g ≠ 0` and `m ≥ 1` attains the supremum `σ(θ)`. Condition (F1) says that every `(|θ_m g| / |g|)^{1/m}` is less than `Λ⁻¹`, and (F3) says that `σ(θ) ≥ Λ⁻¹`. -/
theorem isApproxFlow_radius_iff {Λ : ℝ≥0} (hΛ : 0 < Λ) :
    ((∀ g : K, g ≠ 0 → ∀ m : ℕ, 0 < m → v (θ.coeff m g) * Λ ^ m < v g) ∧
        ∀ Λ₁ : ℝ≥0, Λ < Λ₁ → ∃ g : K, g ≠ 0 ∧ ∃ m : ℕ, 0 < m ∧ v g ≤ v (θ.coeff m g) * Λ₁ ^ m) ↔
      θ.radius v = Λ ∧ ∀ g : K, g ≠ 0 → ∀ m : ℕ, 0 < m →
        (((v (θ.coeff m g) / v g) ^ (m : ℝ)⁻¹ : ℝ≥0) : ℝ≥0∞) ≠ θ.sigma v := by
  have hge {Λ₁ : ℝ≥0} (h₁ : 0 < Λ₁) {g : K} (hg : g ≠ 0) {m : ℕ} (hm : 0 < m) :
      Λ₁⁻¹ ≤ (v (θ.coeff m g) / v g) ^ (m : ℝ)⁻¹ ↔ v g ≤ v (θ.coeff m g) * Λ₁ ^ m := by
    rw [← not_lt, rpow_lt_inv_iff h₁ hg hm, not_lt]
  have hΛ' : (Λ : ℝ≥0∞)⁻¹ = ((Λ⁻¹ : ℝ≥0) : ℝ≥0∞) := (ENNReal.coe_inv hΛ.ne').symm
  rw [radius_spec, inv_eq_iff_eq_inv]
  constructor
  · rintro ⟨h1, h3⟩
    have hσ : θ.sigma v = (Λ : ℝ≥0∞)⁻¹ := by
      refine le_antisymm ((isIsometricAt_iff hΛ).1 fun g m => ?_)
        (ENNReal.le_of_forall_pos_nnreal_lt fun r hr hlt => ?_)
      · rcases Nat.eq_zero_or_pos m with rfl | hm
        · rw [pow_zero, mul_one, coeff_zero_apply]
        rcases eq_or_ne g 0 with rfl | hg
        · simp
        exact (h1 g hg m hm).le
      · rw [hΛ', ENNReal.coe_lt_coe] at hlt
        obtain ⟨g, hg, m, hm, hgm⟩ := h3 r⁻¹ ((lt_inv_comm₀ hr hΛ).1 hlt)
        refine le_trans ?_ (rpow_le_sigma hg hm)
        rw [ENNReal.coe_le_coe, ← inv_inv r]
        exact (hge (inv_pos.2 hr) hg hm).2 hgm
    refine ⟨hσ, fun g hg m hm => ne_of_lt ?_⟩
    rw [hσ, hΛ', ENNReal.coe_lt_coe]
    exact (rpow_lt_inv_iff hΛ hg hm).2 (h1 g hg m hm)
  · rintro ⟨hσ, hna⟩
    refine ⟨fun g hg m hm => (rpow_lt_inv_iff hΛ hg hm).1 ?_, fun Λ₁ h₁ => ?_⟩
    · have := lt_of_le_of_ne (rpow_le_sigma hg hm) (hna g hg m hm)
      rwa [hσ, hΛ', ENNReal.coe_lt_coe] at this
    · have : ((Λ₁⁻¹ : ℝ≥0) : ℝ≥0∞) < θ.sigma v := by
        rw [hσ, hΛ', ENNReal.coe_lt_coe]
        exact (inv_lt_inv₀ (hΛ.trans h₁) hΛ).2 h₁
      simp only [sigma, lt_iSup_iff] at this
      obtain ⟨g, hg, m, hm, hlt⟩ := this
      exact ⟨g, hg, m, hm, (hge (hΛ.trans h₁) hg hm).1 (ENNReal.coe_lt_coe.1 hlt).le⟩

end HasseSchmidtMap

/-- An approximate flow of radius `Λ` has radius `Λ` in the sense of Definition 18.3.2. This is Lemma 18.3.5 applied to (F1) and (F3). -/
theorem IsApproximateFlow.radius_eq {K : Type*} [Field K] {v : Valuation K ℝ≥0}
    {θ : K →+* PowerSeries K} {Λ : ℝ≥0} (h : IsApproximateFlow v θ Λ) :
    h.toHasseSchmidtMap.radius v = Λ :=
  ((HasseSchmidtMap.isApproxFlow_radius_iff h.pos).1 ⟨h.lt, h.sharp⟩).1

