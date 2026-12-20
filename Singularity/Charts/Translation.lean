/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Singularity.Charts.MonomialChart
import Singularity.Flows.Radius

/-!
# The radius of a coordinate translation

This file proves Lemma 20.1.9 of Volume 10. Let `α` be a coordinate translation along the coordinate `ξ_l` of a regular local chart of `L`, with normalizer `n_l`. Its radius `r(α)` is the supremum of the `ρ > 0` at which `α` is norm-nonincreasing (Definition 20.1.7(c)). The set of such `ρ` is empty or the interval `(0, r(α)]`, and `r(α) ≤ |ξ_l| / |n_l| ≤ 1`, with `r(α) ≤ |y_j| < 1` along a non-monomial coordinate `y_j`.

## Main definitions and results

* `Charts.IsCoordinateTranslation.toHasseSchmidtMap`: a coordinate translation is a Hasse-Schmidt map (Definition 18.2.1).
* `Charts.IsCoordinateTranslation.radius`: the radius `r(α)`, the radius of this Hasse-Schmidt map in the sense of Definition 18.3.2.
* `Charts.IsCoordinateTranslation.isNormNonincreasingAt_iff`: `α` is norm-nonincreasing at `ρ` exactly when `ρ ≤ r(α)`.
* `Charts.IsCoordinateTranslation.radius_le`, `Charts.IsCoordinateTranslation.radius_le_one`, `Charts.IsCoordinateTranslation.radius_le_absVal_y`: the bounds of Lemma 20.1.9(a).
* `Charts.IsTightAt`: tightness at `ρ` (Definition 20.1.7(d)).
* `Charts.IsCoordinateTranslation.radius_eq_of_isTightAt`: Lemma 20.1.9(a), a coordinate translation is tight at `ρ` only if `ρ = r(α)`.
* `HasseSchmidtMap.isIsometricAt_of_isFractionRing`, `Charts.IsCoordinateTranslation.isNormNonincreasingAt_of_isFractionRing`: Lemma 20.1.9(b), it is enough to test a ring whose fraction field is `L`.

## The choices

The radius is the radius of Definition 18.3.2, `Singularity.HasseSchmidtMap.radius` of `Singularity/Flows/Radius.lean`, for the absolute value of `Ω` restricted to `L`, so it takes values in `[0, ∞]`. It is defined from the proof that `α` is a coordinate translation, which provides the constant term that a Hasse-Schmidt map needs; it depends only on `α`. Part (b) is proved for any Hasse-Schmidt map of a field and any ring with that fraction field, by induction on the degree, which avoids inverting `1 + G` in `L⟦X⟧`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal ENNReal

universe u

namespace Singularity

namespace HasseSchmidtMap

variable {K : Type*} [Field K] {v : Valuation K ℝ≥0} (θ : HasseSchmidtMap K)

/-- If `b f = a` with `b ≠ 0`, and `a` and `b` satisfy the bound of Definition 18.3.2 at `Λ`, then so does `f`. The proof is by induction on `m`, from the Leibniz formula `θ_m(a) = b θ_m(f) + Σ_{i ≥ 1} θ_i(b) θ_{m - i}(f)`. -/
theorem coeff_mul_pow_le_of_mul_eq {Λ : ℝ≥0} {a b f : K} (hb : b ≠ 0) (hab : b * f = a)
    (ha : ∀ m, v (θ.coeff m a) * Λ ^ m ≤ v a) (hb' : ∀ m, v (θ.coeff m b) * Λ ^ m ≤ v b)
    (m : ℕ) : v (θ.coeff m f) * Λ ^ m ≤ v f := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [coeff_zero_apply, pow_zero, mul_one, le_refl]
  rcases eq_or_ne Λ 0 with rfl | hΛ
  · simp [zero_pow hm.ne']
  have hvb : 0 < v b := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff v).2 hb)
  have hΛm : 0 < Λ ^ m := pow_pos (pos_iff_ne_zero.2 hΛ) m
  have key : b * θ.coeff m f = θ.coeff m a -
      ∑ i ∈ Finset.range m, θ.coeff (i + 1) b * θ.coeff (m - (i + 1)) f := by
    have := θ.coeff_mul m b f
    rw [hab, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ'] at this
    simp only [coeff_zero_apply, Nat.sub_zero] at this
    rw [this]
    ring
  have hbound : v (b * θ.coeff m f) ≤ v b * v f / Λ ^ m := by
    rw [key]
    refine Valuation.map_sub_le v ?_ (Valuation.map_sum_le v fun i hi => ?_)
    · rw [le_div_iff₀ hΛm, ← map_mul, hab]
      exact ha m
    · have hi : i < m := Finset.mem_range.1 hi
      rw [le_div_iff₀ hΛm, map_mul, ← Nat.add_sub_cancel' hi, pow_add,
        Nat.add_sub_cancel' hi]
      calc v (θ.coeff (i + 1) b) * v (θ.coeff (m - (i + 1)) f) * (Λ ^ (i + 1) * Λ ^ (m - (i + 1)))
          = (v (θ.coeff (i + 1) b) * Λ ^ (i + 1)) *
            (v (θ.coeff (m - (i + 1)) f) * Λ ^ (m - (i + 1))) := by ring
        _ ≤ v b * v f := mul_le_mul' (hb' (i + 1)) (ih _ (by omega))
  rw [le_div_iff₀ hΛm, map_mul, mul_assoc] at hbound
  exact le_of_mul_le_mul_left hbound hvb

/-- The subring criterion of Lemma 20.1.9(b) of Volume 10 for a Hasse-Schmidt map: if `K` is the fraction field of `R`, it is enough to check the bound of Definition 18.3.2 at `Λ` on the elements of `R`. -/
theorem isIsometricAt_of_isFractionRing (R : Type*) [CommRing R] [Algebra R K]
    [IsFractionRing R K] {Λ : ℝ≥0}
    (h : ∀ (g : R) (m : ℕ), v (θ.coeff m (algebraMap R K g)) * Λ ^ m ≤ v (algebraMap R K g)) :
    θ.IsIsometricAt v Λ := by
  intro f m
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := R) f
  by_cases hb0 : algebraMap R K b = 0
  · simp [hb0]
  exact θ.coeff_mul_pow_le_of_mul_eq hb0 (mul_div_cancel₀ _ hb0) (h a) (h b) m

end HasseSchmidtMap

namespace Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- An element of `Ω` that lies in `L`, read in `L`, is itself. -/
theorem ofAmbient_of_mem {L : IntermediateField k (HahnSeries ℝ κ)} {x : HahnSeries ℝ κ}
    (hx : x ∈ L) : ofAmbient L x = ⟨x, hx⟩ := by
  simp only [ofAmbient, hx, ↓reduceDIte]

/-- An element of `L`, read in `Ω` and back in `L`, is itself. -/
theorem ofAmbient_coe {L : IntermediateField k (HahnSeries ℝ κ)} (f : L) :
    ofAmbient L (f : HahnSeries ℝ κ) = f :=
  ofAmbient_of_mem f.2

/-- Norm-nonincreasing at `ρ` implies norm-nonincreasing at every smaller `ρ'`. -/
theorem IsNormNonincreasingAt.mono {L : IntermediateField k (HahnSeries ℝ κ)}
    {α : L → PowerSeries L} {ρ ρ' : ℝ≥0} (h : IsNormNonincreasingAt L α ρ) (hle : ρ' ≤ ρ) :
    IsNormNonincreasingAt L α ρ' := fun f e =>
  (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le hle e) zero_le).trans (h f e)

/-- The map `α` is tight at `ρ` (Definition 20.1.7(d) of Volume 10): it is norm-nonincreasing at `ρ`, and `|coeff_e α(f)| ρ^e = |f|` for some `f ≠ 0` and some `e ≥ 1`. -/
def IsTightAt (L : IntermediateField k (HahnSeries ℝ κ)) (α : L → PowerSeries L) (ρ : ℝ≥0) : Prop :=
  IsNormNonincreasingAt L α ρ ∧ ∃ f : L, f ≠ 0 ∧ ∃ e : ℕ, 1 ≤ e ∧
    absVal (seriesCoeff L α e f) * ρ ^ e = absVal (f : HahnSeries ℝ κ)

/-- If `α` is tight at `ρ`, then it is norm-nonincreasing at no `ρ' > ρ` (proof of Lemma 20.1.9(a) of Volume 10): the witness `f ≠ 0`, `e ≥ 1` of tightness gives `|coeff_e α(f)| ρ'^e > |f|`. -/
theorem IsTightAt.le_of_isNormNonincreasingAt {L : IntermediateField k (HahnSeries ℝ κ)}
    {α : L → PowerSeries L} {ρ ρ' : ℝ≥0} (h : IsTightAt L α ρ) (h' : IsNormNonincreasingAt L α ρ') :
    ρ' ≤ ρ := by
  obtain ⟨-, f, hf, e, he, heq⟩ := h
  by_contra hlt
  have hf0 : 0 < absVal (f : HahnSeries ℝ κ) :=
    pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 (by exact_mod_cast hf))
  have hc : 0 < absVal (seriesCoeff L α e f) := by
    refine pos_iff_ne_zero.2 fun h0 => ?_
    rw [h0, zero_mul] at heq
    exact hf0.ne heq
  have := mul_lt_mul_of_pos_left
    (pow_lt_pow_left₀ (not_le.1 hlt) zero_le (Nat.one_le_iff_ne_zero.1 he)) hc
  exact (heq ▸ this).not_ge (h' f e)

/-- The coordinates of a regular local chart of `L` lie in `L`. -/
theorem IsRegularLocalChart.coord_mem {L : IntermediateField k (HahnSeries ℝ κ)} {C : Chart k κ}
    (hσ : IsRegularLocalChart L C) (m : C.Idx) : C.coord m ∈ L := by
  apply hσ.model.localRing_subset
  rcases m with i | j | l
  exacts [hσ.z_mem i, hσ.y_mem j, hσ.w_mem l]

/-- The coordinates of a regular local chart have absolute value at most `1`. -/
theorem IsRegularLocalChart.absVal_coord_le_one {L : IntermediateField k (HahnSeries ℝ κ)}
    {C : Chart k κ} (hσ : IsRegularLocalChart L C) (m : C.Idx) : absVal (C.coord m) ≤ 1 := by
  apply hσ.model.absVal_le_one
  rcases m with i | j | l
  exacts [hσ.z_mem i, hσ.y_mem j, hσ.w_mem l]

/-- The normalizers `n_m` of a regular local chart of `L` lie in `L`. -/
theorem IsRegularLocalChart.normalizer_mem {L : IntermediateField k (HahnSeries ℝ κ)}
    {C : Chart k κ} (hσ : IsRegularLocalChart L C) (m : C.Idx) : C.normalizer m ∈ L := by
  rcases m with i | m
  · exact hσ.coord_mem (Sum.inl i)
  · exact one_mem L

/-- The normalizers `n_m` of a regular local chart are non-zero. -/
theorem IsRegularLocalChart.absVal_normalizer_pos {L : IntermediateField k (HahnSeries ℝ κ)}
    {C : Chart k κ} (hσ : IsRegularLocalChart L C) (m : C.Idx) : 0 < absVal (C.normalizer m) := by
  rcases m with i | m
  · exact pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 (hσ.z_ne_zero i))
  · simp [Chart.normalizer]

/-- A coordinate of a regular local chart is not larger than its normalizer: `|ξ_m| ≤ |n_m|`. -/
theorem IsRegularLocalChart.absVal_coord_le_normalizer {L : IntermediateField k (HahnSeries ℝ κ)}
    {C : Chart k κ} (hσ : IsRegularLocalChart L C) (m : C.Idx) :
    absVal (C.coord m) ≤ absVal (C.normalizer m) := by
  rcases m with i | m
  · exact le_rfl
  · simpa [Chart.normalizer] using hσ.absVal_coord_le_one (Sum.inr m)

variable {L : IntermediateField k (HahnSeries ℝ κ)} {C : Chart k κ} {l : C.Idx}
  {α : L →ₐ[k] PowerSeries L}

namespace IsCoordinateTranslation

/-- A coordinate translation is a Hasse-Schmidt map of `L` (Definition 18.2.1). -/
def toHasseSchmidtMap (h : IsCoordinateTranslation L C l α) : HasseSchmidtMap L where
  toRingHom := α.toRingHom
  constantCoeff_apply' := h.constantCoeff_eq

/-- Norm-nonincreasing at `ρ` is the condition of Definition 18.3.2 for the Hasse-Schmidt map of the translation, with the absolute value of `Ω` restricted to `L`. -/
theorem isIsometricAt_iff (h : IsCoordinateTranslation L C l α) (ρ : ℝ≥0) :
    h.toHasseSchmidtMap.IsIsometricAt (absVal.comap (algebraMap L (HahnSeries ℝ κ))) ρ ↔
      IsNormNonincreasingAt L α ρ := by
  simp only [HasseSchmidtMap.IsIsometricAt, IsNormNonincreasingAt, seriesCoeff, ofAmbient_coe,
    Valuation.comap_apply, HasseSchmidtMap.coeff_apply]
  rfl

/-- The radius `r(α)` of a coordinate translation (Definition 20.1.7(c) of Volume 10): the supremum of the `ρ > 0` at which `α` is norm-nonincreasing, which is the radius of `α` as a Hasse-Schmidt map (Definition 18.3.2). -/
noncomputable def radius (h : IsCoordinateTranslation L C l α) : ℝ≥0∞ :=
  h.toHasseSchmidtMap.radius (absVal.comap (algebraMap L (HahnSeries ℝ κ)))

/-- Every `ρ` at which the translation is norm-nonincreasing is at most its radius. -/
theorem le_radius (h : IsCoordinateTranslation L C l α) {ρ : ℝ≥0}
    (hρ : IsNormNonincreasingAt L α ρ) : (ρ : ℝ≥0∞) ≤ h.radius :=
  HasseSchmidtMap.le_radius ((h.isIsometricAt_iff ρ).2 hρ)

/-- The coefficient of `X` in `α(ξ_l)` is the normalizer `n_l`. -/
theorem seriesCoeff_one_coord (hσ : IsRegularLocalChart L C) (h : IsCoordinateTranslation L C l α) :
    seriesCoeff L α 1 (C.coord l) = C.normalizer l := by
  have hX := PowerSeries.coeff_C_mul_X_pow (ofAmbient L (C.normalizer l)) 1 1
  simp only [pow_one, ↓reduceIte] at hX
  rw [seriesCoeff, h.map_self, map_add, hX, PowerSeries.coeff_C, ofAmbient_of_mem (hσ.normalizer_mem l)]
  simp

/-- If `α` is norm-nonincreasing at `ρ`, then `|n_l| ρ ≤ |ξ_l|`: take `f = ξ_l` and `e = 1`. -/
theorem le_div_of_isNormNonincreasingAt (hσ : IsRegularLocalChart L C)
    (h : IsCoordinateTranslation L C l α) {ρ : ℝ≥0} (hρ : IsNormNonincreasingAt L α ρ) :
    ρ ≤ absVal (C.coord l) / absVal (C.normalizer l) := by
  have := hρ ⟨C.coord l, hσ.coord_mem l⟩ 1
  rw [pow_one] at this
  change absVal (seriesCoeff L α 1 (C.coord l)) * ρ ≤ absVal (C.coord l) at this
  rw [h.seriesCoeff_one_coord hσ, mul_comm] at this
  exact (le_div_iff₀ (hσ.absVal_normalizer_pos l)).2 this

/-- The radius bound of Lemma 20.1.9(a) of Volume 10: `r(α) ≤ |ξ_l| / |n_l|`. -/
theorem radius_le (hσ : IsRegularLocalChart L C) (h : IsCoordinateTranslation L C l α) :
    h.radius ≤ ((absVal (C.coord l) / absVal (C.normalizer l) : ℝ≥0) : ℝ≥0∞) :=
  HasseSchmidtMap.radius_le fun ρ _ hρ =>
    ENNReal.coe_le_coe.2 (h.le_div_of_isNormNonincreasingAt hσ ((h.isIsometricAt_iff ρ).1 hρ))

/-- Lemma 20.1.9(a) of Volume 10: `r(α) ≤ 1`. -/
theorem radius_le_one (hσ : IsRegularLocalChart L C) (h : IsCoordinateTranslation L C l α) :
    h.radius ≤ 1 :=
  (h.radius_le hσ).trans (ENNReal.coe_le_one_iff.2
    ((div_le_one₀ (hσ.absVal_normalizer_pos l)).2 (hσ.absVal_coord_le_normalizer l)))

/-- Lemma 20.1.9(a) of Volume 10 for a non-monomial coordinate `y_j`: `r(α) ≤ |y_j| < 1`. -/
theorem radius_le_absVal_y (hσ : IsRegularLocalChart L C) {j : Fin C.c}
    (h : IsCoordinateTranslation L C (Sum.inr (Sum.inl j)) α) :
    h.radius ≤ absVal (C.y j) := by
  simpa [Chart.coord, Chart.normalizer] using h.radius_le hσ

/-- The translation is norm-nonincreasing at its radius: the supremum is attained. For `r(α) = 0` this is the trivial case `ρ = 0`. -/
theorem isNormNonincreasingAt_radius (h : IsCoordinateTranslation L C l α) :
    IsNormNonincreasingAt L α h.radius.toNNReal := by
  intro f e
  by_contra hlt
  rw [not_le] at hlt
  set c := absVal (seriesCoeff L α e f)
  have he : e ≠ 0 := by
    rintro rfl
    have : seriesCoeff L α 0 f = f := by
      rw [seriesCoeff, ofAmbient_coe, PowerSeries.coeff_zero_eq_constantCoeff_apply,
        h.constantCoeff_eq]
    rw [pow_zero, mul_one] at hlt
    have hc : c = absVal (f : HahnSeries ℝ κ) := by simp only [c, this]
    rw [hc] at hlt
    exact lt_irrefl _ hlt
  have hc : c ≠ 0 := by
    rintro hc
    rw [hc, zero_mul] at hlt
    exact not_lt_zero hlt
  set s : ℝ≥0 := (absVal (f : HahnSeries ℝ κ) / c) ^ ((e : ℝ)⁻¹)
  have hs : s ^ e = absVal (f : HahnSeries ℝ κ) / c := NNReal.rpow_inv_natCast_pow _ he
  have hsr : s < h.radius.toNNReal := by
    rw [← pow_lt_pow_iff_left₀ zero_le zero_le he, hs, div_lt_iff₀ (pos_iff_ne_zero.2 hc),
      mul_comm]
    exact hlt
  have hsr' : (s : ℝ≥0∞) < h.radius :=
    (ENNReal.coe_lt_coe.2 hsr).trans_le ENNReal.coe_toNNReal_le_self
  obtain ⟨ρ, hρ⟩ := lt_iSup_iff.1 hsr'
  obtain ⟨-, hρ⟩ := lt_iSup_iff.1 hρ
  obtain ⟨hρ, hsρ⟩ := lt_iSup_iff.1 hρ
  have hle := (h.isIsometricAt_iff ρ).1 hρ f e
  have : absVal (f : HahnSeries ℝ κ) < c * ρ ^ e := by
    rw [← div_lt_iff₀' (pos_iff_ne_zero.2 hc), ← hs]
    exact pow_lt_pow_left₀ (ENNReal.coe_lt_coe.1 hsρ) zero_le he
  exact (lt_irrefl _) (this.trans_le hle)

/-- Lemma 20.1.9(a) of Volume 10: the `ρ > 0` at which `α` is norm-nonincreasing are those with `ρ ≤ r(α)`. So the set is empty or the interval `(0, r(α)]`. -/
theorem isNormNonincreasingAt_iff (hσ : IsRegularLocalChart L C)
    (h : IsCoordinateTranslation L C l α) (ρ : ℝ≥0) :
    IsNormNonincreasingAt L α ρ ↔ (ρ : ℝ≥0∞) ≤ h.radius :=
  ⟨h.le_radius, fun hρ => h.isNormNonincreasingAt_radius.mono
    (ENNReal.le_toNNReal_of_coe_le hρ (ne_top_of_le_ne_top one_ne_top (h.radius_le_one hσ)))⟩

/-- Lemma 20.1.9(a) of Volume 10: a coordinate translation is tight at `ρ` only if `ρ = r(α)`. -/
theorem radius_eq_of_isTightAt (h : IsCoordinateTranslation L C l α) {ρ : ℝ≥0}
    (ht : IsTightAt L α ρ) : h.radius = ρ :=
  le_antisymm
    (HasseSchmidtMap.radius_le fun _ _ hΛ =>
      ENNReal.coe_le_coe.2 (ht.le_of_isNormNonincreasingAt ((h.isIsometricAt_iff _).1 hΛ)))
    (h.le_radius ht.1)

/-- Lemma 20.1.9(b) for a map `α` with constant coefficient the identity: if `L` is the fraction
field of `D` and `|coeff_e α(f)| ρ^e ≤ |f|` for `f ∈ D` and all `e`, then `α` is norm-nonincreasing
at `ρ`. -/
theorem _root_.Singularity.Charts.isNormNonincreasingAt_of_isFractionRing_of_constantCoeff
    (hα0 : ∀ f, PowerSeries.constantCoeff (α f) = f)
    (D : Type*) [CommRing D] [Algebra D L] [IsFractionRing D L] {ρ : ℝ≥0}
    (hD : ∀ (g : D) (e : ℕ), absVal (seriesCoeff L α e (algebraMap D L g)) * ρ ^ e ≤
      absVal ((algebraMap D L g : L) : HahnSeries ℝ κ)) :
    IsNormNonincreasingAt L α ρ := by
  let Φ : HasseSchmidtMap L := ⟨α.toRingHom, hα0⟩
  have hΦ : Φ.IsIsometricAt (absVal.comap (algebraMap L (HahnSeries ℝ κ))) ρ ↔
      IsNormNonincreasingAt L α ρ := by
    simp only [HasseSchmidtMap.IsIsometricAt, IsNormNonincreasingAt, seriesCoeff, ofAmbient_coe,
      Valuation.comap_apply, HasseSchmidtMap.coeff_apply]
    rfl
  exact hΦ.1 (Φ.isIsometricAt_of_isFractionRing D fun g e => by
    have := hD g e
    simp only [seriesCoeff, ofAmbient_coe] at this
    simp only [Valuation.comap_apply, HasseSchmidtMap.coeff_apply]
    exact this)

/-- Lemma 20.1.9(b) of Volume 10: if `L` is the fraction field of `D`, for instance a subalgebra `D`
of `L` with `Frac D = L`, and `|coeff_e α(f)| ρ^e ≤ |f|` for all `f ∈ D` and `e`, then `α` is
norm-nonincreasing at `ρ`. -/
theorem isNormNonincreasingAt_of_isFractionRing (h : IsCoordinateTranslation L C l α)
    (D : Type*) [CommRing D] [Algebra D L] [IsFractionRing D L] {ρ : ℝ≥0}
    (hD : ∀ (g : D) (e : ℕ), absVal (seriesCoeff L α e (algebraMap D L g)) * ρ ^ e ≤
      absVal ((algebraMap D L g : L) : HahnSeries ℝ κ)) :
    IsNormNonincreasingAt L α ρ :=
  isNormNonincreasingAt_of_isFractionRing_of_constantCoeff h.constantCoeff_eq D hD

end IsCoordinateTranslation

end Charts

end Singularity
