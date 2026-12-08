/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.Basic.Setting
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Singularity.Monomialization.Valuation.Distance

/-!
# Dependent and independent Artin-Schreier defect

Definition 16.1.1 of Volume 10 of the handbook. Let `F ⊆ Ω` be henselian and `F(ϑ) / F` an Artin-Schreier extension with defect, `℘(ϑ) = ϑ^p - ϑ ∈ F` and `ϑ ∉ F`. The extension is independent if `sup ν(ϑ - F) = 0`, and dependent if `sup ν(ϑ - F) < 0`.

## Main definitions

* `IsArtinSchreierDefect p F ϑ`: `F` is henselian and `F(ϑ) / F` is an Artin-Schreier extension with defect.
* `IsIndependentDefect p F ϑ`: Definition 16.1.1, the extension is independent.
* `IsDependentDefect p F ϑ`: Definition 16.1.1, the extension is dependent.

## Main results

* `isArtinSchreierDefect_iff`, `isIndependentDefect_iff` and `isDependentDefect_iff`: the definitions of Chapter 16 are Definition 4.7.2 (`IsArtinSchreierDefectExtension`, `IsIndependentDefectExtension`, `IsDependentDefectExtension`) for the valuation ring of `|·|` on `Ω`, a valuation of rank one. The key step is `IsArtinSchreierDefectExtension.distance_eq_one_iff`: `dist(ϑ, F) = 1` in `ℝ≥0` if and only if the cut `dist(ϑ, F)` of `Γ̃` is `H^-` for a convex subgroup `H`, and then `H = 0`.

## Choices

The valuation of a subfield of `Ω` is the restriction of the valuation ring of the absolute value of `Ω`. `F` is henselian in the sense of `IsHenselian`, Definition 4.5.1. Over a henselian field the fundamental equality reads `p = d e f`, so the extension has defect exactly when it is immediate (Section 16.1), and the defect is stated as `IsImmediate`, Definition 4.4.2. With `ν = -log |·|`, `sup ν(ϑ - F) = -log dist(ϑ, F)`, where `dist(ϑ, F) = inf_{c ∈ F} |ϑ - c|` is `distance F ϑ`. So the extension is independent if `dist(ϑ, F) = 1` and dependent if `dist(ϑ, F) > 1`. The characteristic `p` is a parameter, as in `OneVariable/Witness.lean`.
-/

universe u

namespace Singularity.Monomialization

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- `F ⊆ Ω` is henselian and `F(ϑ) / F` is an Artin-Schreier extension with defect (Section 16.1): `ϑ ∉ F`, `℘(ϑ) = ϑ^p - ϑ ∈ F`, and the extension `F(ϑ) / F` is immediate for the restrictions of the absolute value of `Ω`. -/
structure IsArtinSchreierDefect (p : ℕ) (F : IntermediateField k (HahnSeries ℝ κ))
    (ϑ : HahnSeries ℝ κ) : Prop where
  isHenselian : IsHenselian (Charts.absVal.valuationSubring.comap (algebraMap F (HahnSeries ℝ κ)))
  not_mem : ϑ ∉ F
  sub_mem : ϑ ^ p - ϑ ∈ F
  isImmediate : IsImmediate F
    (Charts.absVal.valuationSubring.comap (IntermediateField.adjoin F {ϑ}).val.toRingHom)

/-- Definition 16.1.1, an independent Artin-Schreier defect extension: `F(ϑ) / F` is an Artin-Schreier extension with defect of the henselian field `F` and `sup ν(ϑ - F) = 0`, that is, `dist(ϑ, F) = 1`. -/
def IsIndependentDefect (p : ℕ) (F : IntermediateField k (HahnSeries ℝ κ)) (ϑ : HahnSeries ℝ κ) :
    Prop :=
  IsArtinSchreierDefect p F ϑ ∧ distance F ϑ = 1

/-- Definition 16.1.1, a dependent Artin-Schreier defect extension: `F(ϑ) / F` is an Artin-Schreier extension with defect of the henselian field `F` and `sup ν(ϑ - F) < 0`, that is, `dist(ϑ, F) > 1`. -/
def IsDependentDefect (p : ℕ) (F : IntermediateField k (HahnSeries ℝ κ)) (ϑ : HahnSeries ℝ κ) :
    Prop :=
  IsArtinSchreierDefect p F ϑ ∧ 1 < distance F ϑ

section Link

open scoped NNReal

variable {p : ℕ} [hp : Fact p.Prime] {F : IntermediateField k (HahnSeries ℝ κ)} [CharP F p]
  {ϑ : HahnSeries ℝ κ}

/-- For nonzero `x` and `y` of `Ω`, `w(x) ≤ w(y)` if and only if `|y| ≤ |x|`. -/
theorem hullVal_le_hullVal_iff_absVal {x y : HahnSeries ℝ κ} (hx : x ≠ 0) (hy : y ≠ 0) :
    hullVal Charts.absVal.valuationSubring x ≤ hullVal Charts.absVal.valuationSubring y ↔
      Charts.absVal y ≤ Charts.absVal x := by
  rw [hullVal_le_hullVal_iff hx hy]
  exact (Charts.absVal.isEquiv_valuation_valuationSubring y x).symm

/-- `w(x) < 0` if and only if `|x| > 1`. -/
theorem hullVal_neg_iff_absVal {x : HahnSeries ℝ κ} (hx : x ≠ 0) :
    hullVal Charts.absVal.valuationSubring x < 0 ↔ 1 < Charts.absVal x := by
  rw [← hullVal_one (W := Charts.absVal.valuationSubring), ← not_le,
    hullVal_le_hullVal_iff_absVal one_ne_zero hx, map_one, not_le]

/-- Definition 16.1.1 is Definition 4.7.2: `F(ϑ) / F` is an Artin-Schreier defect extension in the sense of Chapter 16 if and only if it is one in the sense of Section 4.7, for the valuation ring of `|·|` on `Ω`. -/
theorem isArtinSchreierDefect_iff :
    IsArtinSchreierDefect p F ϑ ↔
      IsArtinSchreierDefectExtension F Charts.absVal.valuationSubring p ϑ := by
  have hrange : ϑ ∈ Set.range (algebraMap F (HahnSeries ℝ κ)) ↔ ϑ ∈ F :=
    ⟨fun ⟨d, hd⟩ => hd ▸ d.2, fun h => ⟨⟨ϑ, h⟩, rfl⟩⟩
  have hsub : ϑ ^ p - ϑ ∈ Set.range (algebraMap F (HahnSeries ℝ κ)) ↔ ϑ ^ p - ϑ ∈ F :=
    ⟨fun ⟨d, hd⟩ => hd ▸ d.2, fun h => ⟨⟨_, h⟩, rfl⟩⟩
  constructor
  · intro h
    obtain ⟨a, ha⟩ := hsub.mpr h.sub_mem
    exact ⟨h.isHenselian, finrank_adjoin_eq_of_sub_mem (hrange.not.mpr h.not_mem) ha,
      hsub.mpr h.sub_mem, h.isImmediate⟩
  · intro h
    exact ⟨h.isHenselian, hrange.not.mp h.not_mem_range, hsub.mp h.sub_mem, h.isImmediate⟩

namespace IsArtinSchreierDefectExtension

/-- For an Artin-Schreier defect extension, `|ϑ - c| > 1` for every `c ∈ F` (Theorem 4.7.3(a)), so `dist(ϑ, F) ≥ 1`. -/
theorem one_le_distance (h : IsArtinSchreierDefectExtension F Charts.absVal.valuationSubring p ϑ) :
    1 ≤ distance F ϑ :=
  le_ciInf fun c => ((hullVal_neg_iff_absVal (sub_algebraMap_ne_zero h.not_mem_range c)).mp
    (h.hullVal_sub_neg c)).le

/-- In rank one, `dist(ϑ, F) = 1` in `ℝ≥0` (Chapter 16) if and only if the cut `dist(ϑ, F)` of `Γ̃` is `H^-` for a convex subgroup `H` (Section 4.7). For `⇒`, `H = 0`. For `⇐`, if `dist(ϑ, F) > 1`, then `|ϑ| < dist(ϑ, F)^n` for some `n`, and `μ = w(ϑ) / n` is a negative element above the cut, so `μ ∈ H` and `w(ϑ) = n μ ∈ H`, which is false since `w(ϑ) < H^-`. -/
theorem distance_eq_one_iff (h : IsArtinSchreierDefectExtension F Charts.absVal.valuationSubring p ϑ) :
    distance F ϑ = 1 ↔ ∃ H : AddSubgroup (ValueHull Charts.absVal.valuationSubring),
      (SetLike.coe H).OrdConnected ∧
        distanceCut F Charts.absVal.valuationSubring ϑ = convexCut H := by
  have hϑK := h.not_mem_range
  have hne := sub_algebraMap_ne_zero hϑK
  have hle : ∀ c : F, distance F ϑ ≤ Charts.absVal (ϑ - algebraMap F (HahnSeries ℝ κ) c) :=
    fun c => ciInf_le (OrderBot.bddBelow _) c
  constructor
  · intro hd
    refine ⟨⊥, by rw [AddSubgroup.coe_bot]; exact Set.ordConnected_singleton,
      SetLike.ext fun γ => ?_⟩
    have hbot : γ ∈ convexCut (⊥ : AddSubgroup (ValueHull Charts.absVal.valuationSubring)) ↔ γ < 0 := by
      simp [mem_convexCut]
    rw [hbot]
    refine ⟨fun hγ => by simpa using h.distanceCut_le_Iio hγ, fun hγ => ?_⟩
    obtain ⟨n, hn, x, hx0, hx⟩ := exists_nsmul_eq_hullVal γ
    have hx1 : 1 < Charts.absVal x :=
      (hullVal_neg_iff_absVal hx0).mp (hx ▸ (Left.nsmul_neg_iff hn).mpr hγ)
    have hr : distance F ϑ < Charts.absVal x ^ ((n : ℝ)⁻¹) := by
      rw [hd]
      exact NNReal.one_lt_rpow hx1 (by positivity)
    obtain ⟨c, hc⟩ := exists_lt_of_ciInf_lt hr
    have hpow : Charts.absVal ((ϑ - algebraMap F (HahnSeries ℝ κ) c) ^ n) < Charts.absVal x := by
      rw [map_pow, ← NNReal.rpow_inv_natCast_pow (Charts.absVal x) hn.ne']
      exact pow_lt_pow_left₀ hc zero_le hn.ne'
    have hle' : n • γ ≤
        n • hullVal Charts.absVal.valuationSubring (ϑ - algebraMap F (HahnSeries ℝ κ) c) := by
      rw [hx, ← hullVal_pow (hne c)]
      exact (hullVal_le_hullVal_iff_absVal hx0 (pow_ne_zero n (hne c))).mpr hpow.le
    exact (mem_distanceCut_iff hϑK).mpr ⟨c, (nsmul_le_nsmul_iff_right hn.ne').mp hle'⟩
  · rintro ⟨H, hH, hδ⟩
    refine le_antisymm (not_lt.mp fun hd => ?_) h.one_le_distance
    have hϑ0 : ϑ ≠ 0 := by simpa using hne 0
    have hϑ1 : 1 < Charts.absVal ϑ := by
      simpa using (hullVal_neg_iff_absVal (hne 0)).mp (h.hullVal_sub_neg 0)
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (Charts.absVal ϑ) hd
    have hn0 : n ≠ 0 := by
      rintro rfl
      exact (lt_asymm hϑ1) (by simpa using hn)
    obtain ⟨μ, hμ⟩ := exists_nsmul_eq hn0 (hullVal Charts.absVal.valuationSubring ϑ)
    have hϑδ : hullVal Charts.absVal.valuationSubring ϑ ∈ distanceCut F Charts.absVal.valuationSubring ϑ := by
      simpa using hullVal_sub_mem_distanceCut (W := Charts.absVal.valuationSubring) hϑK 0
    have hμH : μ ∈ H := by
      by_contra hμH
      have hμ0 : μ < 0 := (Left.nsmul_neg_iff (Nat.pos_of_ne_zero hn0)).mp
        (hμ ▸ (hullVal_neg_iff_absVal hϑ0).mpr hϑ1)
      have hμδ : μ ∈ distanceCut F Charts.absVal.valuationSubring ϑ := by
        rw [hδ, mem_convexCut_iff_of_ordConnected hH]
        exact ⟨hμ0, hμH⟩
      obtain ⟨c, hc⟩ := (mem_distanceCut_iff hϑK).mp hμδ
      have h1 : hullVal Charts.absVal.valuationSubring ϑ ≤
          hullVal Charts.absVal.valuationSubring ((ϑ - algebraMap F (HahnSeries ℝ κ) c) ^ n) := by
        rw [← hμ, hullVal_pow (hne c)]
        exact nsmul_le_nsmul_right hc n
      rw [hullVal_le_hullVal_iff_absVal hϑ0 (pow_ne_zero n (hne c)), map_pow] at h1
      exact (hn.trans_le ((pow_le_pow_left₀ zero_le (hle c) n).trans h1)).false
    rw [hδ, mem_convexCut] at hϑδ
    exact lt_irrefl _ (hϑδ _ (hμ ▸ H.nsmul_mem hμH n))

end IsArtinSchreierDefectExtension

/-- Definition 16.1.1, independent defect, is Definition 4.7.2 in rank one: `dist(ϑ, F) = 1` if and only if the cut `dist(ϑ, F)` is `H^-` for a convex subgroup `H` of `Γ̃`. -/
theorem isIndependentDefect_iff :
    IsIndependentDefect p F ϑ ↔
      IsIndependentDefectExtension F Charts.absVal.valuationSubring p ϑ := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h' := isArtinSchreierDefect_iff.mp h.1
    exact ⟨h', h'.distance_eq_one_iff.mp h.2⟩
  · exact ⟨isArtinSchreierDefect_iff.mpr h.1, h.1.distance_eq_one_iff.mpr h.2⟩

/-- Definition 16.1.1, dependent defect, is Definition 4.7.2 in rank one: `dist(ϑ, F) > 1` if and only if the cut `dist(ϑ, F)` is not `H^-` for any convex subgroup `H` of `Γ̃`. -/
theorem isDependentDefect_iff :
    IsDependentDefect p F ϑ ↔
      IsDependentDefectExtension F Charts.absVal.valuationSubring p ϑ := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h' := isArtinSchreierDefect_iff.mp h.1
    exact ⟨h', fun hH => h.2.ne' (h'.distance_eq_one_iff.mpr hH)⟩
  · exact ⟨isArtinSchreierDefect_iff.mpr h.1,
      h.1.one_le_distance.lt_of_ne fun hd => h.2 (h.1.distance_eq_one_iff.mp hd.symm)⟩

end Link

end Singularity.Monomialization
