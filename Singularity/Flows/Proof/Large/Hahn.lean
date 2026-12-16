/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.HahnModel
import Singularity.Flows.Proof.Large.Defs

/-!
# The Hahn field is a large valued field

Let `κ` be an algebraically closed field which contains `k` and has uncountable transcendence degree over `k`. Then the Hahn field `Ω = κ((t^ℝ))` with the absolute value `|f| = exp (-ord f)` (`Singularity.Charts.absVal`) is a large valued field over `k` (`Singularity.IsLargeValuedField`). So large valued fields exist over every field `k`, for instance with `κ` an algebraic closure of a field of rational functions over `k` in uncountably many variables.

## Main results

* `Singularity.HahnField.exists_forall_le_orderTop_sub`: in a Hahn field `R((t^Γ))`, a family of balls `{x | γ ≤ ord(x - c)}` that meet pairwise has a common point.
* `Singularity.Charts.isSphericallyComplete_absVal`: `Ω` is spherically complete.
* `Singularity.Charts.absVal_surjective`: every `r ≥ 0` is an absolute value in `Ω`.
* `Singularity.Charts.isLargeValuedField_absVal`: `Ω` is a large valued field over `k`.

## The proof

The common point is built coefficient by coefficient, as the limit of a pseudo Cauchy sequence in `Singularity.HahnField.limit`. Two balls `(c, γ)` and `(c', γ')` that meet have `ord(c - c') ≥ min γ γ'`, so their centres have the same coefficient at each `g < min γ γ'`. The common point takes at `g` the coefficient of the centre of any ball with `g < γ`, and `0` if there is none. A strictly decreasing sequence in its support starts below some `γ`, so it lies in the support of the centre of that ball, which is well ordered.

The algebraic closedness is Theorem 5.1.6(a) (`Singularity.T5HahnAlgClosed.instIsAlgClosedHahnSeries`). The constants `C a` with `a ≠ 0` have absolute value `1`, so `|·|` is trivial on `k`. A transcendence basis `s` of `κ` over `k` is uncountable, and a nonzero polynomial over `k` in the constants `C a`, `a ∈ s`, is a nonzero constant, so it has absolute value `1`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal Cardinal HahnSeries

universe u

namespace Singularity

namespace HahnField

section Balls

variable {Γ R : Type*} [LinearOrder Γ] [AddCommGroup R] {B : Set (HahnSeries Γ R × WithTop Γ)}

/-- In a family of balls `(c, γ)` that meet pairwise, two centres have the same coefficient at `g` if `g` is less than both radii. -/
theorem coeff_eq_of_lt_of_lt (hB : ∀ b ∈ B, ∀ b' ∈ B, min b.2 b'.2 ≤ (b.1 - b'.1).orderTop)
    {b b' : HahnSeries Γ R × WithTop Γ} (hb : b ∈ B) (hb' : b' ∈ B) {g : Γ}
    (hg : (g : WithTop Γ) < b.2) (hg' : (g : WithTop Γ) < b'.2) : b.1.coeff g = b'.1.coeff g := by
  have h0 := coeff_eq_zero_of_lt_orderTop ((lt_min hg hg').trans_le (hB b hb b' hb'))
  rwa [coeff_sub, sub_eq_zero] at h0

variable (B) in
open Classical in
/-- The coefficients of the common point of a family of balls `(c, γ)`: at `g` the coefficient of the centre of any ball with `g < γ`, and `0` if there is none. -/
noncomputable def ballLimitCoeff (g : Γ) : R :=
  if h : ∃ b ∈ B, (g : WithTop Γ) < b.2 then h.choose.1.coeff g else 0

theorem ballLimitCoeff_eq (hB : ∀ b ∈ B, ∀ b' ∈ B, min b.2 b'.2 ≤ (b.1 - b'.1).orderTop)
    {b : HahnSeries Γ R × WithTop Γ} (hb : b ∈ B) {g : Γ} (hg : (g : WithTop Γ) < b.2) :
    ballLimitCoeff B g = b.1.coeff g := by
  have hex : ∃ b ∈ B, (g : WithTop Γ) < b.2 := ⟨b, hb, hg⟩
  rw [ballLimitCoeff, dite_eq_left hex]
  exact coeff_eq_of_lt_of_lt hB hex.choose_spec.1 hb hex.choose_spec.2 hg

/-- The support of the common point is well ordered: a strictly decreasing sequence in it starts below the radius of some ball, so it lies in the support of the centre of that ball. -/
theorem isWF_support_ballLimitCoeff
    (hB : ∀ b ∈ B, ∀ b' ∈ B, min b.2 b'.2 ≤ (b.1 - b'.1).orderTop) :
    (Function.support (ballLimitCoeff B)).IsWF := by
  rw [Set.isWF_iff_no_descending_seq]
  intro f hf hmem
  have hex : ∃ b ∈ B, ((f 0 : Γ) : WithTop Γ) < b.2 := by
    by_contra hne
    exact hmem 0 (by rw [ballLimitCoeff, dite_eq_right hne])
  obtain ⟨b, hb, hg⟩ := hex
  refine Set.isWF_iff_no_descending_seq.1 b.1.isWF_support f hf fun n => ?_
  have hn : ((f n : Γ) : WithTop Γ) < b.2 :=
    lt_of_le_of_lt (WithTop.coe_le_coe.2 (hf.antitone (Nat.zero_le n))) hg
  have := hmem n
  rw [Function.mem_support, ballLimitCoeff_eq hB hb hn] at this
  exact (mem_support _ _).2 this

variable (B) in
/-- The common point of a family of balls `(c, γ)` that meet pairwise. -/
noncomputable def ballLimit (hB : ∀ b ∈ B, ∀ b' ∈ B, min b.2 b'.2 ≤ (b.1 - b'.1).orderTop) :
    HahnSeries Γ R where
  coeff := ballLimitCoeff B
  isPWO_support' := (isWF_support_ballLimitCoeff hB).isPWO

/-- The common point lies in each ball: `γ ≤ ord(x - c)` for each ball `(c, γ)` of the family. -/
theorem le_orderTop_ballLimit_sub
    (hB : ∀ b ∈ B, ∀ b' ∈ B, min b.2 b'.2 ≤ (b.1 - b'.1).orderTop)
    {b : HahnSeries Γ R × WithTop Γ} (hb : b ∈ B) : b.2 ≤ (ballLimit B hB - b.1).orderTop :=
  le_orderTop_iff_forall.2 fun g hg => by
    rw [coeff_sub, sub_eq_zero]
    exact ballLimitCoeff_eq hB hb hg

variable (B) in
/-- In the Hahn series `R((t^Γ))`, a family of balls `{x | γ ≤ ord(x - c)}` that meet pairwise, that is with `min γ γ' ≤ ord(c - c')`, has a common point. -/
theorem exists_forall_le_orderTop_sub
    (hB : ∀ b ∈ B, ∀ b' ∈ B, min b.2 b'.2 ≤ (b.1 - b'.1).orderTop) :
    ∃ x : HahnSeries Γ R, ∀ b ∈ B, b.2 ≤ (x - b.1).orderTop :=
  ⟨ballLimit B hB, fun _ hb => le_orderTop_ballLimit_sub hB hb⟩

end Balls

end HahnField

namespace Charts

variable {κ : Type u} [Field κ]

/-- Every `r ≥ 0` is the absolute value of an element of `Ω = κ((t^ℝ))`. -/
theorem absVal_surjective : Function.Surjective (absVal (κ := κ)) := by
  intro r
  rcases eq_or_ne r 0 with rfl | hr
  · exact ⟨0, map_zero _⟩
  · exact exists_absVal_eq (pos_iff_ne_zero.2 hr)

/-- `Ω = κ((t^ℝ))` is spherically complete: every family of closed balls that meet pairwise has a common point. -/
theorem isSphericallyComplete_absVal : IsSphericallyComplete (absVal (κ := κ)) := by
  intro B hB
  choose t ht using absVal_surjective (κ := κ)
  obtain ⟨x, hx⟩ := HahnField.exists_forall_le_orderTop_sub
    ((fun b => (b.1, (t b.2).orderTop)) '' B) (by
      rintro _ ⟨b, hb, rfl⟩ _ ⟨b', hb', rfl⟩
      show min (t b.2).orderTop (t b'.2).orderTop ≤ (b.1 - b'.1).orderTop
      have h := hB b hb b' hb'
      rcases le_total b.2 b'.2 with hle | hle
      · rw [max_eq_right hle, ← ht b'.2, absVal_le_iff] at h
        exact (min_le_right _ _).trans h
      · rw [max_eq_left hle, ← ht b.2, absVal_le_iff] at h
        exact (min_le_left _ _).trans h)
  refine ⟨x, fun b hb => ?_⟩
  have h := hx (b.1, (t b.2).orderTop) ⟨b, hb, rfl⟩
  rw [← ht b.2]
  exact absVal_le_iff.2 h

/-- **The Hahn field is large.** If `κ` is algebraically closed and has uncountable transcendence degree over `k`, then `Ω = κ((t^ℝ))` with the absolute value `|f| = exp (-ord f)` is a large valued field over `k`. -/
theorem isLargeValuedField_absVal {k : Type u} [Field k] [Algebra k κ] [IsAlgClosed κ]
    (hκ : ℵ₀ < Algebra.trdeg k κ) : IsLargeValuedField k (absVal (κ := κ)) where
  isAlgClosed := inferInstance
  isSphericallyComplete := isSphericallyComplete_absVal
  surjective := absVal_surjective
  valuation_algebraMap c hc := by
    rw [HahnSeries.algebraMap_apply]
    exact absVal_C ((map_ne_zero _).2 hc)
  exists_uncountable := by
    obtain ⟨s, hs⟩ := exists_isTranscendenceBasis k κ
    let φ : κ →ₐ[k] HahnSeries ℝ κ :=
      { HahnSeries.C with commutes' := fun _ => HahnSeries.algebraMap_apply.symm }
    have hφ : Function.Injective φ := HahnSeries.C_injective
    have hind := (hs.1.map' hφ).to_subtype_range
    refine ⟨Set.range (φ ∘ ((↑) : s → κ)), fun hc => ?_, fun G hG => ?_⟩
    · have h := mk_le_aleph0_iff.2 hc.to_subtype
      rw [mk_range_eq _ (hφ.comp Subtype.val_injective), hs.cardinalMk_eq_trdeg] at h
      exact not_le.2 hκ h
    · have h1 : MvPolynomial.aeval (Subtype.val : Set.range (φ ∘ ((↑) : s → κ)) → _) G ∈
          Algebra.adjoin k (Set.range (Subtype.val : Set.range (φ ∘ ((↑) : s → κ)) → _)) := by
        rw [Algebra.adjoin_range_eq_range_aeval]
        exact (AlgHom.mem_range _).2 ⟨G, rfl⟩
      have hmem := Algebra.adjoin_le (S := φ.range) (by
        rintro _ ⟨⟨_, ⟨i, rfl⟩⟩, rfl⟩
        exact (AlgHom.mem_range φ).2 ⟨i, rfl⟩) h1
      obtain ⟨a, ha⟩ := (AlgHom.mem_range φ).1 hmem
      have hne : MvPolynomial.aeval (Subtype.val : Set.range (φ ∘ ((↑) : s → κ)) → _) G ≠ 0 :=
        fun h0 => hG (hind.eq_zero_of_aeval_eq_zero G h0)
      rw [← ha] at hne ⊢
      show absVal (HahnSeries.C a) = 1
      exact absVal_C fun h0 => hne (by rw [h0, map_zero])

end Charts

end Singularity
