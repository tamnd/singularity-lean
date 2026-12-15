/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.EssentialFiniteness
import Singularity.Charts.Letter.Spec.Defs

/-!
# Unit-ball generators and residues under graded-trivial automorphisms

Part S5c-1 of block B3.4b (the Henselian specialization of a letter) in the proof of Statement C
(issue #1435). Two facts used to assemble the setup of the specialization.

First, a subfield `K` of `Ω = κ((t^ℝ))` that is essentially of finite type over `k` has a finite
set of elements of absolute value at most `1` whose `k`-algebra has fraction field `K`. Second, a
graded-trivial `k`-automorphism of `Ω` keeps the residue of every element of the unit ball, so
composing a point with it keeps the residues of the point.

## Main results

* `Singularity.Charts.Letter.exists_isUnitBallGenerating`: an essentially finite type `K` has a
  finite unit-ball generating set.
* `Singularity.Charts.Letter.residue_apply_of_mem_grTrivialAut`: `res (g z) = res z` for
  `|z| ≤ 1` and `g` graded trivial.
* `Singularity.Charts.Letter.residueFieldImage_comp_of_mem_grTrivialAut`: the residues of the
  values of `g ∘ Q` are those of `Q`.

## Proof outline

Mathlib's `Algebra.essFiniteType_iff` gives a finite set `σ` such that every `z ∈ K` is
`(z t) / t` with `z t` and `t` in the `k`-algebra of `σ`. Replace each `g ∈ σ` by `g⁻¹` when
`|g| > 1`. The new set `A` lies in the unit ball and generates the same subfield, which is `K`, and
`IntermediateField.mem_adjoin_iff_div` writes each `z` as a quotient over the `k`-algebra of `A`.
A zero denominator only happens for `z = 0`, which is `0 / 1`. For the residues, `|g z - z| < |z|`
is less than `1` on the unit ball, so `g z` and `z` have the same residue.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

universe u

namespace Singularity.Charts.Letter

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

local notation "Ω" => HahnSeries ℝ κ

variable {K : IntermediateField k (HahnSeries ℝ κ)}

variable (K) in
/-- **Unit-ball generators.** If `K` is essentially of finite type over `k`, some finite set of
elements of `K` of absolute value at most `1` has a `k`-algebra whose fraction field is `K`. -/
theorem exists_isUnitBallGenerating [Algebra.EssFiniteType k K] :
    ∃ A : Finset K, IsUnitBallGenerating K A := by
  classical
  obtain ⟨σ, hσ⟩ := (Algebra.essFiniteType_iff k K).1 inferInstance
  let r : K → K := fun g => if absVal (g : Ω) ≤ 1 then g else g⁻¹
  refine ⟨σ.image r, ?_, fun z => ?_⟩
  · intro a ha
    obtain ⟨g, -, rfl⟩ := Finset.mem_image.1 ha
    by_cases hg : absVal (g : Ω) ≤ 1
    · simp [r, hg]
    · rw [show r g = g⁻¹ by simp [r, hg], IntermediateField.coe_inv, map_inv₀]
      exact inv_le_one_of_one_le₀ (le_of_lt (not_le.1 hg))
  set L := IntermediateField.adjoin k ((σ.image r : Finset K) : Set K)
  have hσL : ∀ g ∈ σ, g ∈ L := fun g hg => by
    have hr : r g ∈ L :=
      IntermediateField.subset_adjoin _ _ (Finset.mem_coe.2 (Finset.mem_image_of_mem r hg))
    by_cases h1 : absVal (g : Ω) ≤ 1
    · simpa [r, h1] using hr
    · simpa [r, h1] using L.inv_mem hr
  have hadj : Algebra.adjoin k (σ : Set K) ≤ L.toSubalgebra :=
    Algebra.adjoin_le fun g hg => hσL g hg
  obtain ⟨t, ht, hu, hzt⟩ := hσ z
  have hzL : z ∈ L := by
    have hz : z = z * t / t := by rw [mul_div_assoc, div_self hu.ne_zero, mul_one]
    rw [hz]
    exact L.div_mem (hadj hzt) (hadj ht)
  obtain ⟨a, ha, b, hb, hab⟩ := IntermediateField.mem_adjoin_iff_div.1 hzL
  rcases eq_or_ne b 0 with hb0 | hb0
  · refine ⟨0, zero_mem _, 1, one_mem _, one_ne_zero, ?_⟩
    rw [hab, hb0, div_zero, zero_div]
  · exact ⟨a, ha, b, hb, hb0, hab⟩

/-- **Residues under a graded-trivial automorphism.** A graded-trivial `k`-automorphism of `Ω`
keeps the residue of every element of absolute value at most `1`. -/
theorem residue_apply_of_mem_grTrivialAut {g : Ω ≃ₐ[k] Ω} (hg : g ∈ grTrivialAut k κ) {z : Ω}
    (hz : absVal z ≤ 1) : residue (g z) = residue z := by
  rcases eq_or_ne z 0 with rfl | h0
  · rw [map_zero]
  have h : absVal (g z - z) < absVal z := hg z h0
  exact Monomialization.residue_eq_of_absVal_sub_lt_one (h.trans_le hz)

/-- **Residues of a moved point.** Composing a point with a graded-trivial `k`-automorphism of `Ω`
keeps the residues of its values in the unit ball. -/
theorem residueFieldImage_comp_of_mem_grTrivialAut {g : Ω ≃ₐ[k] Ω} (hg : g ∈ grTrivialAut k κ)
    (Q : K →ₐ[k] Ω) : residueFieldImage ((g : Ω →ₐ[k] Ω).comp Q) = residueFieldImage Q := by
  have habs : ∀ y, absVal (g y) = absVal y := fun y => grTrivialAut_le_isometricAut hg y
  ext c
  constructor
  · rintro ⟨f, hf, rfl⟩
    have hf' : absVal (Q f) ≤ 1 := (habs (Q f)).symm.trans_le hf
    exact ⟨f, hf', (residue_apply_of_mem_grTrivialAut hg hf').symm⟩
  · rintro ⟨f, hf, rfl⟩
    exact ⟨f, (habs (Q f)).trans_le hf, residue_apply_of_mem_grTrivialAut hg hf⟩

end Singularity.Charts.Letter
