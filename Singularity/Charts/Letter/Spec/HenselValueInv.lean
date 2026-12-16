/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Letter.Spec.HenselValue
import Singularity.Charts.Letter.Spec.SmallInvIdeal

/-!
# Inverses in the admissible subring

Part S1 of block B3.4b (the Henselian specialization of a letter) in the proof of Statement C
(issue #1435). Fix an admissible Gauss point `(P₀, c₀)` for `U`. An admissible `x` with an
admissible `y` such that `|x y - 1| < 1` has an admissible inverse. The guard `y` is needed: a
parameter `c₀ i` has absolute value `1` but no admissible inverse in general.

## Main results

* `Charts.Letter.inv_mem_admissibleSubring`: `x, y` admissible with `|x y - 1| < 1` give
  `x⁻¹` admissible.
* `Charts.Letter.inv_mem_admissibleSubring_of_sub`: `x` admissible with `|x - P₀ r| < 1` for some
  `r ∈ 𝒪_K` with `|r| = 1` gives `x⁻¹` admissible.

## The proof

Write `π₀ = evalWithInv U P₀ c₀`, `x = f π₀` and `y = g π₀` with `f, g` Henselian of residues
`a, b`. At the admissible point `π₀`, `|x - π₀ a| < 1` and `|y - π₀ b| < 1`, and everything is
bounded by `1`. So `|π₀ (b a - 1)| < 1`, and `b a - 1` lies in `smallInvIdeal U` because `c₀` is a
Gauss point. Then `π ↦ (f π)⁻¹` is Henselian of residue `b` (`HenselFun.IsHenselFun.inv`).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPolynomial NNReal

universe u

namespace Singularity.Charts.Letter

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

local notation "Ω" => HahnSeries ℝ κ

variable {K : IntermediateField k (HahnSeries ℝ κ)} {n : ℕ}
  {U : MvPolynomial (Fin n) (unitBall K)} {P₀ : K →ₐ[k] HahnSeries ℝ κ}
  {c₀ : Fin n → HahnSeries ℝ κ}

/-- **Inverses of admissible elements.** At an admissible Gauss point `(P₀, c₀)`, if `x` and `y`
are admissible with `|x y - 1| < 1`, then `x⁻¹` is admissible. The hypothesis forces `x ≠ 0`, so
`x⁻¹` is the true inverse of `x`. -/
theorem inv_mem_admissibleSubring (hA : IsAdmissibleAt (map (unitBall K).subtype U) P₀ c₀)
    (hG : LargeField.IsGaussPoint absVal P₀.fieldRange.toSubfield c₀) {x y : HahnSeries ℝ κ}
    (hx : x ∈ admissibleSubring U P₀ c₀) (hy : y ∈ admissibleSubring U P₀ c₀)
    (hxy : absVal (x * y - 1) < 1) : x⁻¹ ∈ admissibleSubring U P₀ c₀ := by
  have hy1 := absVal_le_one_of_mem_admissibleSubring hA hy
  obtain ⟨f, a, hf, rfl⟩ := hx
  obtain ⟨g, b, hg, rfl⟩ := hy
  have hπ := isAdmissiblePoint_evalWithInv hA
  have hfa := (HenselFun.IsHenselFun.absVal_sub_lt_and_le_one hf hπ).1
  have hgb := (HenselFun.IsHenselFun.absVal_sub_lt_and_le_one hg hπ).1
  have ha1 : absVal (evalWithInv U P₀ c₀ a) ≤ 1 := hπ.1 a
  have hba : b * a - 1 ∈ smallInvIdeal U := by
    refine mem_smallInvIdeal_of_absVal_lt_one hA hG ?_
    set π := evalWithInv U P₀ c₀
    have e : π (b * a - 1) = (f π * g π - 1) + π a * (π b - g π) + g π * (π a - f π) := by
      rw [map_sub, map_mul, map_one]
      ring
    rw [e]
    refine (Valuation.map_add _ _ _).trans_lt
      (max_lt ((Valuation.map_add _ _ _).trans_lt (max_lt hxy ?_)) ?_)
    · rw [map_mul, Valuation.map_sub_swap]
      exact (mul_le_of_le_one_left' ha1).trans_lt hgb
    · rw [map_mul, Valuation.map_sub_swap]
      exact (mul_le_of_le_one_left' hy1).trans_lt hfa
  exact ⟨_, _, HenselFun.IsHenselFun.inv hf hba, rfl⟩

/-- **Inverses near a unit of `𝒪_K`.** At an admissible Gauss point `(P₀, c₀)`, if `x` is
admissible and `|x - P₀ r| < 1` for some `r ∈ 𝒪_K` with `|r| = 1`, then `x⁻¹` is admissible: take
`y = P₀ r⁻¹`. -/
theorem inv_mem_admissibleSubring_of_sub (hA : IsAdmissibleAt (map (unitBall K).subtype U) P₀ c₀)
    (hG : LargeField.IsGaussPoint absVal P₀.fieldRange.toSubfield c₀) (r : unitBall K)
    (hr : absVal ((r : K) : Ω) = 1) {x : HahnSeries ℝ κ} (hx : x ∈ admissibleSubring U P₀ c₀)
    (h : absVal (x - P₀ (r : K)) < 1) : x⁻¹ ∈ admissibleSubring U P₀ c₀ := by
  have hP : absVal (P₀ (r : K)) = 1 := (hA.isPt r).trans hr
  have hP0 : P₀ (r : K) ≠ 0 := fun h0 => by simp [h0] at hP
  have hs : (r : K)⁻¹ ∈ unitBall K := by
    change absVal (((r : K)⁻¹ : K) : Ω) ≤ 1
    rw [IntermediateField.coe_inv, map_inv₀, hr, inv_one]
  refine inv_mem_admissibleSubring hA hG hx (apply_mem_admissibleSubring U P₀ c₀ ⟨_, hs⟩) ?_
  have e : x * P₀ (r : K)⁻¹ - 1 = (x - P₀ (r : K)) * (P₀ (r : K))⁻¹ := by
    rw [map_inv₀]
    field_simp
  rw [e, map_mul, map_inv₀, hP, inv_one, mul_one]
  exact h

end Singularity.Charts.Letter
