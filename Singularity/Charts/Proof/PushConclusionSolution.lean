/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.PushConclusion

/-!
# (D1) and (D5) at the pushed point from a solution of Statement C

Statement P (issue #1432), item PC.7g, step G13, at the level of `Ω`, for a datum `D` of Statement C at the pushed point and a solution `S` of Statement C. A solution of Statement C has the strict radius clause `c_{ℓ(l)} < γ s` and the visibility clause below the cap for every translation, so no translation is loose and no marking is needed. The directions of the direction data are sent to translations by `idx`, and each group `γ` has a genuine direction that is not norm-nonincreasing at a radius `r > 0` with `Dc² γ r ≤ cap` for every cap. Then the directions below their cap, `F = {l | c_{ℓ(idx l)} < cap(idx l)}`, satisfy (D1) and (D5).

* `Charts.Datum.Solution.isOmegaDirectionConclusion_of_isSolution`: a solution of Statement C with a witness for each group gives (D1) and (D5) for `F`.

Let `l` be the witness of `γ` and `j = idx l`. The radius clause at `r` gives `c_{ℓ(j)} < γ r`, so `Dc² c_{ℓ(j)} < Dc² γ r ≤ cap(j')` for every `j'`. With `Dc ≥ 1` this puts `l` in `F`, gives `Dc c_{ℓ(j)} < cap(j) < 1`, and gives `Dc² c_{ℓ(j)} < cap(idx l') ≤ c_{ℓ(idx l')}` for every direction `l'` outside `F`. (D5) is the visibility clause of the solution.

## An example

Take `D` with two translations, caps `1/2`, `γ = 2`, and `S` with `c_{ℓ(1)} = 1/2`, `c_{ℓ(2)} = 1/60`. With `Dc = 2`, one group whose only direction is the genuine `α_2`, and `r = 1/16`, suppose `α_2` is not norm-nonincreasing at `1/16`. Then `Dc² γ r = 1/2`, the radius clause gives `1/60 < 1/8`, and `F` holds the direction of `α_2`, with `2 · 1/60 ≤ 1`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

universe u

namespace Singularity.Charts.Datum

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ] {D : Datum k κ}

/-- (D1) and (D5) at the pushed point for a solution of Statement C. Let `S` be a solution of a datum `D` of Statement C, and let each group `γ` have a genuine direction that is not norm-nonincreasing at a radius `r > 0` with `Dc² γ r ≤ cap` for every cap, where `Dc ≥ 1`. Then the directions below their cap satisfy (D1) and (D5). -/
theorem Solution.isOmegaDirectionConclusion_of_isSolution
    {G : (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) → Prop} {n : ℕ} (hD : D.IsDatum G n)
    {S : D.Solution} (hS : S.IsSolution G) {Γ : Type*} {Dir : Γ → Type*}
    (idx : (Σ γ, Dir γ) → Fin D.m) (genuine : ∀ γ, Dir γ → Prop) {Dc r : ℝ≥0} (hDc : 1 ≤ Dc)
    (hr : 0 < r) (hcap : ∀ j, Dc ^ 2 * (D.γ * r) ≤ D.cap j)
    (hwit : ∀ γ, ∃ l, genuine γ l ∧ ¬ IsNormNonincreasingAt D.field (D.α (idx ⟨γ, l⟩)) r) :
    S.IsOmegaDirectionConclusion idx genuine Dc {l | S.c (S.ℓ (idx l)) < D.cap (idx l)} where
  D1 γ := by
    obtain ⟨l, hgen, hmove⟩ := hwit γ
    have hc : S.c (S.ℓ (idx ⟨γ, l⟩)) < D.γ * r := hS.radius _ r hr hmove
    have hlt : ∀ j', Dc ^ 2 * S.c (S.ℓ (idx ⟨γ, l⟩)) < D.cap j' := fun j' =>
      (mul_lt_mul_of_pos_left hc (pow_pos (zero_lt_one.trans_le hDc) 2)).trans_le (hcap j')
    have hsq : Dc * S.c (S.ℓ (idx ⟨γ, l⟩)) ≤ Dc ^ 2 * S.c (S.ℓ (idx ⟨γ, l⟩)) :=
      mul_le_mul_of_nonneg_right (le_self_pow₀ hDc two_ne_zero) zero_le
    have hone : S.c (S.ℓ (idx ⟨γ, l⟩)) ≤ Dc * S.c (S.ℓ (idx ⟨γ, l⟩)) :=
      le_mul_of_one_le_left zero_le hDc
    refine ⟨l, hgen, (hone.trans hsq).trans_lt (hlt _), ?_, fun l' hl' => ?_⟩
    · exact (hsq.trans_lt (hlt (idx ⟨γ, l⟩))).le.trans (hD.cap_lt_one (idx ⟨γ, l⟩)).le
    · exact (hlt (idx l')).le.trans (not_lt.1 hl')
  D5 l hl := hS.visible (idx l) hl

end Singularity.Charts.Datum
