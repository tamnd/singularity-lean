/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.TightFlat

/-!
# (D1) and (D5) at the pushed point

Statement P (issue #1432), item PC.7g, step G13, at the level of `Ω`. Let `D` be a tight-flat datum of `C♭` at the pushed point, with marking `M`, and `S` a tight-flat solution. The translations outside `M.Λ` are the loose ones: they are norm-nonincreasing at their radius `ρ_l`, and the solution has `c_{ℓ(l)} < γ ρ_l` and is visible below the cap (the radius and visibility clauses of the loose case). The directions of the direction data are sent to translations by `idx`, and each group `γ` has a genuine direction that is not norm-nonincreasing at a radius `r` with `Dc² γ r ≤ cap`. Then the directions below their cap, `F = {l | c_{ℓ(idx l)} < cap(idx l)}`, satisfy (D1) and (D5): the witness of each group is in `F` with `Dc c ≤ 1` and `Dc² c ≤ c'` for every direction outside `F`, and every direction in `F` is visible (`Charts.Datum.Solution.isOmegaDirectionConclusion_of_isTightFlatSolution`).

## Main definitions and results

* `Charts.Datum.Solution.IsVisible`: clause (3c) for one translation of a solution.
* `Charts.Datum.Solution.IsOmegaDirectionConclusion`: (D1) and (D5) for a solution, at the level of `Ω`.
* `Charts.Datum.Solution.isOmegaDirectionConclusion_of_isTightFlatSolution`: a tight-flat solution with the loose clauses and a witness for each group gives them.

## The proof

Let `l` be the witness of `γ` and `j = idx l`, not norm-nonincreasing at `r`. If `j` is marked, `c_{ℓ(j)} < γ r` is the radius clause of a tight-flat solution. If `j` is loose, `α_j` is norm-nonincreasing at `ρ_j`, so `ρ_j < r` and `c_{ℓ(j)} < γ ρ_j < γ r`. Either way `Dc² c_{ℓ(j)} < Dc² γ r ≤ cap`, for every cap. With `Dc ≥ 1` this gives `c_{ℓ(j)} < cap(j)`, so `l ∈ F`, and `Dc c_{ℓ(j)} < cap < 1`. A direction `l'` outside `F` has `c_{ℓ(idx l')} ≥ cap(idx l') > Dc² c_{ℓ(j)}`. (D5) is the visibility clause of the marked or of the loose translations.

## An example

Take `D` with one marked translation `α_1` and one loose translation `α_2`, caps `1/2`, `γ = 2`, floors `ρ_1 = 1/2`, `ρ_2 = 1/100`, and `S` with `c_{ℓ(1)} = 1/2`, `c_{ℓ(2)} = 1/60` (so `c < 2 ρ_2`). With `Dc = 2`, one group whose only direction is the genuine `α_2`, and `r = 1/16`: `α_2` is not norm-nonincreasing at `r > ρ_2` (its radius is attained), and `Dc² γ r = 1/2`. Then `F` holds the direction of `α_2`, with `2 · 1/60 ≤ 1`.
-/

open NNReal

universe u

namespace Singularity

namespace Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

namespace Datum

variable {D : Datum k κ}

/-- Clause (3c) for the translation `α_l` of a solution, in the shape of `IsSolution.visible`: some coefficient `e ≥ 1` of `α'_l`, rescaled by `u_{ℓ(l)}^e`, sends an element of the chart ring, or a coordinate divided by itself, to an element of absolute value `1`. -/
def Solution.IsVisible (S : D.Solution) (l : Fin D.m) : Prop :=
  ∃ e, 1 ≤ e ∧
    ((∃ f ∈ S.C.ring, absVal (S.u (S.ℓ l) ^ e * seriesCoeff S.field (S.α' l) e f) = 1) ∨
      ∃ i, absVal (S.u (S.ℓ l) ^ e * seriesCoeff S.field (S.α' l) e (S.C.z i) / S.C.z i) = 1)

/-- (D1) and (D5) at the level of `Ω`, for the directions `Σ γ, Dir γ` sent to translations by `idx`, the genuine directions, the constant `Dc` and the visible set `F`.
* (D1): each group `γ` has a genuine direction `l ∈ F` with `Dc c ≤ 1` and `Dc² c ≤ c'` for the radius `c'` of every direction outside `F`.
* (D5): every direction in `F` is visible. -/
structure Solution.IsOmegaDirectionConclusion (S : D.Solution) {Γ : Type*} {Dir : Γ → Type*}
    (idx : (Σ γ, Dir γ) → Fin D.m) (genuine : ∀ γ, Dir γ → Prop) (Dc : ℝ≥0)
    (F : Set (Σ γ, Dir γ)) : Prop where
  D1 : ∀ γ, ∃ l, genuine γ l ∧ ⟨γ, l⟩ ∈ F ∧ Dc * S.c (S.ℓ (idx ⟨γ, l⟩)) ≤ 1 ∧
    ∀ l' ∉ F, Dc ^ 2 * S.c (S.ℓ (idx ⟨γ, l⟩)) ≤ S.c (S.ℓ (idx l'))
  D5 : ∀ l ∈ F, S.IsVisible (idx l)

/-- (D1) and (D5) at the pushed point. A tight-flat solution `S` of a tight-flat datum, whose loose translations (those outside `M.Λ`) are norm-nonincreasing at their radius, have `c < γ ρ` and are visible below the cap, gives (D1) and (D5) for the directions below their cap, provided each group has a genuine direction that is not norm-nonincreasing at a radius `r > 0` with `Dc² γ r ≤ cap` for every cap, and `Dc ≥ 1`. -/
theorem Solution.isOmegaDirectionConclusion_of_isTightFlatSolution
    {G : (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) → Prop} {n : ℕ} {M : D.Marking}
    (hD : D.IsTightFlatDatum G n M) {S : D.Solution} (hS : S.IsTightFlatSolution G M)
    (hLoNorm : ∀ l ∉ M.Λ, IsNormNonincreasingAt D.field (D.α l) (M.ρ l))
    (hLoRadius : ∀ l ∉ M.Λ, S.c (S.ℓ l) < D.γ * M.ρ l)
    (hLoVisible : ∀ l ∉ M.Λ, S.c (S.ℓ l) < D.cap l → S.IsVisible l)
    {Γ : Type*} {Dir : Γ → Type*} (idx : (Σ γ, Dir γ) → Fin D.m) (genuine : ∀ γ, Dir γ → Prop)
    {Dc r : ℝ≥0} (hDc : 1 ≤ Dc) (hr : 0 < r) (hcap : ∀ j, Dc ^ 2 * (D.γ * r) ≤ D.cap j)
    (hwit : ∀ γ, ∃ l, genuine γ l ∧ ¬ IsNormNonincreasingAt D.field (D.α (idx ⟨γ, l⟩)) r) :
    S.IsOmegaDirectionConclusion idx genuine Dc {l | S.c (S.ℓ (idx l)) < D.cap (idx l)} where
  D1 γ := by
    obtain ⟨l, hgen, hmove⟩ := hwit γ
    set j := idx ⟨γ, l⟩
    have hc : S.c (S.ℓ j) < D.γ * r := by
      by_cases hj : j ∈ M.Λ
      · exact hS.radius hD j hj r hr hmove
      · have hρ : M.ρ j < r := lt_of_not_ge fun hle => hmove ((hLoNorm j hj).mono hle)
        exact (hLoRadius j hj).trans
          (mul_lt_mul_of_pos_left hρ (zero_lt_one.trans hD.flat.one_lt_γ))
    have hlt : ∀ j', Dc ^ 2 * S.c (S.ℓ j) < D.cap j' := fun j' =>
      (mul_lt_mul_of_pos_left hc (pow_pos (zero_lt_one.trans_le hDc) 2)).trans_le (hcap j')
    have hle : Dc * S.c (S.ℓ j) ≤ Dc ^ 2 * S.c (S.ℓ j) :=
      mul_le_mul_of_nonneg_right (le_self_pow₀ hDc two_ne_zero) zero_le
    have hle1 : S.c (S.ℓ j) ≤ Dc * S.c (S.ℓ j) := le_mul_of_one_le_left zero_le hDc
    refine ⟨l, hgen, (hle1.trans hle).trans_lt (hlt j), ?_, fun l' hl' => ?_⟩
    · exact (hle.trans_lt (hlt j)).le.trans (hD.flat.cap_lt_one j).le
    · exact (hlt (idx l')).le.trans (not_lt.1 hl')
  D5 l hl := by
    by_cases hj : idx l ∈ M.Λ
    · exact hS.visible (idx l) hj hl
    · exact hLoVisible (idx l) hj hl

end Datum

end Charts

end Singularity
