/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.MarkedFlat

/-!
# Tight `C♭`: marked translations pinned at their floor

This file states a proof-side strengthening of marked `C♭` (`Charts.Datum.IsMarkedFlatDatum`). Nothing under `Statements/` changes.

A *tight-flat datum* is a marked datum of `C♭` whose marked translations are coordinate translations of regular local charts, each pinned at its floor: the floor `ρ_l` is the cap of `α_l`, or `α_l` is tight at `ρ_l`. A *tight-flat solution* is a solution of `C♭` in which every marked translation sits exactly at its floor, `c_{ℓ(l)} = ρ_l`, and is visible there (clause (3c), in the shape of `IsSolution.visible`). Unmarked translations keep exactly the `C♭` clauses. The statement `C♭`-tight asks for a tight-flat solution of every tight-flat datum.

## Main definitions and results

* `Charts.Datum.IsTightFlatDatum`, `Charts.Datum.Solution.IsTightFlatSolution`: tight-flat data and solutions.
* `Charts.Datum.Solution.IsTightFlatSolution.radius`: the strict clause (3a) holds for the marked translations.
* `Charts.Datum.Solution.IsTightFlatSolution.isMarkedFlatSolution`: a tight-flat solution is a marked solution.
* `Charts.Datum.isTightFlatDatum_empty_iff`, `Charts.Datum.Solution.isTightFlatSolution_empty_iff`: with the empty marking the tight-flat notions are the `C♭` notions.
* `Charts.StableChartFlatTightWith`: the statement `C♭`-tight.
* `Charts.stableChartFlatWith_of_stableChartFlatTightWith`: `C♭`-tight gives `C♭`, through the empty marking.

## The proof

For the radius clause, let `l` be marked and `s > 0` a radius at which `α_l` is not norm-nonincreasing. Since `α_l` is norm-nonincreasing at its floor `ρ_l`, it is norm-nonincreasing at every `s ≤ ρ_l`, so `ρ_l < s`. Then `c_{ℓ(l)} = ρ_l < s ≤ γ s` because `γ > 1`.
-/

open NNReal

universe u

namespace Singularity

namespace Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

namespace Datum

/-- A tight-flat datum: a marked datum of `C♭` whose marked translations are coordinate translations of regular local charts, pinned at their floor: the floor is the cap, or the translation is tight there. Both branches keep the fields `floor_pos`, `floor_le_cap` and `floor_norm` of `IsMarkedFlatDatum`, and `M.Λ` is an arbitrary finite set of translations. -/
structure IsTightFlatDatum (G : (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) → Prop) (n : ℕ)
    (D : Datum k κ) (M : D.Marking) : Prop extends D.IsMarkedFlatDatum G n M where
  chart : ∀ l ∈ M.Λ, IsRegularLocalChart D.field (D.σ l)
  translation : ∀ l ∈ M.Λ, IsCoordinateTranslation D.field (D.σ l) (D.dir l) (D.α l)
  pinned : ∀ l ∈ M.Λ, M.ρ l = D.cap l ∨ IsTightAt D.field (D.α l) (M.ρ l)

/-- A tight-flat solution: a solution of `C♭` in which every marked translation sits exactly at its floor and is visible (clause (3c), in the shape of `IsSolution.visible`). -/
structure Solution.IsTightFlatSolution (G : (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) → Prop)
    {D : Datum k κ} (M : D.Marking) (S : D.Solution) : Prop where
  flat : S.IsFlatSolution G
  radius_eq : ∀ l ∈ M.Λ, S.c (S.ℓ l) = M.ρ l
  visible : ∀ l ∈ M.Λ, S.c (S.ℓ l) < D.cap l → ∃ e, 1 ≤ e ∧
    ((∃ f ∈ S.C.ring, absVal (S.u (S.ℓ l) ^ e * seriesCoeff S.field (S.α' l) e f) = 1) ∨
      ∃ i, absVal (S.u (S.ℓ l) ^ e * seriesCoeff S.field (S.α' l) e (S.C.z i) / S.C.z i) = 1)

/-- The strict clause (3a) for marked translations: `c_{ℓ(l)} = ρ_l`, and `α_l` is norm-nonincreasing at every `s ≤ ρ_l`, so a failure at `s` forces `ρ_l < s ≤ γ s`. -/
theorem Solution.IsTightFlatSolution.radius {G : (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) → Prop}
    {n : ℕ} {D : Datum k κ} {M : D.Marking} (hD : D.IsTightFlatDatum G n M) {S : D.Solution}
    (hS : S.IsTightFlatSolution G M) :
    ∀ l ∈ M.Λ, ∀ s : ℝ≥0, 0 < s → ¬ IsNormNonincreasingAt D.field (D.α l) s →
      S.c (S.ℓ l) < D.γ * s := by
  intro l hl s _ hn
  rw [hS.radius_eq l hl]
  have hlt : M.ρ l < s := lt_of_not_ge fun hle => hn ((hD.floor_norm l hl).mono hle)
  exact hlt.trans_le (le_mul_of_one_le_left (by positivity) hD.flat.one_lt_γ.le)

/-- A tight-flat solution is a marked solution: the radius of a marked translation is its floor. -/
theorem Solution.IsTightFlatSolution.isMarkedFlatSolution
    {G : (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) → Prop} {D : Datum k κ} {M : D.Marking}
    {S : D.Solution} (hS : S.IsTightFlatSolution G M) : S.IsMarkedFlatSolution G M where
  flat := hS.flat
  floor l hl := (hS.radius_eq l hl).ge

/-- With the empty marking, a tight-flat datum is exactly a datum of `C♭`. -/
theorem isTightFlatDatum_empty_iff {G : (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) → Prop} {n : ℕ}
    {D : Datum k κ} : D.IsTightFlatDatum G n (Marking.empty D) ↔ D.IsFlatDatum G n :=
  ⟨fun h => h.flat, fun h =>
    { toIsMarkedFlatDatum := isMarkedFlatDatum_empty_iff.2 h
      chart := fun l hl => by simp [Marking.empty] at hl
      translation := fun l hl => by simp [Marking.empty] at hl
      pinned := fun l hl => by simp [Marking.empty] at hl }⟩

/-- With the empty marking, a tight-flat solution is exactly a solution of `C♭`. -/
theorem Solution.isTightFlatSolution_empty_iff
    {G : (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) → Prop} {D : Datum k κ} {S : D.Solution} :
    S.IsTightFlatSolution G (Marking.empty D) ↔ S.IsFlatSolution G :=
  ⟨IsTightFlatSolution.flat, fun h =>
    { flat := h
      radius_eq := fun l hl => by simp [Marking.empty] at hl
      visible := fun l hl => by simp [Marking.empty] at hl }⟩

end Datum

open Datum

variable (k) in
/-- Statement `C♭`-tight over `k` in transcendence degree `n`, for the class `G` of generic flows: for every algebraically closed `κ ⊇ k` as in `C♭`, every tight-flat datum has a tight-flat solution. This is a proof-side strengthening of `C♭`. -/
def StableChartFlatTightWith (n : ℕ)
    (G : ∀ (κ : Type u) [Field κ] [Algebra k κ], (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) → Prop) :
    Prop :=
  ∀ (κ : Type u) [Field κ] [IsAlgClosed κ] [Algebra k κ],
    Cardinal.aleph0 < Algebra.trdeg k κ → Cardinal.mk k < Algebra.trdeg k κ →
      ∀ (D : Datum k κ) (M : D.Marking), D.IsTightFlatDatum (G κ) n M →
        ∃ S : D.Solution, S.IsTightFlatSolution (G κ) M

/-- `C♭`-tight gives `C♭`: a datum of `C♭` is a tight-flat datum with the empty marking, and a tight-flat solution for the empty marking is a solution of `C♭`. -/
theorem stableChartFlatWith_of_stableChartFlatTightWith {n : ℕ}
    {G : ∀ (κ : Type u) [Field κ] [Algebra k κ], (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) → Prop}
    (h : StableChartFlatTightWith k n G) : StableChartFlatWith k n G := by
  intro κ _ _ _ h0 h1 D hD
  obtain ⟨S, hS⟩ := h κ h0 h1 D (Marking.empty D) (isTightFlatDatum_empty_iff.2 hD)
  exact ⟨S, hS.flat⟩

end Charts

end Singularity
