/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Rescaled
import Singularity.Monomialization.Basic.Setting
import Singularity.Statements.StableChartFlat

/-!
# Marked `C♭`: floors on chosen translations

This file sets up a proof-side strengthening of `C♭` (`Charts.StableChartFlatWith`) for the corank induction. Nothing under `Statements/` changes: `IsFlatDatum`, `IsFlatSolution` and `StableChartFlatWith` are used as they are.

A *marking* of a datum is a finite set `Λ` of translation indices with a floor `ρ_l` for each marked `l`. A *marked datum* is a `C♭` datum with `0 < ρ_l ≤ cap(α_l)` and `α_l` norm-nonincreasing at `ρ_l` for every marked `l`. The induction statement `(I_c)` also asks each marked translation to be a coordinate translation of a regular local chart; for an arbitrary (H5♭) series a floor can be unreachable (see `Charts.MarkedFlatUpToCorank`). A *marked solution* is a `C♭` solution with `c_{ℓ(l)} ≥ ρ_l` for every marked `l`. Unmarked translations keep exactly the `C♭` clauses, so the tiny radius lemma can still realize them; marked ones sit in the window `ρ_l ≤ c_{ℓ(l)} ≤ cap(α_l)`. The induction on the corank of `K(a)` carries such floors from one push to the next, which plain `C♭` cannot record.

## Main definitions and results

* `Charts.Datum.Marking`, `Charts.Datum.IsMarkedFlatDatum`, `Charts.Datum.Solution.IsMarkedFlatSolution`, `Charts.Datum.Marking.empty`: markings, marked data and marked solutions.
* `Charts.Datum.isMarkedFlatDatum_empty_iff`, `Charts.Datum.Solution.isMarkedFlatSolution_empty_iff`: with the empty marking the marked notions are the `C♭` notions.
* `Charts.Datum.Solution.IsSolution.isMarkedFlatSolution`: a full solution (`IsSolution`, with visibility (3c)) is a marked solution for every marking, so the marked form lies between `C♭` and the full form.
* `Charts.MarkedFlatUpToCorank`, `Charts.MarkedFlatPushStep`: the marked induction statement `(I_c)` and the push step from `(I_c)` to `(I_{c+1})`.
* `Charts.stableChartFlatWith_of_markedFlatUpToCorank`: marked `(I_c)` for every `c` gives `C♭`, through the empty marking.

## The proof

For the floor of a full solution, let `l` be marked. If `c_{ℓ(l)} = cap(α_l)`, then `ρ_l ≤ cap(α_l) = c_{ℓ(l)}`. Otherwise visibility (3c) and Lemma 21.1.8(a) give `ρ_l ≤ c_{ℓ(l)}` because `α_l` is norm-nonincreasing at `ρ_l` (`Charts.Datum.Solution.IsSolution.le_c_of_lt_cap`); its constant coefficient is the identity by (H5♭).
-/

open NNReal

universe u

namespace Singularity

namespace Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

namespace Datum

/-- A marking of a datum: a finite set `Λ` of translation indices and a floor `ρ_l` for each translation (only the floors of marked translations are used). This is proof-side data for the corank induction. -/
structure Marking (D : Datum k κ) where
  /-- The marked translations. -/
  Λ : Finset (Fin D.m)
  /-- The floors of the translations. -/
  ρ : Fin D.m → ℝ≥0

/-- A marked datum of `C♭`: the hypotheses of `C♭` (`IsFlatDatum`) and, for every marked translation `α_l`, a floor `0 < ρ_l ≤ cap(α_l)` at which `α_l` is norm-nonincreasing. -/
structure IsMarkedFlatDatum (G : (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) → Prop) (n : ℕ)
    (D : Datum k κ) (M : D.Marking) : Prop where
  flat : D.IsFlatDatum G n
  floor_pos : ∀ l ∈ M.Λ, 0 < M.ρ l
  floor_le_cap : ∀ l ∈ M.Λ, M.ρ l ≤ D.cap l
  floor_norm : ∀ l ∈ M.Λ, IsNormNonincreasingAt D.field (D.α l) (M.ρ l)

/-- A marked solution: a solution of `C♭` (`IsFlatSolution`) whose marked translations sit at radius at least their floor, `ρ_l ≤ c_{ℓ(l)}`. -/
structure Solution.IsMarkedFlatSolution (G : (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) → Prop)
    {D : Datum k κ} (M : D.Marking) (S : D.Solution) : Prop where
  flat : S.IsFlatSolution G
  floor : ∀ l ∈ M.Λ, M.ρ l ≤ S.c (S.ℓ l)

/-- The empty marking: no translation is marked. -/
def Marking.empty (D : Datum k κ) : D.Marking :=
  ⟨∅, fun _ => 0⟩

/-- With the empty marking, a marked datum is exactly a datum of `C♭`. -/
theorem isMarkedFlatDatum_empty_iff {G : (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) → Prop} {n : ℕ}
    {D : Datum k κ} : D.IsMarkedFlatDatum G n (Marking.empty D) ↔ D.IsFlatDatum G n :=
  ⟨IsMarkedFlatDatum.flat, fun h =>
    { flat := h
      floor_pos := fun l hl => by simp [Marking.empty] at hl
      floor_le_cap := fun l hl => by simp [Marking.empty] at hl
      floor_norm := fun l hl => by simp [Marking.empty] at hl }⟩

/-- With the empty marking, a marked solution is exactly a solution of `C♭`. -/
theorem Solution.isMarkedFlatSolution_empty_iff
    {G : (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) → Prop} {D : Datum k κ} {S : D.Solution} :
    S.IsMarkedFlatSolution G (Marking.empty D) ↔ S.IsFlatSolution G :=
  ⟨IsMarkedFlatSolution.flat, fun h =>
    { flat := h
      floor := fun l hl => by simp [Marking.empty] at hl }⟩

/-- A full solution (`IsSolution`, with visibility (3c)) of a marked datum is a marked solution: below the cap, visibility and Lemma 21.1.8(a) give `ρ_l ≤ c_{ℓ(l)}` (`IsSolution.le_c_of_lt_cap`), and at the cap `ρ_l ≤ cap(α_l)`. So the floor is the part of (3c) that bounds the radius. -/
theorem Solution.IsSolution.isMarkedFlatSolution
    {G : (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) → Prop} {n : ℕ} {D : Datum k κ} {M : D.Marking}
    (hD : D.IsMarkedFlatDatum G n M) {S : D.Solution} (hS : S.IsSolution G) :
    S.IsMarkedFlatSolution G M where
  flat := hS.isFlatSolution
  floor l hl := by
    rcases (hS.cap l).lt_or_eq with hlt | heq
    · exact hS.le_c_of_lt_cap (hD.flat.integralModel l).1 (hD.floor_pos l hl)
        (hD.floor_norm l hl) hlt
    · rw [heq]
      exact hD.floor_le_cap l hl

end Datum

open Datum

variable (k) in
/-- The marked induction statement `(I_c)` in transcendence degree `n`, for the class `G` of generic flows: for every algebraically closed `κ ⊇ k` as in `C♭`, every marked datum of `C♭` whose field `K(a)` has corank at most `c`, and whose marked translations are coordinate translations of regular local charts, has a marked solution. This is a proof-side strengthening of `C♭` used by the corank induction.

The hypothesis on the marked translations is the `chart` and `translation` clauses of `Charts.Datum.IsTightFlatDatum`, without `pinned`. It is needed: without it, `(I_0)` fails for every perfect `k` and every `n ≥ 2`. Take `K = k(x, y)` with `|x| = e⁻¹` and `y` of residue transcendental over `k`, one translation `α(x) = x`, `α(y) = y + ∑_{e ≥ 1} x^{-⌊e s⌋} X^e` with `s ∈ (0, 1)` irrational, marked with floor `ρ = |x|^s`. Then `α` satisfies (H5♭) with `d = x` and is norm-nonincreasing at `ρ`. In a marked solution with `v = u_{ℓ(l)}`, each `v^e x^{-⌊e s⌋}` lies in the chart ring. If `|v| > ρ` these values are unbounded. If `|v| = ρ` they equal `|x|^{e s - ⌊e s⌋} < 1` and come arbitrarily close to `1`, so they do not lie in the maximal ideal generated by the coordinates. -/
def MarkedFlatUpToCorank (n : ℕ)
    (G : ∀ (κ : Type u) [Field κ] [Algebra k κ], (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) → Prop)
    (c : ℕ) : Prop :=
  ∀ (κ : Type u) [Field κ] [IsAlgClosed κ] [Algebra k κ],
    Cardinal.aleph0 < Algebra.trdeg k κ → Cardinal.mk k < Algebra.trdeg k κ →
      ∀ (D : Datum k κ) (M : D.Marking), D.IsMarkedFlatDatum (G κ) n M →
        (∀ l ∈ M.Λ, IsRegularLocalChart D.field (D.σ l)) →
        (∀ l ∈ M.Λ, IsCoordinateTranslation D.field (D.σ l) (D.dir l) (D.α l)) →
        Monomialization.corank (adjoinTuple D.field D.a) ≤ c →
        ∃ S : D.Solution, S.IsMarkedFlatSolution (G κ) M

variable (k) in
/-- The marked push step: marked `(I_c)` gives marked `(I_{c+1})` for every `c`. This is what the push, the floor lemma and the descent of the corank induction have to prove. -/
def MarkedFlatPushStep (n : ℕ)
    (G : ∀ (κ : Type u) [Field κ] [Algebra k κ], (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) → Prop) :
    Prop :=
  ∀ c, MarkedFlatUpToCorank k n G c → MarkedFlatUpToCorank k n G (c + 1)

/-- Marked `(I_c)` for every `c` gives `C♭`: a datum of `C♭` is a marked datum with the empty marking, the hypotheses on marked translations are vacuous, and a marked solution for the empty marking is a solution of `C♭`. -/
theorem stableChartFlatWith_of_markedFlatUpToCorank {n : ℕ}
    {G : ∀ (κ : Type u) [Field κ] [Algebra k κ], (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) → Prop}
    (h : ∀ c, MarkedFlatUpToCorank k n G c) : StableChartFlatWith k n G := by
  intro κ _ _ _ h0 h1 D hD
  obtain ⟨S, hS⟩ := h (Monomialization.corank (adjoinTuple D.field D.a)) κ h0 h1 D
    (Marking.empty D) (isMarkedFlatDatum_empty_iff.2 hD) (fun l hl => by simp [Marking.empty] at hl)
    (fun l hl => by simp [Marking.empty] at hl) le_rfl
  exact ⟨S, Solution.isMarkedFlatSolution_empty_iff.1 hS⟩

/-- The corank induction: the base case `(I_0)` and the marked push step give `(I_c)` for every `c`. -/
theorem markedFlatUpToCorank_of_pushStep {n : ℕ}
    {G : ∀ (κ : Type u) [Field κ] [Algebra k κ], (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) → Prop}
    (h0 : MarkedFlatUpToCorank k n G 0) (hstep : MarkedFlatPushStep k n G) :
    ∀ c, MarkedFlatUpToCorank k n G c
  | 0 => h0
  | c + 1 => hstep c (markedFlatUpToCorank_of_pushStep h0 hstep c)

end Charts

end Singularity
