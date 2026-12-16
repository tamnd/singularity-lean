/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.Induction.State

/-!
# The disc of a state

Definition 15.1.1 of Volume 10 of the handbook. The disc `B_l(U)` of a state `(l, U)` is the set of points of `Ω` closer to `U` than every element of `l`. The book uses the same formula for every subfield `F ⊆ Ω` and every `U ∈ Ω`, and so does this file.

Lemma 15.1.3 says that the disc of a state of distance `δ` is one of the two discs of radius `δ` around `U`, and that it does not change when `l` is replaced by its henselization `l^h`. Parts (a) and (d) are proved here. Parts (b) and (c) are proved here for any subfield `F'` containing `F` and contained in the closure of `F`; `OneVariable/Measure.lean` applies them to `F' = l^h`.

## Main definitions

* `disc F U`: Definition 15.1.1, `B_F(U) = {z ∈ Ω : |U - z| < |U - c| for every c ∈ F}`.

## Main results

* `distance_le_absVal`, `IsState.absVal_le_one` and `IsState.distance_eq_one`: Lemma 15.1.3(a), `δ ≤ |U| ≤ 1`, and `δ = 1` if `|U| = 1`.
* `distance_le_of_isDense` and `distance_eq_of_isDense`: Lemma 15.1.3(b) for a subfield `F'` with `F ⊆ F' ⊆ closure(F)`, no `c ∈ F'` has `|U - c| < dist(U, F)`, and `dist(U, F') = dist(U, F)`.
* `disc_eq_of_isDense`: Lemma 15.1.3(c) for such `F'` with `U ∉ F'`, `B_F(U) = B_{F'}(U)`.
* `disc_eq_of_attained` and `disc_eq_of_not_attained`: Lemma 15.1.3(d), `B_F(U)` is the open disc `D^-(U, δ)` if `δ` is attained in `F`, and the closed disc `D(U, δ)` otherwise.
* `disc_anti`: the first half of Proposition 15.1.5(d), the disc shrinks when the field grows.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

universe u

namespace Singularity.Monomialization

open Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- Definition 15.1.1, the disc `B_F(U) = {z ∈ Ω : |U - z| < |U - c| for every c ∈ F}` of `U` over the subfield `F`; for a state `(l, U)` it is the disc of the state. -/
def disc (F : IntermediateField k (HahnSeries ℝ κ)) (U : HahnSeries ℝ κ) : Set (HahnSeries ℝ κ) :=
  {z | ∀ c ∈ F, absVal (U - z) < absVal (U - c)}

variable {F F' : IntermediateField k (HahnSeries ℝ κ)} {U : HahnSeries ℝ κ}

/-- The distance `dist(U, F)` is at most `|U - c|` for every `c ∈ F`. -/
theorem distance_le {c : HahnSeries ℝ κ} (hc : c ∈ F) : distance F U ≤ absVal (U - c) :=
  ciInf_le (OrderBot.bddBelow _) (⟨c, hc⟩ : F)

/-- A bound `r ≤ dist(U, F)` holds exactly when `r ≤ |U - c|` for every `c ∈ F`. -/
theorem le_distance_iff {r : ℝ≥0} : r ≤ distance F U ↔ ∀ c ∈ F, r ≤ absVal (U - c) :=
  ⟨fun h _ hc => h.trans (distance_le hc), fun h => le_ciInf fun c => h c c.2⟩

/-- If `dist(U, F) < r`, some `c ∈ F` has `|U - c| < r`. -/
theorem exists_lt_of_distance_lt {r : ℝ≥0} (h : distance F U < r) :
    ∃ c ∈ F, absVal (U - c) < r := by
  obtain ⟨c, hc⟩ := exists_lt_of_ciInf_lt h
  exact ⟨c, c.2, hc⟩

/-- The point `U` lies in its disc `B_F(U)` when `U ∉ F`. -/
theorem mem_disc_self (hU : U ∉ F) : U ∈ disc F U := by
  intro c hc
  rw [sub_self, map_zero, pos_iff_ne_zero, Ne, map_eq_zero, sub_eq_zero]
  rintro rfl
  exact hU hc

/-- The first half of Proposition 15.1.5(d): if `F ⊆ F'`, then `B_{F'}(U) ⊆ B_F(U)`. -/
theorem disc_anti (h : F ≤ F') : disc F' U ⊆ disc F U :=
  fun _ hz c hc => hz c (h hc)

/-- Lemma 15.1.3(a), `δ ≤ |U|` for a state `(l, U)` of distance `δ`. It holds for every subfield `F` and every `U`, since `0 ∈ F`. -/
theorem distance_le_absVal : distance F U ≤ absVal U := by
  simpa using distance_le (F := F) (U := U) (zero_mem F)

/-- Lemma 15.1.3(a), `|U| ≤ 1` for a state `(l, U)`. -/
theorem IsState.absVal_le_one (h : IsState F U) : absVal U ≤ 1 :=
  h.absVal_lt_or.elim le_of_lt fun h => h.1.le

/-- Lemma 15.1.3(a), a state `(l, U)` with `|U| = 1` has distance `δ = 1`. -/
theorem IsState.distance_eq_one (h : IsState F U) (hU : absVal U = 1) : distance F U = 1 := by
  refine le_antisymm (hU ▸ distance_le_absVal) (le_distance_iff.2 fun c hc => ?_)
  rcases h.absVal_lt_or with h' | h'
  · exact absurd hU h'.ne
  · exact h'.2 c hc

/-- Lemma 15.1.3(b) for a subfield `F'` contained in the closure of `F`: no `c ∈ F'` has `|U - c| < dist(U, F)`. -/
theorem distance_le_of_isDense
    (hcl : ∀ c ∈ F', ∀ ε : ℝ≥0, 0 < ε → ∃ c' ∈ F, absVal (c - c') < ε)
    {c : HahnSeries ℝ κ} (hc : c ∈ F') : distance F U ≤ absVal (U - c) := by
  refine not_lt.1 fun hlt => ?_
  obtain ⟨c', hc', hcc'⟩ := hcl c hc _ (lt_of_le_of_lt zero_le hlt)
  have : absVal (U - c') < distance F U := by
    rw [show U - c' = (U - c) + (c - c') by ring]
    exact Valuation.map_add_lt _ hlt hcc'
  exact (distance_le hc').not_gt this

/-- Lemma 15.1.3(b) for a subfield `F'` with `F ⊆ F'` contained in the closure of `F`: `dist(U, F') = dist(U, F)`. -/
theorem distance_eq_of_isDense (hFF' : F ≤ F')
    (hcl : ∀ c ∈ F', ∀ ε : ℝ≥0, 0 < ε → ∃ c' ∈ F, absVal (c - c') < ε) :
    distance F' U = distance F U :=
  le_antisymm (le_distance_iff.2 fun _ hc => distance_le (hFF' hc))
    (le_distance_iff.2 fun _ hc => distance_le_of_isDense hcl hc)

/-- Lemma 15.1.3(c) for a subfield `F'` with `F ⊆ F'` contained in the closure of `F`, and `U ∉ F'`: `B_F(U) = B_{F'}(U)`. -/
theorem disc_eq_of_isDense (hFF' : F ≤ F')
    (hcl : ∀ c ∈ F', ∀ ε : ℝ≥0, 0 < ε → ∃ c' ∈ F, absVal (c - c') < ε) (hU : U ∉ F') :
    disc F U = disc F' U := by
  refine subset_antisymm (fun z hz c hc => ?_) (disc_anti hFF')
  by_cases hzU : z = U
  · subst hzU
    exact mem_disc_self hU c hc
  have hpos : 0 < absVal (U - z) := by
    rw [pos_iff_ne_zero, Ne, map_eq_zero, sub_eq_zero]
    exact Ne.symm hzU
  obtain ⟨c', hc', hcc'⟩ := hcl c hc _ hpos
  refine not_le.1 fun hle => ?_
  have : absVal (U - c') ≤ absVal (U - z) := by
    rw [show U - c' = (U - c) + (c - c') by ring]
    exact Valuation.map_add_le _ hle hcc'.le
  exact (hz c' hc').not_ge this

/-- Lemma 15.1.3(d), first case: if some `c ∈ F` has `|U - c| = dist(U, F)`, then `B_F(U)` is the open disc `D^-(U, δ)`. -/
theorem disc_eq_of_attained (h : ∃ c ∈ F, absVal (U - c) = distance F U) :
    disc F U = {z | absVal (U - z) < distance F U} := by
  obtain ⟨c₀, hc₀, h₀⟩ := h
  ext z
  exact ⟨fun hz => h₀ ▸ hz c₀ hc₀, fun hz c hc => hz.trans_le (distance_le hc)⟩

/-- Lemma 15.1.3(d), second case: if no `c ∈ F` has `|U - c| = dist(U, F)`, then `B_F(U)` is the closed disc `D(U, δ)`. -/
theorem disc_eq_of_not_attained (h : ∀ c ∈ F, absVal (U - c) ≠ distance F U) :
    disc F U = {z | absVal (U - z) ≤ distance F U} := by
  ext z
  refine ⟨fun hz => Set.mem_ofPred.2 (not_lt.1 fun hlt => ?_),
    fun hz c hc => hz.trans_lt ((distance_le hc).lt_of_ne (h c hc).symm)⟩
  obtain ⟨c, hc, hcz⟩ := exists_lt_of_distance_lt hlt
  exact (hz c hc).not_gt hcz

end Singularity.Monomialization
