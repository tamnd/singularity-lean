/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Level.DeckDefs

/-!
# Displacements of deck transformations

This file is cut c1 of the input F31 (`Singularity.Model.FlowOfInfiniteDecks`) of the plan for
Statement F (issue #1434). Let `S` be a model at level `j` with the deck properties
(`Singularity.Model.PowerSeriesModel.DeckProperties`). Every deck transformation moves by less than
`1`, and for every `ρ < 1` only finitely many move by at most `ρ`. Hence:

* The deck transformations form a countable set: it is the union over `m` of the finite sets of
  deck transformations with displacement at most `1 - 1 / (m + 1)`.
* Their displacements tend to `1` along the cofinite filter.
* If there are infinitely many deck transformations, then for every `ρ < 1` one of them moves by
  more than `ρ`.

## Main results

* `Singularity.Model.PowerSeriesModel.DeckProperties.countable`: the deck transformations form a
  countable set.
* `Singularity.Model.PowerSeriesModel.DeckProperties.tendsto_displacementNorm`: their
  displacements tend to `1`.
* `Singularity.Model.PowerSeriesModel.DeckProperties.exists_lt_displacementNorm`: with infinitely
  many deck transformations, some displacement exceeds any `ρ < 1`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal Filter Topology

universe u

namespace Singularity.Model.PowerSeriesModel

open Polydisc

variable {k K P : Type u} [Field k] [Field K] [Field P] [Algebra k K] [Algebra k P] {p : ℕ}
  {w : Valuation P ℝ≥0} {η : K →ₐ[k] P} {n j : ℕ} {t : Fin n → K}
  {S : PowerSeriesModel p w η t j} {hj : j ≤ n}

/-- **Countably many deck transformations.** For a model with the deck properties, the deck
transformations form a countable set. -/
theorem DeckProperties.countable (hD : S.DeckProperties hj) :
    {δ | S.IsDeckTransformation hj δ}.Countable := by
  have hsub : {δ | S.IsDeckTransformation hj δ} ⊆ ⋃ m : ℕ,
      {δ | S.IsDeckTransformation hj δ ∧ displacementNorm w δ ≤ 1 - 1 / ((m : ℝ) + 1)} := by
    intro δ hδ
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.2 (hD.displacementNorm_lt δ hδ))
    exact Set.mem_iUnion.2 ⟨m, hδ, by linarith⟩
  exact (Set.countable_iUnion fun m => (hD.finite _ (by
    have : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    linarith)).countable).mono hsub

/-- **Displacements tend to `1`.** For a model with the deck properties, the displacements of the
deck transformations tend to `1` along the cofinite filter. -/
theorem DeckProperties.tendsto_displacementNorm (hD : S.DeckProperties hj) :
    Tendsto (fun δ : {δ // S.IsDeckTransformation hj δ} => displacementNorm w δ.1) cofinite
      (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hfin : {δ : {δ // S.IsDeckTransformation hj δ} | displacementNorm w δ.1 ≤ 1 - ε}.Finite :=
    ((hD.finite (1 - ε) (by linarith)).preimage Subtype.val_injective.injOn).subset
      fun δ hδ => ⟨δ.2, hδ⟩
  filter_upwards [hfin.eventually_cofinite_notMem] with δ hδ
  have hlt := hD.displacementNorm_lt δ.1 δ.2
  have hgt : 1 - ε < displacementNorm w δ.1 := lt_of_not_ge hδ
  rw [Real.dist_eq, abs_sub_lt_iff]
  constructor <;> linarith

/-- **Large displacements.** For a model with the deck properties and infinitely many deck
transformations, for every `ρ < 1` some deck transformation moves by more than `ρ`. -/
theorem DeckProperties.exists_lt_displacementNorm (hD : S.DeckProperties hj)
    (hinf : ¬ S.DeckTransformationsFinite hj) {ρ : ℝ} (hρ : ρ < 1) :
    ∃ δ, S.IsDeckTransformation hj δ ∧ ρ < displacementNorm w δ := by
  by_contra h
  push Not at h
  exact hinf ((hD.finite ρ hρ).subset fun δ hδ => ⟨hδ, h δ hδ⟩)

end Singularity.Model.PowerSeriesModel
