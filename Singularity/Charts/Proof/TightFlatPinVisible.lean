/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.TightFlat
import Singularity.Charts.Proof.TightFlatPin
import Singularity.Charts.Proof.SeparationBlock
import Singularity.Charts.Proof.Visibility

/-!
# Tight `C♭`: clause (3c) at a pin

Let `D` be a tight-flat datum (`Charts.Datum.IsTightFlatDatum`) and `D'` a pin shape of `D` (`Charts.Datum.IsPinShape`), with the Gauss tuple `z` of the floors, and let `S'` be a solution of `C♭` for `D'`. At a pin `l = pin i` the translation `α_l` is rescaled by its own `z_i`, of radius `ρ_l`. This file proves clause (3c) there, the last part of `Charts.Datum.IsPinScaled`, for every extension `β` of `α_l` to `K(z, u')` that fixes `(z, u')`, provided a witness of tightness of `α_l` at `ρ_l` lies in the set `Ψ'` of `D'` (`Charts.Datum.IsPinShape.pin_visible`).

## The proof

If `ρ_l < cap(α_l)`, the pinned clause of a tight-flat datum makes `α_l` tight at `ρ_l`, so it has a nonzero witness `f ∈ K` (`Charts.Datum.IsTightFlatDatum.exists_isTightWitness`). The extension `β` is norm-nonincreasing at `ρ_l` (`Charts.IsNormNonincreasingAt.adjoinTuple`), has constant coefficient the identity (`Charts.constantCoeff_of_extension`), and `f` is a witness for `β`. If `f ∈ Ψ'`, then `f` is an adapted monomial of the chart of `S'`, and a monomial witness gives a witness in `R` of absolute value `1` or a witness `z_j` (`Charts.IsRegularLocalChart.hasChartTightWitness_of_isMonomial`). Since `|z_i| = ρ_l`, this is clause (3c) (`Charts.visible_of_hasChartTightWitness`). No condition `c = 0` on the chart is needed.

## Main results

* `Charts.visible_of_isMonomial_isTightWitness`: clause (3c) from a monomial witness, in any regular local chart.
* `Charts.Datum.IsTightFlatDatum.exists_isTightWitness`: a marked translation below its cap has a nonzero witness at its floor.
* `Charts.Datum.IsPinShape.pin_visible`: clause (3c) at a pin.
-/

open NNReal

universe u

namespace Singularity

namespace Charts

open Monomialization

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- **Clause (3c) from a monomial witness.** Let `C` be a regular local chart of `L` and `β` a ring map with constant coefficient the identity, norm-nonincreasing at `ρ`. If a monomial of `C` witnesses tightness of `β` at `ρ` and `|v| = ρ`, then some `e ≥ 1` has `|v^e coeff_e β(f)| = 1` for some `f ∈ R`, or `|v^e coeff_e β(z_j) / z_j| = 1` for some `j`. -/
theorem visible_of_isMonomial_isTightWitness {L : IntermediateField k (HahnSeries ℝ κ)}
    {β : L →+* PowerSeries L} {ρ : ℝ≥0} {C : Chart k κ} (hC : IsRegularLocalChart L C)
    (hz : ∀ j, C.z j ≠ 0) (hβ0 : ∀ x, PowerSeries.constantCoeff (β x) = x)
    (hn : IsNormNonincreasingAt L β ρ) {f : HahnSeries ℝ κ} (hf : IsMonomial C f)
    (hw : IsTightWitness L β ρ f) {v : HahnSeries ℝ κ} (hv : absVal v = ρ) :
    ∃ e, 1 ≤ e ∧
      ((∃ g ∈ C.ring, absVal (v ^ e * seriesCoeff L β e g) = 1) ∨
        ∃ j, absVal (v ^ e * seriesCoeff L β e (C.z j) / C.z j) = 1) :=
  visible_of_hasChartTightWitness hv hz (hC.hasChartTightWitness_of_isMonomial hβ0 hn hf hw)

namespace Datum

/-- **A witness at the floor.** In a tight-flat datum, a marked translation `α_l` whose floor is below its cap is tight at the floor, so it has a nonzero witness `f ∈ K` of tightness at `ρ_l`. -/
theorem IsTightFlatDatum.exists_isTightWitness {G : (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) → Prop}
    {n : ℕ} {D : Datum k κ} {M : D.Marking} (hD : D.IsTightFlatDatum G n M) {l : Fin D.m}
    (hl : l ∈ M.Λ) (hlt : M.ρ l < D.cap l) :
    ∃ f ∈ D.field, f ≠ 0 ∧ IsTightWitness D.field (D.α l) (M.ρ l) f := by
  rcases hD.pinned l hl with h | h
  · exact absurd h hlt.ne
  · obtain ⟨-, f, hf, hf0, hw⟩ := isTightAt_iff.1 h
    exact ⟨f, hf, hf0, hw⟩

/-- **Clause (3c) at a pin.** Let `D` be a tight-flat datum, `D'` a pin shape of `D` and `S'` a solution of `C♭` for `D'`. Suppose that for each pin `l = pin i` with `ρ_l < cap(α_l)` some witness `f ∈ K` of tightness of `α_l` at `ρ_l` lies in `Ψ'`. Then for every ring map `β` of `K(z, u')` that agrees with `α_l` on `K` and fixes `(z, u')`, clause (3c) of `Charts.Datum.IsPinScaled` holds at `z_i`. -/
theorem IsPinShape.pin_visible {G : (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) → Prop}
    {n : ℕ} {D : Datum k κ} {M : D.Marking} (hD : D.IsTightFlatDatum G n M)
    {z : Fin M.Λ.card → HahnSeries ℝ κ} {D' : Datum k κ} {ext : Fin D.q → Fin D'.q}
    {tor : Fin M.Λ.card → Fin D'.q} {src : ∀ l, l ∉ M.Λ → Fin D'.m}
    (hE : IsPinShape D M z D' ext tor src) {S' : D'.Solution} (hS' : S'.IsFlatSolution G)
    (hwit : ∀ i, M.ρ (M.pin i) < D.cap (M.pin i) → ∃ f ∈ D'.Ψ, f ∈ D.field ∧
      IsTightWitness D.field (D.α (M.pin i)) (M.ρ (M.pin i)) f)
    (i : Fin M.Λ.card) (β : adjoinTuple D.field (Fin.append z S'.u) →+*
        PowerSeries (adjoinTuple D.field (Fin.append z S'.u)))
    (hext : ∀ f ∈ D.field, ∀ e, seriesCoeff (adjoinTuple D.field (Fin.append z S'.u)) β e f =
      seriesCoeff D.field (D.α (M.pin i)) e f)
    (hfix : ∀ b, β (ofAmbient _ (Fin.append z S'.u b)) =
      PowerSeries.C (ofAmbient _ (Fin.append z S'.u b)))
    (hlt : M.ρ (M.pin i) < D.cap (M.pin i)) :
    ∃ e, 1 ≤ e ∧
      ((∃ f ∈ S'.C.ring, absVal (z i ^ e *
          seriesCoeff (adjoinTuple D.field (Fin.append z S'.u)) β e f) = 1) ∨
        ∃ j, absVal (z i ^ e * seriesCoeff (adjoinTuple D.field (Fin.append z S'.u)) β e
          (S'.C.z j) / S'.C.z j) = 1) := by
  have hα0 := (hD.flat.integralModel (M.pin i)).1
  have hn : IsNormNonincreasingAt D.field (D.α (M.pin i)) (M.ρ (M.pin i)) :=
    hD.floor_norm _ (M.pin_mem i)
  -- the Gauss tuple `(z, u')` over `K`
  have hz : IsGaussTuple D.field z fun i => M.ρ (M.pin i) :=
    hE.gauss.mono (le_adjoinTuple _ _)
  have hu' : IsGaussTuple (adjoinTuple D.field z) S'.u S'.c := by
    rw [← hE.field_eq]
    exact hS'.gauss.mono (le_adjoinTuple _ _)
  have hg := hz.finAppend hu'
  have hcpos : ∀ b, 0 < Fin.append (fun i => M.ρ (M.pin i)) S'.c b := fun b => by
    induction b using Fin.addCases with
    | left i => rw [Fin.append_left]; exact hD.floor_pos _ (M.pin_mem i)
    | right b => rw [Fin.append_right]; exact hS'.radius_pos b
  -- the extension `β` and the chart of `S'` over `K(z, u')`
  have hβ0 := constantCoeff_of_extension (hg.algebraicIndependent hcpos) hα0 hext hfix
  have hnβ := IsNormNonincreasingAt.adjoinTuple hg hα0 hext hfix hn
  have hfield : S'.field = adjoinTuple D.field (Fin.append z S'.u) := by
    rw [Solution.field, hE.field_eq, adjoinTuple_adjoinTuple_append]
  have hC : IsMonomialChart (adjoinTuple D.field (Fin.append z S'.u)) S'.C :=
    hfield ▸ hS'.chart
  obtain ⟨f, hfΨ, hfK, hw⟩ := hwit i hlt
  exact visible_of_isMonomial_isTightWitness hC.toIsRegularLocalChart hC.z_ne_zero hβ0 hnβ
    (hS'.adapted_Ψ f hfΨ).1 (hw.adjoinTuple hext hfK) (hE.gauss.absVal_eq i)

end Datum

end Charts

end Singularity
