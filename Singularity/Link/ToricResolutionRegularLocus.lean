/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Link.ToricSubdivisionIso
import Singularity.Link.ToricVarietyRegular

/-!
# Theorem 24.3.1: the toric resolution is an isomorphism over the regular locus

Let `Σ` be a fan and `k` a field. Theorem 24.3.1 of Volume 10 of the handbook gives a regular fan `Σ'` that subdivides `Σ`, is projective over `Σ` and keeps every regular cone of `Σ` (`Singularity.toric_resolution`), and says that the toric morphism `f : X_{Σ'} → X_Σ` is an isomorphism over the regular locus `X_Σ^reg`. This file proves that claim from the covering half of Proposition 6.4.4(6): every regular point of `X_Σ` lies in the chart `U_σ` of a regular cone `σ ∈ Σ`.

That half of Proposition 6.4.4(6) is not yet in Lean. The book proves it from the smallest cone `τ_x` of a point `x` (Proposition 6.4.4(5)), the splitting `S_τ = Q ⊕ L` of (6.4.2) and flat descent of regularity. Here it is the named hypothesis `Singularity.Fan.RegularLocusCovered`, and the results below assume it.

## The proof

* The chart `U_σ` of a regular cone lies in `X_Σ^reg` (`Singularity.Fan.range_ι_subset_regularLocus`). With the hypothesis, `X_Σ^reg` is the union of these charts (`Singularity.Fan.regularLocus_eq_iSup`). In particular it is open (`Singularity.Fan.isOpen_regularLocus`).
* Every regular cone of `Σ` is a cone of `Σ'`, so `f` is an isomorphism over each of these charts, and so over their union (`Singularity.Fan.isIso_morphismRestrict_regularLocus`).

## Main results

* `Singularity.Fan.RegularLocusCovered`: the covering half of Proposition 6.4.4(6), as a hypothesis.
* `Singularity.Fan.regularLocus_eq_iSup`: under it, `X_Σ^reg` is the union of the charts of the regular cones.
* `Singularity.Fan.regularLocusOpens`: `X_Σ^reg` as an open set of `X_Σ`.
* `Singularity.toric_resolution_isIso_regularLocus`: Theorem 24.3.1, the isomorphism over the regular locus.
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace Singularity

namespace Fan

open Toric

variable {r : ℕ} (k : Type u) [Field k]

/-- The covering half of Proposition 6.4.4(6) of Volume 10 over a field `k`: for every fan `Σ`, every regular point of the toric variety `X_Σ` lies in the chart `U_σ` of a regular cone `σ ∈ Σ`. The book proves it from the smallest cone `τ_x` of a point `x` (Proposition 6.4.4(5)) and flat descent of regularity. It is not yet proved in Lean, and the results of this file take it as a hypothesis. -/
def RegularLocusCovered : Prop :=
  ∀ (r : ℕ) (F : Fan r), ∀ x ∈ regularLocus (F.toricVariety k), ∃ σ : F.cones,
    Toric.IsRegular (σ : PointedCone ℝ (Fin r → ℝ)) ∧ x ∈ Set.range (F.ι k σ)

/-- The union of the charts `U_σ` of the regular cones `σ` of `Σ`, an open set of `X_Σ`. -/
noncomputable def regularCharts (F : Fan r) : (F.toricVariety k).Opens :=
  ⨆ σ : {σ : F.cones // Toric.IsRegular (σ : PointedCone ℝ (Fin r → ℝ))}, (F.ι k σ.1).opensRange

theorem mem_regularCharts_iff (F : Fan r) (x : F.toricVariety k) :
    x ∈ F.regularCharts k ↔
      ∃ σ : F.cones, Toric.IsRegular (σ : PointedCone ℝ (Fin r → ℝ)) ∧ x ∈ Set.range (F.ι k σ) := by
  refine ⟨fun hx => ?_, fun ⟨σ, hσ, hxσ⟩ => TopologicalSpace.Opens.mem_iSup.2 ⟨⟨σ, hσ⟩, hxσ⟩⟩
  obtain ⟨⟨σ, hσ⟩, hxσ⟩ := TopologicalSpace.Opens.mem_iSup.1 hx
  exact ⟨σ, hσ, hxσ⟩

/-- The charts of the regular cones lie in the regular locus of `X_Σ`, by Proposition 6.4.4(4). -/
theorem regularCharts_subset_regularLocus (F : Fan r) :
    (F.regularCharts k : Set (F.toricVariety k)) ⊆ regularLocus (F.toricVariety k) := fun x hx => by
  obtain ⟨σ, hσ, hxσ⟩ := (F.mem_regularCharts_iff k x).1 hx
  exact F.range_ι_subset_regularLocus k σ hσ hxσ

variable {k}

/-- Proposition 6.4.4(6), the regular locus. Under its covering half (`Singularity.Fan.RegularLocusCovered`), the regular locus of `X_Σ` is the union of the charts `U_σ` of the regular cones `σ ∈ Σ`. -/
theorem regularLocus_eq_iSup (H : RegularLocusCovered k) (F : Fan r) :
    regularLocus (F.toricVariety k) = (F.regularCharts k : Set (F.toricVariety k)) :=
  subset_antisymm (fun x hx => (F.mem_regularCharts_iff k x).2 (H r F x hx))
    (F.regularCharts_subset_regularLocus k)

/-- Under the covering half of Proposition 6.4.4(6) (`Singularity.Fan.RegularLocusCovered`), the regular locus of `X_Σ` is open. -/
theorem isOpen_regularLocus (H : RegularLocusCovered k) (F : Fan r) :
    IsOpen (regularLocus (F.toricVariety k)) := by
  rw [regularLocus_eq_iSup H F]
  exact (F.regularCharts k).isOpen

/-- The regular locus of `X_Σ` as an open set, under the covering half of Proposition 6.4.4(6) (`Singularity.Fan.RegularLocusCovered`). -/
def regularLocusOpens (H : RegularLocusCovered k) (F : Fan r) : (F.toricVariety k).Opens :=
  ⟨regularLocus (F.toricVariety k), isOpen_regularLocus H F⟩

@[simp]
theorem coe_regularLocusOpens (H : RegularLocusCovered k) (F : Fan r) :
    (regularLocusOpens H F : Set (F.toricVariety k)) = regularLocus (F.toricVariety k) :=
  rfl

end Fan

open Toric

variable {r : ℕ} {k : Type u} [Field k]

/-- **Theorem 24.3.1** (toric resolution), the isomorphism over the regular locus, assuming the covering half of Proposition 6.4.4(6) (`Singularity.Fan.RegularLocusCovered`): every regular point of a toric variety lies in the chart of a regular cone.

Let `Σ` be a fan and `k` a field. There is a fan `Σ'` that subdivides `Σ`, consists of regular cones, is projective over `Σ` and contains every regular cone of `Σ`. Its toric variety `X_{Σ'}` is regular, and the toric morphism `f : X_{Σ'} → X_Σ` (`Singularity.Fan.subdivisionMorphism`) is an isomorphism over the regular locus of `X_Σ`, which is open. -/
theorem toric_resolution_isIso_regularLocus (H : Fan.RegularLocusCovered k) (F : Fan r) :
    ∃ (F' : Fan r) (h : ∀ τ ∈ F'.cones, ∃ σ ∈ F.cones, τ ≤ σ), IsRegularFan F'.cones ∧
      Subdivides F'.cones F.cones ∧ IsProjectiveOver F'.cones F.cones ∧
      (∀ σ ∈ F.cones, Toric.IsRegular σ → σ ∈ F'.cones) ∧ IsRegularScheme (F'.toricVariety k) ∧
      IsIso (Fan.subdivisionMorphism k h ∣_ Fan.regularLocusOpens H F) := by
  obtain ⟨F', hreg, hsub, hproj, hkeep, hX⟩ := toric_resolution_regular F k
  exact ⟨F', hsub.1, hreg, hsub, hproj, hkeep, hX,
    Fan.isIso_morphismRestrict_regularLocus k hsub.1 hkeep rfl (H r F)⟩

end Singularity
