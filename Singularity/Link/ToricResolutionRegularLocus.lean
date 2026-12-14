/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Link.ToricIdealSheaf
import Singularity.Link.ToricSubdivisionIso
import Singularity.Link.ToricVarietyNormal
import Singularity.Link.ToricVarietyRegular
import Singularity.Scheme.ToricRegularOrbit

/-!
# Theorem 24.3.1: the toric resolution is an isomorphism over the regular locus

Let `Σ` be a fan and `k` a field. Theorem 24.3.1 of Volume 10 of the handbook gives a regular fan `Σ'` that subdivides `Σ`, is projective over `Σ` and keeps every regular cone of `Σ` (`Singularity.toric_resolution`), and says that the toric morphism `f : X_{Σ'} → X_Σ` is an isomorphism over the regular locus `X_Σ^reg`. This file proves the covering half of Proposition 6.4.4(6), that every regular point of `X_Σ` lies in the chart `U_σ` of a regular cone `σ ∈ Σ`, and deduces that claim.

## The proof

* Let `x` be a regular point of `X_Σ`, in the chart `U_σ`. Its smallest cone `τ = τ_x` (Proposition 6.4.4(5), `Singularity.Toric.exists_orbitCone`) is a face of `σ`, so a cone of `Σ`, and `x` lies in `U_τ` at a prime containing the ideal `I_τ` of the orbit. The local ring of `X_Σ` at `x` is the local ring of `U_τ` there, so `τ` is regular (`Singularity.Toric.isRegular_of_isRegularLocalRing_of_orbitIdeal_le`). This is `Singularity.Fan.exists_isRegular_of_mem_regularLocus`.
* The chart `U_σ` of a regular cone lies in `X_Σ^reg` (`Singularity.Fan.range_ι_subset_regularLocus`). So `X_Σ^reg` is the union of these charts (`Singularity.Fan.regularLocus_eq_iSup`). In particular it is open (`Singularity.Fan.isOpen_regularLocus`).
* Every regular cone of `Σ` is a cone of `Σ'`, so `f` is an isomorphism over each of these charts, and so over their union (`Singularity.Fan.isIso_morphismRestrict_regularLocus`).

## Main results

* `Singularity.Fan.exists_isRegular_of_mem_regularLocus`: the covering half of Proposition 6.4.4(6).
* `Singularity.Fan.mem_regularLocus_iff_isRegular` and `Singularity.Fan.exists_orbitCone_isRegular_iff`: Proposition 6.4.4(6) at a point: `X_Σ` is regular at `x` if and only if `τ_x` is regular.
* `Singularity.Fan.regularLocus_eq_iSup`: `X_Σ^reg` is the union of the charts of the regular cones.
* `Singularity.Fan.regularLocusOpens`: `X_Σ^reg` as an open set of `X_Σ`.
* `Singularity.Fan.isIso_morphismRestrict_regularLocus`: Corollary 6.5.4(3), first claim: if every regular cone of `Σ` is a cone of `Σ'`, the toric morphism `f : X_{Σ'} → X_Σ` is an isomorphism over `X_Σ^reg`.
* `Singularity.toric_resolution_isIso_regularLocus`: Theorem 24.3.1, the isomorphism over the regular locus.
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace Singularity

namespace Fan

open Toric

variable {r : ℕ} (k : Type u) [Field k]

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

/-- **Proposition 6.4.4(6)** of Volume 10, the covering half, over a field `k`: every regular point `x` of the toric variety `X_Σ` lies in the chart `U_σ` of a regular cone `σ ∈ Σ`, namely of its smallest cone `τ_x`. -/
theorem exists_isRegular_of_mem_regularLocus (F : Fan r) (x : F.toricVariety k)
    (hx : x ∈ regularLocus (F.toricVariety k)) :
    ∃ σ : F.cones, Toric.IsRegular (σ : PointedCone ℝ (Fin r → ℝ)) ∧ x ∈ Set.range (F.ι k σ) := by
  obtain ⟨σ, y, rfl⟩ := F.exists_ι_eq k x
  obtain ⟨τ, hτ, ⟨y', hy'⟩, -, hP, -⟩ := Toric.exists_orbitCone (k := k) (F.isRationalPolyhedral σ) y
  have hτF : τ ∈ F.cones := by
    obtain ⟨m, hm, hmτ⟩ := hτ
    exact F.isFan.2.2.1 σ σ.2 τ ⟨toReal m, hm, hmτ⟩
  let τ' : F.cones := ⟨τ, hτF⟩
  have hle : τ' ≤ σ := hτ.le
  let z : toricScheme k (τ' : PointedCone ℝ (Fin r → ℝ)) := y'
  have hx' : F.ι k τ' z = F.ι k σ y := by
    rw [← F.faceHom_comp_ι k hle, Scheme.Hom.comp_apply]
    exact congrArg (F.ι k σ) hy'
  refine ⟨τ', ?_, z, hx'⟩
  rw [← hx'] at hx
  have := (F.isRegularLocalRing_stalk_ι_iff k τ' z).1 hx
  have : IsRegularLocalRing (Localization.AtPrime y'.asIdeal) :=
    IsRegularLocalRing.of_ringEquiv
      (Spec.stalkIso (CommRingCat.of (toricRing k τ)) z).commRingCatIsoToRingEquiv
  exact isRegular_of_isRegularLocalRing_of_orbitIdeal_le k (F.isFan.2.1 τ hτF) y'.asIdeal
    (hP y' hy')

/-- **Proposition 6.4.4(6)** of Volume 10, over a field `k`, at a point. Let `x ∈ X_Σ` and let `τ` be the smallest cone of `Σ` whose chart `U_τ` contains `x`, the cone `τ_x` of Proposition 6.4.4(5) (`Singularity.Fan.exists_orbitCone`). Then `X_Σ` is regular at `x` if and only if `τ` is regular. If `x` is regular, it lies in the chart `U_σ` of a regular cone (`Singularity.Fan.exists_isRegular_of_mem_regularLocus`), `τ ⊆ σ` is a face of `σ`, and a face of a regular cone is regular. Conversely the chart of a regular cone is regular (`Singularity.Fan.range_ι_subset_regularLocus`). -/
theorem mem_regularLocus_iff_isRegular (F : Fan r) (x : F.toricVariety k) (τ : F.cones)
    (hx : x ∈ (F.ι k τ).opensRange)
    (hmin : ∀ σ : F.cones, x ∈ (F.ι k σ).opensRange → τ ≤ σ) :
    x ∈ regularLocus (F.toricVariety k) ↔ Toric.IsRegular (τ : PointedCone ℝ (Fin r → ℝ)) := by
  refine ⟨fun hreg => ?_, fun hτ => F.range_ι_subset_regularLocus k τ hτ hx⟩
  obtain ⟨σ, hσ, hxσ⟩ := F.exists_isRegular_of_mem_regularLocus k x hreg
  have hle : (τ : PointedCone ℝ (Fin r → ℝ)) ≤ σ := hmin σ hxσ
  have hface := (F.isFan.2.2.2 σ σ.2 τ τ.2).1
  rw [inf_eq_right.2 hle] at hface
  exact hσ.of_isFace hface

/-- **Proposition 6.4.4(6)** of Volume 10, over a field `k`, with the cone `τ_x` of Proposition 6.4.4(5): every point `x ∈ X_Σ` has a smallest cone `τ_x ∈ Σ` with `x ∈ U_{τ_x}`, the point lies in `V(τ_x)`, and `X_Σ` is regular at `x` if and only if `τ_x` is regular. -/
theorem exists_orbitCone_isRegular_iff (F : Fan r) (x : F.toricVariety k) :
    ∃ τ : F.cones, x ∈ (F.ι k τ).opensRange ∧
      (∀ σ : F.cones, x ∈ (F.ι k σ).opensRange → τ ≤ σ) ∧ x ∈ (F.orbitIdealSheaf k τ).support ∧
      (x ∈ regularLocus (F.toricVariety k) ↔ Toric.IsRegular (τ : PointedCone ℝ (Fin r → ℝ))) := by
  obtain ⟨τ, hx, hmin, hV⟩ := F.exists_orbitCone k x
  exact ⟨τ, hx, hmin, hV, F.mem_regularLocus_iff_isRegular k x τ hx hmin⟩

/-- **Proposition 6.4.4(6)**, the regular locus: the regular locus of `X_Σ` is the union of the charts `U_σ` of the regular cones `σ ∈ Σ`. -/
theorem regularLocus_eq_iSup (F : Fan r) :
    regularLocus (F.toricVariety k) = (F.regularCharts k : Set (F.toricVariety k)) :=
  subset_antisymm
    (fun x hx => (F.mem_regularCharts_iff k x).2 (F.exists_isRegular_of_mem_regularLocus k x hx))
    (F.regularCharts_subset_regularLocus k)

/-- The regular locus of `X_Σ` is open. -/
theorem isOpen_regularLocus (F : Fan r) : IsOpen (regularLocus (F.toricVariety k)) := by
  rw [regularLocus_eq_iSup k F]
  exact (F.regularCharts k).isOpen

/-- The regular locus of `X_Σ` as an open set. -/
def regularLocusOpens (F : Fan r) : (F.toricVariety k).Opens :=
  ⟨regularLocus (F.toricVariety k), isOpen_regularLocus k F⟩

@[simp]
theorem coe_regularLocusOpens (F : Fan r) :
    (regularLocusOpens k F : Set (F.toricVariety k)) = regularLocus (F.toricVariety k) :=
  rfl

/-- **Corollary 6.5.4(3)** of Volume 10, first claim: `f` is an isomorphism over the regular locus `X^reg`. Let `Σ'` be a fan whose cones lie in cones of `Σ`, such that every regular cone of `Σ` is a cone of `Σ'`, as for every fan of a sequence of star subdivisions in Theorem 6.5.3(3). Then the toric morphism `f : X_{Σ'} → X = X_Σ` is an isomorphism over `X^reg`: it is one over the chart of every regular cone of `Σ` (`Singularity.Fan.isIso_morphismRestrict_regular`), and these charts cover `X^reg` (Proposition 6.4.4(6), `Singularity.Fan.exists_isRegular_of_mem_regularLocus`). -/
theorem isIso_morphismRestrict_regularLocus {F F' : Fan r}
    (h : ∀ τ ∈ F'.cones, ∃ σ ∈ F.cones, τ ≤ σ)
    (hreg : ∀ σ ∈ F.cones, Toric.IsRegular σ → σ ∈ F'.cones) :
    IsIso (subdivisionMorphism k h ∣_ regularLocusOpens k F) :=
  Scheme.isIso_morphismRestrict_of_le _
    (fun x hx => (F.mem_regularCharts_iff k x).2 (F.exists_isRegular_of_mem_regularLocus k x hx))
    (isIso_morphismRestrict_regular k h hreg)

end Fan

open Toric

variable {r : ℕ} {k : Type u} [Field k]

/-- **Theorem 24.3.1** (toric resolution), the isomorphism over the regular locus.

Let `Σ` be a fan and `k` a field. There is a fan `Σ'` that subdivides `Σ`, consists of regular cones, is projective over `Σ` and contains every regular cone of `Σ`. Its toric variety `X_{Σ'}` is regular, and the toric morphism `f : X_{Σ'} → X_Σ` (`Singularity.Fan.subdivisionMorphism`) is an isomorphism over the regular locus of `X_Σ`, which is open. -/
theorem toric_resolution_isIso_regularLocus (F : Fan r) :
    ∃ (F' : Fan r) (h : ∀ τ ∈ F'.cones, ∃ σ ∈ F.cones, τ ≤ σ), IsRegularFan F'.cones ∧
      Subdivides F'.cones F.cones ∧ IsProjectiveOver F'.cones F.cones ∧
      (∀ σ ∈ F.cones, Toric.IsRegular σ → σ ∈ F'.cones) ∧ IsRegularScheme (F'.toricVariety k) ∧
      IsIso (Fan.subdivisionMorphism k h ∣_ Fan.regularLocusOpens k F) := by
  obtain ⟨F', hreg, hsub, hproj, hkeep, hX⟩ := toric_resolution_regular F k
  exact ⟨F', hsub.1, hreg, hsub, hproj, hkeep, hX,
    Fan.isIso_morphismRestrict_regularLocus k hsub.1 hkeep⟩

end Singularity
