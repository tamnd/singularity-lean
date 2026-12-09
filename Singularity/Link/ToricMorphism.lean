/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Link.ToricVariety

/-!
# Toric morphisms of fans

Let `Σ` be a fan whose cones lie in a cone `σ`, for instance a fan with support `σ`. This file builds the toric morphism `p : X_Σ → U_σ` of Proposition 7.5.4(3) of Volume 10 (`Singularity.Fan.toricMorphism`). On the chart `U_τ` of `X_Σ`, `τ ∈ Σ`, it is the map `U_τ → U_σ` given by the inclusion `σ^∨ ∩ M ⊆ τ^∨ ∩ M` (`Singularity.Fan.ι_toricMorphism`). These maps agree on the overlaps, so they glue.

It also builds the toric morphism `X_{Σ'} → X_Σ` of Section 6.4 for a fan `Σ'` each of whose cones lies in a cone of `Σ`, for instance a subdivision of `Σ` (`Singularity.Fan.subdivisionMorphism`). On the chart `U_τ`, `τ ∈ Σ'`, it is `U_τ → U_σ → X_Σ` for any `σ ∈ Σ` containing `τ` (`Singularity.Fan.ι_subdivisionMorphism`). This does not depend on `σ`: if `τ ⊆ σ₁` and `τ ⊆ σ₂`, both maps factor through the chart of the cone `σ₁ ∩ σ₂` of `Σ` (`Singularity.Fan.faceHom_comp_ι_eq`).

## Formalization choices

* The lattice map of the morphisms is the identity of `ℤ^r`. The book uses no other map of fans, so the file does not build the morphism of a general map of fans.
* The target `U_σ` of `p` is the affine toric variety of `σ`, which need not be a cone of `Σ`.
-/

open AlgebraicGeometry CategoryTheory Limits

universe u

namespace Singularity

namespace Fan

open Toric

variable {r : ℕ} (F : Fan r) (k : Type u) [CommRing k]

/-- The toric morphism `p : X_Σ → U_σ` for a fan `Σ` whose cones lie in `σ`. On the chart `U_τ`, `τ ∈ Σ`, it is the map `U_τ → U_σ` given by `σ^∨ ∩ M ⊆ τ^∨ ∩ M`. -/
noncomputable def toricMorphism (σ : PointedCone ℝ (Fin r → ℝ)) (hσ : ∀ τ ∈ F.cones, τ ≤ σ) :
    F.toricVariety k ⟶ toricScheme k σ :=
  colimit.desc (F.diagram k)
    { pt := toricScheme k σ
      ι :=
        { app τ := Spec.map (CommRingCat.ofHom (faceHom k (hσ τ τ.2)).toRingHom)
          naturality {τ τ'} h := by
            change Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ 𝟙 _
            rw [Category.comp_id, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
              ← faceHom_comp h.le (hσ τ' τ'.2)]
            rfl } }

/-- On the chart `U_τ` of `X_Σ`, the toric morphism is the map `U_τ → U_σ` given by `σ^∨ ∩ M ⊆ τ^∨ ∩ M`. -/
theorem ι_toricMorphism (σ : PointedCone ℝ (Fin r → ℝ)) (hσ : ∀ τ ∈ F.cones, τ ≤ σ)
    (τ : F.cones) :
    F.ι k τ ≫ F.toricMorphism k σ hσ =
      Spec.map (CommRingCat.ofHom (faceHom k (hσ τ τ.2)).toRingHom) :=
  colimit.ι_desc _ _

/-- For a cone `τ` inside two cones `σ₁, σ₂ ∈ Σ`, the maps `U_τ → U_{σ₁} → X_Σ` and `U_τ → U_{σ₂} → X_Σ` agree: both factor through the chart of `σ₁ ∩ σ₂`. -/
theorem faceHom_comp_ι_eq {τ σ₁ σ₂ : PointedCone ℝ (Fin r → ℝ)} (hσ₁ : σ₁ ∈ F.cones)
    (hσ₂ : σ₂ ∈ F.cones) (h₁ : τ ≤ σ₁) (h₂ : τ ≤ σ₂) :
    Spec.map (CommRingCat.ofHom (faceHom k h₁).toRingHom) ≫ F.ι k ⟨σ₁, hσ₁⟩ =
      Spec.map (CommRingCat.ofHom (faceHom k h₂).toRingHom) ≫ F.ι k ⟨σ₂, hσ₂⟩ := by
  let ρ : F.cones := ⟨σ₁ ⊓ σ₂, F.inf_mem hσ₁ hσ₂⟩
  have hτ : τ ≤ σ₁ ⊓ σ₂ := le_inf h₁ h₂
  have e : ∀ {σ} (hσ : σ ∈ F.cones) (hτσ : τ ≤ σ) (hρσ : σ₁ ⊓ σ₂ ≤ σ),
      Spec.map (CommRingCat.ofHom (faceHom k hτσ).toRingHom) ≫ F.ι k ⟨σ, hσ⟩ =
        Spec.map (CommRingCat.ofHom (faceHom k hτ).toRingHom) ≫ F.ι k ρ := fun {σ} hσ hτσ hρσ => by
    have hcomp : Spec.map (CommRingCat.ofHom (faceHom k hτσ).toRingHom) =
        Spec.map (CommRingCat.ofHom (faceHom k hτ).toRingHom) ≫
          Spec.map (CommRingCat.ofHom (faceHom k hρσ).toRingHom) := by
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← faceHom_comp hτ hρσ]
      rfl
    rw [hcomp, Category.assoc, F.faceHom_comp_ι k (τ := ρ) (σ := ⟨σ, hσ⟩) hρσ]
  rw [e hσ₁ h₁ inf_le_left, e hσ₂ h₂ inf_le_right]

variable {F} in
/-- The toric morphism `X_{Σ'} → X_Σ` for a fan `Σ'` each of whose cones lies in a cone of `Σ`, for instance a subdivision of `Σ` (Section 6.4). On the chart `U_τ`, `τ ∈ Σ'`, it is `U_τ → U_σ → X_Σ` for a cone `σ ∈ Σ` containing `τ`. -/
noncomputable def subdivisionMorphism {F' : Fan r} (h : ∀ τ ∈ F'.cones, ∃ σ ∈ F.cones, τ ≤ σ) :
    F'.toricVariety k ⟶ F.toricVariety k :=
  colimit.desc (F'.diagram k)
    { pt := F.toricVariety k
      ι :=
        { app τ := Spec.map (CommRingCat.ofHom (faceHom k (h τ τ.2).choose_spec.2).toRingHom) ≫
            F.ι k ⟨_, (h τ τ.2).choose_spec.1⟩
          naturality {τ τ'} hττ' := by
            change Spec.map _ ≫ Spec.map _ ≫ _ = (Spec.map _ ≫ _) ≫ 𝟙 _
            rw [Category.comp_id, F.faceHom_comp_ι_eq k (h τ τ.2).choose_spec.1
              (h τ' τ'.2).choose_spec.1 (h τ τ.2).choose_spec.2
              ((show (τ : PointedCone ℝ (Fin r → ℝ)) ≤ τ' from hττ'.le).trans
                (h τ' τ'.2).choose_spec.2), ← Category.assoc, ← Spec.map_comp,
              ← CommRingCat.ofHom_comp, ← faceHom_comp hττ'.le (h τ' τ'.2).choose_spec.2]
            rfl } }

variable {F} in
/-- On the chart `U_τ`, `τ ∈ Σ'`, the toric morphism `X_{Σ'} → X_Σ` is `U_τ → U_σ → X_Σ` for every cone `σ ∈ Σ` containing `τ`. -/
theorem ι_subdivisionMorphism {F' : Fan r} (h : ∀ τ ∈ F'.cones, ∃ σ ∈ F.cones, τ ≤ σ)
    (τ : F'.cones) {σ : PointedCone ℝ (Fin r → ℝ)} (hσ : σ ∈ F.cones)
    (hτσ : (τ : PointedCone ℝ (Fin r → ℝ)) ≤ σ) :
    F'.ι k τ ≫ subdivisionMorphism k h =
      Spec.map (CommRingCat.ofHom (faceHom k hτσ).toRingHom) ≫ F.ι k ⟨σ, hσ⟩ := by
  rw [← F.faceHom_comp_ι_eq k (h τ τ.2).choose_spec.1 hσ (h τ τ.2).choose_spec.2 hτσ]
  exact colimit.ι_desc _ _

end Fan

end Singularity
