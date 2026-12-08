/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Link.ToricVariety

/-!
# The toric morphism of a fan to a cone

Let `Σ` be a regular fan whose cones lie in a cone `σ`, for instance a fan with support `σ`. This file builds the toric morphism `p : X_Σ → U_σ` of Proposition 7.5.4(3) of Volume 10 (`Singularity.RegularFan.toricMorphism`). On the chart `U_τ` of `X_Σ`, `τ ∈ Σ`, it is the map `U_τ → U_σ` given by the inclusion `σ^∨ ∩ M ⊆ τ^∨ ∩ M` (`Singularity.RegularFan.ι_toricMorphism`). These maps agree on the overlaps, so they glue.

## Formalization choices

* The target `U_σ` is the affine toric variety of `σ`, which need not be regular, so `p` is not a map of toric varieties of regular fans. The book uses only this morphism, so the file does not build the morphism `X_{Σ'} → X_Σ` of a general map of fans.
-/

open AlgebraicGeometry CategoryTheory Limits

universe u

namespace Singularity

namespace RegularFan

open Toric

variable {r : ℕ} (F : RegularFan r) (k : Type u) [Field k]

/-- The toric morphism `p : X_Σ → U_σ` for a regular fan `Σ` whose cones lie in `σ`. On the chart `U_τ`, `τ ∈ Σ`, it is the map `U_τ → U_σ` given by `σ^∨ ∩ M ⊆ τ^∨ ∩ M`. -/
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
    colimit.ι (F.diagram k) τ ≫ F.toricMorphism k σ hσ =
      Spec.map (CommRingCat.ofHom (faceHom k (hσ τ τ.2)).toRingHom) :=
  colimit.ι_desc _ _

end RegularFan

end Singularity
