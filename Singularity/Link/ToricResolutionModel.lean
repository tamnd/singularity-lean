/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Link.Models
import Singularity.Link.ToricLink
import Singularity.Link.ToricProper
import Singularity.Link.ToricSubdivisionIso
import Singularity.Link.ToricVarietyNormal
import Singularity.Scheme.ToricNormalFan

/-!
# The toric morphism of a fan inside a cone is a model

Step 1 of the proof of Proposition 7.5.4(3) of Volume 10 (`Singularity.ToricResolution`). Let `σ` be a cone, `m_0` a lattice point in the interior of `σ^∨`, `π = (χ^{m_0})` on `U_σ`, and `Σ` a fan with a cone, whose cones lie in `σ`. This file proves that the toric morphism `p : X_Σ → U_σ` is a model of `(U_σ, π)` when the cones of `Σ` cover `σ` (`Singularity.Fan.isModel_toricMorphism`): `X_Σ` is reduced, `p` is an isomorphism over the complement `D(χ^{m_0})` of `V(π)`, the preimage of `D(χ^{m_0})` is dense, and `p` is proper by Theorem 6.4.5(2).

## The proof

The faces of `σ` form a fan `Σ_σ`, the normal fan of the ideal `(χ^0)` (`Singularity.Toric.isFan_faces`). The chart `U_σ → X_{Σ_σ}` is an isomorphism, since every face of `σ` lies in `σ`. Through it, `p` is the toric morphism `f : X_Σ → X_{Σ_σ}` of Section 6.4 (`Singularity.Fan.toricMorphism_comp_ι`). Since `m_0` is in the interior of `σ^∨`, `σ ∩ m_0^⊥ = 0`, so `D(χ^{m_0})` is the image of the torus `U_0 → U_σ`. By Corollary 6.5.4(1) (`Singularity.Fan.preimage_torus` and `Singularity.Fan.isIso_morphismRestrict_torus`), `f^{-1}(U_0)` is the torus of `X_Σ` and `f` is an isomorphism over `U_0`. The torus of `X_Σ` is dense (`Singularity.Fan.dense_opensRange_ι_bot`). The charts are spectra of domains, so `X_Σ` is reduced. If the cones of `Σ` cover `σ`, then `|Σ| = σ = |Σ_σ|`, so `Σ` subdivides `Σ_σ`, `f` is proper by Theorem 6.4.5(2) (`Singularity.Fan.isProper_subdivisionMorphism`), and so is `p`.

## Main results

* `Singularity.Toric.isFan_faces`: the faces of a cone form a fan, and `Singularity.Fan.faces` is this fan.
* `Singularity.Toric.supportCompl_toricBoundary`: the complement of `V(π)` is `D(χ^{m_0})`.
* `Singularity.Fan.isIso_ι_faces`: the chart of `σ` in the fan of faces of `σ` is an isomorphism.
* `Singularity.Fan.toricMorphism_comp_ι`: `p` followed by this chart is the toric morphism of the subdivision.
* `Singularity.Fan.isIso_restrict_toricMorphism`: `p` is an isomorphism over `D(χ^{m_0})`.
* `Singularity.Fan.preimage_supportCompl_toricBoundary`: `p^{-1}(D(χ^{m_0}))` is the torus of `X_Σ`.
* `Singularity.Fan.support_faces`: the support of the fan of faces of `σ` is `σ`.
* `Singularity.Fan.isProper_toricMorphism`: `p` is proper if the cones of `Σ` cover `σ`, from `Singularity.Fan.isProper_subdivisionMorphism`.
* `Singularity.Fan.isModel_toricMorphism`: if the cones of `Σ` cover `σ`, `p` is a model of `(U_σ, π)`.
-/

open AlgebraicGeometry CategoryTheory Limits

open scoped Matrix

universe u

namespace Singularity

namespace Toric

variable {r : ℕ} {σ : PointedCone ℝ (Fin r → ℝ)}

/-- The faces of a cone `σ` form a fan: it is the normal fan of the ideal `(χ^0)`, whose only cone
`τ_0` is `σ`. -/
theorem isFan_faces (hσ : IsToricCone σ) : IsFan {τ | IsFace τ σ} := by
  have hσ' : normalCone σ (fun _ : Fin 1 => 0) 0 = σ :=
    le_antisymm (normalCone_le 0) fun u hu => mem_normalCone.2 ⟨hu, fun _ => le_rfl⟩
  have e : normalFan σ (fun _ : Fin 1 => 0) = {τ | IsFace τ σ} := by
    ext τ
    refine ⟨fun ⟨j, hj⟩ => ?_, fun h => ⟨0, hσ'.symm ▸ h⟩⟩
    rw [Subsingleton.elim j 0, hσ'] at hj
    exact hj
  exact e ▸ isFan_normalFan hσ _

variable (k : Type u) [Field k]

/-- The complement of `V(π)`, `π = (χ^{m_0})`, is the basic open set `D(χ^{m_0})` of `U_σ`. -/
theorem supportCompl_toricBoundary (m₀ : monoid σ) :
    ((supportCompl (toricBoundary k σ m₀) : (toricScheme k σ).Opens) : Set (toricScheme k σ)) =
      (PrimeSpectrum.basicOpen (AddMonoidAlgebra.single m₀ (1 : k)) :
        Set (PrimeSpectrum (toricRing k σ))) := by
  change ((toricBoundary k σ m₀).support : Set (toricScheme k σ))ᶜ = _
  rw [toricBoundary, Scheme.IdealSheafData.coe_support_ofIdealTop, Scheme.zeroLocus_span,
    Scheme.zeroLocus_singleton, compl_compl, toricSection, basicOpen_eq_of_affine]
  rfl

/-- For `m_0` in the interior of `σ^∨`, the image of the torus `U_0 → U_σ` is `D(χ^{m_0})`, the
complement of `V(π)`: the face `σ ∩ m_0^⊥` of `σ` is `0`. -/
theorem range_faceHom_bot (hσ : IsRationalPolyhedral σ) (m₀ : monoid σ)
    (hm₀ : toReal (m₀ : Fin r → ℤ) ∈ interior (dual σ : Set (Fin r → ℝ))) :
    Set.range (Spec.map (CommRingCat.ofHom (faceHom k (bot_le : ⊥ ≤ σ)).toRingHom)) =
      ((supportCompl (toricBoundary k σ m₀) : (toricScheme k σ).Opens) :
        Set (toricScheme k σ)) := by
  rw [supportCompl_toricBoundary]
  refine range_comap_faceHom hσ m₀.2 (fun u => ⟨fun hu => ?_, fun hu => ?_⟩) bot_le
  · rw [(Submodule.mem_bot _).1 hu]
    exact ⟨zero_mem _, dotProduct_zero _⟩
  · rw [Submodule.mem_bot]
    by_contra h0
    exact (dotProduct_pos_of_mem_interior hm₀ hu.1 h0).ne' hu.2

end Toric

namespace Fan

open Toric

variable {r : ℕ} {σ : PointedCone ℝ (Fin r → ℝ)}

/-- The fan `Σ_σ` of the faces of a cone `σ`. -/
abbrev faces (hσ : IsToricCone σ) : Fan r :=
  ⟨{τ | IsFace τ σ}, isFan_faces hσ⟩

variable (k : Type u) [Field k] (hσ : IsToricCone σ)

/-- The toric variety of the fan of faces of `σ` is `U_σ`: the chart of `σ` is an isomorphism,
since the charts of the faces of `σ` lie in it. -/
theorem isIso_ι_faces : IsIso ((faces hσ).ι k ⟨σ, isFace_refl σ⟩) :=
  isIso_of_isOpenImmersion_of_opensRange_eq_top _ <| eq_top_iff.2 <|
    ((faces hσ).iSup_opensRange_ι k).symm.le.trans <|
      iSup_le fun τ => (faces hσ).opensRange_ι_mono k (show (τ : PointedCone ℝ (Fin r → ℝ)) ≤ σ
        from τ.2.le)

variable {F : Fan r} (hF : ∀ τ ∈ F.cones, τ ≤ σ)

include hF in
/-- The cones of a fan inside `σ` lie in the cone `σ` of the fan of faces of `σ`. -/
theorem exists_le_faces : ∀ τ ∈ F.cones, ∃ ρ ∈ (faces hσ).cones, τ ≤ ρ :=
  fun τ hτ => ⟨σ, isFace_refl σ, hF τ hτ⟩

/-- Through the chart `U_σ ≅ X_{Σ_σ}`, the toric morphism `p : X_Σ → U_σ` is the toric morphism
`X_Σ → X_{Σ_σ}` of Section 6.4. -/
theorem toricMorphism_comp_ι :
    F.toricMorphism k σ hF ≫ (faces hσ).ι k ⟨σ, isFace_refl σ⟩ =
      subdivisionMorphism k (exists_le_faces hσ hF) := by
  refine colimit.hom_ext fun τ => ?_
  change F.ι k τ ≫ _ = F.ι k τ ≫ _
  rw [← Category.assoc, ι_toricMorphism,
    ι_subdivisionMorphism k (exists_le_faces hσ hF) τ (isFace_refl σ) (hF τ τ.2)]

variable {k} in
/-- The chart `U_σ ≅ X_{Σ_σ}` maps `D(χ^{m_0})` onto the torus `U_0` of `X_{Σ_σ}`, for `m_0` in
the interior of `σ^∨`. -/
theorem preimage_ι_faces_torus (m₀ : monoid σ)
    (hm₀ : toReal (m₀ : Fin r → ℤ) ∈ interior (dual σ : Set (Fin r → ℝ))) :
    (faces hσ).ι k ⟨σ, isFace_refl σ⟩ ⁻¹ᵁ
        ((faces hσ).ι k ⟨⊥, (faces hσ).bot_mem (isFace_refl σ)⟩).opensRange =
      supportCompl (toricBoundary k σ m₀) := by
  have e := (faces hσ).faceHom_comp_ι k (τ := ⟨⊥, (faces hσ).bot_mem (isFace_refl σ)⟩)
    (σ := ⟨σ, isFace_refl σ⟩) (show (⊥ : PointedCone ℝ (Fin r → ℝ)) ≤ σ from bot_le)
  ext x
  rw [SetLike.mem_coe, SetLike.mem_coe, Scheme.Hom.mem_preimage, Scheme.Hom.mem_opensRange,
    ← SetLike.mem_coe, ← range_faceHom_bot k hσ.1 m₀ hm₀]
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨y, ((faces hσ).ι k ⟨σ, isFace_refl σ⟩).isOpenEmbedding.injective ?_⟩
    rw [← hy, ← e, Scheme.Hom.comp_apply]
  · rintro ⟨y, rfl⟩
    exact ⟨y, by rw [← e, Scheme.Hom.comp_apply]⟩

include hσ hF in
/-- **Proposition 7.5.4(3)**, from Corollary 6.5.4(1): the toric morphism `p : X_Σ → U_σ` is an
isomorphism over the complement `D(χ^{m_0})` of `V(π)`, if `Σ` has a cone. -/
theorem isIso_restrict_toricMorphism {τ : PointedCone ℝ (Fin r → ℝ)} (hτ : τ ∈ F.cones)
    (m₀ : monoid σ) (hm₀ : toReal (m₀ : Fin r → ℤ) ∈ interior (dual σ : Set (Fin r → ℝ))) :
    IsIso (F.toricMorphism k σ hF ∣_ supportCompl (toricBoundary k σ m₀)) := by
  have := isIso_ι_faces k hσ
  have h : IsIso (subdivisionMorphism k (exists_le_faces hσ hF) ∣_
      ((faces hσ).ι k ⟨⊥, (faces hσ).bot_mem (isFace_refl σ)⟩).opensRange) :=
    isIso_morphismRestrict_torus k (exists_le_faces hσ hF) hτ
  rw [← toricMorphism_comp_ι k hσ hF, morphismRestrict_comp] at h
  rw [← preimage_ι_faces_torus hσ m₀ hm₀]
  exact @IsIso.of_isIso_comp_right _ _ _ _ _ _
    ((faces hσ).ι k ⟨σ, isFace_refl σ⟩ ∣_
      ((faces hσ).ι k ⟨⊥, (faces hσ).bot_mem (isFace_refl σ)⟩).opensRange) _ h

include hσ hF in
/-- The preimage of `D(χ^{m_0})` under the toric morphism `p : X_Σ → U_σ` is the torus of `X_Σ`,
if `Σ` has a cone. -/
theorem preimage_supportCompl_toricBoundary {τ : PointedCone ℝ (Fin r → ℝ)} (hτ : τ ∈ F.cones)
    (m₀ : monoid σ) (hm₀ : toReal (m₀ : Fin r → ℤ) ∈ interior (dual σ : Set (Fin r → ℝ))) :
    F.toricMorphism k σ hF ⁻¹ᵁ supportCompl (toricBoundary k σ m₀) =
      (F.ι k ⟨⊥, F.bot_mem hτ⟩).opensRange := by
  rw [← preimage_ι_faces_torus hσ m₀ hm₀, ← Scheme.Hom.comp_preimage, toricMorphism_comp_ι]
  exact preimage_torus k (exists_le_faces hσ hF) hτ

omit [Field k] in
/-- The support of the fan of faces of `σ` is `σ`. -/
theorem support_faces : support (faces hσ).cones = (σ : Set (Fin r → ℝ)) :=
  le_antisymm (Set.iUnion₂_subset fun _ hτ => hτ.le) fun _ hu =>
    Set.mem_biUnion (show σ ∈ (faces hσ).cones from isFace_refl σ) hu

include hσ hF in
/-- **Proposition 7.5.4(3)**, from Theorem 6.4.5(2): if the cones of `Σ` cover `σ`, the toric morphism `p : X_Σ → U_σ` is proper. Through the chart `U_σ ≅ X_{Σ_σ}`, `p` is the toric morphism of the subdivision `Σ` of the fan `Σ_σ` of faces of `σ` (`Singularity.Fan.isProper_subdivisionMorphism`). -/
theorem isProper_toricMorphism (hs : support F.cones = (σ : Set (Fin r → ℝ))) :
    IsProper (F.toricMorphism k σ hF) := by
  have := isIso_ι_faces k hσ
  have : IsProper (subdivisionMorphism k (exists_le_faces hσ hF)) :=
    isProper_subdivisionMorphism k _ (by rw [hs, support_faces])
  have e : F.toricMorphism k σ hF = subdivisionMorphism k (exists_le_faces hσ hF) ≫
      inv ((faces hσ).ι k ⟨σ, isFace_refl σ⟩) := by
    rw [← toricMorphism_comp_ι k hσ hF, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  rw [e]
  infer_instance

end Fan

namespace Fan

open Toric

variable {r : ℕ} (F : Fan r) (k : Type u) [Field k]

variable {F} {σ : PointedCone ℝ (Fin r → ℝ)}

/-- **Proposition 7.5.4(3)**, the model. Let `σ` be a cone, `m_0` a lattice point in the interior
of `σ^∨`, `π = (χ^{m_0})` on `U_σ`, and `Σ` a fan with a cone, whose cones lie in `σ` and cover `σ`.
Then the toric morphism `p : X_Σ → U_σ` is a model of `(U_σ, π)`. It is proper by Theorem 6.4.5(2)
(`Singularity.Fan.isProper_toricMorphism`), since `Σ` subdivides the fan of faces of `σ`. -/
theorem isModel_toricMorphism (hσ : IsToricCone σ) (hF : ∀ τ ∈ F.cones, τ ≤ σ)
    {τ : PointedCone ℝ (Fin r → ℝ)} (hτ : τ ∈ F.cones) (m₀ : monoid σ)
    (hm₀ : toReal (m₀ : Fin r → ℤ) ∈ interior (dual σ : Set (Fin r → ℝ)))
    (hs : support F.cones = (σ : Set (Fin r → ℝ))) :
    IsModel (F.toricMorphism k σ hF) (toricBoundary k σ m₀) where
  isProper := isProper_toricMorphism k hσ hF hs
  isReduced := inferInstance
  isIso_restrict := isIso_restrict_toricMorphism k hσ hF hτ m₀ hm₀
  dense_preimage := by
    rw [preimage_supportCompl_toricBoundary k hσ hF hτ m₀ hm₀]
    exact F.dense_opensRange_ι_bot k hτ

end Fan

end Singularity
