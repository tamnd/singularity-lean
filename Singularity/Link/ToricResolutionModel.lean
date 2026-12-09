/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Link.Models
import Singularity.Link.ToricLink
import Singularity.Link.ToricSubdivisionIso
import Singularity.Scheme.ToricNormalFan

/-!
# The toric morphism of a fan inside a cone is a model, up to properness

Step 1 of the proof of Proposition 7.5.4(3) of Volume 10 (`Singularity.ToricResolution`). Let `σ` be a cone, `m_0` a lattice point in the interior of `σ^∨`, `π = (χ^{m_0})` on `U_σ`, and `Σ` a fan with a cone, whose cones lie in `σ`. This file proves the properties of a model of `(U_σ, π)` other than properness for the toric morphism `p : X_Σ → U_σ`: `X_Σ` is reduced, `p` is an isomorphism over the complement `D(χ^{m_0})` of `V(π)`, and the preimage of `D(χ^{m_0})` is dense. So `p` is a model as soon as it is proper (`Singularity.Fan.isModel_toricMorphism`). Properness of `p` is part of Theorem 6.4.5(2) and is not proved here.

## The proof

The faces of `σ` form a fan `Σ_σ`, the normal fan of the ideal `(χ^0)` (`Singularity.Toric.isFan_faces`). The chart `U_σ → X_{Σ_σ}` is an isomorphism, since every face of `σ` lies in `σ`. Through it, `p` is the toric morphism `f : X_Σ → X_{Σ_σ}` of Section 6.4 (`Singularity.Fan.toricMorphism_comp_ι`). Since `m_0` is in the interior of `σ^∨`, `σ ∩ m_0^⊥ = 0`, so `D(χ^{m_0})` is the image of the torus `U_0 → U_σ`. By Corollary 6.5.4(1) (`Singularity.Fan.preimage_torus` and `Singularity.Fan.isIso_morphismRestrict_torus`), `f^{-1}(U_0)` is the torus of `X_Σ` and `f` is an isomorphism over `U_0`. The torus of `X_Σ` meets every chart `U_τ` in a nonempty open set and `U_τ` is irreducible, so the torus is dense. The charts are spectra of domains, so `X_Σ` is reduced.

## Main results

* `Singularity.Toric.isFan_faces`: the faces of a cone form a fan, and `Singularity.Fan.faces` is this fan.
* `Singularity.Toric.supportCompl_toricBoundary`: the complement of `V(π)` is `D(χ^{m_0})`.
* `Singularity.Fan.isIso_ι_faces`: the chart of `σ` in the fan of faces of `σ` is an isomorphism.
* `Singularity.Fan.toricMorphism_comp_ι`: `p` followed by this chart is the toric morphism of the subdivision.
* `Singularity.Fan.isIso_restrict_toricMorphism`: `p` is an isomorphism over `D(χ^{m_0})`.
* `Singularity.Fan.preimage_supportCompl_toricBoundary`: `p^{-1}(D(χ^{m_0}))` is the torus of `X_Σ`.
* `Singularity.Fan.dense_opensRange_ι_bot`: the torus is dense in `X_Σ`.
* `Singularity.Fan.isModel_toricMorphism`: if `p` is proper, it is a model of `(U_σ, π)`.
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

end Fan

namespace Fan

open Toric

variable {r : ℕ} (F : Fan r) (k : Type u) [Field k]

/-- The toric variety `X_Σ` is reduced: its charts are spectra of the domains `k[S_σ]`. -/
instance isReduced_toricVariety : IsReduced (F.toricVariety k) := by
  have : ∀ σ : F.cones, IsReduced ((F.diagram k).obj σ) := fun σ =>
    inferInstanceAs (IsReduced (Spec (.of (toricRing k (σ : PointedCone ℝ (Fin r → ℝ))))))
  exact @IsReduced.of_openCover (F.toricVariety k) (F.openCover k) fun i => this i

/-- The torus `U_0` of `X_Σ` is dense, if `Σ` has a cone: it meets every chart `U_τ`, and `U_τ` is
irreducible. -/
theorem dense_opensRange_ι_bot {τ : PointedCone ℝ (Fin r → ℝ)} (hτ : τ ∈ F.cones) :
    Dense ((F.ι k ⟨⊥, F.bot_mem hτ⟩).opensRange : Set (F.toricVariety k)) := by
  rw [dense_iff_inter_open]
  rintro W hW ⟨x, hx⟩
  obtain ⟨ρ, y₀, hy₀⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective (F.diagram k) x
  obtain ⟨y, rfl⟩ : ∃ y : toricScheme k (ρ : PointedCone ℝ (Fin r → ℝ)), F.ι k ρ y = x :=
    ⟨y₀, hy₀⟩
  have hle : (⟨⊥, F.bot_mem hτ⟩ : F.cones) ≤ ρ :=
    show (⊥ : PointedCone ℝ (Fin r → ℝ)) ≤ ρ from bot_le
  obtain ⟨z₀⟩ : Nonempty (toricScheme k (⊥ : PointedCone ℝ (Fin r → ℝ))) :=
    PrimeSpectrum.nonempty_iff_nontrivial.2 inferInstance
  obtain ⟨z, hzW, hzT⟩ := nonempty_preirreducible_inter (hW.preimage (F.ι k ρ).continuous)
    ((F.ι k ⟨⊥, F.bot_mem hτ⟩).opensRange.isOpen.preimage (F.ι k ρ).continuous) ⟨y, hx⟩
    ⟨Spec.map (CommRingCat.ofHom (faceHom k hle).toRingHom) z₀, by
      rw [Set.mem_preimage, ← Scheme.Hom.comp_apply, F.faceHom_comp_ι k hle]
      exact ⟨z₀, rfl⟩⟩
  exact ⟨F.ι k ρ z, hzW, hzT⟩

variable {F} {σ : PointedCone ℝ (Fin r → ℝ)}

/-- **Proposition 7.5.4(3)**, the model. Let `σ` be a cone, `m_0` a lattice point in the interior
of `σ^∨`, `π = (χ^{m_0})` on `U_σ`, and `Σ` a fan with a cone, whose cones lie in `σ`. If the toric
morphism `p : X_Σ → U_σ` is proper, it is a model of `(U_σ, π)`. -/
theorem isModel_toricMorphism (hσ : IsToricCone σ) (hF : ∀ τ ∈ F.cones, τ ≤ σ)
    {τ : PointedCone ℝ (Fin r → ℝ)} (hτ : τ ∈ F.cones) (m₀ : monoid σ)
    (hm₀ : toReal (m₀ : Fin r → ℤ) ∈ interior (dual σ : Set (Fin r → ℝ)))
    (hp : IsProper (F.toricMorphism k σ hF)) :
    IsModel (F.toricMorphism k σ hF) (toricBoundary k σ m₀) where
  isProper := hp
  isReduced := inferInstance
  isIso_restrict := isIso_restrict_toricMorphism k hσ hF hτ m₀ hm₀
  dense_preimage := by
    rw [preimage_supportCompl_toricBoundary k hσ hF hτ m₀ hm₀]
    exact F.dense_opensRange_ι_bot k hτ

end Fan

end Singularity
