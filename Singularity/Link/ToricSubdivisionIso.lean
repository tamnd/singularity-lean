/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Link.ToricMorphism
import Singularity.Scheme.ToricAffine

/-!
# The toric morphism of a subdivision over the common cones

Let `Σ` and `Σ'` be fans such that each cone of `Σ'` lies in a cone of `Σ`, for instance a subdivision `Σ'` of `Σ`, and let `f : X_{Σ'} → X_Σ` be the toric morphism (`Singularity.Fan.subdivisionMorphism`). This file proves part of Corollary 6.5.4(1) and (3) of Volume 10 and of the statements of Theorem 6.4.5(2) they quote: for every cone `σ ∈ Σ ∩ Σ'`, `f^{-1}(U_σ) = U_σ` and `f` is an isomorphism over `U_σ`. Since the zero cone lies in every nonempty fan, `f^{-1}(T) = T` for the torus `T = U_0`, and `f` is an isomorphism over `T`.

## Main results

* `Singularity.Toric.mem_range_comap_faceHom_inf`: for `τ ⊆ ρ` and a face `θ = ρ ∩ m^⊥` of `ρ` cut out by a lattice point, the preimage of `U_θ ⊆ U_ρ` under `U_τ → U_ρ` is `U_{τ ∩ θ} ⊆ U_τ`.
* `Singularity.Fan.bot_mem`: the zero cone lies in every fan that has a cone.
* `Singularity.Fan.inf_mem_of_le`: for `τ ∈ Σ'` inside `ρ ∈ Σ` and `σ ∈ Σ`, `τ ∩ σ ∈ Σ'`.
* `Singularity.Fan.exists_mem_range_ι_of_subdivisionMorphism`: a point of `X_{Σ'}` over `U_σ` lies in a chart `U_κ`, `κ ∈ Σ'`, `κ ⊆ σ`.
* `Singularity.Fan.ι_subdivisionMorphism_self`: on the chart `U_σ` of `X_{Σ'}`, `σ ∈ Σ ∩ Σ'`, `f` is the chart `U_σ` of `X_Σ`.
* `Singularity.Fan.preimage_opensRange_ι`: `f^{-1}(U_σ) = U_σ` for `σ ∈ Σ ∩ Σ'`.
* `Singularity.Fan.isIso_morphismRestrict`: `f` is an isomorphism over `U_σ` for `σ ∈ Σ ∩ Σ'`.
* `Singularity.Fan.preimage_torus` and `Singularity.Fan.isIso_morphismRestrict_torus`: `f^{-1}(T) = T`, and `f` is an isomorphism over `T`.
* `Singularity.Fan.isIso_morphismRestrict_iSup`: `f` is an isomorphism over a union of charts `U_σ`, `σ ∈ Σ ∩ Σ'` (`Singularity.Scheme.isIso_morphismRestrict_iSup`: being an isomorphism is local on the target).
* `Singularity.Fan.isIso_morphismRestrict_regular` and `Singularity.Fan.isIso_morphismRestrict_regularLocus`: Corollary 6.5.4(3), first claim. If every regular cone of `Σ` is a cone of `Σ'`, then `f` is an isomorphism over the charts of the regular cones of `Σ`. It is also an isomorphism over `X^reg`, given the half of Proposition 6.4.4(6) saying that `X^reg` is covered by these charts.

If `Σ'` is regular, `X_{Σ'}` is regular by `Singularity.Fan.isRegularScheme_toricVariety_iff` (`Link/ToricVarietyRegular.lean`), which is the regularity claim of Corollary 6.5.4(1).

## The proof

Let `τ ∈ Σ'` and `ρ ∈ Σ` with `τ ⊆ ρ`. On the chart `U_τ`, `f` is `U_τ → U_ρ → X_Σ`, and `U_ρ ∩ U_σ = U_{ρ ∩ σ}` in `X_Σ`. The face `ρ ∩ σ` of `ρ` is `ρ ∩ m^⊥` for a lattice point `m ∈ S_ρ`, so `U_{ρ ∩ σ}` is the basic open set `D(χ^m)` of `U_ρ`. Its preimage in `U_τ` is `D(χ^m) = U_{τ ∩ m^⊥}`, and `τ ∩ m^⊥ = τ ∩ σ` is a cone of `Σ'` inside `σ`. So `f^{-1}(U_σ) ∩ U_τ ⊆ U_σ` in `X_{Σ'}`. Conversely the chart `U_σ` of `X_{Σ'}` maps by the identity onto the chart `U_σ` of `X_Σ`. So `f` restricted to `f^{-1}(U_σ) = U_σ` is the identity of `U_σ` read through the two charts.
-/

open AlgebraicGeometry CategoryTheory Limits

open scoped Matrix

universe u

namespace Singularity

namespace Scheme

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- For opens `U ≤ V` of `Y`, the image of `V ∩ U`, an open of `V`, is `U`. -/
theorem image_ι_preimage_ι_of_le {U V : Y.Opens} (hUV : U ≤ V) : V.ι ''ᵁ V.ι ⁻¹ᵁ U = U := by
  rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι, inf_eq_right.2 hUV]

/-- If `f` is an isomorphism over an open `V` of the target, it is an isomorphism over every open `U ≤ V`. -/
theorem isIso_morphismRestrict_of_le {U V : Y.Opens} (hUV : U ≤ V) (H : IsIso (f ∣_ V)) :
    IsIso (f ∣_ U) := by
  have h := IsZariskiLocalAtTarget.restrict (P := MorphismProperty.isomorphisms Scheme) H
    (V.ι ⁻¹ᵁ U)
  exact ((MorphismProperty.isomorphisms Scheme).arrow_mk_iso_iff
    (morphismRestrictRestrict f V _ ≪≫ morphismRestrictEq f (image_ι_preimage_ι_of_le hUV))).mp h

/-- If `f` is an isomorphism over each open `U_i` of the target, it is an isomorphism over their union: being an isomorphism is local on the target. -/
theorem isIso_morphismRestrict_iSup {ι : Type*} (U : ι → Y.Opens) (H : ∀ i, IsIso (f ∣_ U i)) :
    IsIso (f ∣_ ⨆ i, U i) := by
  refine IsZariskiLocalAtTarget.of_iSup_eq_top (P := MorphismProperty.isomorphisms Scheme)
    (fun i => (⨆ i, U i).ι ⁻¹ᵁ U i) (eq_top_iff.2 fun x _ => ?_) fun i => ?_
  · obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.1 x.2
    exact TopologicalSpace.Opens.mem_iSup.2 ⟨i, hi⟩
  · exact ((MorphismProperty.isomorphisms Scheme).arrow_mk_iso_iff
      (morphismRestrictRestrict f _ _ ≪≫
        morphismRestrictEq f (image_ι_preimage_ι_of_le (le_iSup U i)))).mpr (H i)

end Scheme

namespace Toric

variable {r : ℕ} {k : Type u} [Field k]

/-- Let `τ ⊆ ρ` be rational polyhedral cones and `θ = ρ ∩ m^⊥` a face of `ρ` cut out by a lattice point `m ∈ S_ρ`. A point of `U_τ` whose image in `U_ρ` lies in `U_θ = D(χ^m)` lies in `U_{τ ∩ θ} = D(χ^m) ⊆ U_τ`. -/
theorem mem_range_comap_faceHom_inf {τ ρ θ : PointedCone ℝ (Fin r → ℝ)}
    (hτ : IsRationalPolyhedral τ) (hρ : IsRationalPolyhedral ρ) (hτρ : τ ≤ ρ)
    (hθ : IsLatticeFace θ ρ) (y : PrimeSpectrum (toricRing k τ))
    (hy : PrimeSpectrum.comap (faceHom k hτρ).toRingHom y ∈
      Set.range (PrimeSpectrum.comap (faceHom k hθ.le).toRingHom)) :
    y ∈ Set.range (PrimeSpectrum.comap (faceHom k (inf_le_left : τ ⊓ θ ≤ τ)).toRingHom) := by
  have hθle := hθ.le
  obtain ⟨m, hm, hθm⟩ := hθ
  have hmτ : m ∈ monoid τ := monoid_anti hτρ hm
  have hτθ : ∀ u, u ∈ τ ⊓ θ ↔ u ∈ τ ∧ toReal m ⬝ᵥ u = 0 := fun u => by
    rw [Submodule.mem_inf, hθm]
    exact ⟨fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, hτρ h1, h2⟩⟩
  rw [range_comap_faceHom hρ hm hθm hθle, SetLike.mem_coe, PrimeSpectrum.mem_basicOpen] at hy
  rw [range_comap_faceHom hτ hmτ hτθ inf_le_left, SetLike.mem_coe, PrimeSpectrum.mem_basicOpen]
  intro hmem
  refine hy ?_
  change faceHom k hτρ (AddMonoidAlgebra.single (⟨m, hm⟩ : monoid ρ) (1 : k)) ∈ y.asIdeal
  rw [faceHom_single]
  exact hmem

end Toric

namespace Fan

open Toric

variable {r : ℕ}

/-- The zero cone lies in every fan that has a cone: it is the face of a cone `σ` cut out by a lattice point in the interior of `σ^∨`. -/
theorem bot_mem (F : Fan r) {σ : PointedCone ℝ (Fin r → ℝ)} (hσ : σ ∈ F.cones) :
    (⊥ : PointedCone ℝ (Fin r → ℝ)) ∈ F.cones := by
  obtain ⟨m₀, hm₀⟩ := exists_mem_interior_dual (F.isFan.2.1 σ hσ)
  refine F.isFan.2.2.1 σ hσ ⊥ ⟨toReal m₀, interior_subset hm₀, fun u => ⟨fun hu => ?_, fun hu => ?_⟩⟩
  · rw [(Submodule.mem_bot _).1 hu]
    exact ⟨zero_mem _, dotProduct_zero _⟩
  · rw [Submodule.mem_bot]
    by_contra h0
    exact (dotProduct_pos_of_mem_interior hm₀ hu.1 h0).ne' hu.2

/-- Let `τ ∈ Σ'` lie in a cone `ρ ∈ Σ`. Then `τ ∩ σ ∈ Σ'` for every `σ ∈ Σ`: since `ρ ∩ σ = ρ ∩ m^⊥` is a face of `ρ` with `m ∈ ρ^∨ ⊆ τ^∨`, `τ ∩ σ = τ ∩ m^⊥` is a face of `τ`. -/
theorem inf_mem_of_le {F F' : Fan r} {τ ρ σ : PointedCone ℝ (Fin r → ℝ)} (hτ : τ ∈ F'.cones)
    (hρ : ρ ∈ F.cones) (hσ : σ ∈ F.cones) (hτρ : τ ≤ ρ) : τ ⊓ σ ∈ F'.cones := by
  obtain ⟨m, hm, hmf⟩ := (F.isFan.2.2.2 ρ hρ σ hσ).1
  refine F'.isFan.2.2.1 τ hτ _ ⟨m, fun u hu => hm u (hτρ hu), fun u => ⟨fun hu => ?_, fun hu => ?_⟩⟩
  · obtain ⟨hu₁, hu₂⟩ := Submodule.mem_inf.1 hu
    exact ⟨hu₁, ((hmf u).1 (Submodule.mem_inf.2 ⟨hτρ hu₁, hu₂⟩)).2⟩
  · exact Submodule.mem_inf.2 ⟨hu.1, (Submodule.mem_inf.1 ((hmf u).2 ⟨hτρ hu.1, hu.2⟩)).2⟩

variable (k : Type u) [Field k] {F F' : Fan r} (h : ∀ τ ∈ F'.cones, ∃ σ ∈ F.cones, τ ≤ σ)

/-- A point of `X_{Σ'}` whose image under the toric morphism `f : X_{Σ'} → X_Σ` lies in the chart `U_σ`, `σ ∈ Σ`, lies in a chart `U_κ` of `X_{Σ'}` with `κ ⊆ σ`. -/
theorem exists_mem_range_ι_of_subdivisionMorphism {σ : PointedCone ℝ (Fin r → ℝ)}
    (hσ : σ ∈ F.cones) (x : F'.toricVariety k)
    (hx : subdivisionMorphism k h x ∈ Set.range (F.ι k ⟨σ, hσ⟩)) :
    ∃ κ : F'.cones, (κ : PointedCone ℝ (Fin r → ℝ)) ≤ σ ∧ x ∈ Set.range (F'.ι k κ) := by
  obtain ⟨τ, y₀, hy₀⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective (F'.diagram k) x
  obtain ⟨y, rfl⟩ : ∃ y : toricScheme k (τ : PointedCone ℝ (Fin r → ℝ)), F'.ι k τ y = x :=
    ⟨y₀, hy₀⟩
  obtain ⟨ρ, hρ, hτρ⟩ := h τ τ.2
  have hx' : F.ι k ⟨ρ, hρ⟩ (Spec.map (CommRingCat.ofHom (faceHom k hτρ).toRingHom) y) ∈
      (F.ι k ⟨σ, hσ⟩).opensRange := by
    rw [← Scheme.Hom.comp_apply, ← ι_subdivisionMorphism k h τ hρ hτρ, Scheme.Hom.comp_apply]
    exact Scheme.Hom.mem_opensRange.2 hx
  let θ : F.cones := ⟨ρ ⊓ σ, F.inf_mem hρ hσ⟩
  have hmem : F.ι k ⟨ρ, hρ⟩ (Spec.map (CommRingCat.ofHom (faceHom k hτρ).toRingHom) y) ∈
      (F.ι k ⟨ρ, hρ⟩).opensRange ⊓ (F.ι k ⟨σ, hσ⟩).opensRange :=
    ⟨Scheme.Hom.mem_opensRange.2 ⟨_, rfl⟩, hx'⟩
  rw [F.opensRange_ι_inf k (ρ := θ) rfl] at hmem
  obtain ⟨z, hz⟩ := Scheme.Hom.mem_opensRange.1 hmem
  have hθρ : θ ≤ ⟨ρ, hρ⟩ := show ρ ⊓ σ ≤ ρ from inf_le_left
  rw [← F.faceHom_comp_ι k hθρ, Scheme.Hom.comp_apply] at hz
  have hz' := (F.ι k ⟨ρ, hρ⟩).isOpenEmbedding.injective hz
  obtain ⟨w, hw⟩ := mem_range_comap_faceHom_inf (k := k) (F'.isRationalPolyhedral τ)
    (F.isRationalPolyhedral ⟨ρ, hρ⟩) hτρ (F.isLatticeFace hθρ) y ⟨z, hz'⟩
  have he : (τ : PointedCone ℝ (Fin r → ℝ)) ⊓ (ρ ⊓ σ) = (τ : PointedCone ℝ (Fin r → ℝ)) ⊓ σ := by
    rw [← inf_assoc, inf_eq_left.2 hτρ]
  let κ : F'.cones := ⟨(τ : PointedCone ℝ (Fin r → ℝ)) ⊓ (ρ ⊓ σ),
    he ▸ inf_mem_of_le τ.2 hρ hσ hτρ⟩
  have hκτ : κ ≤ τ := show (τ : PointedCone ℝ (Fin r → ℝ)) ⊓ (ρ ⊓ σ) ≤ τ from inf_le_left
  obtain ⟨w', hw'⟩ : ∃ w' : toricScheme k (κ : PointedCone ℝ (Fin r → ℝ)),
      Spec.map (CommRingCat.ofHom (faceHom k hκτ).toRingHom) w' = y := ⟨w, hw⟩
  refine ⟨κ, inf_le_right.trans inf_le_right, w', ?_⟩
  rw [← hw', ← Scheme.Hom.comp_apply, F'.faceHom_comp_ι k hκτ]

/-- On the chart `U_σ` of `X_{Σ'}`, for a cone `σ ∈ Σ ∩ Σ'`, the toric morphism `X_{Σ'} → X_Σ` is the chart `U_σ` of `X_Σ`. -/
theorem ι_subdivisionMorphism_self {σ : PointedCone ℝ (Fin r → ℝ)} (hσ : σ ∈ F.cones)
    (hσ' : σ ∈ F'.cones) :
    F'.ι k ⟨σ, hσ'⟩ ≫ subdivisionMorphism k h = F.ι k ⟨σ, hσ⟩ := by
  rw [ι_subdivisionMorphism k h ⟨σ, hσ'⟩ hσ le_rfl, faceHom_refl]
  have e : Spec.map (CommRingCat.ofHom (AlgHom.id k (toricRing k σ)).toRingHom) = 𝟙 _ :=
    Spec.map_id _
  rw [e, Category.id_comp]

/-- **Corollary 6.5.4(1)**, from Theorem 6.4.5(2): for a cone `σ ∈ Σ ∩ Σ'`, the preimage of the chart `U_σ` of `X_Σ` under the toric morphism `f : X_{Σ'} → X_Σ` is the chart `U_σ` of `X_{Σ'}`. -/
theorem preimage_opensRange_ι {σ : PointedCone ℝ (Fin r → ℝ)} (hσ : σ ∈ F.cones)
    (hσ' : σ ∈ F'.cones) :
    subdivisionMorphism k h ⁻¹ᵁ (F.ι k ⟨σ, hσ⟩).opensRange = (F'.ι k ⟨σ, hσ'⟩).opensRange := by
  refine le_antisymm (fun x hx => ?_) (fun x hx => ?_)
  · obtain ⟨κ, hκσ, y, rfl⟩ :=
      exists_mem_range_ι_of_subdivisionMorphism k h hσ x (Scheme.Hom.mem_opensRange.1 hx)
    exact F'.opensRange_ι_mono k (σ := ⟨σ, hσ'⟩) hκσ (Scheme.Hom.mem_opensRange.2 ⟨y, rfl⟩)
  · obtain ⟨y, rfl⟩ := Scheme.Hom.mem_opensRange.1 hx
    show subdivisionMorphism k h (F'.ι k ⟨σ, hσ'⟩ y) ∈ (F.ι k ⟨σ, hσ⟩).opensRange
    rw [← Scheme.Hom.comp_apply, ι_subdivisionMorphism_self k h hσ hσ']
    exact Scheme.Hom.mem_opensRange.2 ⟨y, rfl⟩

/-- **Corollary 6.5.4(1)**, from Theorem 6.4.5(2): for a cone `σ ∈ Σ ∩ Σ'`, the toric morphism `f : X_{Σ'} → X_Σ` is an isomorphism over the chart `U_σ` of `X_Σ`. Through the charts, `f^{-1}(U_σ) → U_σ` is the identity of `U_σ`. -/
theorem isIso_morphismRestrict {σ : PointedCone ℝ (Fin r → ℝ)} (hσ : σ ∈ F.cones)
    (hσ' : σ ∈ F'.cones) :
    IsIso (subdivisionMorphism k h ∣_ (F.ι k ⟨σ, hσ⟩).opensRange) := by
  let e' := (F'.ι k ⟨σ, hσ'⟩).isoOpensRange ≪≫
    (F'.toricVariety k).isoOfEq (preimage_opensRange_ι k h hσ hσ').symm
  have he : e'.hom ≫ subdivisionMorphism k h ∣_ (F.ι k ⟨σ, hσ⟩).opensRange =
      (F.ι k ⟨σ, hσ⟩).isoOpensRange.hom := by
    rw [← cancel_mono (F.ι k ⟨σ, hσ⟩).opensRange.ι, Category.assoc, morphismRestrict_ι,
      Scheme.Hom.isoOpensRange_hom_ι, Iso.trans_hom, Category.assoc,
      ← Category.assoc (Scheme.isoOfEq _ _).hom, Scheme.isoOfEq_hom_ι,
      ← Category.assoc, Scheme.Hom.isoOpensRange_hom_ι, ι_subdivisionMorphism_self]
  have : IsIso (e'.hom ≫ subdivisionMorphism k h ∣_ (F.ι k ⟨σ, hσ⟩).opensRange) := by
    rw [he]
    infer_instance
  exact IsIso.of_isIso_comp_left e'.hom _

/-- **Corollary 6.5.4(1)**, `f^{-1}(T) = T`: if `Σ'` has a cone, the preimage of the torus `T = U_0` of `X_Σ` under the toric morphism `f : X_{Σ'} → X_Σ` is the torus of `X_{Σ'}`. -/
theorem preimage_torus {τ : PointedCone ℝ (Fin r → ℝ)} (hτ : τ ∈ F'.cones) :
    subdivisionMorphism k h ⁻¹ᵁ
        (F.ι k ⟨⊥, F.bot_mem (h τ hτ).choose_spec.1⟩).opensRange =
      (F'.ι k ⟨⊥, F'.bot_mem hτ⟩).opensRange :=
  preimage_opensRange_ι k h _ _

/-- **Corollary 6.5.4(1)**: if `Σ'` has a cone, the toric morphism `f : X_{Σ'} → X_Σ` is an isomorphism over the torus `T = U_0` of `X_Σ`. -/
theorem isIso_morphismRestrict_torus {τ : PointedCone ℝ (Fin r → ℝ)} (hτ : τ ∈ F'.cones) :
    IsIso (subdivisionMorphism k h ∣_
      (F.ι k ⟨⊥, F.bot_mem (h τ hτ).choose_spec.1⟩).opensRange) :=
  isIso_morphismRestrict k h _ (F'.bot_mem hτ)

/-- **Corollary 6.5.4(1)**, from Theorem 6.4.5(2), over a union of common cones: for cones `σ_i ∈ Σ ∩ Σ'`, the toric morphism `f : X_{Σ'} → X_Σ` is an isomorphism over the union of the charts `U_{σ_i}` of `X_Σ`. -/
theorem isIso_morphismRestrict_iSup {ι : Type*} (c : ι → PointedCone ℝ (Fin r → ℝ))
    (hc : ∀ i, c i ∈ F.cones) (hc' : ∀ i, c i ∈ F'.cones) :
    IsIso (subdivisionMorphism k h ∣_ ⨆ i, (F.ι k ⟨c i, hc i⟩).opensRange) :=
  Scheme.isIso_morphismRestrict_iSup (subdivisionMorphism k h)
    (fun i => (F.ι k ⟨c i, hc i⟩).opensRange) fun i => isIso_morphismRestrict k h (hc i) (hc' i)

/-- **Corollary 6.5.4(3)**, the isomorphism over the charts of the regular cones: if every regular cone of `Σ` is a cone of `Σ'`, as for the last fan of a sequence of star subdivisions in Theorem 6.5.3(3), the toric morphism `f : X_{Σ'} → X_Σ` is an isomorphism over the union of the charts `U_σ` of the regular cones `σ ∈ Σ`. -/
theorem isIso_morphismRestrict_regular
    (hreg : ∀ σ ∈ F.cones, Toric.IsRegular σ → σ ∈ F'.cones) :
    IsIso (subdivisionMorphism k h ∣_
      ⨆ σ : {σ : F.cones // Toric.IsRegular (σ : PointedCone ℝ (Fin r → ℝ))},
        (F.ι k σ.1).opensRange) := by
  refine Scheme.isIso_morphismRestrict_iSup (subdivisionMorphism k h)
    (fun σ : {σ : F.cones // Toric.IsRegular (σ : PointedCone ℝ (Fin r → ℝ))} =>
      (F.ι k σ.1).opensRange) fun σ => ?_
  obtain ⟨⟨σ, hσ⟩, hσr⟩ := σ
  exact isIso_morphismRestrict k h hσ (hreg σ hσ hσr)

/-- **Corollary 6.5.4(3)**, `f` is an isomorphism over the regular locus `X^reg`. Let every regular cone of `Σ` be a cone of `Σ'`, as for the last fan of a sequence of star subdivisions in Theorem 6.5.3(3). Let `U` be the open set `X^reg` of `X = X_Σ`. If every regular point of `X` lies in the chart of a regular cone, the half of Proposition 6.4.4(6) taken here as the hypothesis `hloc`, then the toric morphism `f : X_{Σ'} → X` is an isomorphism over `U`. -/
theorem isIso_morphismRestrict_regularLocus
    (hreg : ∀ σ ∈ F.cones, Toric.IsRegular σ → σ ∈ F'.cones) {U : (F.toricVariety k).Opens}
    (hU : (U : Set (F.toricVariety k)) = regularLocus (F.toricVariety k))
    (hloc : ∀ x ∈ regularLocus (F.toricVariety k),
      ∃ σ : F.cones, Toric.IsRegular (σ : PointedCone ℝ (Fin r → ℝ)) ∧ x ∈ Set.range (F.ι k σ)) :
    IsIso (subdivisionMorphism k h ∣_ U) := by
  refine Scheme.isIso_morphismRestrict_of_le _ (fun x hx => ?_)
    (isIso_morphismRestrict_regular k h hreg)
  obtain ⟨σ, hσ, hxσ⟩ := hloc x (hU ▸ hx)
  exact TopologicalSpace.Opens.mem_iSup.2 ⟨⟨σ, hσ⟩, hxσ⟩

end Fan

end Singularity
