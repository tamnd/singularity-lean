/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.AlgebraicGeometry.AffineSpace
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.RingTheory.MvPolynomial.Localization
import Singularity.Frames.CubeVariety

/-!
# The function field of a cube frame

Let `X` be an integral scheme with function field `K`, and `n` a set of variables. The paragraph "The graded pair" after Definition 11.1.7 of Volume 10 of the handbook uses that the sections of `X × 𝔸^n` over `U × 𝔸^n` are the polynomials `B[t]` in the coordinates, for `U = Spec B` affine, and that the function field of `X × 𝔸^n` is `K(t)`. This file proves these facts for `𝔸(n; X)`. They are the second stage of the construction of the cube frames.

## The proof

The projection `p : 𝔸(n; X) ⟶ X` is surjective, so it maps the generic point to the generic point, and it induces a map `ι : K → K'` of function fields that extends the maps of local rings along `p`. Let `U` be an open set of `X`. The map `B[t] → Γ(𝔸(n; X), p⁻¹ U)` sends `b` to `p^* b` and `t_i` to the coordinate `t_i`.

* If `U` is affine, it is bijective: `p⁻¹ U` is the image of the open immersion `𝔸(n; U) ⟶ 𝔸(n; X)`, and `Γ(𝔸(n; U), ⊤) = Γ(U, ⊤)[t]` (Mathlib).
* So `K'` is the fraction field of `B[t]` for `U` affine and nonempty. As `K` is the fraction field of `B`, the map `K[t] → K'` that sends `t_i` to `t_i` is injective, and `K'` is generated as a field by `ι K` and the `t_i`.

## Main results

* `Singularity.affineSpaceFieldMap`: the map `ι : K → K'`, and `Singularity.affineSpaceFieldMap_comp_algebraMap`: it extends the maps of local rings along `p`.
* `Singularity.affineSpaceVar`: the coordinate `t_i` in `K'`.
* `Singularity.affineSpaceSections`: the map `B[t] → Γ(𝔸(n; X), p⁻¹ U)`, and `Singularity.bijective_affineSpaceSections`: it is bijective for `U` affine.
* `Singularity.injective_eval₂Hom_affineSpaceVar`: the `t_i` are algebraically independent over `ι K`.
* `Singularity.closure_affineSpaceFieldMap`: `K' = K(t)`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace Singularity

variable (n : Type u) {X : Scheme.{u}}

/-- The projection `𝔸(n; X) ⟶ X` maps the generic point to the generic point. -/
theorem affineSpace_over_genericPoint [IrreducibleSpace X] :
    (𝔸(n; X) ↘ X) (genericPoint 𝔸(n; X)) = genericPoint X := by
  have hg := (genericPoint_spec 𝔸(n; X)).image (𝔸(n; X) ↘ X).continuous
  rw [Set.image_univ_of_surjective (𝔸(n; X) ↘ X).surjective, closure_univ] at hg
  exact hg.eq (genericPoint_spec X)

/-- The preimage of a nonempty open set under the projection is nonempty. -/
theorem nonempty_affineSpace_preimage (U : X.Opens) [Nonempty U] :
    Nonempty ((𝔸(n; X) ↘ X) ⁻¹ᵁ U) := by
  obtain ⟨⟨x, hx⟩⟩ := ‹Nonempty U›
  obtain ⟨z, rfl⟩ := (𝔸(n; X) ↘ X).surjective x
  exact ⟨⟨z, hx⟩⟩

/-- The map `B[t] → Γ(𝔸(n; X), p⁻¹ U)` for an open set `U` of `X`, with `B = Γ(X, U)`: it sends `b` to `p^* b` and `t_i` to the coordinate `t_i`. -/
noncomputable def affineSpaceSections (U : X.Opens) :
    MvPolynomial n Γ(X, U) →+* Γ(𝔸(n; X), (𝔸(n; X) ↘ X) ⁻¹ᵁ U) :=
  MvPolynomial.eval₂Hom ((𝔸(n; X) ↘ X).app U).hom
    fun i => 𝔸(n; X).presheaf.map (homOfLE le_top).op (AffineSpace.coord X i)

/-- The map `B[t] → Γ(𝔸(n; X), p⁻¹ U)` is bijective for `U` affine. -/
theorem bijective_affineSpaceSections (U : X.Opens) (hU : IsAffineOpen U) :
    Function.Bijective (affineSpaceSections n U) := by
  have : IsAffine U := hU
  set j := AffineSpace.map n U.ι
  have hj : j ''ᵁ ⊤ = (𝔸(n; X) ↘ X) ⁻¹ᵁ U := by
    have h := IsOpenImmersion.image_preimage_eq_preimage_image_of_isPullback
      (AffineSpace.isPullback_map (n := n) U.ι).flip ⊤
    rwa [Scheme.Opens.ι_image_top] at h
  have he : ⊤ ≤ j ⁻¹ᵁ ((𝔸(n; X) ↘ X) ⁻¹ᵁ U) := by rw [← hj, Scheme.Hom.preimage_image_eq]
  have hψ : Function.Bijective (j.appLE ((𝔸(n; X) ↘ X) ⁻¹ᵁ U) ⊤ he).hom := by
    refine (Scheme.Hom.appLE_congr j (Scheme.Hom.preimage_image_eq j ⊤).ge hj rfl
      (fun f => Function.Bijective f.hom)).1 ?_
    rw [← Scheme.Hom.appIso_hom']
    exact ConcreteCategory.bijective_of_isIso _
  have hpoly : Function.Bijective (MvPolynomial.eval₂Hom ((𝔸(n; U.toScheme) ↘ U.toScheme).appTop).hom
      (AffineSpace.coord U.toScheme)) := by
    have h := congrArg (fun f => ⇑(CommRingCat.Hom.hom f)) ((Iso.eq_inv_comp _).2
      (AffineSpace.isoOfIsAffine_hom_appTop (n := n) (S := U.toScheme)).symm)
    simp only [CommRingCat.hom_ofHom, CommRingCat.hom_comp, RingHom.coe_comp] at h
    rw [h]
    exact (ConcreteCategory.bijective_of_isIso ((AffineSpace.isoOfIsAffine n U).hom.app ⊤)).comp
      (ConcreteCategory.bijective_of_isIso _)
  have hρ : Function.Bijective (U.ι.appLE U ⊤ U.ι_preimage_self.ge).hom :=
    ConcreteCategory.bijective_of_isIso _
  have hcomp : (j.appLE ((𝔸(n; X) ↘ X) ⁻¹ᵁ U) ⊤ he).hom.comp (affineSpaceSections n U) =
      (MvPolynomial.eval₂Hom ((𝔸(n; U.toScheme) ↘ U.toScheme).appTop).hom
        (AffineSpace.coord U.toScheme)).comp
          (MvPolynomial.map (U.ι.appLE U ⊤ U.ι_preimage_self.ge).hom) := by
    have key : ∀ (f g : 𝔸(n; U.toScheme) ⟶ X) (_ : f = g) e₁ e₂,
        f.appLE U ⊤ e₁ = g.appLE U ⊤ e₂ := by
      rintro f _ rfl _ _
      rfl
    refine MvPolynomial.ringHom_ext (fun b => ?_) (fun i => ?_)
    · simp only [affineSpaceSections, RingHom.coe_comp, Function.comp_apply,
        MvPolynomial.eval₂Hom_C, MvPolynomial.map_C]
      have h₁ := Scheme.Hom.comp_appLE j (𝔸(n; X) ↘ X) U ⊤ he
      have h₂ := Scheme.Hom.appLE_comp_appLE (𝔸(n; U.toScheme) ↘ U.toScheme) U.ι U ⊤ ⊤
        U.ι_preimage_self.ge le_rfl
      have h₃ : (𝔸(n; U.toScheme) ↘ U.toScheme).appTop =
          (𝔸(n; U.toScheme) ↘ U.toScheme).appLE ⊤ ⊤ le_rfl :=
        (Scheme.Hom.appLE_eq_app _).symm
      rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply, ← h₁, h₃, h₂]
      exact congrArg (fun f : Γ(X, U) ⟶ Γ(𝔸(n; U.toScheme), ⊤) => f b)
        (key _ _ (AffineSpace.map_over (n := n) U.ι) _ _)
    · simp only [affineSpaceSections, RingHom.coe_comp, Function.comp_apply,
        MvPolynomial.eval₂Hom_X', MvPolynomial.map_X]
      rw [← CommRingCat.comp_apply, Scheme.Hom.map_appLE, ← AffineSpace.map_appTop_coord (n := n) U.ι,
        Scheme.Hom.appTop, ← Scheme.Hom.appLE_eq_app]
      rfl
  have h := hpoly.comp (And.intro (MvPolynomial.map_injective _ hρ.1)
    (MvPolynomial.map_surjective _ hρ.2))
  rw [← RingHom.coe_comp, ← hcomp, RingHom.coe_comp] at h
  exact (Function.Bijective.of_comp_iff' hψ _).1 h

variable (X) [IsIntegral X]

/-- The map `ι : K → K'` from the function field of `X` to the function field of `𝔸(n; X)`. -/
noncomputable def affineSpaceFieldMap : X.functionField →+* 𝔸(n; X).functionField :=
  (X.presheaf.stalkSpecializes (specializes_of_eq (affineSpace_over_genericPoint n)) ≫
    (𝔸(n; X) ↘ X).stalkMap (genericPoint 𝔸(n; X))).hom

/-- The coordinate `t_i` of `𝔸(n; X)` in its function field. -/
noncomputable def affineSpaceVar (i : n) : 𝔸(n; X).functionField :=
  𝔸(n; X).presheaf.germ ⊤ (genericPoint 𝔸(n; X)) trivial (AffineSpace.coord X i)

variable {X}

/-- `ι` extends the maps of local rings along the projection. -/
theorem affineSpaceFieldMap_comp_algebraMap (z : 𝔸(n; X)) :
    (affineSpaceFieldMap n X).comp
        (algebraMap (X.presheaf.stalk ((𝔸(n; X) ↘ X) z)) X.functionField) =
      (algebraMap (𝔸(n; X).presheaf.stalk z) 𝔸(n; X).functionField).comp
        ((𝔸(n; X) ↘ X).stalkMap z).hom := by
  simp only [affineSpaceFieldMap, RingHom.algebraMap_toAlgebra, ← CommRingCat.hom_comp]
  rw [TopCat.Presheaf.stalkSpecializes_comp_assoc]
  exact congrArg CommRingCat.Hom.hom (Scheme.Hom.stalkSpecializes_stalkMap _ _ _ _)

/-- `ι` sends the image of a section `b` of `X` over `U` to the image of `p^* b`. -/
theorem affineSpaceFieldMap_algebraMap (U : X.Opens) [Nonempty U]
    [Nonempty ((𝔸(n; X) ↘ X) ⁻¹ᵁ U)] (b : Γ(X, U)) :
    affineSpaceFieldMap n X (algebraMap Γ(X, U) X.functionField b) =
      algebraMap Γ(𝔸(n; X), (𝔸(n; X) ↘ X) ⁻¹ᵁ U) 𝔸(n; X).functionField
        ((𝔸(n; X) ↘ X).app U b) := by
  obtain ⟨⟨z, hz⟩⟩ := ‹Nonempty ((𝔸(n; X) ↘ X) ⁻¹ᵁ U)›
  change affineSpaceFieldMap n X (X.germToFunctionField U b) =
    𝔸(n; X).germToFunctionField _ ((𝔸(n; X) ↘ X).app U b)
  rw [← Scheme.algebraMap_germ_eq_germToFunctionField (X := 𝔸(n; X)) hz,
    show 𝔸(n; X).presheaf.germ _ z hz ((𝔸(n; X) ↘ X).app U b) =
      (𝔸(n; X) ↘ X).stalkMap z (X.presheaf.germ U _ hz b) from
        (Scheme.Hom.germ_stalkMap_apply _ _ _ _ _).symm,
    ← Scheme.algebraMap_germ_eq_germToFunctionField (X := X) (x := (𝔸(n; X) ↘ X) z) hz,
    ← RingHom.comp_apply, affineSpaceFieldMap_comp_algebraMap, RingHom.comp_apply]

/-- In the function field, the map `B[t] → Γ(𝔸(n; X), p⁻¹ U)` is evaluation at the `t_i`. -/
theorem algebraMap_comp_affineSpaceSections (U : X.Opens) [Nonempty U]
    [Nonempty ((𝔸(n; X) ↘ X) ⁻¹ᵁ U)] :
    (algebraMap Γ(𝔸(n; X), (𝔸(n; X) ↘ X) ⁻¹ᵁ U) 𝔸(n; X).functionField).comp
        (affineSpaceSections n U) =
      (MvPolynomial.eval₂Hom (affineSpaceFieldMap n X) (affineSpaceVar n X)).comp
        (MvPolynomial.map (algebraMap Γ(X, U) X.functionField)) := by
  refine MvPolynomial.ringHom_ext (fun b => ?_) (fun i => ?_)
  · simp [affineSpaceSections, affineSpaceFieldMap_algebraMap]
  · simp only [affineSpaceSections, RingHom.coe_comp, Function.comp_apply,
      MvPolynomial.eval₂Hom_X', MvPolynomial.map_X, affineSpaceVar,
      RingHom.algebraMap_toAlgebra]
    rw [← CommRingCat.comp_apply, TopCat.Presheaf.germ_res]

/-- An affine open set of `X` that is not empty. -/
theorem exists_isAffineOpen_nonempty : ∃ U : X.Opens, IsAffineOpen U ∧ Nonempty U := by
  obtain ⟨U, hU, hx, -⟩ := exists_isAffineOpen_mem_and_subset (x := genericPoint X)
    (U := ⊤) trivial
  exact ⟨U, hU, ⟨⟨_, hx⟩⟩⟩

attribute [local instance] MvPolynomial.algebraMvPolynomial in
/-- The coordinates `t_i` are algebraically independent over `ι K`: the map `K[t] → K'` is injective. -/
theorem injective_eval₂Hom_affineSpaceVar :
    Function.Injective (MvPolynomial.eval₂Hom (affineSpaceFieldMap n X) (affineSpaceVar n X)) := by
  obtain ⟨U, hU, hne⟩ := exists_isAffineOpen_nonempty (X := X)
  have := nonempty_affineSpace_preimage n U
  have := functionField_isFractionRing_of_isAffineOpen X U hU
  have hinj : Function.Injective ((MvPolynomial.eval₂Hom (affineSpaceFieldMap n X)
      (affineSpaceVar n X)).comp (MvPolynomial.map (algebraMap Γ(X, U) X.functionField))) := by
    rw [← algebraMap_comp_affineSpaceSections]
    exact (Scheme.germToFunctionField_injective _ _).comp (bijective_affineSpaceSections n U hU).1
  rw [injective_iff_map_eq_zero]
  intro P hP
  obtain ⟨⟨Q, m⟩, rfl⟩ := IsLocalization.mk'_surjective
    ((nonZeroDivisors Γ(X, U)).map (MvPolynomial.C (σ := n))) P
  have hQ : Q = 0 := by
    refine hinj.eq_iff.1 ?_
    rw [map_zero, RingHom.comp_apply, ← MvPolynomial.algebraMap_def,
      ← IsLocalization.mk'_spec (MvPolynomial n X.functionField) Q m, map_mul, hP, zero_mul]
  simp only [hQ, IsLocalization.mk'_zero]

/-- `K' = K(t)`: the function field of `𝔸(n; X)` is generated as a field by the image of `K` and the coordinates. -/
theorem closure_affineSpaceFieldMap :
    Subfield.closure (Set.range (affineSpaceFieldMap n X) ∪ Set.range (affineSpaceVar n X)) = ⊤ := by
  obtain ⟨U, hU, hne⟩ := exists_isAffineOpen_nonempty (X := X)
  have := nonempty_affineSpace_preimage n U
  have := functionField_isFractionRing_of_isAffineOpen _ _ (hU.preimage (𝔸(n; X) ↘ X))
  have h : ∀ s : Γ(𝔸(n; X), (𝔸(n; X) ↘ X) ⁻¹ᵁ U),
      algebraMap _ 𝔸(n; X).functionField s ∈ Subfield.closure
        (Set.range (affineSpaceFieldMap n X) ∪ Set.range (affineSpaceVar n X)) := by
    intro s
    obtain ⟨Q, rfl⟩ := (bijective_affineSpaceSections n U hU).2 s
    rw [← RingHom.comp_apply, algebraMap_comp_affineSpaceSections, RingHom.comp_apply]
    exact MvPolynomial.eval₂_mem
      (fun _ _ => Subfield.subset_closure (Set.mem_union_left _ (Set.mem_range_self _)))
      fun i => Subfield.subset_closure (Set.mem_union_right _ (Set.mem_range_self i))
  refine eq_top_iff.2 fun y _ => ?_
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective
    (A := Γ(𝔸(n; X), (𝔸(n; X) ↘ X) ⁻¹ᵁ U)) y
  exact div_mem (h a) (h b)

end Singularity
