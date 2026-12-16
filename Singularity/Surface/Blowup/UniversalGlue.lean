/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.AlgebraicGeometry.RelativeGluing
import Singularity.Surface.Blowup.UniversalOpen

/-!
# The blowup of a locally Noetherian scheme

Handbook: Volume 4, Section 1.1 (Blowups). Target T8, issue #686, step A5 of the blowup plan, part 2.

Let `X` be a locally Noetherian scheme and let `D` be an ideal sheaf on `X`. This file proves that
the blowup of `X` along `D` exists: there is a morphism `f : Y ⟶ X` with `Singularity.IsBlowup f D`
(`Singularity.exists_isBlowup`). An ideal sheaf of Mathlib (`Scheme.IdealSheafData`) is given by its
ideals on the affine open sets, so it is quasi-coherent.

The proof glues blowups over the affine open sets.

1. For each affine open set `U` of `X`, let `f_U : Y_U ⟶ X` be a blowup over `U`
   (`Singularity.IsBlowupOver`). By `Singularity.isBlowupOver_blowupScheme`, the blowup of
   `Spec Γ(X, U)` along the ideal `D(U)` is one.
2. For `U ⊆ V`, the universal property of `f_V` gives a morphism `Y_U ⟶ Y_V` over `X`. These
   morphisms make a functor on the affine open sets, by the uniqueness.
3. The square with `Y_U ⟶ Y_V` and the open immersion `U ⟶ V` is a pullback square
   (`Singularity.blowupGlue_isPullback`). The pullback of `Y_V` to `U` is an open subscheme of
   `Y_V`, so it is locally Noetherian, and the universal property of `f_U` gives the inverse of the
   map from `Y_U`.
4. So the schemes `Y_U` are a relative gluing datum over the cover of `X` by all its affine open
   sets (`AlgebraicGeometry.Scheme.Cover.RelativeGluingData`), and they glue to a scheme `Y` over
   `X`. The preimage of `U` in `Y` is `Y_U`.
5. `Y ⟶ X` is the blowup. Its restriction to each `Y_U` is `f_U`, so `Y` is locally Noetherian and
   the inverse image of `D` on `Y` is invertible. For the universal property, let `g : T ⟶ X` be a
   morphism. The morphisms `g⁻¹(U) ⟶ Y_U` glue to a morphism `T ⟶ Y`, because they agree on the
   overlaps by the uniqueness.

The cover by all affine open sets is locally directed: two affine open sets meet in a union of
affine open sets that are in both. So the gluing needs no cocycle condition, and the uniqueness on
the open subschemes of `T` is sufficient.

## Main definitions

* `Singularity.blowupGlueData`: the relative gluing datum of the blowups over the affine open sets.
* `Singularity.schemeBlowup D`: the blowup of a locally Noetherian scheme `X` along `D`, and
  `Singularity.schemeBlowupTo D` its morphism to `X`.

## Main results

* `Singularity.blowupGlue_isPullback`: the restriction of `Y_V` to `U ⊆ V` is `Y_U`.
* `Singularity.isBlowupOver_blowupGlueData_toBase`, `Singularity.isBlowup_blowupGlueData_toBase`: the
  glued scheme is the blowup of `X`.
* `Singularity.isBlowup_schemeBlowupTo` and `Singularity.exists_isBlowup`: the blowup of a locally
  Noetherian scheme along an ideal sheaf exists.

## What is not proved

The blowup of a quasi-projective variety is quasi-projective. This needs the `Proj` of a Rees
algebra of a sheaf of algebras, and the plan states it after step B6.

## References

* [Sta] The Stacks project authors, *The Stacks project*, Tags 0806, 01LH and 01OF.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

universe u

open AlgebraicGeometry CategoryTheory Limits

namespace Singularity

variable {X : Scheme.{u}} {D : X.IdealSheafData}

/-! ### The blowups over the affine open sets -/

section Glue

variable (Y : X.affineOpens → Scheme.{u}) (f : ∀ U, Y U ⟶ X)
  (hf : ∀ U, IsBlowupOver (f U) D U.1)

/-- The morphism from the blowup `Y_U` over the affine open set `U` to the open subscheme `U`. -/
noncomputable def blowupGlueProj (U : X.affineOpens) : Y U ⟶ U.1.toScheme :=
  IsOpenImmersion.lift U.1.ι (f U) (by rw [Scheme.Opens.range_ι]; exact (hf U).range_subset)

@[reassoc (attr := simp)]
theorem blowupGlueProj_ι (U : X.affineOpens) : blowupGlueProj Y f hf U ≫ U.1.ι = f U :=
  IsOpenImmersion.lift_fac _ _ _

/-- The morphism `Y_U ⟶ Y_V` over `X` for affine open sets `U ⊆ V`, by the universal property of
`Y_V`. -/
noncomputable def blowupGlueTrans {U V : X.affineOpens} (h : U ≤ V) : Y U ⟶ Y V :=
  haveI := (hf U).locallyNoetherian
  (hf V).lift (f U) ((hf U).range_subset.trans h) (hf U).invertible

@[reassoc (attr := simp)]
theorem blowupGlueTrans_fac {U V : X.affineOpens} (h : U ≤ V) :
    blowupGlueTrans Y f hf h ≫ f V = f U :=
  haveI := (hf U).locallyNoetherian
  (hf V).lift_fac _ _ _

theorem blowupGlueTrans_refl (U : X.affineOpens) :
    blowupGlueTrans Y f hf (le_refl U) = 𝟙 (Y U) := by
  have := (hf U).locallyNoetherian
  refine (hf U).hom_ext ?_ ?_
  · rw [blowupGlueTrans_fac]
    exact (hf U).invertible
  · rw [blowupGlueTrans_fac, Category.id_comp]

theorem blowupGlueTrans_trans {U V W : X.affineOpens} (h₁ : U ≤ V) (h₂ : V ≤ W) :
    blowupGlueTrans Y f hf (h₁.trans h₂) =
      blowupGlueTrans Y f hf h₁ ≫ blowupGlueTrans Y f hf h₂ := by
  have := (hf U).locallyNoetherian
  refine (hf W).hom_ext ?_ ?_
  · rw [blowupGlueTrans_fac]
    exact (hf U).invertible
  · rw [blowupGlueTrans_fac, Category.assoc, blowupGlueTrans_fac, blowupGlueTrans_fac]

/-- The blowups over the affine open sets as a functor on the affine open sets. -/
noncomputable def blowupGlueFunctor : X.directedAffineCover.I₀ ⥤ Scheme.{u} where
  obj U := Y U
  map i := blowupGlueTrans Y f hf (leOfHom i)
  map_id U := blowupGlueTrans_refl Y f hf U
  map_comp i j := blowupGlueTrans_trans Y f hf (leOfHom i) (leOfHom j)

theorem blowupGlueTrans_proj {U V : X.affineOpens} (h : U ≤ V) :
    blowupGlueTrans Y f hf h ≫ blowupGlueProj Y f hf V =
      blowupGlueProj Y f hf U ≫ X.homOfLE h := by
  rw [← cancel_mono V.1.ι, Category.assoc, Category.assoc, blowupGlueProj_ι, Scheme.homOfLE_ι,
    blowupGlueProj_ι, blowupGlueTrans_fac]

/-- **The restriction of `Y_V` to `U ⊆ V` is `Y_U`.** The square with `Y_U ⟶ Y_V`, the two maps
`Y_U ⟶ U` and `Y_V ⟶ V`, and the open immersion `U ⟶ V` is a pullback square. The pullback `P` of
`Y_V` to `U` is an open subscheme of `Y_V`, so the universal property of `Y_U` gives a morphism
`P ⟶ Y_U`, and the uniqueness shows that it is inverse to the map `Y_U ⟶ P`. -/
theorem blowupGlue_isPullback {U V : X.affineOpens} (h : U ≤ V) :
    IsPullback (blowupGlueTrans Y f hf h) (blowupGlueProj Y f hf U) (blowupGlueProj Y f hf V)
      (X.homOfLE h) := by
  have := (hf U).locallyNoetherian
  have := (hf V).locallyNoetherian
  have sq := blowupGlueTrans_proj Y f hf h
  have : IsLocallyNoetherian (pullback (blowupGlueProj Y f hf V) (X.homOfLE h)) :=
    isLocallyNoetherian_of_isOpenImmersion (pullback.fst _ _)
  have hP : pullback.fst (blowupGlueProj Y f hf V) (X.homOfLE h) ≫ f V =
      pullback.snd (blowupGlueProj Y f hf V) (X.homOfLE h) ≫ U.1.ι := by
    rw [← blowupGlueProj_ι Y f hf V, pullback.condition_assoc, Scheme.homOfLE_ι]
  have hPr : Set.range (pullback.fst (blowupGlueProj Y f hf V) (X.homOfLE h) ≫ f V) ⊆
      (U.1 : Set X) := by
    rw [hP]
    exact (range_comp_subset_range _ _).trans (Scheme.Opens.range_ι _).subset
  have hPi : IsInvertibleInverseImage
      (pullback.fst (blowupGlueProj Y f hf V) (X.homOfLE h) ≫ f V) D :=
    (hf V).invertible.comp_of_isOpenImmersion _
  have hk := (hf U).lift_fac _ hPr hPi
  have h1 : (hf U).lift _ hPr hPi ≫ blowupGlueTrans Y f hf h =
      pullback.fst (blowupGlueProj Y f hf V) (X.homOfLE h) := by
    refine (hf V).hom_ext ?_ ?_
    · rw [Category.assoc, blowupGlueTrans_fac, hk]
      exact hPi
    · rw [Category.assoc, blowupGlueTrans_fac, hk]
  refine IsPullback.of_iso_pullback ⟨sq⟩
    ⟨pullback.lift (blowupGlueTrans Y f hf h) (blowupGlueProj Y f hf U) sq,
      (hf U).lift _ hPr hPi, ?_, ?_⟩ (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
  · refine (hf U).hom_ext ?_ ?_
    · rw [Category.assoc, hk, pullback.lift_fst_assoc, blowupGlueTrans_fac]
      exact (hf U).invertible
    · rw [Category.assoc, hk, pullback.lift_fst_assoc, blowupGlueTrans_fac, Category.id_comp]
  · refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, pullback.lift_fst, h1, Category.id_comp]
    · rw [Category.assoc, pullback.lift_snd, Category.id_comp, ← cancel_mono U.1.ι,
        Category.assoc, blowupGlueProj_ι, hk, hP]

/-- **The relative gluing datum of the blowups over the affine open sets.** The blowups `Y_U` over
the affine open sets `U` of `X`, with their maps to `U`. The squares of `blowupGlue_isPullback` are
pullback squares, so the datum glues (`AlgebraicGeometry.Scheme.Cover.RelativeGluingData`). -/
noncomputable def blowupGlueData : X.directedAffineCover.RelativeGluingData where
  functor := blowupGlueFunctor Y f hf
  natTrans :=
    { app := blowupGlueProj Y f hf
      naturality := fun _ _ i => blowupGlueTrans_proj Y f hf (leOfHom i) }
  equifibered := fun _ _ i => blowupGlue_isPullback Y f hf (leOfHom i)

theorem ι_blowupGlueData_toBase (U : X.affineOpens) :
    colimit.ι (blowupGlueData Y f hf).functor U ≫ (blowupGlueData Y f hf).toBase = f U :=
  ((blowupGlueData Y f hf).ι_toBase U).trans (blowupGlueProj_ι Y f hf U)

/-- The uniqueness on an open set that lies over the affine open set `U`. Let `W` be a locally
Noetherian scheme, let `a : W ⟶ U` and let `k₁ k₂ : W ⟶ Y` be two morphisms over `X` with
`k₁ ≫ π = k₂ ≫ π = a ≫ ι_U`. If the inverse image of `D` under `a ≫ ι_U` is invertible, then
`k₁ = k₂`. Both factor through `Y_U`, the pullback of `Y` to `U`. -/
theorem blowupGlue_hom_ext_of_affine (U : X.affineOpens) {W : Scheme.{u}} [IsLocallyNoetherian W]
    (a : W ⟶ U.1.toScheme) {k₁ k₂ : W ⟶ (blowupGlueData Y f hf).glued}
    (e₁ : k₁ ≫ (blowupGlueData Y f hf).toBase = a ≫ U.1.ι)
    (e₂ : k₂ ≫ (blowupGlueData Y f hf).toBase = a ≫ U.1.ι)
    (hg : IsInvertibleInverseImage (a ≫ U.1.ι) D) : k₁ = k₂ := by
  have H := (blowupGlueData Y f hf).isPullback_natTrans_ι_toBase U
  have hp₁ : H.lift a k₁ e₁.symm ≫ blowupGlueProj Y f hf U = a := H.lift_fst _ _ _
  have hp₂ : H.lift a k₂ e₂.symm ≫ blowupGlueProj Y f hf U = a := H.lift_fst _ _ _
  have hl₁ : H.lift a k₁ e₁.symm ≫ f U = a ≫ U.1.ι :=
    (congrArg (H.lift a k₁ e₁.symm ≫ ·) (blowupGlueProj_ι Y f hf U).symm).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ U.1.ι) hp₁))
  have hl₂ : H.lift a k₂ e₂.symm ≫ f U = a ≫ U.1.ι :=
    (congrArg (H.lift a k₂ e₂.symm ≫ ·) (blowupGlueProj_ι Y f hf U).symm).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ U.1.ι) hp₂))
  have hl : H.lift a k₁ e₁.symm = H.lift a k₂ e₂.symm :=
    (hf U).hom_ext ((congrArg (IsInvertibleInverseImage · D) hl₁).mpr hg) (hl₁.trans hl₂.symm)
  exact (H.lift_snd a k₁ e₁.symm).symm.trans
    ((congrArg (· ≫ colimit.ι (blowupGlueData Y f hf).functor U) hl).trans
      (H.lift_snd a k₂ e₂.symm))

/-- **The uniqueness for the glued scheme.** Let `T` be a locally Noetherian scheme and let
`h₁ h₂ : T ⟶ Y` be two morphisms over `X`. If the inverse image of `D` under `h₁ ≫ π` is
invertible, then `h₁ = h₂`. On the preimage of each affine open set `U` of `X`, both factor through
`Y_U`, and the uniqueness of `Y_U` applies. -/
theorem blowupGlue_hom_ext {T : Scheme.{u}} [IsLocallyNoetherian T]
    {h₁ h₂ : T ⟶ (blowupGlueData Y f hf).glued}
    (hg : IsInvertibleInverseImage (h₁ ≫ (blowupGlueData Y f hf).toBase) D)
    (e : h₁ ≫ (blowupGlueData Y f hf).toBase = h₂ ≫ (blowupGlueData Y f hf).toBase) :
    h₁ = h₂ := by
  refine Scheme.hom_ext_of_forall _ _ fun t => ?_
  obtain ⟨U, hU⟩ := exists_affineOpens_mem ((h₁ ≫ (blowupGlueData Y f hf).toBase) t)
  set g := h₁ ≫ (blowupGlueData Y f hf).toBase
  refine ⟨g ⁻¹ᵁ U.1, hU, ?_⟩
  have hW : (g ∣_ U.1) ≫ U.1.ι = (g ⁻¹ᵁ U.1).ι ≫ g := morphismRestrict_ι _ _
  refine blowupGlue_hom_ext_of_affine Y f hf U (g ∣_ U.1) ?_ ?_ ?_
  · rw [Category.assoc, hW]
  · rw [Category.assoc, hW, ← e]
  · rw [hW]
    exact hg.comp_of_isOpenImmersion _

/-- **Volume 4, Theorem 1.1.2 of the handbook, for a locally Noetherian scheme, over the open set
`X`.** The blowups over the affine open sets of `X` glue to a blowup over `X` along `D`. -/
theorem isBlowupOver_blowupGlueData_toBase : IsBlowupOver (blowupGlueData Y f hf).toBase D ⊤ := by
  set d := blowupGlueData Y f hf
  refine ⟨?_, by simp, ?_, fun T _ g _ hg => ?_⟩
  · refine (isLocallyNoetherian_iff_openCover d.cover).2 fun U => ?_
    exact (hf U).locallyNoetherian
  · intro y
    obtain ⟨U, b, rfl⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective d.functor y
    have hb := (hf U).invertible b
    rw [← ι_blowupGlueData_toBase Y f hf U] at hb
    exact (isInvertibleInverseImageAt_comp_iff _ _ D b).1 hb
  · let 𝒱 := T.openCoverOfIsOpenCover (fun U : X.affineOpens => g ⁻¹ᵁ U.1) (by
      rw [TopologicalSpace.IsOpenCover, eq_top_iff]
      rintro t -
      obtain ⟨U, hU⟩ := exists_affineOpens_mem (g t)
      exact TopologicalSpace.Opens.mem_iSup.2 ⟨U, hU⟩)
    have hV : ∀ U : X.affineOpens, Set.range ((g ⁻¹ᵁ U.1).ι ≫ g) ⊆ (U.1 : Set X) := fun U => by
      rw [← morphismRestrict_ι]
      exact (range_comp_subset_range _ _).trans (Scheme.Opens.range_ι _).subset
    have hVi : ∀ U : X.affineOpens, IsInvertibleInverseImage ((g ⁻¹ᵁ U.1).ι ≫ g) D :=
      fun U => hg.comp_of_isOpenImmersion _
    let φ : ∀ U : X.affineOpens, (g ⁻¹ᵁ U.1).toScheme ⟶ d.glued := fun U =>
      (hf U).lift _ (hV U) (hVi U) ≫ colimit.ι d.functor U
    have hφ : ∀ U : X.affineOpens, φ U ≫ d.toBase = (g ⁻¹ᵁ U.1).ι ≫ g := fun U =>
      (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (ι_blowupGlueData_toBase Y f hf U)).trans
        ((hf U).lift_fac _ _ _))
    have hglue : ∀ U V : 𝒱.I₀, pullback.fst (𝒱.f U) (𝒱.f V) ≫ φ U =
        pullback.snd (𝒱.f U) (𝒱.f V) ≫ φ V := fun U V => by
      have : IsLocallyNoetherian (pullback (𝒱.f U) (𝒱.f V)) :=
        isLocallyNoetherian_of_isOpenImmersion (pullback.fst (𝒱.f U) (𝒱.f V) ≫ 𝒱.f U)
      have e₁ : (pullback.fst (𝒱.f U) (𝒱.f V) ≫ φ U) ≫ d.toBase =
          (pullback.fst (𝒱.f U) (𝒱.f V) ≫ 𝒱.f U) ≫ g :=
        (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (hφ U)).trans (Category.assoc _ _ _).symm)
      have e₂ : (pullback.snd (𝒱.f U) (𝒱.f V) ≫ φ V) ≫ d.toBase =
          (pullback.snd (𝒱.f U) (𝒱.f V) ≫ 𝒱.f V) ≫ g :=
        (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (hφ V)).trans (Category.assoc _ _ _).symm)
      refine blowupGlue_hom_ext Y f hf ?_ ?_
      · exact (congrArg (IsInvertibleInverseImage · D) e₁).mpr (hg.comp_of_isOpenImmersion _)
      · exact e₁.trans ((congrArg (· ≫ g) pullback.condition).trans e₂.symm)
    have hfac : 𝒱.glueMorphisms φ hglue ≫ d.toBase = g := by
      refine Scheme.Cover.hom_ext 𝒱 _ _ fun U => ?_
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ d.toBase) (𝒱.ι_glueMorphisms φ hglue U)).trans (hφ U))
    refine ⟨𝒱.glueMorphisms φ hglue, hfac, fun h hh => ?_⟩
    beta_reduce at hh
    refine blowupGlue_hom_ext Y f hf ?_ (hh.trans hfac.symm)
    rw [hh]
    exact hg

/-- **Volume 4, Theorem 1.1.2 of the handbook, for a locally Noetherian scheme.** The blowups over
the affine open sets of a locally Noetherian scheme `X` glue to the blowup of `X` along `D`. -/
theorem isBlowup_blowupGlueData_toBase [IsLocallyNoetherian X] :
    IsBlowup (blowupGlueData Y f hf).toBase D :=
  isBlowupOver_top_iff.1 (isBlowupOver_blowupGlueData_toBase Y f hf)

end Glue

/-! ### The blowup of a locally Noetherian scheme -/

section Blowup

variable [IsLocallyNoetherian X] (D : X.IdealSheafData)

/-- **The blowup of a locally Noetherian scheme `X` along an ideal sheaf `D`.** It is glued from
the blowups of `Spec Γ(X, U)` along the ideals `D(U)`, for the affine open sets `U` of `X`. -/
noncomputable def schemeBlowup : Scheme.{u} :=
  (blowupGlueData (fun U : X.affineOpens => Algebra.blowupScheme (D.ideal ⟨U.1, U.2⟩))
    (fun U => Algebra.blowupSchemeToSpec (D.ideal ⟨U.1, U.2⟩) ≫ IsAffineOpen.fromSpec U.2)
    (fun U => isBlowupOver_blowupScheme D U.2)).glued

/-- The morphism from the blowup of `X` along `D` to `X`. -/
noncomputable def schemeBlowupTo : schemeBlowup D ⟶ X :=
  (blowupGlueData (fun U : X.affineOpens => Algebra.blowupScheme (D.ideal ⟨U.1, U.2⟩))
    (fun U => Algebra.blowupSchemeToSpec (D.ideal ⟨U.1, U.2⟩) ≫ IsAffineOpen.fromSpec U.2)
    (fun U => isBlowupOver_blowupScheme D U.2)).toBase

/-- **Volume 4, Theorem 1.1.2 of the handbook, the existence of the blowup.** Let `X` be a locally
Noetherian scheme and let `D` be an ideal sheaf on `X`. Then `schemeBlowupTo D` is the blowup of
`X` along `D`: the scheme `schemeBlowup D` is locally Noetherian, the inverse image of `D` on it is
invertible, and each morphism `g : T ⟶ X` from a locally Noetherian scheme with an invertible
inverse image of `D` factors through it in exactly one way. -/
theorem isBlowup_schemeBlowupTo : IsBlowup (schemeBlowupTo D) D :=
  isBlowup_blowupGlueData_toBase _ _ _

/-- **The blowup of a locally Noetherian scheme exists.** For each locally Noetherian scheme `X` and
each ideal sheaf `D` on `X` there is a morphism `f : Y ⟶ X` with `IsBlowup f D`. -/
theorem exists_isBlowup : ∃ (Y : Scheme.{u}) (f : Y ⟶ X), IsBlowup f D :=
  ⟨_, _, isBlowup_schemeBlowupTo D⟩

end Blowup

end Singularity
