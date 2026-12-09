/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.AlgebraicGeometry.RelativeGluing
import Singularity.Scheme.BlowupFlatBaseChange
import Singularity.Scheme.UniversalBlowup

/-!
# The blowup of an arbitrary scheme exists

Handbook: Volume 10, Section 6.1 (Blowups), Definition 6.1.1 and Theorem 6.1.3 (node SG0V100602).
Milestone M1, issue #1431.

Let `X` be any scheme and let `D` be a quasi-coherent ideal sheaf of finite type on `X`
(`Singularity.IsFiniteTypeIdeal`). This file proves that the blowup of `X` along `D` exists, with the
universal property tested on all schemes: there is a morphism `f : Y ⟶ X` with
`Singularity.IsUniversalBlowup f D` (`Singularity.exists_isUniversalBlowup_of_isFiniteTypeIdeal`).
There is no Noetherian hypothesis.

The proof is the gluing of `Singularity.Surface.Blowup.UniversalGlue`, with the universal property
for all schemes in place of the Noetherian one.

1. For each affine open set `U` of `X`, the blowup of `Spec Γ(X, U)` along the finitely generated
   ideal `D(U)` is a blowup over `U` (`Singularity.isUniversalBlowupOver_blowupScheme`).
2. For `U ⊆ V`, the universal property of `Y_V` gives a morphism `Y_U ⟶ Y_V` over `X`. These
   morphisms make a functor on the affine open sets, by the uniqueness.
3. The square with `Y_U ⟶ Y_V` and the open immersion `U ⟶ V` is a pullback square
   (`Singularity.universalBlowupGlue_isPullback`): the universal property of `Y_U` gives the inverse
   of the map from `Y_U` to the pullback.
4. So the schemes `Y_U` glue to a scheme `Y` over `X`
   (`AlgebraicGeometry.Scheme.Cover.RelativeGluingData`), whose preimage of `U` is `Y_U`.
5. The inverse image of `D` on `Y` is invertible, since it is on each `Y_U`. For the universal
   property, the lifts over the affine open sets glue on the test scheme, because they agree on the
   overlaps by the uniqueness.

## Main definitions

* `Singularity.universalBlowupGlueData`: the relative gluing datum of the blowups over the affine
  open sets.
* `Singularity.schemeUniversalBlowup D`: the blowup of `X` along `D`, and
  `Singularity.schemeUniversalBlowupTo D` its morphism to `X`.

## Main results

* `Singularity.isUniversalBlowup_universalBlowupGlueData_toBase`: the glued scheme is the blowup.
* `Singularity.isUniversalBlowup_schemeUniversalBlowupTo` and
  `Singularity.exists_isUniversalBlowup_of_isFiniteTypeIdeal`: Theorem 6.1.3, the blowup of any
  scheme along a quasi-coherent ideal sheaf of finite type exists.
* `Singularity.IsUniversalBlowup.pullback_snd`: Theorem 6.1.3(3), the blowup commutes with flat base
  change, for any scheme.
-/

universe u

open AlgebraicGeometry CategoryTheory Limits

namespace Singularity

variable {X : Scheme.{u}} {D : X.IdealSheafData}

/-! ### Gluing blowups over the affine open sets -/

section Glue

variable (Y : X.affineOpens → Scheme.{u}) (f : ∀ U, Y U ⟶ X)
  (hf : ∀ U, IsUniversalBlowupOver (f U) D U.1)

/-- The morphism from the blowup `Y_U` over the affine open set `U` to the open subscheme `U`. -/
noncomputable def universalBlowupGlueProj (U : X.affineOpens) : Y U ⟶ U.1.toScheme :=
  IsOpenImmersion.lift U.1.ι (f U) (by rw [Scheme.Opens.range_ι]; exact (hf U).range_subset)

@[reassoc (attr := simp)]
theorem universalBlowupGlueProj_ι (U : X.affineOpens) :
    universalBlowupGlueProj Y f hf U ≫ U.1.ι = f U :=
  IsOpenImmersion.lift_fac _ _ _

/-- The morphism `Y_U ⟶ Y_V` over `X` for affine open sets `U ⊆ V`, by the universal property of
`Y_V`. -/
noncomputable def universalBlowupGlueTrans {U V : X.affineOpens} (h : U ≤ V) : Y U ⟶ Y V :=
  (hf V).lift (f U) ((hf U).range_subset.trans h) (hf U).invertible

@[reassoc (attr := simp)]
theorem universalBlowupGlueTrans_fac {U V : X.affineOpens} (h : U ≤ V) :
    universalBlowupGlueTrans Y f hf h ≫ f V = f U :=
  (hf V).lift_fac _ _ _

theorem universalBlowupGlueTrans_refl (U : X.affineOpens) :
    universalBlowupGlueTrans Y f hf (le_refl U) = 𝟙 (Y U) := by
  refine (hf U).hom_ext ?_ ?_
  · rw [universalBlowupGlueTrans_fac]
    exact (hf U).invertible
  · rw [universalBlowupGlueTrans_fac, Category.id_comp]

theorem universalBlowupGlueTrans_trans {U V W : X.affineOpens} (h₁ : U ≤ V) (h₂ : V ≤ W) :
    universalBlowupGlueTrans Y f hf (h₁.trans h₂) =
      universalBlowupGlueTrans Y f hf h₁ ≫ universalBlowupGlueTrans Y f hf h₂ := by
  refine (hf W).hom_ext ?_ ?_
  · rw [universalBlowupGlueTrans_fac]
    exact (hf U).invertible
  · rw [universalBlowupGlueTrans_fac, Category.assoc, universalBlowupGlueTrans_fac,
      universalBlowupGlueTrans_fac]

/-- The blowups over the affine open sets as a functor on the affine open sets. -/
noncomputable def universalBlowupGlueFunctor : X.directedAffineCover.I₀ ⥤ Scheme.{u} where
  obj U := Y U
  map i := universalBlowupGlueTrans Y f hf (leOfHom i)
  map_id U := universalBlowupGlueTrans_refl Y f hf U
  map_comp i j := universalBlowupGlueTrans_trans Y f hf (leOfHom i) (leOfHom j)

theorem universalBlowupGlueTrans_proj {U V : X.affineOpens} (h : U ≤ V) :
    universalBlowupGlueTrans Y f hf h ≫ universalBlowupGlueProj Y f hf V =
      universalBlowupGlueProj Y f hf U ≫ X.homOfLE h := by
  rw [← cancel_mono V.1.ι, Category.assoc, Category.assoc, universalBlowupGlueProj_ι,
    Scheme.homOfLE_ι, universalBlowupGlueProj_ι, universalBlowupGlueTrans_fac]

/-- **The restriction of `Y_V` to `U ⊆ V` is `Y_U`.** The square with `Y_U ⟶ Y_V`, the two maps
`Y_U ⟶ U` and `Y_V ⟶ V`, and the open immersion `U ⟶ V` is a pullback square. The universal
property of `Y_U` gives a morphism from the pullback `P` of `Y_V` to `U` back to `Y_U`, and the
uniqueness shows that it is inverse to the map `Y_U ⟶ P`. -/
theorem universalBlowupGlue_isPullback {U V : X.affineOpens} (h : U ≤ V) :
    IsPullback (universalBlowupGlueTrans Y f hf h) (universalBlowupGlueProj Y f hf U)
      (universalBlowupGlueProj Y f hf V) (X.homOfLE h) := by
  have sq := universalBlowupGlueTrans_proj Y f hf h
  have hP : pullback.fst (universalBlowupGlueProj Y f hf V) (X.homOfLE h) ≫ f V =
      pullback.snd (universalBlowupGlueProj Y f hf V) (X.homOfLE h) ≫ U.1.ι := by
    rw [← universalBlowupGlueProj_ι Y f hf V, pullback.condition_assoc, Scheme.homOfLE_ι]
  have hPr : Set.range (pullback.fst (universalBlowupGlueProj Y f hf V) (X.homOfLE h) ≫ f V) ⊆
      (U.1 : Set X) := by
    rw [hP]
    exact (range_comp_subset_range _ _).trans (Scheme.Opens.range_ι _).subset
  have hPi : IsInvertibleInverseImage
      (pullback.fst (universalBlowupGlueProj Y f hf V) (X.homOfLE h) ≫ f V) D :=
    (hf V).invertible.comp_of_isOpenImmersion _
  have hk := (hf U).lift_fac _ hPr hPi
  have h1 : (hf U).lift _ hPr hPi ≫ universalBlowupGlueTrans Y f hf h =
      pullback.fst (universalBlowupGlueProj Y f hf V) (X.homOfLE h) := by
    refine (hf V).hom_ext ?_ ?_
    · rw [Category.assoc, universalBlowupGlueTrans_fac, hk]
      exact hPi
    · rw [Category.assoc, universalBlowupGlueTrans_fac, hk]
  refine IsPullback.of_iso_pullback ⟨sq⟩
    ⟨pullback.lift (universalBlowupGlueTrans Y f hf h) (universalBlowupGlueProj Y f hf U) sq,
      (hf U).lift _ hPr hPi, ?_, ?_⟩ (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
  · refine (hf U).hom_ext ?_ ?_
    · rw [Category.assoc, hk, pullback.lift_fst_assoc, universalBlowupGlueTrans_fac]
      exact (hf U).invertible
    · rw [Category.assoc, hk, pullback.lift_fst_assoc, universalBlowupGlueTrans_fac,
        Category.id_comp]
  · refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, pullback.lift_fst, h1, Category.id_comp]
    · rw [Category.assoc, pullback.lift_snd, Category.id_comp, ← cancel_mono U.1.ι,
        Category.assoc, universalBlowupGlueProj_ι, hk, hP]

/-- **The relative gluing datum of the blowups over the affine open sets.** The blowups `Y_U` over
the affine open sets `U` of `X`, with their maps to `U`. The squares of
`universalBlowupGlue_isPullback` are pullback squares, so the datum glues. -/
noncomputable def universalBlowupGlueData : X.directedAffineCover.RelativeGluingData where
  functor := universalBlowupGlueFunctor Y f hf
  natTrans :=
    { app := universalBlowupGlueProj Y f hf
      naturality := fun _ _ i => universalBlowupGlueTrans_proj Y f hf (leOfHom i) }
  equifibered := fun _ _ i => universalBlowupGlue_isPullback Y f hf (leOfHom i)

theorem ι_universalBlowupGlueData_toBase (U : X.affineOpens) :
    colimit.ι (universalBlowupGlueData Y f hf).functor U ≫
      (universalBlowupGlueData Y f hf).toBase = f U :=
  ((universalBlowupGlueData Y f hf).ι_toBase U).trans (universalBlowupGlueProj_ι Y f hf U)

/-- The preimage of the affine open set `U` in the glued scheme is `Y_U`: the restriction of the
glued morphism over `U` is the blowup over `U`. -/
theorem isUniversalBlowupOver_universalBlowupGlueData_restrict (U : X.affineOpens) :
    IsUniversalBlowupOver
      (((universalBlowupGlueData Y f hf).toBase ⁻¹ᵁ U.1).ι ≫ (universalBlowupGlueData Y f hf).toBase)
      D U.1 := by
  have H := (universalBlowupGlueData Y f hf).isPullback_natTrans_ι_toBase U
  have H' := isPullback_morphismRestrict (universalBlowupGlueData Y f hf).toBase U.1
  have he : (H.isoIsPullback _ _ H').hom ≫
      ((universalBlowupGlueData Y f hf).toBase ⁻¹ᵁ U.1).ι ≫
        (universalBlowupGlueData Y f hf).toBase = f U :=
    (H.isoIsPullback_hom_snd_assoc _ _ H' _).trans (ι_universalBlowupGlueData_toBase Y f hf U)
  exact (hf U).of_iso (H.isoIsPullback _ _ H').symm
    ((Iso.inv_comp_eq _).2 he.symm)

/-- **Volume 10, Theorem 6.1.3 of the handbook, the gluing.** The blowups over the affine open sets
of any scheme `X` glue to the blowup of `X` along `D`, with the universal property for all
schemes. -/
theorem isUniversalBlowup_universalBlowupGlueData_toBase :
    IsUniversalBlowup (universalBlowupGlueData Y f hf).toBase D := by
  set d := universalBlowupGlueData Y f hf
  refine isUniversalBlowup_of_forall_affineOpens ?_
    (isUniversalBlowupOver_universalBlowupGlueData_restrict Y f hf)
  intro y
  obtain ⟨U, b, rfl⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective d.functor y
  have hb := (hf U).invertible b
  rw [← ι_universalBlowupGlueData_toBase Y f hf U] at hb
  exact (isInvertibleInverseImageAt_comp_iff _ _ D b).1 hb

end Glue

/-! ### The blowup of an arbitrary scheme -/

section Blowup

variable (D : X.IdealSheafData) (hD : IsFiniteTypeIdeal D)

/-- **The blowup of a scheme `X` along an ideal sheaf `D` of finite type.** It is glued from the
blowups of `Spec Γ(X, U)` along the finitely generated ideals `D(U)`, for the affine open sets `U`
of `X`. -/
noncomputable def schemeUniversalBlowup : Scheme.{u} :=
  (universalBlowupGlueData (fun U : X.affineOpens => Algebra.blowupScheme (D.ideal ⟨U.1, U.2⟩))
    (fun U => Algebra.blowupSchemeToSpec (D.ideal ⟨U.1, U.2⟩) ≫ IsAffineOpen.fromSpec U.2)
    (fun U => isUniversalBlowupOver_blowupScheme D U.2 (hD U))).glued

/-- The morphism from the blowup of `X` along `D` to `X`. -/
noncomputable def schemeUniversalBlowupTo : schemeUniversalBlowup D hD ⟶ X :=
  (universalBlowupGlueData (fun U : X.affineOpens => Algebra.blowupScheme (D.ideal ⟨U.1, U.2⟩))
    (fun U => Algebra.blowupSchemeToSpec (D.ideal ⟨U.1, U.2⟩) ≫ IsAffineOpen.fromSpec U.2)
    (fun U => isUniversalBlowupOver_blowupScheme D U.2 (hD U))).toBase

/-- **Volume 10, Theorem 6.1.3 of the handbook, the existence of the blowup.** Let `X` be any
scheme and let `D` be an ideal sheaf of finite type on `X`. Then `schemeUniversalBlowupTo D hD` is
the blowup of `X` along `D`: the inverse image of `D` on it is invertible, and each morphism
`g : T ⟶ X` from any scheme with an invertible inverse image of `D` factors through it in exactly
one way. -/
theorem isUniversalBlowup_schemeUniversalBlowupTo :
    IsUniversalBlowup (schemeUniversalBlowupTo D hD) D :=
  isUniversalBlowup_universalBlowupGlueData_toBase _ _ _

include hD in
/-- **Volume 10, Definition 6.1.1 and Theorem 6.1.3 of the handbook: the blowup exists.** For each
scheme `X` and each quasi-coherent ideal sheaf `D` of finite type on `X` there is a morphism
`f : Y ⟶ X` with `IsUniversalBlowup f D`. No Noetherian hypothesis is needed. -/
theorem exists_isUniversalBlowup_of_isFiniteTypeIdeal :
    ∃ (Y : Scheme.{u}) (f : Y ⟶ X), IsUniversalBlowup f D :=
  ⟨_, _, isUniversalBlowup_schemeUniversalBlowupTo D hD⟩

end Blowup

/-! ### Flat base change -/

/-- **Volume 10, Theorem 6.1.3(3) of the handbook, for any scheme.** Let `b : B ⟶ X` be the blowup
of `X` along `D` and let `u : X' ⟶ X` be flat. Then the projection `B ×_X X' ⟶ X'` is the blowup of
`X'` along the inverse image `D 𝒪_{X'}`. No Noetherian hypothesis is needed: the inverse image of
`D` stays invertible under the flat projection `B ×_X X' ⟶ B`
(`Singularity.IsInvertibleInverseImage.comp_of_flat`). -/
theorem IsUniversalBlowup.pullback_snd {B X' : Scheme.{u}} {b : B ⟶ X} {D : X.IdealSheafData}
    (hb : IsUniversalBlowup b D) (u : X' ⟶ X) [Flat u] :
    IsUniversalBlowup (pullback.snd b u) (D.comap u) where
  invertible := by
    rw [isInvertibleInverseImage_comap_iff, ← pullback.condition]
    exact hb.invertible.comp_of_flat (pullback.fst b u)
  universal T g hg := by
    obtain ⟨h, hh, hu⟩ := hb.universal T (g ≫ u) (isInvertibleInverseImage_comap_iff.1 hg)
    beta_reduce at hh hu
    refine ⟨pullback.lift h g hh, pullback.lift_snd _ _ _, fun k hk => ?_⟩
    beta_reduce at hk
    refine pullback.hom_ext ?_ (by rw [hk, pullback.lift_snd])
    rw [pullback.lift_fst]
    refine hu _ ?_
    rw [Category.assoc, pullback.condition, ← Category.assoc, hk]

end Singularity
