/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Scheme.UniversalBlowup

/-!
# The blowup is local on an open cover of the base

Handbook: Volume 10, Section 6.1 (Blowups). Milestone M7, issue #1436.

`Singularity.isUniversalBlowup_of_forall_affineOpens` shows that a morphism `f : Y ⟶ X` that is the
blowup over each affine open set of `X` is the blowup of `X`. This file proves the same from any
open cover `(U_i)` of `X`: if the restriction of `f` to `f⁻¹(U_i)` is the blowup over `U_i` for
each `i`, then `f` is the blowup of `X` along `D`. The inverse image of `D` under `f` is then
invertible at each point, since it is invertible on each `f⁻¹(U_i)`, and the lifts over the open
sets `U_i` glue on the test scheme.

## Main results

* `Singularity.isUniversalBlowup_of_isUniversalBlowupOver_cover`: a morphism that is the blowup
  over each member of an open cover of `X` is the blowup of `X`.
* `Singularity.hom_ext_of_isUniversalBlowupOver_cover`: the uniqueness of the universal property,
  from the same hypothesis.
-/

universe u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace

namespace Singularity

variable {X Y : Scheme.{u}} {f : Y ⟶ X} {D : X.IdealSheafData} {ι : Type*} (U : ι → X.Opens)

/-- **The uniqueness of the universal property, from an open cover.** Let `(U_i)` be an open cover
of `X` such that the restriction of `f` to `f⁻¹(U_i)` is the blowup over `U_i` for each `i`. Let
`h₁ h₂ : T ⟶ Y` be two morphisms with `h₁ ≫ f = h₂ ≫ f`, along which the inverse image of `D` is
invertible. Then `h₁ = h₂`. -/
theorem hom_ext_of_isUniversalBlowupOver_cover (hU : ∀ x : X, ∃ i, x ∈ U i)
    (hloc : ∀ i, IsUniversalBlowupOver ((f ⁻¹ᵁ U i).ι ≫ f) D (U i))
    {T : Scheme.{u}} {h₁ h₂ : T ⟶ Y} (hg : IsInvertibleInverseImage (h₁ ≫ f) D)
    (e : h₁ ≫ f = h₂ ≫ f) : h₁ = h₂ := by
  refine Scheme.hom_ext_of_forall _ _ fun t => ?_
  obtain ⟨i, hi⟩ := hU ((h₁ ≫ f) t)
  set g := h₁ ≫ f
  refine ⟨g ⁻¹ᵁ U i, hi, ?_⟩
  have hW : (g ∣_ U i) ≫ (U i).ι = (g ⁻¹ᵁ U i).ι ≫ g := morphismRestrict_ι _ _
  refine hom_ext_of_isUniversalBlowupOver_restrict (hloc i) (g ∣_ U i) ?_ ?_ ?_
  · rw [Category.assoc, hW]
  · rw [Category.assoc, hW, ← e]
  · rw [hW]
    exact hg.comp_of_isOpenImmersion _

/-- **The blowup is local on an open cover of the base.** Let `(U_i)` be an open cover of `X` such
that the restriction of `f : Y ⟶ X` to `f⁻¹(U_i)` is the blowup over `U_i` along `D` for each `i`.
Then `f` is the blowup of `X` along `D`. -/
theorem isUniversalBlowup_of_isUniversalBlowupOver_cover (hU : ∀ x : X, ∃ i, x ∈ U i)
    (hloc : ∀ i, IsUniversalBlowupOver ((f ⁻¹ᵁ U i).ι ≫ f) D (U i)) :
    IsUniversalBlowup f D := by
  have hinv : IsInvertibleInverseImage f D := fun y => by
    obtain ⟨i, hi⟩ := hU (f y)
    obtain ⟨y', rfl⟩ : y ∈ Set.range (f ⁻¹ᵁ U i).ι := by
      rw [Scheme.Opens.range_ι]
      exact hi
    exact (isInvertibleInverseImageAt_comp_iff _ f D y').1 ((hloc i).invertible y')
  refine ⟨hinv, fun T g hg => ?_⟩
  let 𝒱 := T.openCoverOfIsOpenCover (fun i => g ⁻¹ᵁ U i) (by
    rw [TopologicalSpace.IsOpenCover, eq_top_iff]
    rintro t -
    obtain ⟨i, hi⟩ := hU (g t)
    exact TopologicalSpace.Opens.mem_iSup.2 ⟨i, hi⟩)
  have hV : ∀ i, Set.range ((g ⁻¹ᵁ U i).ι ≫ g) ⊆ (U i : Set X) := fun i => by
    rw [← morphismRestrict_ι]
    exact (range_comp_subset_range _ _).trans (Scheme.Opens.range_ι _).subset
  have hVi : ∀ i, IsInvertibleInverseImage ((g ⁻¹ᵁ U i).ι ≫ g) D :=
    fun i => hg.comp_of_isOpenImmersion _
  let φ : ∀ i, (g ⁻¹ᵁ U i).toScheme ⟶ Y := fun i =>
    (hloc i).lift _ (hV i) (hVi i) ≫ (f ⁻¹ᵁ U i).ι
  have hφ : ∀ i, φ i ≫ f = (g ⁻¹ᵁ U i).ι ≫ g := fun i =>
    (Category.assoc _ _ _).trans ((hloc i).lift_fac _ _ _)
  have hglue : ∀ i j : 𝒱.I₀, pullback.fst (𝒱.f i) (𝒱.f j) ≫ φ i =
      pullback.snd (𝒱.f i) (𝒱.f j) ≫ φ j := fun i j => by
    have e₁ : (pullback.fst (𝒱.f i) (𝒱.f j) ≫ φ i) ≫ f =
        (pullback.fst (𝒱.f i) (𝒱.f j) ≫ 𝒱.f i) ≫ g :=
      (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (hφ i)).trans (Category.assoc _ _ _).symm)
    have e₂ : (pullback.snd (𝒱.f i) (𝒱.f j) ≫ φ j) ≫ f =
        (pullback.snd (𝒱.f i) (𝒱.f j) ≫ 𝒱.f j) ≫ g :=
      (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (hφ j)).trans (Category.assoc _ _ _).symm)
    refine hom_ext_of_isUniversalBlowupOver_cover U hU hloc ?_ ?_
    · exact (congrArg (IsInvertibleInverseImage · D) e₁).mpr (hg.comp_of_isOpenImmersion _)
    · exact e₁.trans ((congrArg (· ≫ g) pullback.condition).trans e₂.symm)
  have hfac : 𝒱.glueMorphisms φ hglue ≫ f = g := by
    refine Scheme.Cover.hom_ext 𝒱 _ _ fun i => ?_
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ f) (𝒱.ι_glueMorphisms φ hglue i)).trans (hφ i))
  refine ⟨𝒱.glueMorphisms φ hglue, hfac, fun h hh => ?_⟩
  beta_reduce at hh
  refine hom_ext_of_isUniversalBlowupOver_cover U hU hloc ?_ (hh.trans hfac.symm)
  rw [hh]
  exact hg

end Singularity
