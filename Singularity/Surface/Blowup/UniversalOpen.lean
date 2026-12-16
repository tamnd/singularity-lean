/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Surface.Blowup.UniversalLocal

/-!
# The blowup over an open set and the blowup of an affine open set

Handbook: Volume 4, Section 1.1 (Blowups). Target T8, issue #686, step A5 of the blowup plan, part 1.

Let `X` be a scheme, let `D` be an ideal sheaf on `X` and let `U` be an open set of `X`. This file
defines `Singularity.IsBlowupOver f D U`: the morphism `f : Y ⟶ X` has its image in `U`, and it is
the blowup of the open subscheme `U` along `D`, with the universal property of
`Singularity.IsBlowup` for the morphisms `g : T ⟶ X` with image in `U`. For `U = X` this is
`Singularity.IsBlowup`.

The condition `IsBlowupOver` does not use an ideal sheaf on `U`. It uses the stalks of `D` at the
points of `U`, as `Singularity.IsInvertibleInverseImage` does. So the restriction to an open set
needs no restriction of ideal sheaves.

1. Restriction. If `f` is the blowup of `X` along `D`, then the restriction of `f` to the preimage
   of `U` is the blowup over `U` (`Singularity.IsBlowup.restrict`).
2. Uniqueness. Two blowups over `U` are isomorphic over `X`
   (`Singularity.IsBlowupOver.exists_iso`).
3. Affine open sets. Let `X` be locally Noetherian and let `U` be an affine open set of `X`. Then the
   blowup of `Spec Γ(X, U)` along the ideal `D(U)` of the sections of `D` on `U` is the blowup over
   `U` (`Singularity.isBlowupOver_blowupScheme`). The stalk of `D` at a point of `U` is the stalk of
   the ideal sheaf of `D(U)` on `Spec Γ(X, U)`, so the condition of
   `Singularity.IsInvertibleInverseImage` is the same on `X` and on `Spec Γ(X, U)`.

## Main definitions

* `Singularity.IsBlowupOver f D U`: `f` is the blowup of the open set `U` of `X` along `D`.
* `Singularity.IsBlowupOver.lift`: the morphism `T ⟶ Y` of the universal property.

## Main results

* `Singularity.isBlowupOver_top_iff`: for a locally Noetherian `X`, the blowup over `X` is
  `Singularity.IsBlowup`.
* `Singularity.IsBlowupOver.isProper_of_top`: a blowup of a locally Noetherian scheme is proper.
* `Singularity.IsBlowupOver.hom_ext`, `Singularity.IsBlowup.hom_ext`: the uniqueness.
* `Singularity.IsBlowupOver.restrict`, `Singularity.IsBlowup.restrict`: the restriction to a
  smaller open set.
* `Singularity.IsBlowupOver.exists_iso`, `Singularity.IsBlowup.exists_iso`: two blowups are
  isomorphic over `X`.
* `Singularity.map_stalkIdeal_fromSpec`: the stalk of `D` at a point of an affine open set `U` is
  the stalk of the ideal sheaf of `D(U)` on `Spec Γ(X, U)`.
* `Singularity.isInvertibleInverseImage_comp_fromSpec_iff`: the condition of
  `Singularity.IsInvertibleInverseImage` is the same on `X` and on `Spec Γ(X, U)`.
* `Singularity.isBlowupOver_blowupScheme`: the blowup of `Spec Γ(X, U)` along `D(U)` is the blowup
  over the affine open set `U`.

## What is not proved

This file does not glue the blowups over the affine open sets to the blowup of `X`. The gluing is in
`Singularity.Surface.Blowup.UniversalGlue`, part 2 of step A5.

## References

* [Sta] The Stacks project authors, *The Stacks project*, Tags 0806 and 01LH.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

universe u

open AlgebraicGeometry CategoryTheory Limits

namespace Singularity

/-- The image of a composite `g ≫ f` is in the image of `f`. -/
theorem range_comp_subset_range {T Y X : Scheme.{u}} (g : T ⟶ Y) (f : Y ⟶ X) :
    Set.range (g ≫ f) ⊆ Set.range f := by
  rintro _ ⟨t, rfl⟩
  exact ⟨g t, rfl⟩

/-! ### The blowup over an open set -/

section Over

variable {X Y : Scheme.{u}}

/-- The morphism `f : Y ⟶ X` is the blowup of the open set `U` of `X` along the ideal sheaf `D`.
The scheme `Y` is locally Noetherian, the image of `f` is in `U`, the inverse image of `D` on `Y`
is invertible, and each morphism `g : T ⟶ X` from a locally Noetherian scheme with image in `U` and
with an invertible inverse image of `D` is `h ≫ f` for exactly one `h : T ⟶ Y`. For `U = X` and a
locally Noetherian `X` this is `Singularity.IsBlowup` (`Singularity.isBlowupOver_top_iff`). -/
structure IsBlowupOver (f : Y ⟶ X) (D : X.IdealSheafData) (U : X.Opens) : Prop where
  locallyNoetherian : IsLocallyNoetherian Y
  range_subset : Set.range f ⊆ (U : Set X)
  invertible : IsInvertibleInverseImage f D
  universal : ∀ (T : Scheme.{u}) [IsLocallyNoetherian T] (g : T ⟶ X),
    Set.range g ⊆ (U : Set X) → IsInvertibleInverseImage g D → ∃! h : T ⟶ Y, h ≫ f = g

variable {f : Y ⟶ X} {D : X.IdealSheafData} {U : X.Opens}

/-- The blowup of `X` is the blowup over the open set `X`. -/
theorem IsBlowup.isBlowupOver_top (hf : IsBlowup f D) : IsBlowupOver f D ⊤ :=
  ⟨hf.locallyNoetherian, by simp, hf.invertible, fun T _ g _ hg => hf.universal T g hg⟩

/-- A proper blowup over the open set `X` is the blowup of `X`. Properness is automatic when `X` is
locally Noetherian (`Singularity.IsBlowupOver.isProper_of_top`). -/
theorem IsBlowupOver.isBlowup_of_top (hf : IsBlowupOver f D ⊤) (hp : IsProper f) :
    IsBlowup f D :=
  ⟨hf.locallyNoetherian, hf.invertible, fun T _ g hg => hf.universal T g (by simp) hg, hp⟩

/-- The morphism of the universal property of the blowup `f` over `U`: for `g : T ⟶ X` with image
in `U` and with an invertible inverse image of `D`, the morphism `h : T ⟶ Y` with `h ≫ f = g`. -/
noncomputable def IsBlowupOver.lift (hf : IsBlowupOver f D U) {T : Scheme.{u}}
    [IsLocallyNoetherian T] (g : T ⟶ X) (hr : Set.range g ⊆ (U : Set X))
    (hg : IsInvertibleInverseImage g D) : T ⟶ Y :=
  (hf.universal T g hr hg).exists.choose

@[reassoc (attr := simp)]
theorem IsBlowupOver.lift_fac (hf : IsBlowupOver f D U) {T : Scheme.{u}}
    [IsLocallyNoetherian T] (g : T ⟶ X) (hr : Set.range g ⊆ (U : Set X))
    (hg : IsInvertibleInverseImage g D) : hf.lift g hr hg ≫ f = g :=
  (hf.universal T g hr hg).exists.choose_spec

/-- **The uniqueness of the universal property over `U`.** Let `T` be a locally Noetherian scheme
and let `h₁ h₂ : T ⟶ Y` be two morphisms with `h₁ ≫ f = h₂ ≫ f`. If the inverse image of `D` under
`h₁ ≫ f` is invertible, then `h₁ = h₂`. -/
theorem IsBlowupOver.hom_ext (hf : IsBlowupOver f D U) {T : Scheme.{u}} [IsLocallyNoetherian T]
    {h₁ h₂ : T ⟶ Y} (hg : IsInvertibleInverseImage (h₁ ≫ f) D) (e : h₁ ≫ f = h₂ ≫ f) :
    h₁ = h₂ :=
  (hf.universal T (h₁ ≫ f) ((range_comp_subset_range _ _).trans hf.range_subset) hg).unique rfl
    e.symm

/-- **The uniqueness of the universal property of the blowup.** Let `T` be a locally Noetherian
scheme and let `h₁ h₂ : T ⟶ Y` be two morphisms with `h₁ ≫ f = h₂ ≫ f`. If the inverse image of
`D` under `h₁ ≫ f` is invertible, then `h₁ = h₂`. -/
theorem IsBlowup.hom_ext (hf : IsBlowup f D) {T : Scheme.{u}} [IsLocallyNoetherian T]
    {h₁ h₂ : T ⟶ Y} (hg : IsInvertibleInverseImage (h₁ ≫ f) D) (e : h₁ ≫ f = h₂ ≫ f) :
    h₁ = h₂ :=
  (hf.isBlowupOver_top).hom_ext hg e

/-- **The restriction of a blowup to an open set.** Let `f` be the blowup over `U` and let `V ⊆ U`
be open. Then the restriction of `f` to the open subscheme `f⁻¹(V)` of `Y` is the blowup over `V`.
A morphism `g : T ⟶ X` with image in `V` factors through `f`, and its lift has image in `f⁻¹(V)`. -/
theorem IsBlowupOver.restrict (hf : IsBlowupOver f D U) {V : X.Opens} (hVU : V ≤ U) :
    IsBlowupOver ((f ⁻¹ᵁ V).ι ≫ f) D V where
  locallyNoetherian := by
    have := hf.locallyNoetherian
    infer_instance
  range_subset := by
    rintro _ ⟨y, rfl⟩
    have hy : (f ⁻¹ᵁ V).ι y ∈ ((f ⁻¹ᵁ V : Y.Opens) : Set Y) := by
      rw [← Scheme.Opens.range_ι]
      exact ⟨y, rfl⟩
    exact hy
  invertible := hf.invertible.comp_of_isOpenImmersion _
  universal T _ g hr hg := by
    obtain ⟨h, hh, hu⟩ := hf.universal T g (hr.trans hVU) hg
    beta_reduce at hh hu
    have hrange : Set.range h ⊆ Set.range (f ⁻¹ᵁ V).ι := by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨t, rfl⟩
      have ht : g t ∈ (V : Set X) := hr ⟨t, rfl⟩
      rw [← hh] at ht
      exact ht
    refine ⟨IsOpenImmersion.lift _ h hrange, ?_, fun k hk => ?_⟩
    · beta_reduce
      rw [IsOpenImmersion.lift_fac_assoc, hh]
    · beta_reduce at hk ⊢
      rw [← cancel_mono (f ⁻¹ᵁ V).ι, IsOpenImmersion.lift_fac]
      exact hu _ (by rw [Category.assoc, hk])

/-- **Volume 4, Theorem 1.1.2, part 3 of the handbook, on an open set.** Let `f` be the blowup of
`X` along `D` and let `V` be an open set of `X`. Then the restriction of `f` to the open subscheme
`f⁻¹(V)` of `Y` is the blowup over `V`. -/
theorem IsBlowup.restrict (hf : IsBlowup f D) (V : X.Opens) :
    IsBlowupOver ((f ⁻¹ᵁ V).ι ≫ f) D V :=
  (hf.isBlowupOver_top).restrict le_top

/-- **Two blowups over `U` are isomorphic over `X`.** If `f : Y ⟶ X` and `f' : Y' ⟶ X` are blowups
over `U`, then there is an isomorphism `e : Y ≅ Y'` with `e.hom ≫ f' = f`. -/
theorem IsBlowupOver.exists_iso {Y' : Scheme.{u}} {f' : Y' ⟶ X} (hf : IsBlowupOver f D U)
    (hf' : IsBlowupOver f' D U) : ∃ e : Y ≅ Y', e.hom ≫ f' = f := by
  have := hf.locallyNoetherian
  have := hf'.locallyNoetherian
  obtain ⟨a, ha, -⟩ := hf'.universal Y f hf.range_subset hf.invertible
  obtain ⟨b, hb, -⟩ := hf.universal Y' f' hf'.range_subset hf'.invertible
  refine ⟨⟨a, b, ?_, ?_⟩, ha⟩
  · refine hf.hom_ext ?_ ?_
    · rw [Category.assoc, hb, ha]
      exact hf.invertible
    · rw [Category.assoc, hb, ha, Category.id_comp]
  · refine hf'.hom_ext ?_ ?_
    · rw [Category.assoc, ha, hb]
      exact hf'.invertible
    · rw [Category.assoc, ha, hb, Category.id_comp]

/-- **Two blowups are isomorphic over `X`.** If `f : Y ⟶ X` and `f' : Y' ⟶ X` are blowups of `X`
along `D`, then there is an isomorphism `e : Y ≅ Y'` with `e.hom ≫ f' = f`. -/
theorem IsBlowup.exists_iso {Y' : Scheme.{u}} {f' : Y' ⟶ X} (hf : IsBlowup f D)
    (hf' : IsBlowup f' D) : ∃ e : Y ≅ Y', e.hom ≫ f' = f :=
  (hf.isBlowupOver_top).exists_iso (hf'.isBlowupOver_top)

end Over

/-! ### The blowup over an affine open set -/

section Affine

variable {X : Scheme.{u}}

/-- Let `U` be an affine open set of `X` and let `p` be a point of `Spec Γ(X, U)`. The image of the
stalk of `D` at the image of `p` in `X`, under the stalk map at `p`, is the stalk at `p` of the
ideal sheaf of the ideal `D(U)` of `Γ(X, U)`. Both are generated by the sections of `D` on `U`. -/
theorem map_stalkIdeal_fromSpec (D : X.IdealSheafData) {U : X.Opens} (hU : IsAffineOpen U)
    (p : Spec Γ(X, U)) :
    (stalkIdeal D (hU.fromSpec p)).map (hU.fromSpec.stalkMap p).hom =
      stalkIdeal (Algebra.specIdealSheaf (D.ideal ⟨U, hU⟩)) p := by
  have hp : hU.fromSpec p ∈ U := by
    have h : hU.fromSpec p ∈ Set.range hU.fromSpec := ⟨p, rfl⟩
    rw [hU.range_fromSpec] at h
    exact h
  have key : X.presheaf.germ U (hU.fromSpec p) hp ≫ hU.fromSpec.stalkMap p =
      (Scheme.ΓSpecIso Γ(X, U)).inv ≫ (Spec Γ(X, U)).presheaf.map (homOfLE le_top).op ≫
        (Spec Γ(X, U)).presheaf.germ ⊤ p trivial := by
    rw [Scheme.Hom.germ_stalkMap, IsAffineOpen.fromSpec_app_self, Category.assoc]
    congr 1
    exact ((Spec Γ(X, U)).presheaf.germ_res' _ p hp).trans
      ((Spec Γ(X, U)).presheaf.germ_res' (U := ⊤) _ p trivial).symm
  rw [stalkIdeal_eq_map_germ D ⟨U, hU⟩ hp, stalkIdeal_eq_map_germ _ ⟨⊤, isAffineOpen_top _⟩ trivial,
    Algebra.specIdealSheaf, Scheme.IdealSheafData.ofIdealTop_ideal, Ideal.map_map, Ideal.map_map,
    Ideal.map_map]
  congr 1
  ext x
  exact congrArg (fun h : Γ(X, U) ⟶ _ => h.hom x) key

/-- **The condition of `Singularity.IsInvertibleInverseImage` on an affine open set.** Let `U` be
an affine open set of `X` and let `g : T ⟶ Spec Γ(X, U)` be a morphism. The inverse image of `D`
under `g ≫ (Spec Γ(X, U) ⟶ X)` is invertible if and only if the inverse image of the ideal sheaf of
`D(U)` under `g` is invertible. -/
theorem isInvertibleInverseImage_comp_fromSpec_iff (D : X.IdealSheafData) {U : X.Opens}
    (hU : IsAffineOpen U) {T : Scheme.{u}} (g : T ⟶ Spec Γ(X, U)) :
    IsInvertibleInverseImage (g ≫ hU.fromSpec) D ↔
      IsInvertibleInverseImage g (Algebra.specIdealSheaf (D.ideal ⟨U, hU⟩)) := by
  refine forall_congr' fun t => ?_
  have e : (stalkIdeal D ((g ≫ hU.fromSpec) t)).map ((g ≫ hU.fromSpec).stalkMap t).hom =
      ((stalkIdeal D (hU.fromSpec (g t))).map (hU.fromSpec.stalkMap (g t)).hom).map
        (g.stalkMap t).hom := by
    rw [Ideal.map_map, Scheme.Hom.stalkMap_comp]
    rfl
  rw [e, map_stalkIdeal_fromSpec]

/-- **Volume 4, Theorem 1.1.2 of the handbook, over an affine open set.** Let `X` be a locally
Noetherian scheme, let `D` be an ideal sheaf on `X` and let `U` be an affine open set of `X`. Then
the blowup of `Spec Γ(X, U)` along the ideal `D(U)`, followed by `Spec Γ(X, U) ⟶ X`, is the blowup
of `U` along `D`. This is `Singularity.Algebra.isBlowup_blowupSchemeToSpec` for the Noetherian ring
`Γ(X, U)`, moved to `X` by `Singularity.isInvertibleInverseImage_comp_fromSpec_iff`. -/
theorem isBlowupOver_blowupScheme [IsLocallyNoetherian X] (D : X.IdealSheafData) {U : X.Opens}
    (hU : IsAffineOpen U) :
    IsBlowupOver (Algebra.blowupSchemeToSpec (D.ideal ⟨U, hU⟩) ≫ hU.fromSpec) D U := by
  have : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  have hB := Algebra.isBlowup_blowupSchemeToSpec (D.ideal ⟨U, hU⟩)
  refine ⟨hB.locallyNoetherian, ?_, (isInvertibleInverseImage_comp_fromSpec_iff D hU _).2
    hB.invertible, fun T _ g hr hg => ?_⟩
  · exact (range_comp_subset_range _ _).trans hU.range_fromSpec.subset
  · have hr' : Set.range g ⊆ Set.range hU.fromSpec := by
      rw [hU.range_fromSpec]
      exact hr
    have hg' : IsOpenImmersion.lift hU.fromSpec g hr' ≫ hU.fromSpec = g :=
      IsOpenImmersion.lift_fac _ _ _
    have hgi : IsInvertibleInverseImage (IsOpenImmersion.lift hU.fromSpec g hr')
        (Algebra.specIdealSheaf (D.ideal ⟨U, hU⟩)) := by
      rw [← isInvertibleInverseImage_comp_fromSpec_iff, hg']
      exact hg
    obtain ⟨h, hh, hu⟩ := hB.universal T _ hgi
    beta_reduce at hh hu
    refine ⟨h, ?_, fun k hk => hu k ?_⟩
    · beta_reduce
      rw [← Category.assoc, hh, hg']
    · beta_reduce at hk
      rw [← cancel_mono hU.fromSpec, Category.assoc, hk, hg']

/-- **A blowup is proper.** Let `X` be locally Noetherian and let `f : Y ⟶ X` be a blowup over the
open set `X` along `D`. Then `f` is proper. Over an affine open set `U` of `X`, the restriction of
`f` is a blowup over `U`, so by uniqueness it is isomorphic to the blowup
`Proj S ⟶ Spec Γ(X, U)` of the Rees algebra `S` of `D(U)`, which is proper because `Γ(X, U)` is
Noetherian. Properness is local on the target. -/
theorem IsBlowupOver.isProper_of_top [IsLocallyNoetherian X] {Y : Scheme.{u}} {f : Y ⟶ X}
    {D : X.IdealSheafData} (hf : IsBlowupOver f D ⊤) : IsProper f := by
  rw [IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := @IsProper) _ (iSup_affineOpens_eq_top X)]
  intro U
  have : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian U
  have hU : IsAffineOpen U.1 := U.2
  obtain ⟨e, he⟩ := (hf.restrict le_top).exists_iso (isBlowupOver_blowupScheme D hU)
  have h : f ∣_ U.1 = e.hom ≫ Algebra.blowupSchemeToSpec (D.ideal U) ≫ hU.isoSpec.inv := by
    rw [← cancel_mono U.1.ι, morphismRestrict_ι, Category.assoc, Category.assoc,
      IsAffineOpen.isoSpec_inv_ι]
    exact he.symm
  rw [h]
  infer_instance

/-- For a locally Noetherian scheme `X`, the blowup over the open set `X` is the blowup of `X`. -/
theorem isBlowupOver_top_iff [IsLocallyNoetherian X] {Y : Scheme.{u}} {f : Y ⟶ X}
    {D : X.IdealSheafData} : IsBlowupOver f D ⊤ ↔ IsBlowup f D :=
  ⟨fun h => h.isBlowup_of_top h.isProper_of_top, IsBlowup.isBlowupOver_top⟩

end Affine

end Singularity
