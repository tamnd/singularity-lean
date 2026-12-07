/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Surface.Blowup.UniversalAffine
import Singularity.Surface.Blowup.ExceptionalPoints

/-!
# The blowup of an affine Noetherian scheme satisfies the universal property

Handbook: Volume 4, Section 1.1 (Blowups). Target T8, issue #686, step A4 of the blowup plan.

Let `A` be a Noetherian ring, let `I` be an ideal of `A`, let `Bl` be the blowup of `Spec A` along
`I` (`Singularity.Algebra.blowupScheme`) and let `π : Bl ⟶ Spec A` be its structure map. This file
proves `Singularity.IsBlowup π (specIdealSheaf I)`. Thus `Bl` is the blowup of `Spec A` along `I` in
the sense of the universal property [Stacks, Tag 0806], with the three fields of `IsBlowup`.

1. `locallyNoetherian`: the charts `A[I/x]` are finitely generated `A`-algebras, so they are
   Noetherian rings, and the charts `Spec A[I/x]` cover `Bl`.
2. `invertible`: the inverse image of `I` on each chart `Spec A[I/x]` is invertible
   (`Singularity.isInvertibleInverseImage_blowupSchemeChartι`). The chart is an open immersion, so
   its stalk maps are isomorphisms, and the condition at a point of the chart is the condition at
   its image in `Bl`.
3. `universal`: let `T` be a locally Noetherian scheme and let `g : T ⟶ Spec A` be a morphism with
   an invertible inverse image of `I`. Cover `T` by affine open sets `Spec R_i`. Each `R_i` is
   Noetherian, and the inverse image of `I` on `Spec R_i` is invertible. So the affine result
   (`Singularity.Algebra.existsUnique_hom_blowupScheme_of_isInvertibleInverseImage'`) gives exactly
   one morphism `Spec R_i ⟶ Bl` over `Spec A`. We first prove the uniqueness on `T`: two morphisms
   `T ⟶ Bl` over `Spec A` agree on each `Spec R_i`, so they are equal. The fibre product of
   `Spec R_i` and `Spec R_j` over `T` is an open subscheme of `T`, so it is locally Noetherian and
   the uniqueness applies to it. Thus the morphisms on the sets `Spec R_i` agree on the overlaps,
   and they glue (`AlgebraicGeometry.Scheme.Cover.glueMorphisms`).

## Main results

* `Singularity.isInvertibleInverseImageAt_comp_iff`: for an open immersion `ι : T' ⟶ T`, the
  condition of `Singularity.IsInvertibleInverseImage` for `ι ≫ g` at `t` is the condition for `g`
  at `ι t`.
* `Singularity.IsInvertibleInverseImage.comp_of_isOpenImmersion`: the restriction of an invertible
  inverse image to an open subscheme is invertible.
* `Singularity.idealChart_fg`, `Singularity.isNoetherianRing_idealChart`: the chart `A[I/x]` of a
  finitely generated ideal is a finitely generated `A`-algebra, and it is Noetherian if `A` is.
* `Singularity.Algebra.isLocallyNoetherian_blowupScheme`: the blowup of a Noetherian affine scheme
  is locally Noetherian.
* `Singularity.Algebra.isInvertibleInverseImage_blowupSchemeToSpec`: the inverse image of `I` on the
  blowup is invertible.
* `Singularity.Algebra.existsUnique_hom_blowupScheme_of_isAffine`: the affine case of step A3 for
  an affine locally Noetherian scheme `U`, through `U ≅ Spec Γ(U)`.
* `Singularity.Algebra.hom_ext_blowupScheme_of_isInvertibleInverseImage`: the uniqueness for a
  locally Noetherian scheme `T`.
* `Singularity.Algebra.existsUnique_hom_blowupScheme_of_isLocallyNoetherian`: the universal property
  for a locally Noetherian scheme `T`.
* `Singularity.Algebra.isBlowup_blowupSchemeToSpec`: `IsBlowup (blowupSchemeToSpec I)
  (specIdealSheaf I)` for a Noetherian ring `A`.

## What is not proved

The base is affine. The blowup of a locally Noetherian scheme that is not affine, glued from the
affine blowups, is step A5 of the blowup plan.

## References

* [Sta] The Stacks project authors, *The Stacks project*, Tag 0806.
-/

universe u

open AlgebraicGeometry CategoryTheory Limits

namespace Singularity

/-! ### The condition on an open subscheme -/

section OpenImmersion

variable {X T T' : Scheme.{u}}

/-- Let `ι : T' ⟶ T` be an open immersion, let `g : T ⟶ X` be a morphism and let `D` be an ideal
sheaf on `X`. At a point `t` of `T'`, the condition of `Singularity.IsInvertibleInverseImage` for
`ι ≫ g` holds if and only if the condition for `g` holds at `ι t`. The reason is that the stalk map
of `ι` at `t` is an isomorphism. -/
theorem isInvertibleInverseImageAt_comp_iff (ι : T' ⟶ T) [IsOpenImmersion ι] (g : T ⟶ X)
    (D : X.IdealSheafData) (t : T') :
    (∃ a ∈ nonZeroDivisors (T'.presheaf.stalk t),
      (stalkIdeal D ((ι ≫ g) t)).map ((ι ≫ g).stalkMap t).hom = Ideal.span {a}) ↔
      ∃ a ∈ nonZeroDivisors (T.presheaf.stalk (ι t)),
        (stalkIdeal D (g (ι t))).map (g.stalkMap (ι t)).hom = Ideal.span {a} := by
  have e : (stalkIdeal D ((ι ≫ g) t)).map ((ι ≫ g).stalkMap t).hom =
      ((stalkIdeal D (g (ι t))).map (g.stalkMap (ι t)).hom).map (ι.stalkMap t).hom := by
    rw [Ideal.map_map, Scheme.Hom.stalkMap_comp]
    rfl
  rw [e]
  exact exists_mem_nonZeroDivisors_map_equiv_iff
    (asIso (ι.stalkMap t)).commRingCatIsoToRingEquiv _

/-- Let `ι : T' ⟶ T` be an open immersion. If the inverse image of `D` under `g : T ⟶ X` is
invertible, then the inverse image of `D` under `ι ≫ g` is invertible. -/
theorem IsInvertibleInverseImage.comp_of_isOpenImmersion {g : T ⟶ X} {D : X.IdealSheafData}
    (hg : IsInvertibleInverseImage g D) (ι : T' ⟶ T) [IsOpenImmersion ι] :
    IsInvertibleInverseImage (ι ≫ g) D := fun t =>
  (isInvertibleInverseImageAt_comp_iff ι g D t).2 (hg (ι t))

end OpenImmersion

/-! ### The charts of a finitely generated ideal are finitely generated algebras -/

section Chart

variable {R : Type*} [CommRing R]

/-- Let `I` be a finitely generated ideal of `R`. Then the chart `R[I/f]` is a finitely generated
`R`-algebra: if `I = (a_1, ..., a_n)`, then `R[I/f]` is generated by `a_1/f, ..., a_n/f`. -/
theorem idealChart_fg {I : Ideal R} (hI : I.FG) (f : R) : (idealChart I f).FG := by
  classical
  obtain ⟨S, hS⟩ := hI
  let d : R →ₗ[R] Localization.Away f :=
    LinearMap.toSpanSingleton R _ (IsLocalization.Away.invSelf f)
  have hd : idealChart I f = Algebra.adjoin R (d '' (I : Set R)) :=
    congrArg (Algebra.adjoin R) (Set.image_congr fun a _ => (Algebra.smul_def a _).symm)
  refine ⟨S.image d, ?_⟩
  rw [hd, Finset.coe_image]
  refine le_antisymm (Algebra.adjoin_mono (Set.image_mono ?_)) (Algebra.adjoin_le ?_)
  · rw [← hS]
    exact Submodule.subset_span
  · rintro _ ⟨a, ha, rfl⟩
    have ha' : a ∈ Ideal.span (S : Set R) := by
      rw [hS]
      exact ha
    have h1 : d a ∈ (Submodule.span R (S : Set R)).map d := Submodule.mem_map_of_mem ha'
    rw [Submodule.map_span] at h1
    exact Algebra.span_le_adjoin R _ h1

/-- Let `R` be a Noetherian ring. Then each chart `R[I/f]` is a Noetherian ring. -/
theorem isNoetherianRing_idealChart [IsNoetherianRing R] (I : Ideal R) (f : R) :
    IsNoetherianRing (idealChart I f) :=
  isNoetherianRing_of_fg (idealChart_fg (IsNoetherian.noetherian I) f)

end Chart

end Singularity

namespace Singularity.Algebra

variable {A : Type u} [CommRing A]

/-! ### The blowup is locally Noetherian and the inverse image of `I` on it is invertible -/

section Fields

/-- Let `A` be a Noetherian ring. The blowup of `Spec A` along each ideal `I` is a locally
Noetherian scheme: it is covered by the charts `Spec A[I/x]`, and each `A[I/x]` is Noetherian. -/
theorem isLocallyNoetherian_blowupScheme [IsNoetherianRing A] (I : Ideal A) :
    IsLocallyNoetherian (blowupScheme I) := by
  obtain ⟨ι, x, hx⟩ : ∃ (ι : Type u) (x : ι → A), Ideal.span (Set.range x) = I := by
    have h : Set.range (fun z : I => (z : A)) = (I : Set A) :=
      Set.ext fun z => ⟨by rintro ⟨w, rfl⟩; exact w.2, fun hz => ⟨⟨z, hz⟩, rfl⟩⟩
    exact ⟨I, fun z => (z : A), by rw [h, Ideal.span_eq]⟩
  subst hx
  refine (isLocallyNoetherian_iff_openCover (blowupSchemeChartCover x).openCover).2 fun i => ?_
  have : IsNoetherianRing (CommRingCat.of (idealChart (Ideal.span (Set.range x)) (x i))) :=
    isNoetherianRing_idealChart _ _
  exact isLocallyNoetherian_Spec.2 this

/-- **Volume 4, Theorem 1.1.2, part 1 of the handbook, in the form of
`Singularity.IsInvertibleInverseImage`.** The inverse image of `I` under the structure map
`π : Bl ⟶ Spec A` of the blowup is invertible: at each point of the blowup, the ideal of the local
ring generated by `I` is generated by one nonzerodivisor. -/
theorem isInvertibleInverseImage_blowupSchemeToSpec (I : Ideal A) :
    IsInvertibleInverseImage (blowupSchemeToSpec I) (specIdealSheaf I) := by
  intro t
  obtain ⟨x, hx, ht⟩ := exists_mem_blowupSchemeChartOpen_of_ideal t
  obtain ⟨P, rfl⟩ := exists_blowupSchemeChartι_eq_of_mem hx ht
  exact (isInvertibleInverseImageAt_comp_iff (blowupSchemeChartι hx) _ _ P).1
    (isInvertibleInverseImage_blowupSchemeChartι hx P)

end Fields

/-! ### The universal property on a locally Noetherian scheme -/

section Universal

variable {I : Ideal A}

/-- The affine universal property for an affine locally Noetherian scheme `U`. This is
`Singularity.Algebra.existsUnique_hom_blowupScheme_of_isInvertibleInverseImage'` for the Noetherian
ring `Γ(U)`, moved to `U` by the isomorphism `U ≅ Spec Γ(U)`. -/
theorem existsUnique_hom_blowupScheme_of_isAffine (hI : I.FG) (U : Scheme.{u}) [IsAffine U]
    [IsLocallyNoetherian U] (g : U ⟶ Spec (CommRingCat.of A))
    (hg : IsInvertibleInverseImage g (specIdealSheaf I)) :
    ∃! h : U ⟶ blowupScheme I, h ≫ blowupSchemeToSpec I = g := by
  have : IsNoetherianRing Γ(U, ⊤) :=
    IsLocallyNoetherian.component_noetherian ⟨⊤, isAffineOpen_top U⟩
  obtain ⟨h', hh', hu'⟩ := existsUnique_hom_blowupScheme_of_isInvertibleInverseImage'
    (B := Γ(U, ⊤)) hI (U.isoSpec.inv ≫ g) (hg.comp_of_isOpenImmersion U.isoSpec.inv)
  refine ⟨U.isoSpec.hom ≫ h', ?_, fun y hy => ?_⟩
  · beta_reduce at hh' ⊢
    rw [Category.assoc, hh', Iso.hom_inv_id_assoc]
  · beta_reduce at hy hu' ⊢
    rw [← hu' (U.isoSpec.inv ≫ y) (by rw [Category.assoc, hy]), Iso.hom_inv_id_assoc]

/-- **The uniqueness of Volume 4, Theorem 1.1.2, part 3 of the handbook, for a locally Noetherian
scheme.** Let `I` be a finitely generated ideal of `A`, let `T` be a locally Noetherian scheme and
let `g : T ⟶ Spec A` be a morphism such that the inverse image of `I` on `T` is invertible. Then
two morphisms `h₁ h₂ : T ⟶ Bl` with `h₁ ≫ π = g` and `h₂ ≫ π = g` are equal. -/
theorem hom_ext_blowupScheme_of_isInvertibleInverseImage (hI : I.FG) {T : Scheme.{u}}
    [IsLocallyNoetherian T] {g : T ⟶ Spec (CommRingCat.of A)}
    (hg : IsInvertibleInverseImage g (specIdealSheaf I)) {h₁ h₂ : T ⟶ blowupScheme I}
    (e₁ : h₁ ≫ blowupSchemeToSpec I = g) (e₂ : h₂ ≫ blowupSchemeToSpec I = g) : h₁ = h₂ := by
  refine Scheme.Cover.hom_ext T.affineCover _ _ fun i => ?_
  have hu := existsUnique_hom_blowupScheme_of_isAffine hI (T.affineCover.X i)
    (T.affineCover.f i ≫ g) (hg.comp_of_isOpenImmersion (T.affineCover.f i))
  refine hu.unique ?_ ?_
  · rw [Category.assoc, e₁]
  · rw [Category.assoc, e₂]

/-- **Volume 4, Theorem 1.1.2, part 3 of the handbook, for a locally Noetherian scheme.** Let `I` be
a finitely generated ideal of `A`, let `T` be a locally Noetherian scheme and let `g : T ⟶ Spec A`
be a morphism such that the inverse image of `I` on `T` is invertible. Then `g = h ≫ π` for exactly
one morphism `h : T ⟶ Bl`. The morphisms of the affine case on an affine open cover of `T` glue. -/
theorem existsUnique_hom_blowupScheme_of_isLocallyNoetherian (hI : I.FG) (T : Scheme.{u})
    [IsLocallyNoetherian T] (g : T ⟶ Spec (CommRingCat.of A))
    (hg : IsInvertibleInverseImage g (specIdealSheaf I)) :
    ∃! h : T ⟶ blowupScheme I, h ≫ blowupSchemeToSpec I = g := by
  let 𝒰 := T.affineCover
  have hex : ∀ i, ∃! h : 𝒰.X i ⟶ blowupScheme I, h ≫ blowupSchemeToSpec I = 𝒰.f i ≫ g :=
    fun i => existsUnique_hom_blowupScheme_of_isAffine hI (T.affineCover.X i)
      (T.affineCover.f i ≫ g) (hg.comp_of_isOpenImmersion (T.affineCover.f i))
  choose φ hφ hφu using hex
  beta_reduce at hφ hφu
  have hglue : ∀ i j, pullback.fst (𝒰.f i) (𝒰.f j) ≫ φ i = pullback.snd (𝒰.f i) (𝒰.f j) ≫ φ j :=
    fun i j => by
      have : IsLocallyNoetherian (pullback (𝒰.f i) (𝒰.f j)) :=
        isLocallyNoetherian_of_isOpenImmersion (pullback.fst (𝒰.f i) (𝒰.f j) ≫ 𝒰.f i)
      have hP := hg.comp_of_isOpenImmersion (pullback.fst (𝒰.f i) (𝒰.f j) ≫ 𝒰.f i)
      rw [Category.assoc] at hP
      refine hom_ext_blowupScheme_of_isInvertibleInverseImage hI hP ?_ ?_
      · rw [Category.assoc, hφ i]
      · rw [Category.assoc, hφ j, ← pullback.condition_assoc]
  refine ⟨Scheme.Cover.glueMorphisms 𝒰 φ hglue, ?_, fun h hh => ?_⟩
  · beta_reduce
    refine Scheme.Cover.hom_ext 𝒰 _ _ fun i => ?_
    rw [Scheme.Cover.ι_glueMorphisms_assoc, hφ i]
  · beta_reduce at hh
    refine Scheme.Cover.hom_ext 𝒰 _ _ fun i => ?_
    rw [Scheme.Cover.ι_glueMorphisms]
    exact hφu i _ (by rw [Category.assoc, hh])

/-- **Volume 4, Theorem 1.1.2 of the handbook, as the universal property of
`Singularity.IsBlowup`.** Let `A` be a Noetherian ring and let `I` be an ideal of `A`. The
structure map `π : Bl ⟶ Spec A` of the blowup `Bl = Proj (⊕ I^n t^n)` is the blowup of `Spec A`
along the ideal sheaf of `I`: `Bl` is locally Noetherian, the inverse image of `I` on `Bl` is
invertible, and each morphism `g : T ⟶ Spec A` from a locally Noetherian scheme with an invertible
inverse image of `I` factors as `h ≫ π` for exactly one `h : T ⟶ Bl`. -/
theorem isBlowup_blowupSchemeToSpec [IsNoetherianRing A] (I : Ideal A) :
    IsBlowup (blowupSchemeToSpec I) (specIdealSheaf I) where
  locallyNoetherian := isLocallyNoetherian_blowupScheme I
  invertible := isInvertibleInverseImage_blowupSchemeToSpec I
  universal T _ g hg :=
    existsUnique_hom_blowupScheme_of_isLocallyNoetherian (IsNoetherian.noetherian I) T g hg
  isProper := inferInstance

end Universal

end Singularity.Algebra
