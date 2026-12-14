/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Scheme.Projective

/-!
# Base change, isomorphisms and restriction of projective morphisms

`Singularity/Scheme/Projective.lean` defines projective morphisms in the form that Volume 10 of the
handbook uses: `IsProjOver g` for `g : X ⟶ Spec R`, and `IsLocallyProjective f` for `f : X ⟶ Y`,
which asks `IsProjOver` over every affine open set of `Y`. This file proves the formal properties
of these notions that the book uses without comment, for Theorem 24.3.1, Corollary 25.1.2 and
Corollary 6.5.4 of Volume 10.

The key fact is the base change of `Proj`: `Proj A ×_{Spec R} Spec S = Proj (S ⊗[R] A)`
(`isPullback_projToSpec` in `Singularity/Scheme/ProjBaseChange.lean`). If `A` is generated over
`R` by finitely many elements `a_i` of degree `1`, then `S ⊗[R] A` is generated over `S` by the
elements `1 ⊗ a_i` of degree `1`. So `IsProjOver` is stable under every base change
`Spec S ⟶ Spec R` (`IsProjOver.of_isPullback`). Every morphism `Spec S ⟶ Spec R` is `Spec` of a
ring map, so no ring map has to be given.

## Main results

* `Singularity.IsProjOver.of_isPullback`, `Singularity.IsProjOver.pullback_snd`: `Proj` over `R`
  is stable under base change along any `Spec S ⟶ Spec R`.
* `Singularity.isLocallyProjective_iff`: `f` is locally projective if and only if
  `f⁻¹(U) ⟶ U ≅ Spec Γ(Y, U)` is `Proj` over `Γ(Y, U)` for every affine open set `U`.
* `Singularity.IsLocallyProjective.isProjOver_of_isPullback`: the base change of a locally
  projective morphism along `Spec S ⟶ Spec Γ(Y, U) ⟶ Y`, for `U` an affine open set, is `Proj`
  over `S`.
* `Singularity.IsProjOver.isLocallyProjective`: a morphism that is `Proj` over `R` is locally
  projective.
* `Singularity.IsLocallyProjective.iso_comp`, `Singularity.IsLocallyProjective.comp_iso`: locally
  projective morphisms are stable under isomorphisms of the source and of the target.
* `Singularity.IsLocallyProjective.restrict`: the restriction `f⁻¹(W) ⟶ W` of a locally projective
  morphism over an open set `W` of the target is locally projective.
* `Singularity.isLocallyProjective_of_isIso`: an isomorphism onto a locally Noetherian scheme is
  locally projective.

## References

* [EGA II] A. Grothendieck, *Éléments de géométrie algébrique II*, 5.5.5.
* [Har77] R. Hartshorne, *Algebraic Geometry*, II.7.
-/

universe u

namespace Singularity

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TensorProduct

section Proj

/-- **Base change of `Proj`.** Let `g : X ⟶ Spec R` be `Proj` over `R` and let `X'` be the fibre
product of `X` and `Spec S` over `Spec R`, for any morphism `h : Spec S ⟶ Spec R`. Then the
projection `X' ⟶ Spec S` is `Proj` over `S`: if `X = Proj A` with `A` generated over `R` by
elements `a_i` of degree `1`, then `X' = Proj (S ⊗[R] A)` and `S ⊗[R] A` is generated over `S` by
the elements `1 ⊗ a_i` of degree `1`. -/
theorem IsProjOver.of_isPullback {R S : CommRingCat.{u}} {X X' : Scheme.{u}} {g : X ⟶ Spec R}
    (hg : IsProjOver (R := R) g) {h : Spec S ⟶ Spec R} {fst : X' ⟶ X} {g' : X' ⟶ Spec S}
    (H : IsPullback fst g' g h) : IsProjOver (R := S) g' := by
  classical
  obtain ⟨A, _, _, 𝒜, _, s, hs1, hs, e, rfl⟩ := hg
  let : Algebra R S := (Spec.preimage h).hom.toAlgebra
  have hh : Spec.map (CommRingCat.ofHom (algebraMap R S)) = h := Spec.map_preimage h
  have H' : IsPullback (fst ≫ e.hom) g' (projToSpec 𝒜) h :=
    H.of_iso (Iso.refl _) e (Iso.refl _) (Iso.refl _) (by simp) (by simp) (by simp) (by simp)
  rw [← hh] at H'
  refine ⟨S ⊗[R] A, inferInstance, inferInstance, fun i ↦ (𝒜 i).baseChange S, inferInstance,
    s.image ((1 : S) ⊗ₜ[R] ·), ?_, ?_, H'.isoIsPullback _ _ (isPullback_projToSpec 𝒜 S), ?_⟩
  · intro a ha
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
    exact Submodule.tmul_mem_baseChange_of_mem _ (hs1 b hb)
  · rw [Finset.coe_image]
    exact Algebra.TensorProduct.adjoin_one_tmul_image_eq_top _ hs
  · exact IsPullback.isoIsPullback_hom_snd _ _ H' (isPullback_projToSpec 𝒜 S)

/-- **Base change of `Proj`.** If `g : X ⟶ Spec R` is `Proj` over `R`, then for every morphism
`h : Spec S ⟶ Spec R` the projection `X ×_{Spec R} Spec S ⟶ Spec S` is `Proj` over `S`. -/
theorem IsProjOver.pullback_snd {R S : CommRingCat.{u}} {X : Scheme.{u}} {g : X ⟶ Spec R}
    (hg : IsProjOver (R := R) g) (h : Spec S ⟶ Spec R) :
    IsProjOver (R := S) (pullback.snd g h) :=
  hg.of_isPullback (IsPullback.of_hasPullback g h)

end Proj

section Locally

variable {X Y : Scheme.{u}}

/-- Over an affine open set `U` of `Y`, the restriction `f⁻¹(U) ⟶ U ≅ Spec Γ(Y, U)` is the fibre
product of `f` and `Spec Γ(Y, U) ⟶ Y`. -/
theorem isPullback_restrict_isoSpec (f : X ⟶ Y) (U : Y.affineOpens) :
    IsPullback (f ⁻¹ᵁ (U : Y.Opens)).ι (f ∣_ (U : Y.Opens) ≫ U.2.isoSpec.hom) f U.2.fromSpec :=
  (isPullback_morphismRestrict f U).flip.of_iso (Iso.refl _) (Iso.refl _) U.2.isoSpec
    (Iso.refl _) (by simp) (by simp) (by simp)
    (by rw [Iso.refl_hom, Category.comp_id, U.2.isoSpec_hom_fromSpec])

/-- A morphism `f : X ⟶ Y` is locally projective if and only if over every affine open set `U`
of `Y` the restriction `f⁻¹(U) ⟶ U ≅ Spec Γ(Y, U)` is `Proj` over `Γ(Y, U)`. -/
theorem isLocallyProjective_iff {f : X ⟶ Y} :
    IsLocallyProjective f ↔ ∀ U : Y.affineOpens,
      IsProjOver (R := Γ(Y, U)) (f ∣_ (U : Y.Opens) ≫ U.2.isoSpec.hom) := by
  refine ⟨fun hf U => ?_, fun h U => ⟨_, h U, (isPullback_restrict_isoSpec f U).w.symm⟩⟩
  obtain ⟨g, hg, hgf⟩ := hf U
  have hg' : g = f ∣_ (U : Y.Opens) ≫ U.2.isoSpec.hom := by
    rw [← Iso.comp_inv_eq, ← cancel_mono (U : Y.Opens).ι, Category.assoc, U.2.isoSpec_inv_ι, hgf,
      morphismRestrict_ι]
  exact hg' ▸ hg

/-- **Base change of a locally projective morphism to an affine scheme.** Let `f : X ⟶ Y` be
locally projective, let `U` be an affine open set of `Y` and let `h : Spec S ⟶ Spec Γ(Y, U)`. Then
the base change of `f` along `Spec S ⟶ Spec Γ(Y, U) ≅ U ⊆ Y` is `Proj` over `S`. -/
theorem IsLocallyProjective.isProjOver_of_isPullback {f : X ⟶ Y} (hf : IsLocallyProjective f)
    (U : Y.affineOpens) {S : CommRingCat.{u}} (h : Spec S ⟶ Spec Γ(Y, U)) {X' : Scheme.{u}}
    {a : X' ⟶ X} {b : X' ⟶ Spec S} (H : IsPullback a b f (h ≫ U.2.fromSpec)) :
    IsProjOver (R := S) b := by
  have hU := isPullback_restrict_isoSpec f U
  have hc : IsPullback (hU.lift a (b ≫ h) (by rw [H.w, Category.assoc])) b
      (f ∣_ (U : Y.Opens) ≫ U.2.isoSpec.hom) h :=
    IsPullback.of_right (by rwa [hU.lift_fst]) (hU.lift_snd _ _ _) hU
  exact (isLocallyProjective_iff.1 hf U).of_isPullback hc

/-- A morphism `f` is locally projective if over every affine open set `U` of `Y` some base change
of `f` along `Spec Γ(Y, U) ⟶ Y` is `Proj` over `Γ(Y, U)`. -/
theorem isLocallyProjective_of_isPullback {f : X ⟶ Y}
    (h : ∀ U : Y.affineOpens, ∃ (X' : Scheme.{u}) (a : X' ⟶ X) (b : X' ⟶ Spec Γ(Y, U)),
      IsPullback a b f U.2.fromSpec ∧ IsProjOver (R := Γ(Y, U)) b) :
    IsLocallyProjective f := by
  refine isLocallyProjective_iff.2 fun U => ?_
  obtain ⟨X', a, b, H, hb⟩ := h U
  have := hb.iso_comp ((isPullback_restrict_isoSpec f U).isoIsPullback _ _ H)
  rwa [IsPullback.isoIsPullback_hom_snd] at this

/-- A morphism that is `Proj` over `R` is locally projective: over an affine open set `U` of
`Spec R` its restriction is the base change along `Spec Γ(Spec R, U) ⟶ Spec R`. -/
theorem IsProjOver.isLocallyProjective {R : CommRingCat.{u}} {g : X ⟶ Spec R}
    (hg : IsProjOver (R := R) g) : IsLocallyProjective g :=
  isLocallyProjective_iff.2 fun U => hg.of_isPullback (isPullback_restrict_isoSpec g U)

/-- A locally projective morphism stays locally projective after an isomorphism of the source. -/
theorem IsLocallyProjective.iso_comp {X' : Scheme.{u}} {f : X ⟶ Y} (hf : IsLocallyProjective f)
    (e : X' ≅ X) : IsLocallyProjective (e.hom ≫ f) :=
  isLocallyProjective_of_isPullback fun U =>
    ⟨(f ⁻¹ᵁ (U : Y.Opens)).toScheme, (f ⁻¹ᵁ (U : Y.Opens)).ι ≫ e.inv,
      f ∣_ (U : Y.Opens) ≫ U.2.isoSpec.hom,
      (isPullback_restrict_isoSpec f U).of_iso (Iso.refl _) e.symm (Iso.refl _) (Iso.refl _)
        (by simp) (by simp) (by simp) (by simp), isLocallyProjective_iff.1 hf U⟩

/-- A locally projective morphism stays locally projective after an isomorphism of the target. -/
theorem IsLocallyProjective.comp_iso {Y' : Scheme.{u}} {f : X ⟶ Y} (hf : IsLocallyProjective f)
    (e : Y ≅ Y') : IsLocallyProjective (f ≫ e.hom) := by
  refine isLocallyProjective_iff.2 fun U => ?_
  have hV : IsAffineOpen (e.hom ⁻¹ᵁ (U : Y'.Opens)) := U.2.preimage_of_isIso e.hom
  have hle : (U : Y'.Opens) ≤ e.inv ⁻¹ᵁ e.hom ⁻¹ᵁ (U : Y'.Opens) := by
    rw [← Scheme.Hom.comp_preimage, e.inv_hom_id]
    exact le_rfl
  have key := IsAffineOpen.SpecMap_appLE_fromSpec e.inv hV U.2 hle
  have H : IsPullback ((f ≫ e.hom) ⁻¹ᵁ (U : Y'.Opens)).ι
      ((f ≫ e.hom) ∣_ (U : Y'.Opens) ≫ U.2.isoSpec.hom) f (U.2.fromSpec ≫ e.inv) :=
    (isPullback_restrict_isoSpec (f ≫ e.hom) U).of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _)
      e.symm (by simp) (by simp) (by simp) (by simp)
  rw [← key] at H
  exact hf.isProjOver_of_isPullback ⟨_, hV⟩ _ H

/-- **Restriction over an open set.** If `f : X ⟶ Y` is locally projective and `W` is an open set
of `Y`, then the restriction `f⁻¹(W) ⟶ W` is locally projective. -/
theorem IsLocallyProjective.restrict {f : X ⟶ Y} (hf : IsLocallyProjective f) (W : Y.Opens) :
    IsLocallyProjective (f ∣_ W) := by
  refine isLocallyProjective_iff.2 fun U => ?_
  have hV : IsAffineOpen (W.ι ''ᵁ (U : W.toScheme.Opens)) := U.2.image_of_isOpenImmersion W.ι
  have hle : (U : W.toScheme.Opens) ≤ W.ι ⁻¹ᵁ W.ι ''ᵁ (U : W.toScheme.Opens) :=
    (W.ι.preimage_image_eq _).ge
  have key := IsAffineOpen.SpecMap_appLE_fromSpec W.ι hV U.2 hle
  have H := (isPullback_restrict_isoSpec (f ∣_ W) U).paste_horiz
    (isPullback_morphismRestrict f W).flip
  rw [← key] at H
  exact hf.isProjOver_of_isPullback ⟨_, hV⟩ _ H

/-- An isomorphism onto a locally Noetherian scheme is locally projective. -/
theorem isLocallyProjective_of_isIso [IsLocallyNoetherian Y] (f : X ⟶ Y) [IsIso f] :
    IsLocallyProjective f := by
  simpa using (isLocallyProjective_id (X := Y)).iso_comp (asIso f)

end Locally

end Singularity
