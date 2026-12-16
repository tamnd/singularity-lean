/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Control.LogChartPolynomial
import Singularity.Frames.CubeVariety

/-!
# Log regularity of the local rings of an affine space over a scheme

Let `Y` be a scheme and `z` a point of `𝔸(n; Y)` over the point `y` of `Y`. This file shows that the local ring of `𝔸(n; Y)` at `z` is the localization of `𝒪_{Y,y}[t_v : v ∈ n]` at the inverse image of its maximal ideal (`Singularity.isLocalization_stalk_affineSpace`). So if `𝒪_{Y,y}` is log regular for an ideal `P`, then the local ring at `z` is log regular for every ideal `P'` with `√P' = √(P 𝒪 · ∏_v t_v)` (`Singularity.isLogRegular_stalk_affineSpace`).

This is Statement P(a2) of Volume 10 of the handbook (the paragraph after Proposition 11.3.2) for the smooth base change `Y_T = Y × 𝔸^{T \ S} → Y` of a cube frame: the normalized blowup `Y_T` of `X_T` is a base change of the normalized blowup `Y` of `X_S` (`Singularity.IsNormalizedBlowup.pullback_snd`), so it is `𝔸^{T \ S}` over `Y`, and its boundary is the boundary of `Y` times the new coordinates.

## The proof

The ring map `ψ : 𝒪_{Y,y}[t] → 𝒪_{𝔸(n; Y), z}` is the map of local rings of the projection on `𝒪_{Y,y}` and sends `t_v` to the germ of the coordinate `t_v`.

* If `Y` is affine, then `Γ(𝔸(n; Y)) = Γ(Y)[t]` (`AlgebraicGeometry.AffineSpace.isoOfIsAffine`), the local ring at `z` is a localization of `Γ(Y)[t]`, and `𝒪_{Y,y}[t]` is a localization of `Γ(Y)[t]` at a smaller submonoid. So the local ring at `z` is a localization of `𝒪_{Y,y}[t]`, at the inverse image of its maximal ideal since it is local.
* In general `y` has an affine open neighbourhood `U`, and `𝔸(n; U)` is an open subscheme of `𝔸(n; Y)` that contains `z`. The open immersions give isomorphisms of local rings that commute with `ψ`.

The chart comes from `LogChart.isLogRegular_localization_mvPolynomial`.

## Main definitions

* `Singularity.affineSpaceStalkHom z`: the ring map `𝒪_{Y,y}[t] → 𝒪_{𝔸(n; Y), z}`.
* `Singularity.pullbackStalkHom a p w`: the ring map `𝒪_{V,p(w)}[t] → 𝒪_{W,w}` for maps `a : W ⟶ 𝔸(n; Z)` and `p : W ⟶ V`.

## Main results

* `Singularity.isLocalization_stalk_affineSpace`: the local ring of `𝔸(n; Y)` at `z` is a localization of `𝒪_{Y,y}[t]`.
* `Singularity.isLogRegular_stalk_affineSpace`: it is log regular for `√(P 𝒪 · ∏_v t_v)` if `𝒪_{Y,y}` is log regular for `P`.
* `Singularity.isLogRegular_stalk_of_iso`, `Singularity.isLogRegular_stalk_of_isPullback`: the same for a scheme isomorphic to `𝔸(n; Y)` over `Y`, such as a base change of `𝔸(n; Z) ⟶ Z`.
* `Singularity.isLocalization_stalk_of_isPullback`, `Singularity.exists_logChart_stalk_of_isPullback`: for a base change `W` of `𝔸(n; Z) ⟶ Z` along `V ⟶ Z`, the local ring of `W` is a localization of `𝒪_{V,p(w)}[t]`, and it has a log chart whose monomials are the images of the `e^c t^k`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

namespace Singularity

variable {Y : Scheme.{u}} {n : Type u}

/-- The ring map `𝒪_{Y,y}[t_v : v ∈ n] → 𝒪_{𝔸(n; Y), z}` at a point `z` over `y`: the map of local rings of the projection on `𝒪_{Y,y}`, and `t_v ↦ t_v`. -/
noncomputable def affineSpaceStalkHom (z : 𝔸(n; Y)) :
    MvPolynomial n (Y.presheaf.stalk ((𝔸(n; Y) ↘ Y) z)) →+* 𝔸(n; Y).presheaf.stalk z :=
  MvPolynomial.eval₂Hom ((𝔸(n; Y) ↘ Y).stalkMap z).hom
    fun v => 𝔸(n; Y).presheaf.germ ⊤ z trivial (AffineSpace.coord Y v)

@[simp]
theorem affineSpaceStalkHom_C (z : 𝔸(n; Y)) (a : Y.presheaf.stalk ((𝔸(n; Y) ↘ Y) z)) :
    affineSpaceStalkHom z (MvPolynomial.C a) = ((𝔸(n; Y) ↘ Y).stalkMap z).hom a :=
  MvPolynomial.eval₂Hom_C _ _ _

@[simp]
theorem affineSpaceStalkHom_X (z : 𝔸(n; Y)) (v : n) :
    affineSpaceStalkHom z (MvPolynomial.X v) =
      𝔸(n; Y).presheaf.germ ⊤ z trivial (AffineSpace.coord Y v) :=
  MvPolynomial.eval₂Hom_X' _ _ _

/-- Let `A → B → S` be ring maps with `S` local, `B` a localization of `A` at `M` and `S` a localization of `A`. If the elements of `M` are units in `S`, then `S` is the localization of `B` at the inverse image of the maximal ideal of `S`. -/
private theorem isLocalization_atPrime_of_tower {A B S : Type*} [CommRing A] [CommRing B]
    [CommRing S] [IsLocalRing S] [Algebra A B] [Algebra B S] [Algebra A S] [IsScalarTower A B S]
    (M N : Submonoid A) [IsLocalization M B] [IsLocalization N S]
    (hM : ∀ a ∈ M, IsUnit (algebraMap A S a)) :
    IsLocalization.AtPrime S ((maximalIdeal S).comap (algebraMap B S)) := by
  have : IsLocalization ((maximalIdeal S).comap (algebraMap A S)).primeCompl S :=
    IsLocalization.of_le N _ (fun a ha h => (mem_maximalIdeal _).1 h
      (IsLocalization.map_units S ⟨a, ha⟩)) fun r hr => notMem_maximalIdeal.1 hr
  have := IsLocalization.isLocalization_of_submonoid_le B S M
    ((maximalIdeal S).comap (algebraMap A S)).primeCompl
    fun a ha h => (mem_maximalIdeal _).1 h (hM a ha)
  refine IsLocalization.of_le
    (((maximalIdeal S).comap (algebraMap A S)).primeCompl.map (algebraMap A B)) _ ?_
    fun r hr => notMem_maximalIdeal.1 hr
  rintro _ ⟨a, ha, rfl⟩ h
  have h' : algebraMap B S (algebraMap A B a) ∈ maximalIdeal S := h
  rw [← IsScalarTower.algebraMap_apply] at h'
  exact ha h'

/-- Let `σ : S ≃ S₁` and `α : A ≃ A₁` be isomorphisms of rings with `S`, `S₁` local, and `f : A → S`, `f₁ : A₁ → S₁` ring maps with `σ ∘ f = f₁ ∘ α`. If `S₁` is the localization of `A₁` at the inverse image of its maximal ideal, then `S` is the localization of `A` at the inverse image of its maximal ideal. -/
private theorem isLocalization_atPrime_of_ringEquiv {A A₁ S S₁ : Type*} [CommRing A] [CommRing A₁]
    [CommRing S] [CommRing S₁] [IsLocalRing S] [IsLocalRing S₁] (α : A ≃+* A₁) (σ : S ≃+* S₁)
    (f : A →+* S) (f₁ : A₁ →+* S₁) (h : ∀ a, σ (f a) = f₁ (α a))
    (h₁ : letI := f₁.toAlgebra; IsLocalization.AtPrime S₁ ((maximalIdeal S₁).comap f₁)) :
    letI := f.toAlgebra; IsLocalization.AtPrime S ((maximalIdeal S).comap f) := by
  let := f₁.toAlgebra
  let := f.toAlgebra
  have hunit (a : A) : IsUnit (f a) ↔ IsUnit (f₁ (α a)) := by
    rw [← h]
    exact (MulEquiv.isUnit_map σ.toMulEquiv).symm
  refine ⟨fun a => notMem_maximalIdeal.1 a.2, fun s => ?_, fun {x y} hxy => ?_⟩
  · obtain ⟨⟨x, c⟩, hc⟩ := IsLocalization.surj ((maximalIdeal S₁).comap f₁).primeCompl (σ s)
    refine ⟨⟨α.symm x, α.symm c, notMem_maximalIdeal.2 ((hunit _).2 ?_)⟩, σ.injective ?_⟩
    · rw [α.apply_symm_apply]
      exact notMem_maximalIdeal.1 c.2
    · simp only [RingHom.algebraMap_toAlgebra, map_mul, h, RingEquiv.apply_symm_apply] at hc ⊢
      exact hc
  · have : f₁ (α x) = f₁ (α y) := by rw [← h, ← h]; exact congrArg σ hxy
    obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists
      ((maximalIdeal S₁).comap f₁).primeCompl S₁).1 this
    refine ⟨⟨α.symm c, notMem_maximalIdeal.2 ((hunit _).2 ?_)⟩, α.injective ?_⟩
    · rw [α.apply_symm_apply]
      exact notMem_maximalIdeal.1 c.2
    · simpa using hc

/-- The local ring of `𝔸(n; Y)` at `z` over an affine scheme `Y` is the localization of `𝒪_{Y,y}[t]` at the inverse image of its maximal ideal. -/
private theorem isLocalization_stalk_affineSpace_of_isAffine [IsAffine Y] (z : 𝔸(n; Y)) :
    letI := (affineSpaceStalkHom z).toAlgebra
    IsLocalization.AtPrime (𝔸(n; Y).presheaf.stalk z)
      ((maximalIdeal _).comap (affineSpaceStalkHom z)) := by
  let := (affineSpaceStalkHom z).toAlgebra
  let y := (𝔸(n; Y) ↘ Y) z
  let χ := MvPolynomial.eval₂Hom ((𝔸(n; Y) ↘ Y).appTop).hom (AffineSpace.coord Y)
  have hχ : Function.Bijective χ := by
    have : IsIso ((Scheme.ΓSpecIso _).hom ≫ CommRingCat.ofHom χ) := by
      rw [← AffineSpace.isoOfIsAffine_hom_appTop (n := n) (S := Y)]
      exact (inferInstance : IsIso ((AffineSpace.isoOfIsAffine n Y).hom.app ⊤))
    have : IsIso (CommRingCat.ofHom χ) := IsIso.of_isIso_comp_left (Scheme.ΓSpecIso _).hom _
    exact ConcreteCategory.bijective_of_isIso (CommRingCat.ofHom χ)
  let e := RingEquiv.ofBijective χ hχ
  let : Algebra Γ(Y, ⊤) (Y.presheaf.stalk y) := (Y.presheaf.germ ⊤ y trivial).hom.toAlgebra
  let q := (isAffineOpen_top Y).primeIdealOf ⟨y, trivial⟩
  have : IsLocalization.AtPrime (Y.presheaf.stalk y) q.asIdeal :=
    (isAffineOpen_top Y).isLocalization_stalk ⟨y, trivial⟩
  let : Algebra Γ(𝔸(n; Y), ⊤) (𝔸(n; Y).presheaf.stalk z) :=
    (𝔸(n; Y).presheaf.germ ⊤ z trivial).hom.toAlgebra
  let p := (isAffineOpen_top 𝔸(n; Y)).primeIdealOf ⟨z, trivial⟩
  have : IsLocalization.AtPrime (𝔸(n; Y).presheaf.stalk z) p.asIdeal :=
    (isAffineOpen_top 𝔸(n; Y)).isLocalization_stalk ⟨z, trivial⟩
  let : Algebra (MvPolynomial n Γ(Y, ⊤)) (𝔸(n; Y).presheaf.stalk z) :=
    ((algebraMap Γ(𝔸(n; Y), ⊤) _).comp e.symm.symm.toRingHom).toAlgebra
  have := IsLocalization.isLocalization_of_base_ringEquiv p.asIdeal.primeCompl
    (𝔸(n; Y).presheaf.stalk z) e.symm
  let : Algebra (MvPolynomial n Γ(Y, ⊤)) (MvPolynomial n (Y.presheaf.stalk y)) :=
    MvPolynomial.algebraMvPolynomial
  have : IsLocalization (q.asIdeal.primeCompl.map MvPolynomial.C)
      (MvPolynomial n (Y.presheaf.stalk y)) :=
    MvPolynomial.isLocalization _ _
  have : IsScalarTower (MvPolynomial n Γ(Y, ⊤)) (MvPolynomial n (Y.presheaf.stalk y))
      (𝔸(n; Y).presheaf.stalk z) := by
    refine IsScalarTower.of_algebraMap_eq' (MvPolynomial.ringHom_ext (fun a => ?_) fun v => ?_)
    · change (𝔸(n; Y).presheaf.germ ⊤ z trivial).hom (χ (MvPolynomial.C a)) =
        affineSpaceStalkHom z (MvPolynomial.map (Y.presheaf.germ ⊤ y trivial).hom (MvPolynomial.C a))
      rw [MvPolynomial.map_C, affineSpaceStalkHom_C]
      simp only [χ, MvPolynomial.eval₂Hom_C]
      exact (Scheme.Hom.germ_stalkMap_apply (𝔸(n; Y) ↘ Y) ⊤ z trivial a).symm
    · change (𝔸(n; Y).presheaf.germ ⊤ z trivial).hom (χ (MvPolynomial.X v)) =
        affineSpaceStalkHom z (MvPolynomial.map (Y.presheaf.germ ⊤ y trivial).hom (MvPolynomial.X v))
      rw [MvPolynomial.map_X, affineSpaceStalkHom_X]
      simp only [χ, MvPolynomial.eval₂Hom_X']
  refine isLocalization_atPrime_of_tower (B := MvPolynomial n (Y.presheaf.stalk y))
    (q.asIdeal.primeCompl.map MvPolynomial.C) (p.asIdeal.primeCompl.map e.symm) ?_
  rintro _ ⟨a, ha, rfl⟩
  rw [IsScalarTower.algebraMap_apply _ (MvPolynomial n (Y.presheaf.stalk y)),
    MvPolynomial.algebraMap_def, MvPolynomial.map_C, RingHom.algebraMap_toAlgebra,
    affineSpaceStalkHom_C]
  exact (IsLocalization.map_units (Y.presheaf.stalk y) (⟨a, ha⟩ : q.asIdeal.primeCompl)).map _

/-- **The local rings of an affine space over a scheme.** The local ring of `𝔸(n; Y)` at a point `z` over `y ∈ Y` is the localization of `𝒪_{Y,y}[t_v : v ∈ n]` at the inverse image of its maximal ideal, by the ring map `affineSpaceStalkHom z`. -/
theorem isLocalization_stalk_affineSpace (z : 𝔸(n; Y)) :
    letI := (affineSpaceStalkHom z).toAlgebra
    IsLocalization.AtPrime (𝔸(n; Y).presheaf.stalk z)
      ((maximalIdeal _).comap (affineSpaceStalkHom z)) := by
  obtain ⟨U, hU, hy, -⟩ := (TopologicalSpace.Opens.isBasis_iff_nbhd.1
    Y.isBasis_affineOpens) (show (𝔸(n; Y) ↘ Y) z ∈ (⊤ : Y.Opens) from trivial)
  have : IsAffine (Scheme.Opens.toScheme U) := hU
  obtain ⟨z₀, rfl⟩ := exists_affineSpace_map_eq U hy
  have hpt : (𝔸(n; Y) ↘ Y) (AffineSpace.map n (Scheme.Opens.ι U) z₀) =
      Scheme.Opens.ι U ((𝔸(n; Scheme.Opens.toScheme U) ↘ Scheme.Opens.toScheme U) z₀) := by
    rw [← Scheme.Hom.comp_apply, AffineSpace.map_over, Scheme.Hom.comp_apply]
  let eU := (Y.presheaf.stalkCongr (.of_eq hpt) ≪≫
    asIso ((Scheme.Opens.ι U).stalkMap
      ((𝔸(n; Scheme.Opens.toScheme U) ↘ Scheme.Opens.toScheme U) z₀))).commRingCatIsoToRingEquiv
  have key : (𝔸(n; Y) ↘ Y).stalkMap (AffineSpace.map n (Scheme.Opens.ι U) z₀) ≫
      (AffineSpace.map n (Scheme.Opens.ι U)).stalkMap z₀ =
        ((Y.presheaf.stalkCongr (.of_eq hpt)).hom ≫ (Scheme.Opens.ι U).stalkMap
          ((𝔸(n; Scheme.Opens.toScheme U) ↘ Scheme.Opens.toScheme U) z₀)) ≫
          (𝔸(n; Scheme.Opens.toScheme U) ↘ Scheme.Opens.toScheme U).stalkMap z₀ := by
    rw [← Scheme.Hom.stalkMap_comp,
      Scheme.Hom.stalkMap_congr_hom _ _ (AffineSpace.map_over (Scheme.Opens.ι U)),
      Scheme.Hom.stalkMap_comp]
    rfl
  refine isLocalization_atPrime_of_ringEquiv (MvPolynomial.mapEquiv n eU)
    (asIso ((AffineSpace.map n (Scheme.Opens.ι U)).stalkMap z₀)).commRingCatIsoToRingEquiv _ _
    (fun a => ?_) (isLocalization_stalk_affineSpace_of_isAffine z₀)
  change ((AffineSpace.map n (Scheme.Opens.ι U)).stalkMap z₀).hom (affineSpaceStalkHom _ a) =
    affineSpaceStalkHom z₀ (MvPolynomial.map (eU : _ →+* _) a)
  rw [← RingHom.comp_apply, ← RingHom.comp_apply]
  congr 1
  refine MvPolynomial.ringHom_ext (fun b => ?_) fun v => ?_
  · simp only [RingHom.comp_apply, affineSpaceStalkHom_C, MvPolynomial.map_C]
    exact congrArg (fun g => CommRingCat.Hom.hom g b) key
  · simp only [RingHom.comp_apply, affineSpaceStalkHom_X, MvPolynomial.map_X]
    exact (Scheme.Hom.germ_stalkMap_apply _ ⊤ z₀ trivial _).trans
      (congrArg (𝔸(n; Scheme.Opens.toScheme U).presheaf.germ ⊤ z₀ trivial).hom
        (AffineSpace.map_appTop_coord (Scheme.Opens.ι U) v))

/-- **Statement P(a2) for an affine space over a scheme.** Let `z` be a point of `𝔸(n; Y)` over `y ∈ Y`, with `𝒪_{Y,y}` Noetherian, log regular for an ideal `P` and containing a field `𝕜` with only one ring map to each ring, as `𝔽_p` or `ℚ`. Then the local ring of `𝔸(n; Y)` at `z` is log regular for every ideal `P'` with `√P' = √(P 𝒪 · ∏_v t_v)`. -/
theorem isLogRegular_stalk_affineSpace [Fintype n] (z : 𝔸(n; Y))
    [IsNoetherianRing (Y.presheaf.stalk ((𝔸(n; Y) ↘ Y) z))] (𝕜 : Type*) [Field 𝕜]
    [Algebra 𝕜 (Y.presheaf.stalk ((𝔸(n; Y) ↘ Y) z))]
    [∀ (S : Type u) [CommRing S], Subsingleton (𝕜 →+* S)]
    {P : Ideal (Y.presheaf.stalk ((𝔸(n; Y) ↘ Y) z))} (C : LogChart _ P)
    (P' : Ideal (𝔸(n; Y).presheaf.stalk z))
    (hP' : P'.radical = (P.map ((𝔸(n; Y) ↘ Y).stalkMap z).hom *
      Ideal.span {∏ v, 𝔸(n; Y).presheaf.germ ⊤ z trivial (AffineSpace.coord Y v)}).radical) :
    IsLogRegular (𝔸(n; Y).presheaf.stalk z) P' := by
  let := (affineSpaceStalkHom z).toAlgebra
  have : IsLocalization.AtPrime (𝔸(n; Y).presheaf.stalk z)
      ((maximalIdeal _).comap (affineSpaceStalkHom z)) := isLocalization_stalk_affineSpace z
  refine C.isLogRegular_localization_mvPolynomial 𝕜
    (𝔓 := (maximalIdeal _).comap (affineSpaceStalkHom z)) (fun x hx => ?_) P' ?_
  · rw [Ideal.mem_comap, affineSpaceStalkHom_C]
    exact map_nonunit _ x hx
  · have h1 : (algebraMap (MvPolynomial n _) (𝔸(n; Y).presheaf.stalk z)).comp MvPolynomial.C =
        ((𝔸(n; Y) ↘ Y).stalkMap z).hom :=
      RingHom.ext fun x => affineSpaceStalkHom_C z x
    rw [h1, RingHom.algebraMap_toAlgebra, map_prod]
    simpa using hP'

/-- Statement P(a2) along an isomorphism `e : W ≅ 𝔸(n; V)`, with the chart at the image of `e(w)` in `V`. The ring map `𝒪_{V,p(w)}[t] → 𝒪_{W,w}` is `affineSpaceStalkHom` followed by the isomorphism of local rings of `e`. -/
private theorem isLogRegular_stalk_of_iso_aux [Fintype n] {W V : Scheme.{u}} (e : W ≅ 𝔸(n; V))
    (w : W) [IsNoetherianRing (V.presheaf.stalk ((𝔸(n; V) ↘ V) (e.hom w)))] (𝕜 : Type*) [Field 𝕜]
    [Algebra 𝕜 (V.presheaf.stalk ((𝔸(n; V) ↘ V) (e.hom w)))]
    [∀ (S : Type u) [CommRing S], Subsingleton (𝕜 →+* S)]
    {P : Ideal (V.presheaf.stalk ((𝔸(n; V) ↘ V) (e.hom w)))} (C : LogChart _ P)
    (P' : Ideal (W.presheaf.stalk w))
    (hP' : P'.radical = (P.map ((e.hom.stalkMap w).hom.comp ((𝔸(n; V) ↘ V).stalkMap (e.hom w)).hom) *
      Ideal.span {∏ v, W.presheaf.germ ⊤ w trivial (e.hom.appTop (AffineSpace.coord V v))}).radical) :
    IsLogRegular (W.presheaf.stalk w) P' := by
  let ψ := (e.hom.stalkMap w).hom.comp (affineSpaceStalkHom (e.hom w))
  let := ψ.toAlgebra
  have : IsLocalization.AtPrime (W.presheaf.stalk w) ((maximalIdeal _).comap ψ) := by
    refine isLocalization_atPrime_of_ringEquiv (RingEquiv.refl _)
      (asIso (e.hom.stalkMap w)).commRingCatIsoToRingEquiv.symm ψ (affineSpaceStalkHom (e.hom w))
      (fun a => ?_) (isLocalization_stalk_affineSpace (e.hom w))
    rw [RingEquiv.symm_apply_eq]
    rfl
  have hC (x) : ψ (MvPolynomial.C x) = e.hom.stalkMap w (((𝔸(n; V) ↘ V).stalkMap (e.hom w)) x) := by
    simp only [ψ, RingHom.comp_apply, affineSpaceStalkHom_C]
  have hX (v : n) : ψ (MvPolynomial.X v) =
      W.presheaf.germ ⊤ w trivial (e.hom.appTop (AffineSpace.coord V v)) := by
    simp only [ψ, RingHom.comp_apply, affineSpaceStalkHom_X]
    exact Scheme.Hom.germ_stalkMap_apply e.hom ⊤ w trivial _
  refine C.isLogRegular_localization_mvPolynomial 𝕜 (𝔓 := (maximalIdeal _).comap ψ)
    (fun x hx => ?_) P' ?_
  · rw [Ideal.mem_comap, hC]
    exact map_nonunit _ _ (map_nonunit _ x hx)
  · have h1 : (algebraMap (MvPolynomial n _) (W.presheaf.stalk w)).comp MvPolynomial.C =
        (e.hom.stalkMap w).hom.comp ((𝔸(n; V) ↘ V).stalkMap (e.hom w)).hom :=
      RingHom.ext fun x => hC x
    rw [h1, RingHom.algebraMap_toAlgebra, map_prod]
    simpa only [hX] using hP'

/-- **Statement P(a2) along an isomorphism with an affine space.** Let `e : W ≅ 𝔸(n; V)` be an isomorphism, `p : W ⟶ V` its composite with the projection and `w ∈ W`, with `𝒪_{V,p(w)}` Noetherian, log regular for an ideal `P` and containing a field `𝕜` with only one ring map to each ring. Then the local ring of `W` at `w` is log regular for every ideal `P'` with `√P' = √(P 𝒪 · ∏_v t_v)`, where `t_v` is the pullback along `e` of the coordinate `t_v`. The ring map `𝒪_{V,p(w)}[t] → 𝒪_{W,w}` is `affineSpaceStalkHom` followed by the isomorphism of local rings of `e`, so the local ring of `W` is a localization of `𝒪_{V,p(w)}[t]` as in `isLocalization_stalk_affineSpace`. -/
theorem isLogRegular_stalk_of_iso [Fintype n] {W V : Scheme.{u}} (e : W ≅ 𝔸(n; V)) {p : W ⟶ V}
    (hp : e.hom ≫ 𝔸(n; V) ↘ V = p) (w : W) [IsNoetherianRing (V.presheaf.stalk (p w))]
    (𝕜 : Type*) [Field 𝕜] [Algebra 𝕜 (V.presheaf.stalk (p w))]
    [∀ (S : Type u) [CommRing S], Subsingleton (𝕜 →+* S)]
    {P : Ideal (V.presheaf.stalk (p w))} (C : LogChart _ P) (P' : Ideal (W.presheaf.stalk w))
    (hP' : P'.radical = (P.map (p.stalkMap w).hom *
      Ideal.span {∏ v, W.presheaf.germ ⊤ w trivial (e.hom.appTop (AffineSpace.coord V v))}).radical) :
    IsLogRegular (W.presheaf.stalk w) P' := by
  subst hp
  have : IsNoetherianRing (V.presheaf.stalk ((𝔸(n; V) ↘ V) (e.hom w))) :=
    ‹IsNoetherianRing (V.presheaf.stalk ((e.hom ≫ 𝔸(n; V) ↘ V) w))›
  let : Algebra 𝕜 (V.presheaf.stalk ((𝔸(n; V) ↘ V) (e.hom w))) :=
    ‹Algebra 𝕜 (V.presheaf.stalk ((e.hom ≫ 𝔸(n; V) ↘ V) w))›
  refine isLogRegular_stalk_of_iso_aux e w 𝕜 C P' ?_
  rw [Scheme.Hom.stalkMap_comp] at hP'
  exact hP'

/-- **Statement P(a2) for a base change of an affine space.** Let `p : W ⟶ V` be a base change of the projection `𝔸(n; Z) ⟶ Z` along `g : V ⟶ Z`, with `a : W ⟶ 𝔸(n; Z)` the other projection, and `w ∈ W`, with `𝒪_{V,p(w)}` Noetherian, log regular for an ideal `P` and containing a field `𝕜` with only one ring map to each ring. Then the local ring of `W` at `w` is log regular for every ideal `P'` with `√P' = √(P 𝒪 · ∏_v t_v)`, where `t_v` is the pullback along `a` of the coordinate `t_v`. This is `isLogRegular_stalk_of_iso` for the isomorphism of `W` with `𝔸(n; V)` over `V`. -/
theorem isLogRegular_stalk_of_isPullback [Fintype n] {W V Z : Scheme.{u}} {a : W ⟶ 𝔸(n; Z)}
    {p : W ⟶ V} {g : V ⟶ Z} (h : IsPullback a p (𝔸(n; Z) ↘ Z) g) (w : W)
    [IsNoetherianRing (V.presheaf.stalk (p w))] (𝕜 : Type*) [Field 𝕜]
    [Algebra 𝕜 (V.presheaf.stalk (p w))] [∀ (S : Type u) [CommRing S], Subsingleton (𝕜 →+* S)]
    {P : Ideal (V.presheaf.stalk (p w))} (C : LogChart _ P) (P' : Ideal (W.presheaf.stalk w))
    (hP' : P'.radical = (P.map (p.stalkMap w).hom *
      Ideal.span {∏ v, W.presheaf.germ ⊤ w trivial (a.appTop (AffineSpace.coord Z v))}).radical) :
    IsLogRegular (W.presheaf.stalk w) P' := by
  refine isLogRegular_stalk_of_iso (h.isoIsPullback _ _ (AffineSpace.isPullback_map g))
    (h.isoIsPullback_hom_snd _ _ _) w 𝕜 C P' ?_
  have hc (v : n) : (h.isoIsPullback _ _ (AffineSpace.isPullback_map g)).hom.appTop
      (AffineSpace.coord V v) = a.appTop (AffineSpace.coord Z v) := by
    rw [← AffineSpace.map_appTop_coord g v, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop,
      h.isoIsPullback_hom_fst]
  simpa only [hc] using hP'

/-- The ring map `𝒪_{V,p(w)}[t_v : v ∈ n] → 𝒪_{W,w}` for maps `a : W ⟶ 𝔸(n; Z)` and `p : W ⟶ V`: the map of local rings of `p`, and `t_v ↦ a^* t_v`. -/
noncomputable def pullbackStalkHom {W V Z : Scheme.{u}} (a : W ⟶ 𝔸(n; Z)) (p : W ⟶ V) (w : W) :
    MvPolynomial n (V.presheaf.stalk (p w)) →+* W.presheaf.stalk w :=
  MvPolynomial.eval₂Hom (p.stalkMap w).hom
    fun v => W.presheaf.germ ⊤ w trivial (a.appTop (AffineSpace.coord Z v))

@[simp]
theorem pullbackStalkHom_C {W V Z : Scheme.{u}} (a : W ⟶ 𝔸(n; Z)) (p : W ⟶ V) (w : W)
    (x : V.presheaf.stalk (p w)) :
    pullbackStalkHom a p w (MvPolynomial.C x) = (p.stalkMap w).hom x :=
  MvPolynomial.eval₂Hom_C _ _ _

@[simp]
theorem pullbackStalkHom_X {W V Z : Scheme.{u}} (a : W ⟶ 𝔸(n; Z)) (p : W ⟶ V) (w : W) (v : n) :
    pullbackStalkHom a p w (MvPolynomial.X v) =
      W.presheaf.germ ⊤ w trivial (a.appTop (AffineSpace.coord Z v)) :=
  MvPolynomial.eval₂Hom_X' _ _ _

/-- The local ring of `W` at `w` along an isomorphism `e : W ≅ 𝔸(n; V)` over `V` is the localization of `𝒪_{V,p(w)}[t]` at the inverse image of its maximal ideal. -/
private theorem isLocalization_stalk_of_iso {W V : Scheme.{u}} (e : W ≅ 𝔸(n; V)) {p : W ⟶ V}
    (hp : e.hom ≫ 𝔸(n; V) ↘ V = p) (w : W) :
    letI := (pullbackStalkHom e.hom p w).toAlgebra
    IsLocalization.AtPrime (W.presheaf.stalk w)
      ((maximalIdeal _).comap (pullbackStalkHom e.hom p w)) := by
  subst hp
  have h (a : MvPolynomial n (V.presheaf.stalk ((e.hom ≫ 𝔸(n; V) ↘ V) w))) :
      pullbackStalkHom e.hom (e.hom ≫ 𝔸(n; V) ↘ V) w a =
        (e.hom.stalkMap w).hom (affineSpaceStalkHom (e.hom w) a) := by
    induction a using MvPolynomial.induction_on with
    | C x =>
      refine (pullbackStalkHom_C _ _ _ x).trans ?_
      refine (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
        (Scheme.Hom.stalkMap_comp e.hom (𝔸(n; V) ↘ V) w)) x).trans ?_
      exact congrArg (e.hom.stalkMap w).hom (affineSpaceStalkHom_C (e.hom w) x).symm
    | add f g hf hg =>
      exact ((map_add _ f g).trans (congrArg₂ (· + ·) hf hg)).trans
        ((congrArg (e.hom.stalkMap w).hom (map_add (affineSpaceStalkHom (e.hom w)) f g)).trans
          (map_add _ _ _)).symm
    | mul_X f v hf =>
      refine ((map_mul _ f (MvPolynomial.X v)).trans (congrArg₂ (· * ·) hf
        ((pullbackStalkHom_X _ _ _ v).trans ?_))).trans
        ((congrArg (e.hom.stalkMap w).hom (map_mul (affineSpaceStalkHom (e.hom w)) f
          (MvPolynomial.X v))).trans (map_mul _ _ _)).symm
      refine (Scheme.Hom.germ_stalkMap_apply e.hom ⊤ w trivial _).symm.trans ?_
      exact congrArg (e.hom.stalkMap w).hom (affineSpaceStalkHom_X (e.hom w) v).symm
  refine isLocalization_atPrime_of_ringEquiv (RingEquiv.refl _)
    (asIso (e.hom.stalkMap w)).commRingCatIsoToRingEquiv.symm _ (affineSpaceStalkHom (e.hom w))
    (fun a => ?_) (isLocalization_stalk_affineSpace (e.hom w))
  exact (RingEquiv.symm_apply_eq _).2 (h a)

/-- **The local rings of a base change of an affine space.** Let `p : W ⟶ V` be a base change of the projection `𝔸(n; Z) ⟶ Z` along `g : V ⟶ Z`, with `a : W ⟶ 𝔸(n; Z)` the other projection. Then the local ring of `W` at `w` is the localization of `𝒪_{V,p(w)}[t_v : v ∈ n]` at the inverse image of its maximal ideal, by the ring map `pullbackStalkHom a p w`. -/
theorem isLocalization_stalk_of_isPullback {W V Z : Scheme.{u}} {a : W ⟶ 𝔸(n; Z)}
    {p : W ⟶ V} {g : V ⟶ Z} (h : IsPullback a p (𝔸(n; Z) ↘ Z) g) (w : W) :
    letI := (pullbackStalkHom a p w).toAlgebra
    IsLocalization.AtPrime (W.presheaf.stalk w)
      ((maximalIdeal _).comap (pullbackStalkHom a p w)) := by
  have hc (v : n) : (h.isoIsPullback _ _ (AffineSpace.isPullback_map g)).hom.appTop
      (AffineSpace.coord V v) = a.appTop (AffineSpace.coord Z v) := by
    rw [← AffineSpace.map_appTop_coord g v, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop,
      h.isoIsPullback_hom_fst]
  have he : pullbackStalkHom a p w =
      pullbackStalkHom (h.isoIsPullback _ _ (AffineSpace.isPullback_map g)).hom p w :=
    MvPolynomial.ringHom_ext
      (fun x => (pullbackStalkHom_C _ _ _ x).trans (pullbackStalkHom_C _ _ _ x).symm) fun v => by
      rw [pullbackStalkHom_X, pullbackStalkHom_X, hc]
  rw [he]
  exact isLocalization_stalk_of_iso _ (h.isoIsPullback_hom_snd _ _ _) w

/-- **Statement P(a2) for a base change of an affine space, with the monomials of the chart.** In the setting of `isLogRegular_stalk_of_isPullback`, the local ring of `W` at `w` has a log chart for `P'` whose monomials are the images under `pullbackStalkHom a p w` of the products `e^c G` of a monomial `e^c` of `C` and a monomial `G` in the `t_v`. -/
theorem exists_logChart_stalk_of_isPullback [Fintype n] {W V Z : Scheme.{u}} {a : W ⟶ 𝔸(n; Z)}
    {p : W ⟶ V} {g : V ⟶ Z} (h : IsPullback a p (𝔸(n; Z) ↘ Z) g) (w : W)
    [IsNoetherianRing (V.presheaf.stalk (p w))] (𝕜 : Type*) [Field 𝕜]
    [Algebra 𝕜 (V.presheaf.stalk (p w))] [∀ (S : Type u) [CommRing S], Subsingleton (𝕜 →+* S)]
    {P : Ideal (V.presheaf.stalk (p w))} (C : LogChart _ P) (P' : Ideal (W.presheaf.stalk w))
    (hP' : P'.radical = (P.map (p.stalkMap w).hom *
      Ideal.span {∏ v, W.presheaf.germ ⊤ w trivial (a.appTop (AffineSpace.coord Z v))}).radical) :
    ∃ C' : LogChart (W.presheaf.stalk w) P', ∀ a' : C'.monoid,
      ∃ (c : C.monoid) (G : MvPolynomial n (V.presheaf.stalk (p w))),
        G ∈ Submonoid.closure (Set.range MvPolynomial.X) ∧
          C'.mono a' = pullbackStalkHom a p w (MvPolynomial.C (C.mono c) * G) := by
  let := (pullbackStalkHom a p w).toAlgebra
  have := isLocalization_stalk_of_isPullback h w
  refine C.exists_logChart_localization_mvPolynomial 𝕜
    (𝔓 := (maximalIdeal _).comap (pullbackStalkHom a p w)) (fun x hx => ?_) P' ?_
  · rw [Ideal.mem_comap, pullbackStalkHom_C]
    exact map_nonunit _ x hx
  · have h1 : (algebraMap (MvPolynomial n _) (W.presheaf.stalk w)).comp MvPolynomial.C =
        (p.stalkMap w).hom :=
      RingHom.ext fun x => pullbackStalkHom_C a p w x
    rw [h1, RingHom.algebraMap_toAlgebra, map_prod]
    simpa using hP'

end Singularity
