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

## Main results

* `Singularity.isLocalization_stalk_affineSpace`: the local ring of `𝔸(n; Y)` at `z` is a localization of `𝒪_{Y,y}[t]`.
* `Singularity.isLogRegular_stalk_affineSpace`: it is log regular for `√(P 𝒪 · ∏_v t_v)` if `𝒪_{Y,y}` is log regular for `P`.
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

end Singularity
