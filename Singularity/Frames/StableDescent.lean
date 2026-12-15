/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.FrameSliceStable
import Singularity.Frames.StableLiftFrame
import Singularity.Link.Models
import Singularity.Scheme.GenericPoints
import Singularity.Scheme.NormalizedBlowupIso

/-!
# The function field of a normalized blowup, and stability from the blowup

This file is part 1 of item PC.4s.3c of the route change for Statement P on issue #1432 (pieces c1 and c2 of the plan). Parts 3a and 3b take a map `ι : K(X) → K(Z)` along a normalized blowup `ρ : Z ⟶ X`, compatible with the maps of local rings, and ring maps `θ^Z : K(Z) → K(Z)⟦T⟧` with `θ^Z ∘ ι = map ι ∘ θ` and constant term the identity, as hypotheses. Here they are constructed, and stability of an ideal of `X` is read off on `Z`.

## The function field map

A morphism `ρ : Z ⟶ X` of integral schemes that preserves generic points maps the generic point of `Z` to the generic point of `X`. The map `ι : K(X) → K(Z)` is the map of stalks at the generic point (`functionFieldMap`), and it extends the maps of local rings at every point (`functionFieldMap_comp_algebraMap`). If `ρ` is an isomorphism over an open set that contains the generic point of `X`, the map of stalks at the generic point of `Z` is an isomorphism, so `ι` is bijective. A normalized blowup along an ideal with nowhere dense support is an isomorphism over the complement of the support (`IsNormalizedBlowup.isIso_restrict_supportCompl`), which gives `IsNormalizedBlowup.functionFieldEquiv`. A ring map `θ : K → K⟦T⟧` is carried along a ring isomorphism `e : K ≃ L` to `liftSeries e θ = map e ∘ θ ∘ e⁻¹`.

## Stability from the blowup

Let `ρ` be a normalized blowup along a stable ideal `s`, and `J` an invariant ideal with support in the support of `π`. Suppose that for every flow `θ_i`, integral of level `N`, its lift `θ^Z_i` satisfies, at every point `z` of `Z` over `x` with `π_x = (g)`, every germ `F` of `J 𝒪_{Z,z}` and every `m ≥ 1`: `g^(N m) θ^Z_{i,m}(F)` lies in `𝒪_{Z,z}` and is integral over `J 𝒪_{Z,z}`. Then `J` is stable (`LinkFrame.isStable_of_lift`). A point `w` of the link of `X` is the restriction of a point `v` of the link of `Z` (Theorem 7.3.5, `LinkPoint.comap_surjective`), since `ρ` is proper and an isomorphism off the support of `s`. At `v` the hypothesis gives `|θ^Z_{i,m}(F)|_v e^(-N m) ≤ |J 𝒪_Z|_v = |J|_w`, and `θ^Z_{i,m}(F) = ι(θ_{i,m}(f))` for `F` the image of `f`. The bound descends to `w` (`BethPoint.NormLE.of_comap_mul`), since `θ_{i,m}(f)` has some bound at `w`: `g^(N m) θ_{i,m}(f)` is regular at `x`.

## Main results

* `Singularity.apply_genericPoint_of_preservesGenericPoints`: a morphism of integral schemes that preserves generic points maps the generic point to the generic point.
* `Singularity.isIso_stalkMap_of_isIso_morphismRestrict`: a morphism that is an isomorphism over `U` is an isomorphism on the stalks at the points over `U`.
* `Singularity.functionFieldMap`, `Singularity.functionFieldMap_comp_algebraMap`, `Singularity.bijective_functionFieldMap`: the map of function fields.
* `Singularity.IsNormalizedBlowup.functionFieldEquiv`: the function fields of a normalized blowup and of its target are isomorphic, compatibly with the local rings.
* `Singularity.liftSeries`, `Singularity.liftSeries_apply`, `Singularity.constantCoeff_liftSeries`: the transport of a ring map into power series.
* `Singularity.LinkFrame.isStable_of_lift`: stability of an ideal of a link frame from integral closure memberships on a normalized blowup along a stable ideal.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory PowerSeries

universe u

namespace Singularity

section FunctionField

variable {X Z : Scheme.{u}}

/-- A morphism of integral schemes that preserves generic points maps the generic point of the source to the generic point of the target. -/
theorem apply_genericPoint_of_preservesGenericPoints [IsIntegral X] [IsIntegral Z] {ρ : Z ⟶ X}
    (h : PreservesGenericPoints ρ) : ρ (genericPoint Z) = genericPoint X := by
  have h1 := h (genericPoint Z) (by
    rw [irreducibleComponents_eq_singleton, Set.mem_singleton_iff]
    exact (genericPoint_spec Z).def)
  rw [irreducibleComponents_eq_singleton, Set.mem_singleton_iff] at h1
  exact (isGenericPoint_def.2 h1).eq (genericPoint_spec X)

/-- A morphism that is an isomorphism over `U` is an isomorphism on the stalks at the points over `U`: `f⁻¹(U) ⟶ Y ⟶ X` is an open immersion, and so is `f⁻¹(U) ⟶ Y`. -/
theorem isIso_stalkMap_of_isIso_morphismRestrict {Y : Scheme.{u}} (f : Y ⟶ X) (U : X.Opens)
    [IsIso (f ∣_ U)] {y : Y} (hy : f y ∈ U) : IsIso (f.stalkMap y) := by
  have : IsOpenImmersion ((f ⁻¹ᵁ U).ι ≫ f) := by
    rw [← morphismRestrict_ι]
    infer_instance
  have h1 := (IsOpenImmersion.iff_isIso_stalkMap.1 this).2 ⟨y, hy⟩
  have e := Scheme.Hom.stalkMap_comp (f ⁻¹ᵁ U).ι f ⟨y, hy⟩
  have h2 : IsIso (f.stalkMap ((f ⁻¹ᵁ U).ι ⟨y, hy⟩) ≫ (f ⁻¹ᵁ U).ι.stalkMap ⟨y, hy⟩) := e ▸ h1
  have : IsIso ((f ⁻¹ᵁ U).ι.stalkMap ⟨y, hy⟩) :=
    (IsOpenImmersion.iff_isIso_stalkMap.1 inferInstance).2 _
  exact IsIso.of_isIso_comp_right (f.stalkMap ((f ⁻¹ᵁ U).ι ⟨y, hy⟩))
    ((f ⁻¹ᵁ U).ι.stalkMap ⟨y, hy⟩)

/-- The map of stalks along the specialization `x ⤳ y` given by an equality `x = y` is bijective. -/
theorem bijective_stalkSpecializes_of_eq {x y : X} (h : x = y) :
    Function.Bijective (X.presheaf.stalkSpecializes (specializes_of_eq h)).hom := by
  subst h
  rw [TopCat.Presheaf.stalkSpecializes_refl]
  exact ConcreteCategory.bijective_of_isIso (𝟙 _)

variable [IsIntegral X] [IsIntegral Z]

/-- The map `K(X) → K(Z)` of function fields along a morphism `ρ : Z ⟶ X` that maps the generic point to the generic point: the map of stalks at the generic point of `Z`. -/
noncomputable def functionFieldMap {ρ : Z ⟶ X} (h : ρ (genericPoint Z) = genericPoint X) :
    X.functionField →+* Z.functionField :=
  (X.presheaf.stalkSpecializes (specializes_of_eq h) ≫ ρ.stalkMap (genericPoint Z)).hom

/-- The map of function fields extends the map of local rings at every point. -/
theorem functionFieldMap_comp_algebraMap {ρ : Z ⟶ X}
    (h : ρ (genericPoint Z) = genericPoint X) (z : Z) :
    (functionFieldMap h).comp (algebraMap (X.presheaf.stalk (ρ z)) X.functionField) =
      (algebraMap (Z.presheaf.stalk z) Z.functionField).comp (ρ.stalkMap z).hom := by
  simp only [functionFieldMap, RingHom.algebraMap_toAlgebra, ← CommRingCat.hom_comp]
  rw [TopCat.Presheaf.stalkSpecializes_comp_assoc]
  exact congrArg CommRingCat.Hom.hom (Scheme.Hom.stalkSpecializes_stalkMap ρ _ _ _)

/-- The map of function fields extends the map of local rings at every point, elementwise. -/
theorem functionFieldMap_algebraMap {ρ : Z ⟶ X}
    (h : ρ (genericPoint Z) = genericPoint X) (z : Z) (f : X.presheaf.stalk (ρ z)) :
    functionFieldMap h (algebraMap _ X.functionField f) =
      algebraMap _ Z.functionField ((ρ.stalkMap z).hom f) :=
  DFunLike.congr_fun (functionFieldMap_comp_algebraMap h z) f

/-- If the map of stalks at the generic point of `Z` is an isomorphism, the map of function fields is bijective. -/
theorem bijective_functionFieldMap {ρ : Z ⟶ X} (h : ρ (genericPoint Z) = genericPoint X)
    [IsIso (ρ.stalkMap (genericPoint Z))] : Function.Bijective (functionFieldMap h) :=
  (ConcreteCategory.bijective_of_isIso (ρ.stalkMap (genericPoint Z))).comp
    (bijective_stalkSpecializes_of_eq h)

variable [IsLocallyNoetherian X] {ρ : Z ⟶ X}
  {I : X.IdealSheafData}

/-- A normalized blowup maps the generic point to the generic point. -/
theorem IsNormalizedBlowup.apply_genericPoint (hρ : IsNormalizedBlowup ρ I) :
    ρ (genericPoint Z) = genericPoint X :=
  apply_genericPoint_of_preservesGenericPoints hρ.preservesGenericPoints

/-- A normalized blowup `ρ` of an integral locally Noetherian scheme with integrally closed local rings, along an ideal with nowhere dense support, is an isomorphism on the stalks at the generic point of `Z`: the generic point of `X` lies off the support, over which `ρ` is an isomorphism. -/
theorem IsNormalizedBlowup.isIso_stalkMap_genericPoint
    (hX : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    (hI : IsNowhereDense (I.support : Set X)) (hρ : IsNormalizedBlowup ρ I) :
    IsIso (ρ.stalkMap (genericPoint Z)) := by
  have := hρ.isIso_restrict_supportCompl hX
  refine isIso_stalkMap_of_isIso_morphismRestrict ρ (supportCompl I) ?_
  rw [hρ.apply_genericPoint]
  refine notMem_of_isNowhereDense_of_closure_mem_irreducibleComponents ?_ I.support.isClosed hI
  rw [irreducibleComponents_eq_singleton, Set.mem_singleton_iff]
  exact (genericPoint_spec X).def

/-- The isomorphism `K(X) ≅ K(Z)` of function fields along a normalized blowup `ρ : Z ⟶ X` of an integral locally Noetherian scheme with integrally closed local rings, along an ideal with nowhere dense support. It extends the maps of local rings (`IsNormalizedBlowup.functionFieldEquiv_algebraMap`). -/
noncomputable def IsNormalizedBlowup.functionFieldEquiv
    (hX : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    (hI : IsNowhereDense (I.support : Set X)) (hρ : IsNormalizedBlowup ρ I) :
    X.functionField ≃+* Z.functionField :=
  have := hρ.isIso_stalkMap_genericPoint hX hI
  RingEquiv.ofBijective (functionFieldMap hρ.apply_genericPoint)
    (bijective_functionFieldMap hρ.apply_genericPoint)

/-- The isomorphism of function fields of a normalized blowup extends the maps of local rings. -/
theorem IsNormalizedBlowup.functionFieldEquiv_comp_algebraMap
    (hX : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    (hI : IsNowhereDense (I.support : Set X)) (hρ : IsNormalizedBlowup ρ I) (z : Z) :
    (hρ.functionFieldEquiv hX hI : X.functionField →+* Z.functionField).comp
        (algebraMap (X.presheaf.stalk (ρ z)) X.functionField) =
      (algebraMap (Z.presheaf.stalk z) Z.functionField).comp (ρ.stalkMap z).hom :=
  functionFieldMap_comp_algebraMap hρ.apply_genericPoint z

/-- The isomorphism of function fields of a normalized blowup extends the maps of local rings, elementwise. -/
theorem IsNormalizedBlowup.functionFieldEquiv_algebraMap
    (hX : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    (hI : IsNowhereDense (I.support : Set X)) (hρ : IsNormalizedBlowup ρ I) (z : Z)
    (f : X.presheaf.stalk (ρ z)) :
    hρ.functionFieldEquiv hX hI (algebraMap _ X.functionField f) =
      algebraMap _ Z.functionField ((ρ.stalkMap z).hom f) :=
  functionFieldMap_algebraMap hρ.apply_genericPoint z f

end FunctionField

section LiftSeries

variable {K L : Type*} [CommRing K] [CommRing L]

/-- The transport `map e ∘ θ ∘ e⁻¹ : L → L⟦T⟧` of a ring map `θ : K → K⟦T⟧` along a ring isomorphism `e : K ≃ L`. -/
noncomputable def liftSeries (e : K ≃+* L) (θ : K →+* PowerSeries K) : L →+* PowerSeries L :=
  (PowerSeries.map (e : K →+* L)).comp (θ.comp (e.symm : L →+* K))

/-- The transported map extends `θ`: `θ^L(e q) = map e (θ q)`. -/
theorem liftSeries_apply (e : K ≃+* L) (θ : K →+* PowerSeries K) (q : K) :
    liftSeries e θ (e q) = PowerSeries.map (e : K →+* L) (θ q) := by
  simp [liftSeries]

/-- The transported map has constant term the identity if `θ` has. -/
theorem constantCoeff_liftSeries (e : K ≃+* L) {θ : K →+* PowerSeries K}
    (hθ : ∀ q, constantCoeff (θ q) = q) (q : L) : constantCoeff (liftSeries e θ q) = q := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  simp [liftSeries, coeff_map, coeff_zero_eq_constantCoeff_apply, hθ]

end LiftSeries

namespace LinkFrame

variable {k : Type u} [Field k] {A : LinkFrame.{u} k}

/-- **Stability from a normalized blowup** (item PC.4s.3c, piece c2). Let `ρ : Z ⟶ X` be a normalized blowup along a stable ideal `s`, `ι : K(X) → K(Z)` a map that extends the maps of local rings, and `θ^Z_i` ring maps with `θ^Z_i ∘ ι = map ι ∘ θ_i`. Let `J` be invariant with support in the support of `π`. Suppose that every flow `θ_i` is integral of some level `N` for which, at every point `z` over a point `x` at which `θ_i` is read with `π_x = (g)`, every germ `F` of `J 𝒪_{Z,z}` and every `m ≥ 1`, the function `g^(N m) θ^Z_{i,m}(F)` lies in `𝒪_{Z,z}` and is integral over `J 𝒪_{Z,z}`. Then `J` is stable.

A point `w` of the link of `X` is the restriction of a point `v` of the link of `Z` (Theorem 7.3.5). At `v` the hypothesis gives the stability bound for `θ^Z_{i,m}(F) = ι(θ_{i,m}(f))`, and it descends to `w`, where `θ_{i,m}(f)` has a bound since `g^(N m) θ_{i,m}(f)` is regular. -/
theorem isStable_of_lift {s : A.X.IdealSheafData} (hs : A.IsStable s) {Z : Scheme.{u}}
    [IsIntegral Z] {ρ : Z ⟶ A.X} (hρ : IsNormalizedBlowup ρ s)
    (ι : A.X.functionField →+* Z.functionField)
    (hι : ∀ z, ι.comp (algebraMap (A.X.presheaf.stalk (ρ z)) A.X.functionField) =
      (algebraMap (Z.presheaf.stalk z) Z.functionField).comp (ρ.stalkMap z).hom)
    (θ : Fin A.chainLength → Z.functionField →+* PowerSeries Z.functionField)
    (hθ : ∀ i q, θ i (ι q) = PowerSeries.map ι (A.flow i q)) {J : A.X.IdealSheafData}
    (hinv : A.IsInvariant J) (hsupp : (J.support : Set A.X) ⊆ A.boundary.support)
    (H : ∀ i, ∃ N, A.IsIntegralFlow i N ∧ ∀ (z : Z), ρ z ∈ A.Dom i →
      ∀ (g : A.X.presheaf.stalk (ρ z)), stalkIdeal A.boundary (ρ z) = Ideal.span {g} →
        ∀ F ∈ pullbackIdealAt ρ J z,
        ∀ m : ℕ, 0 < m → ∃ y, algebraMap _ Z.functionField y =
          algebraMap _ _ ((ρ.stalkMap z).hom g) ^ (N * m) * coeff m (θ i (algebraMap _ _ F)) ∧
            IsIntegralOverIdeal (pullbackIdealAt ρ J z) y) :
    A.IsStable J := by
  refine ⟨hinv, hsupp, OnDomain.of_mem fun i w hd f hf m hm => ?_⟩
  obtain ⟨N, hN, HN⟩ := H i
  have : LocallyOfFiniteType A.toBase := IsVariety.finiteType
  have : IsLocallyNoetherian A.X := LocallyOfFiniteType.isLocallyNoetherian A.toBase
  have := hρ.isProper
  have := hρ.isIso_restrict_supportCompl A.isIntegrallyClosed
  obtain ⟨v, rfl⟩ := LinkPoint.comap_surjective ρ (U := supportCompl s) (π := A.boundary)
    (fun x hx => show x ∈ (s.support : Set A.X)ᶜ from fun hxs => hx (hs.2.1 hxs)) w
  obtain ⟨g, -, hg⟩ := A.boundary_invertible (LinkPoint.comap ρ v).centre
  have hg' : stalkIdeal A.boundary (ρ v.centre) = Ideal.span {(g : A.X.presheaf.stalk (ρ v.centre))} :=
    hg
  have hgZ : stalkIdeal (A.boundary.comap ρ) v.centre =
      Ideal.span {(ρ.stalkMap v.centre).hom g} := by
    rw [stalkIdeal_comap, pullbackIdealAt, hg']
    exact (Ideal.map_span _ _).trans (congrArg Ideal.span Set.image_singleton)
  have hι' : ι (algebraMap (A.X.presheaf.stalk (LinkPoint.comap ρ v).centre) _ f) =
      algebraMap _ Z.functionField ((ρ.stalkMap v.centre).hom f) :=
    DFunLike.congr_fun (hι v.centre) f
  -- The bound at `v`.
  have h1 := IsIntegralFlow.normLE_coeff_lift_of_isIntegralOverIdeal (A := A) v hgZ (θ i) (N := N)
    (J.comap ρ) (fun F hF m hm => by
      rw [stalkIdeal_comap] at hF ⊢
      exact HN v.centre (mem_dom_iff.2 hd) g hg' F hF m hm)
    (F := (ρ.stalkMap v.centre).hom f)
    (by rw [stalkIdeal_comap]; exact Ideal.mem_map_of_mem _ hf) hm
  have h1' : v.NormLE (ι (coeff m (A.flow i (algebraMap _ _ f))))
      ((LinkPoint.comap ρ v).idealNorm J / Real.exp (-N) ^ m) := by
    rw [LinkPoint.idealNorm_comap, ← coeff_map, ← hθ, hι']
    exact h1
  -- Some bound at `w`.
  obtain ⟨r, hr⟩ := hN.2 (LinkPoint.comap ρ v).centre hd g hg f m
  have hw : 0 < (LinkPoint.comap ρ v).seminorm (g ^ (N * m)) := by
    rw [map_pow, (LinkPoint.comap ρ v).seminorm_eq_exp_of_stalkIdeal_eq hg]
    exact pow_pos (Real.exp_pos _) _
  have h₀ : (LinkPoint.comap ρ v).NormLE (coeff m (A.flow i (algebraMap _ _ f)))
      ((LinkPoint.comap ρ v).seminorm r / (LinkPoint.comap ρ v).seminorm (g ^ (N * m))) :=
    ⟨r, g ^ (N * m), hw, by rw [hr, map_pow, mul_comm], by rw [div_mul_cancel₀ _ hw.ne']⟩
  have h2 := BethPoint.NormLE.of_comap_mul (hι v.centre) h₀ (s := 1) (by rw [map_one]; exact one_pos)
    (c := (LinkPoint.comap ρ v).idealNorm J / Real.exp (-N) ^ m) (by rw [map_one, mul_one]; exact h1')
  rw [map_one, div_one] at h2
  rw [hN.1]
  exact h2

end LinkFrame

end Singularity
