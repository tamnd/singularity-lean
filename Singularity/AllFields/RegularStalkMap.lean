/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.Restrict
import Singularity.Algebra.SeparableRegular
import Singularity.AllFields.FieldOfDefinition
import Singularity.Scheme.IdealComap

/-!
# Regular stalk maps and the scheme form of Appendix A.6.3

This file reduces the scheme form of Appendix A.6.3 of the handbook (`Singularity.SeparableGeometricallyRegular`) to a statement about local rings. A local homomorphism `φ : R → S` of local rings satisfies `RegularParametersAscend φ` if `R` is regular exactly when `S` is, and the image of a regular system of parameters of `R` has as many elements and extends to a regular system of parameters of `S`. If each stalk map of a morphism of schemes `q : X ⟶ Y` has this property, then `q` preserves the singular locus, `Sing X = q⁻¹(Sing Y)`, and the inverse image of a divisor with simple normal crossings has simple normal crossings. For a base change `X = X₀ ×_E K` along a field extension, the stalk map of the projection at a point is the map `A_P → (A ⊗_E K)_Q` of an affine chart. So the property of these maps of local rings gives the scheme form of Appendix A.6.3. It is proved for `X₀` and `X` locally Noetherian, and so for `X₀` locally of finite type over `E`.

The hypothesis that `X` is locally Noetherian is needed. Let `K₀ ⊆ K` be fields with `K` purely transcendental over `K₀` of infinite transcendence degree, and let `X₀ = Spec K`, which is regular. The local ring of `K ⊗_{K₀} K` at the kernel of the multiplication map is not Noetherian, so `X₀ ×_{K₀} K` has a point that is not regular in the sense of Mathlib, which asks for a Noetherian local ring.

## Main definitions

* `Singularity.RegularParametersAscend`: the property of a homomorphism of local rings described above.

## Main results

* `Singularity.regularParametersAscend_respectsIso`: the property respects isomorphisms.
* `Singularity.regularParametersAscend_localRingHom_tensorProduct`: for a separable field extension `K / K₀` and a Noetherian `K₀`-algebra `A` with `A ⊗_{K₀} K` Noetherian, the maps `A_P → (A ⊗_{K₀} K)_Q` have the property (from `Singularity/Algebra/SeparableRegular.lean`).
* `Singularity.regularLocus_compl_eq_preimage_of_regularParametersAscend` and `Singularity.isSncDivisor_comap_of_regularParametersAscend`: the consequences for a morphism of schemes whose stalk maps have the property.
* `Singularity.exists_iso_preimage_affineOpen_comp`: the chart `q⁻¹(V) ≅ Spec (Γ(V) ⊗_E K)` of a base change, compatible with the projection.
* `Singularity.regularParametersAscend_stalkMap_of_isPullback`: for `X₀` and `X₀ ×_E K` locally Noetherian, the stalk maps of the projection `X₀ ×_E K ⟶ X₀` have the property if the maps `A_P → (A ⊗_E K)_Q` have it for every Noetherian `E`-algebra `A` with `A ⊗_E K` Noetherian.
* `Singularity.separableGeometricallyRegular_of_isLocallyNoetherian`: Appendix A.6.3 for locally Noetherian schemes `X₀` and `X₀ ×_{K₀} K`.
* `Singularity.separableGeometricallyRegular_of_locallyOfFiniteType`: Appendix A.6.3 for a scheme `X₀` locally of finite type over `K₀`.
* `Singularity.separableGeometricallyRegular_holds`: `Singularity.SeparableGeometricallyRegular` holds.
-/

open AlgebraicGeometry CategoryTheory Limits IsLocalRing TensorProduct Classical

universe u

namespace Singularity

/-- A homomorphism `φ : R → S` of local rings **carries regular systems of parameters**: `R` is regular exactly when `S` is, and the image of a regular system of parameters `s` of `R` has as many elements as `s` and is part of a regular system of parameters of `S`. It is stated for all rings, with the local ring structures as hypotheses, so that it is a property of ring homomorphisms. -/
def RegularParametersAscend {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S) : Prop :=
  ∀ (_ : IsLocalRing R) (_ : IsLocalRing S),
    (IsRegularLocalRing R ↔ IsRegularLocalRing S) ∧
      ∀ s : Finset R, IsRegularSystemOfParameters s →
        (s.image φ).card = s.card ∧ ∃ t : Finset S, Disjoint (s.image φ) t ∧
          IsRegularSystemOfParameters (s.image φ ∪ t)

/-- A ring isomorphism of local rings carries a regular system of parameters to one. -/
theorem isRegularSystemOfParameters_image_ringEquiv {R S : Type u} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] (e : R ≃+* S) {s : Finset R}
    (hs : IsRegularSystemOfParameters s) : IsRegularSystemOfParameters (s.image e) := by
  refine ⟨?_, ?_⟩
  · rw [Finset.coe_image, ← Ideal.map_span, hs.1, map_ringEquiv_maximalIdeal]
  · rw [Finset.card_image_of_injective _ e.injective, ← ringKrullDim_eq_of_ringEquiv e, hs.2]

/-- `RegularParametersAscend` respects isomorphisms of rings. -/
theorem regularParametersAscend_respectsIso : RingHom.RespectsIso @RegularParametersAscend := by
  refine ⟨fun {R S T} _ _ _ φ e hφ hR hT => ?_, fun {R S T} _ _ _ φ e hφ hR hT => ?_⟩
  · have hS : IsLocalRing S := e.symm.isLocalRing
    obtain ⟨hreg, hpar⟩ := hφ hR hS
    refine ⟨hreg.trans ⟨fun _ => .of_ringEquiv e, fun _ => .of_ringEquiv e.symm⟩,
      fun s hs => ?_⟩
    obtain ⟨hcard, t, hdisj, ht⟩ := hpar s hs
    have himg : s.image (e.toRingHom.comp φ) = (s.image φ).image e := by
      rw [Finset.image_image]
      rfl
    refine ⟨by rw [himg, Finset.card_image_of_injective _ e.injective, hcard], t.image e, ?_, ?_⟩
    · rw [himg]
      exact (Finset.disjoint_image e.injective).2 hdisj
    · rw [himg, ← Finset.image_union]
      exact isRegularSystemOfParameters_image_ringEquiv e ht
  · have hS : IsLocalRing S := e.isLocalRing
    obtain ⟨hreg, hpar⟩ := hφ hS hT
    refine ⟨⟨fun _ => hreg.1 (.of_ringEquiv e), fun h => have := hreg.2 h; .of_ringEquiv e.symm⟩,
      fun s hs => ?_⟩
    obtain ⟨hcard, t, hdisj, ht⟩ :=
      hpar (s.image e) (isRegularSystemOfParameters_image_ringEquiv e hs)
    have himg : s.image (φ.comp e.toRingHom) = (s.image e).image φ := by
      rw [Finset.image_image]
      rfl
    refine ⟨by rw [himg, hcard, Finset.card_image_of_injective _ e.injective], t, ?_, ?_⟩
    · rwa [himg]
    · rwa [himg]

/-- **Separable base change carries regular systems of parameters** (the ring part of Appendix A.6.3 of the handbook, in the form used here). Let `K / K₀` be a separable field extension, let `A` be a Noetherian `K₀`-algebra such that `A ⊗_{K₀} K` is Noetherian, let `Q` be a prime of `A ⊗_{K₀} K` and let `P` be the prime of `A` under it. Then the map `A_P → (A ⊗_{K₀} K)_Q` carries regular systems of parameters: this is `Singularity.Algebra.isRegularLocalRing_localization_tensorProduct_iff` with `Singularity.Algebra.exists_isRegularSystemOfParameters_tensorProduct`. -/
theorem regularParametersAscend_localRingHom_tensorProduct {K₀ K A : Type u} [Field K₀] [Field K]
    [Algebra K₀ K] [CommRing A] [Algebra K₀ A] [Algebra.IsTranscendentalSeparable K₀ K]
    [IsNoetherianRing A] [IsNoetherianRing (A ⊗[K₀] K)] (Q : Ideal (A ⊗[K₀] K)) [Q.IsPrime] :
    RegularParametersAscend (Localization.localRingHom (Q.comap (algebraMap A (A ⊗[K₀] K))) Q
      (algebraMap A (A ⊗[K₀] K)) rfl) := by
  intro _ _
  refine ⟨Singularity.Algebra.isRegularLocalRing_localization_tensorProduct_iff Q,
    fun s hs => ?_⟩
  have : IsNoetherianRing (Localization.AtPrime (Q.comap (algebraMap A (A ⊗[K₀] K)))) :=
    IsLocalization.isNoetherianRing (Q.comap (algebraMap A (A ⊗[K₀] K))).primeCompl _
      inferInstance
  have := isRegularLocalRing_of_isRegularSystemOfParameters hs
  exact Singularity.Algebra.exists_isRegularSystemOfParameters_tensorProduct Q hs

section Scheme

variable {X Y : Scheme.{u}} (q : X ⟶ Y)

/-- If each stalk map of `q : X ⟶ Y` carries regular systems of parameters, then `q` preserves the singular locus: `Sing X = q⁻¹(Sing Y)`. -/
theorem regularLocus_compl_eq_preimage_of_regularParametersAscend
    (h : ∀ x : X, RegularParametersAscend (q.stalkMap x).hom) :
    (regularLocus X)ᶜ = q.base ⁻¹' (regularLocus Y)ᶜ := by
  ext x
  simp only [Set.mem_compl_iff, Set.mem_preimage, regularLocus, Set.mem_ofPred_eq]
  exact not_congr (h x inferInstance inferInstance).1.symm

/-- If each stalk map of `q : X ⟶ Y` carries regular systems of parameters, then the inverse image `D 𝒪_X` of a divisor `D` on `Y` with simple normal crossings has simple normal crossings. At a point `x`, the stalk of `D` at `q x` is generated by the product of some members `t` of a regular system of parameters `s`, the stalk of `D 𝒪_X` at `x` is generated by the product of the images of `t`, and the images of `s` are part of a regular system of parameters at `x`. -/
theorem isSncDivisor_comap_of_regularParametersAscend
    (h : ∀ x : X, RegularParametersAscend (q.stalkMap x).hom) {D : Y.IdealSheafData}
    (hD : IsSncDivisor D) : IsSncDivisor (D.comap q) := by
  intro x
  obtain ⟨s, hs, t, hts, hDx⟩ := hD (q x)
  obtain ⟨hcard, u, -, hu⟩ := (h x inferInstance inferInstance).2 s hs
  have hinj : Set.InjOn (q.stalkMap x).hom s := Finset.card_image_iff.1 hcard
  have hprod : ∏ y ∈ t.image (q.stalkMap x).hom, y = ∏ y ∈ t, (q.stalkMap x).hom y :=
    Finset.prod_image (hinj.mono (Finset.coe_subset.2 hts))
  refine ⟨s.image (q.stalkMap x).hom ∪ u, hu, t.image (q.stalkMap x).hom,
    (Finset.image_subset_image hts).trans Finset.subset_union_left, ?_⟩
  rw [stalkIdeal_comap, pullbackIdealAt, hDx, Ideal.map_span, Set.image_singleton, map_prod,
    hprod]

end Scheme

section BaseChange

variable {K : Type u} [Field K] {E : Subfield K} {X X₀ : Scheme.{u}}
  {f : X ⟶ Spec (.of K)} {f₀ : X₀ ⟶ Spec (.of E)} {q : X ⟶ X₀}

/-- Let `X₀` be a scheme over a subfield `E ⊆ K`, let `X = X₀ ×_E K` and let `q : X ⟶ X₀` be the projection. For an affine open `V` of `X₀`, the ring `Γ(V)` is an `E`-algebra, and there is an isomorphism `q⁻¹(V) ≅ Spec (Γ(V) ⊗_E K)` under which the restriction of `q` is the map induced by `Γ(V) → Γ(V) ⊗_E K`. If `X₀` is locally of finite type over `E`, then `Γ(V)` is a finitely generated `E`-algebra. This refines `exists_iso_preimage_affineOpen`. -/
theorem exists_iso_preimage_affineOpen_comp
    (hq : IsPullback q f f₀ (specOfSubfield E)) {V : X₀.Opens} (hV : IsAffineOpen V) :
    ∃ _ : Algebra E Γ(X₀, V), (LocallyOfFiniteType f₀ → Algebra.FiniteType E Γ(X₀, V)) ∧
      ∃ e : (q ⁻¹ᵁ V : Scheme.{u}) ≅ Spec (.of (Γ(X₀, V) ⊗[E] K)),
        e.hom ≫ Spec.map (CommRingCat.ofHom (S := Γ(X₀, V) ⊗[E] K)
          Algebra.TensorProduct.includeLeftRingHom) = q ∣_ V ≫ hV.isoSpec.hom := by
  let φ : CommRingCat.of E ⟶ Γ(X₀, V) := (Scheme.ΓSpecIso _).inv ≫ f₀.appLE ⊤ V le_top
  let := φ.hom.toAlgebra
  have hφ : V.ι ≫ f₀ = hV.isoSpec.hom ≫ Spec.map φ := by
    rw [← hV.isoSpec_hom_fromSpec, Category.assoc,
      ← IsAffineOpen.SpecMap_appLE_fromSpec f₀ (isAffineOpen_top _) hV le_top,
      IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Spec.map_comp]
  have h₁ : IsPullback (q ∣_ V ≫ hV.isoSpec.hom) ((q ⁻¹ᵁ V).ι ≫ f) (Spec.map φ)
      (specOfSubfield E) :=
    ((isPullback_morphismRestrict q V).paste_vert hq).of_iso (Iso.refl _) hV.isoSpec
      (Iso.refl _) (Iso.refl _) (by simp) (by simp) (by simpa using hφ) (by simp)
  have h₂ := isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_tensorProduct E Γ(X₀, V) K)
  exact ⟨this, fun _ => RingHom.FiniteType.comp (HasRingHomProperty.appLE (P := @LocallyOfFiniteType) f₀
      ‹_› ⟨⊤, isAffineOpen_top _⟩ ⟨V, hV⟩ le_top)
      (.of_surjective _ (Scheme.ΓSpecIso _).symm.commRingCatIsoToRingEquiv.surjective),
    h₁.isoIsPullback _ _ h₂, h₁.isoIsPullback_hom_fst _ _ h₂⟩

/-- Let `X₀` be a scheme over a subfield `E ⊆ K`, let `X = X₀ ×_E K` and let `q : X ⟶ X₀` be the projection, with `X₀` and `X` locally Noetherian. Suppose that for each Noetherian `E`-algebra `A` with `A ⊗_E K` Noetherian and each prime `Q` of `A ⊗_E K`, the map `A_P → (A ⊗_E K)_Q`, with `P` the prime under `Q`, carries regular systems of parameters. Then each stalk map of `q` carries regular systems of parameters. On an affine chart `q⁻¹(V) ≅ Spec (Γ(V) ⊗_E K)` the stalk map of `q` is such a map (`Scheme.arrowStalkMapSpecIso`). -/
theorem regularParametersAscend_stalkMap_of_isPullback [IsLocallyNoetherian X₀]
    [IsLocallyNoetherian X] (hq : IsPullback q f f₀ (specOfSubfield E))
    (hring : ∀ (A : Type u) [CommRing A] [Algebra E A] [IsNoetherianRing A]
      [IsNoetherianRing (A ⊗[E] K)] (Q : Ideal (A ⊗[E] K)) [Q.IsPrime],
        RegularParametersAscend (R := Localization.AtPrime (Q.comap (algebraMap A (A ⊗[E] K))))
          (S := Localization.AtPrime Q)
          (Localization.localRingHom (Q.comap (algebraMap A (A ⊗[E] K))) Q
            (algebraMap A (A ⊗[E] K)) rfl))
    (x : X) : RegularParametersAscend (q.stalkMap x).hom := by
  have hP := regularParametersAscend_respectsIso
  obtain ⟨⟨V, hVa⟩, hV⟩ := exists_affineOpens_mem (q x)
  have hVa : IsAffineOpen V := hVa
  obtain ⟨_, _, e, he⟩ := exists_iso_preimage_affineOpen_comp hq hVa
  have : IsNoetherianRing Γ(X₀, V) := IsLocallyNoetherian.component_noetherian ⟨V, hVa⟩
  have : IsLocallyNoetherian (Spec (.of (Γ(X₀, V) ⊗[E] K))) :=
    isLocallyNoetherian_of_isOpenImmersion e.inv
  have : IsNoetherianRing (Γ(X₀, V) ⊗[E] K) :=
    isLocallyNoetherian_Spec.mp this
  let x' : (q ⁻¹ᵁ V : Scheme.{u}) := ⟨x, hV⟩
  refine (hP.arrow_mk_iso_iff (morphismRestrictStalkMap q V x')).1 ?_
  have key : RegularParametersAscend ((q ∣_ V ≫ hVa.isoSpec.hom).stalkMap x').hom := by
    rw [← he, Scheme.Hom.stalkMap_comp]
    refine (hP.cancel_right_isIso (Scheme.Hom.stalkMap (Spec.map (CommRingCat.ofHom
      (S := Γ(X₀, V) ⊗[E] K) Algebra.TensorProduct.includeLeftRingHom)) (e.hom x'))
      (e.hom.stalkMap x')).2 ?_
    refine (hP.arrow_mk_iso_iff (Scheme.arrowStalkMapSpecIso _ _)).2 ?_
    have : (e.hom x').asIdeal.IsPrime := PrimeSpectrum.isPrime (e.hom x')
    exact hring Γ(X₀, V) (e.hom x').asIdeal
  rw [Scheme.Hom.stalkMap_comp] at key
  exact (hP.cancel_left_isIso (hVa.isoSpec.hom.stalkMap ((q ∣_ V) x'))
    ((q ∣_ V).stalkMap x')).1 key

/-- **Separable extensions are geometrically regular** (Appendix A.6.3 of the handbook, the consequence for locally Noetherian schemes). Let `K₀ ⊆ K` be fields with `K / K₀` separable, let `X₀` be a scheme over `K₀`, let `X = X₀ ×_{K₀} K` and let `q : X ⟶ X₀` be the projection, with `X₀` and `X` locally Noetherian. Then `Sing X = q⁻¹(Sing X₀)`, and the inverse image `D 𝒪_X` of a divisor `D` with simple normal crossings on `X₀` has simple normal crossings. The hypothesis that `X` is locally Noetherian is needed, see the module docstring; it holds when `X₀` is locally of finite type over `K₀` (`separableGeometricallyRegular_of_locallyOfFiniteType`). -/
theorem separableGeometricallyRegular_of_isLocallyNoetherian
    [Algebra.IsTranscendentalSeparable E K] [IsLocallyNoetherian X₀] [IsLocallyNoetherian X]
    (hq : IsPullback q f f₀ (specOfSubfield E)) :
    (regularLocus X)ᶜ = q.base ⁻¹' (regularLocus X₀)ᶜ ∧
      ∀ D : X₀.IdealSheafData, IsSncDivisor D → IsSncDivisor (D.comap q) := by
  have h := regularParametersAscend_stalkMap_of_isPullback hq
    fun A _ _ _ _ Q _ => regularParametersAscend_localRingHom_tensorProduct Q
  exact ⟨regularLocus_compl_eq_preimage_of_regularParametersAscend q h,
    fun _ hD => isSncDivisor_comap_of_regularParametersAscend q h hD⟩

/-- **Separable extensions are geometrically regular** (Appendix A.6.3 of the handbook, the scheme form `Singularity.SeparableGeometricallyRegular`, for `X₀` locally of finite type). Let `K₀ ⊆ K` be fields with `K / K₀` separable, let `X₀` be a scheme locally of finite type over `K₀`, let `X = X₀ ×_{K₀} K` and let `q : X ⟶ X₀` be the projection. Then `Sing X = q⁻¹(Sing X₀)`, and the inverse image `D 𝒪_X` of a divisor `D` with simple normal crossings on `X₀` has simple normal crossings. Both `X₀` and `X` are locally of finite type over a field, so they are locally Noetherian, and this is `separableGeometricallyRegular_of_isLocallyNoetherian`. -/
theorem separableGeometricallyRegular_of_locallyOfFiniteType
    [Algebra.IsTranscendentalSeparable E K] [LocallyOfFiniteType f₀]
    (hq : IsPullback q f f₀ (specOfSubfield E)) :
    (regularLocus X)ᶜ = q.base ⁻¹' (regularLocus X₀)ᶜ ∧
      ∀ D : X₀.IdealSheafData, IsSncDivisor D → IsSncDivisor (D.comap q) := by
  have : LocallyOfFiniteType f :=
    MorphismProperty.of_isPullback (P := @LocallyOfFiniteType) hq ‹_›
  have : IsLocallyNoetherian X₀ := LocallyOfFiniteType.isLocallyNoetherian f₀
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  exact separableGeometricallyRegular_of_isLocallyNoetherian hq

end BaseChange

/-- **Separable extensions are geometrically regular** (Appendix A.6.3 of the handbook, the consequence for schemes): `SeparableGeometricallyRegular` holds, by `separableGeometricallyRegular_of_locallyOfFiniteType`. -/
theorem separableGeometricallyRegular_holds : SeparableGeometricallyRegular.{u} :=
  fun _ _ _ _ _ _ _ _ _ _ hq => separableGeometricallyRegular_of_locallyOfFiniteType hq

end Singularity
