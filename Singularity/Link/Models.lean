/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.AlgebraicGeometry.ValuativeCriterion
import Singularity.Link.Restrict
import Singularity.Link.ValuationRing
import Singularity.Statements.Blowup

/-!
# Points of the link over a model

This file proves Theorem 7.3.5 of Volume 10. Let `p : Y ⟶ X` be separated, universally closed and an isomorphism over an open set `U` that contains the complement of `V(π)`. The restriction map `L(Y, π 𝒪_Y) → L(X, π)` of normalized links is a bijection, and a homeomorphism when `Y` is quasi-compact and `X` and `Y` are locally Noetherian. Proper maps are separated and universally closed, so this covers proper maps that are isomorphisms off `V(π)`.

The proof is the valuative criterion. A point `w` of `L(X, π)` is a morphism `Spec κ(ξ_w)° ⟶ X` (`BethPoint.toSpec`). Since `|π|_w ≠ 0`, the morphism `Spec κ(ξ_w) ⟶ X` lands in `U` (`BethPoint.range_toSpecField_subset`), so it lifts to `Y` through the inverse of `p` over `U`. The valuative criterion for the universally closed map `p` then lifts `Spec κ(ξ_w)° ⟶ X` to `Y`, and the lift is a point of `Y^beth` over `w` (`BethPoint.liesOver_ofSpec`). This gives surjectivity.

For injectivity, let `v` be a point of `L(Y, π 𝒪_Y)` over `w`. The map `p` induces a map of valuation rings `κ(ξ_w)° → κ(ξ_v)°` that preserves the valuations (`BethPoint.valuationRingMap`). The morphism of `v` and the base change of a lift `l` of the morphism of `w` are two lifts of the same square, which agree on the generic point because `p` is an isomorphism over `U`. By the valuative criterion for the separated map `p` they are equal, so `v` is the point given by `l` (`BethPoint.eq_ofSpec_of_lift`). Hence `v` depends only on `w`.

The homeomorphism is a continuous bijection from a compact space to a Hausdorff space. It carries the tubes of closed and of open sets of `Y` in `L(Y, π 𝒪_Y)`, which are open and closed, to the tubes in `L(X, π)` (Proposition 7.3.8).

## Main results

* `Singularity.exists_lift_of_isIso_morphismRestrict`: a morphism into `X` that lands in `U` lifts to `Y` when `p` is an isomorphism over `U`.
* `Singularity.eq_of_comp_eq_of_isIso_morphismRestrict`: such a lift is unique.
* `Singularity.BethPoint.exists_toSpec_lift`: the valuative criterion for `w` with `|π|_w ≠ 0`.
* `Singularity.LinkPoint.comap_surjective`: the restriction map `L(Y, π 𝒪_Y) → L(X, π)` is surjective.
* `Singularity.BethPoint.eq_ofSpec_of_lift`: a point of `Y^beth` is determined by its restriction.
* `Singularity.LinkPoint.comap_injective`, `Singularity.LinkPoint.comap_bijective`: the restriction map is injective, hence bijective.
* `Singularity.LinkPoint.comapHomeomorph`: the restriction map is a homeomorphism.
* `Singularity.IsPair`, `Singularity.IsModel`: Definition 7.3.1, pairs and models.
* `Singularity.IsModel.comap_bijective`, `Singularity.IsModel.comapHomeomorph`: Theorem 7.3.5(3) for a model of a pair.
* `Singularity.LinkPoint.isOpen_setOf_liesOver_centre_mem`, `Singularity.LinkPoint.isClosed_setOf_liesOver_centre_mem`: Proposition 7.3.8 for models, the tube of a closed set of `Y` is open and the tube of an open set is closed.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace Singularity

variable {X Y T : Scheme.{u}}

/-- If `p : Y ⟶ X` is an isomorphism over `U`, a morphism `g : T ⟶ X` whose image lies in `U` lifts
to `Y`. -/
theorem exists_lift_of_isIso_morphismRestrict (p : Y ⟶ X) {U : X.Opens} [IsIso (p ∣_ U)]
    (g : T ⟶ X) (hg : Set.range g ⊆ U) : ∃ h : T ⟶ Y, h ≫ p = g := by
  refine ⟨IsOpenImmersion.lift U.ι g (by rwa [Scheme.Opens.range_ι]) ≫ inv (p ∣_ U) ≫
    (p ⁻¹ᵁ U).ι, ?_⟩
  rw [Category.assoc, Category.assoc, ← morphismRestrict_ι, IsIso.inv_hom_id_assoc,
    IsOpenImmersion.lift_fac]

/-- If `p : Y ⟶ X` is an isomorphism over `U`, two morphisms `g₁, g₂ : T ⟶ Y` with the same
composite with `p`, whose image lies over `U`, are equal. -/
theorem eq_of_comp_eq_of_isIso_morphismRestrict (p : Y ⟶ X) {U : X.Opens} [IsIso (p ∣_ U)]
    {g₁ g₂ : T ⟶ Y} (h : g₁ ≫ p = g₂ ≫ p) (hr : Set.range (g₁ ≫ p) ⊆ U) : g₁ = g₂ := by
  have hr₁ : Set.range g₁ ⊆ Set.range (p ⁻¹ᵁ U).ι := by
    rintro _ ⟨t, rfl⟩
    rw [Scheme.Opens.range_ι]
    exact hr ⟨t, rfl⟩
  have hr₂ : Set.range g₂ ⊆ Set.range (p ⁻¹ᵁ U).ι := by
    rintro _ ⟨t, rfl⟩
    rw [Scheme.Opens.range_ι]
    exact (h ▸ hr) ⟨t, rfl⟩
  rw [← IsOpenImmersion.lift_fac _ _ hr₁, ← IsOpenImmersion.lift_fac _ _ hr₂]
  congr 1
  rw [← cancel_mono (p ∣_ U), ← cancel_mono U.ι, Category.assoc, Category.assoc,
    morphismRestrict_ι, ← Category.assoc, ← Category.assoc, IsOpenImmersion.lift_fac,
    IsOpenImmersion.lift_fac, h]

namespace BethPoint

/-- The valuative criterion at a point `w` of `X^beth` with `|π|_w ≠ 0`: if `p : Y ⟶ X` is
universally closed and an isomorphism over an open set `U` that contains the complement of `V(π)`,
then `Spec κ(ξ_w)° ⟶ X` lifts to `Y`. -/
theorem exists_toSpec_lift (p : Y ⟶ X) [UniversallyClosed p] {U : X.Opens} [IsIso (p ∣_ U)]
    {π : X.IdealSheafData} (hU : (π.support : Set X)ᶜ ⊆ U) (w : BethPoint X)
    (hw : w.idealNorm π ≠ 0) :
    ∃ l : Spec (CommRingCat.of w.valuationRing) ⟶ Y, l ≫ p = w.toSpec := by
  obtain ⟨i₁, hi₁⟩ :=
    exists_lift_of_isIso_morphismRestrict p w.toSpecField ((w.range_toSpecField_subset hw).trans hU)
  have hE : ValuativeCriterion.Existence p := by
    have h := ‹UniversallyClosed p›
    rw [UniversallyClosed.eq_valuativeCriterion] at h
    exact h.1
  let S : ValuativeCommSq p :=
    { R := w.valuationRing
      K := w.ValuationField
      i₁ := i₁
      i₂ := w.toSpec
      commSq := ⟨by rw [hi₁, map_toSpec]⟩ }
  obtain ⟨⟨l, -, hl⟩⟩ := (hE S).exists_lift
  exact ⟨l, hl⟩

end BethPoint

namespace LinkPoint

/-- The surjectivity half of Theorem 7.3.5: if `p : Y ⟶ X` is universally closed and an isomorphism
over an open set `U` that contains the complement of `V(π)`, then every point of `L(X, π)` is the
restriction of a point of `L(Y, π 𝒪_Y)`. -/
theorem comap_surjective (p : Y ⟶ X) [UniversallyClosed p] {U : X.Opens} [IsIso (p ∣_ U)]
    {π : X.IdealSheafData} (hU : (π.support : Set X)ᶜ ⊆ U) :
    Function.Surjective (comap (π := π) p) := fun w => by
  have hw : w.idealNorm π ≠ 0 := by
    rw [w.idealNorm_boundary]
    exact (Real.exp_pos _).ne'
  obtain ⟨l, hl⟩ := w.toBethPoint.exists_toSpec_lift p hU hw
  obtain ⟨v, -, hv⟩ := exists_comap_eq_of_liesOver (BethPoint.liesOver_ofSpec w.toBethPoint l hl)
  exact ⟨v, hv⟩

end LinkPoint

section Injective

open IsLocalRing

open scoped NNReal

/-- A ring map `ψ` between the valuation rings of `ν_K` and `ν_L` with `ν_L ∘ ψ = ν_K` is local. -/
theorem isLocalHom_of_valuation_eq {K L : Type u} [Field K] [Field L] {νK : Valuation K ℝ≥0}
    {νL : Valuation L ℝ≥0} (ψ : νK.valuationSubring →+* νL.valuationSubring)
    (hψ : ∀ x, νL (ψ x) = νK x) : IsLocalHom ψ := by
  refine ⟨fun x hx => ?_⟩
  by_contra hnx
  have h1 : νK x < 1 := (valuation_lt_one_iff_mem_maximalIdeal νK x).mpr hnx
  rw [← hψ x] at h1
  exact (valuation_lt_one_iff_mem_maximalIdeal νL (ψ x)).mp h1 hx

namespace BethPoint

set_option backward.isDefEq.respectTransparency false in
/-- The point of `Y^beth` given by `Spec K° ⟶ Spec 𝒪_{Y,y} ⟶ Y` does not change under a map of
valuation rings `ψ : K° → L°` with `ν_L ∘ ψ = ν_K`. -/
theorem ofSpec_SpecMap_comp_fromSpecStalk {K L : Type u} [Field K] [Field L]
    (νK : Valuation K ℝ≥0) (νL : Valuation L ℝ≥0) (ψ : νK.valuationSubring →+* νL.valuationSubring)
    (hψ : ∀ x, νL (ψ x) = νK x) {y : Y}
    (φ : Y.presheaf.stalk y ⟶ CommRingCat.of νK.valuationSubring) [IsLocalHom φ.hom] :
    ofSpec νL (Spec.map (φ ≫ CommRingCat.ofHom ψ) ≫ Y.fromSpecStalk y) =
      ofSpec νK (Spec.map φ ≫ Y.fromSpecStalk y) := by
  have := isLocalHom_of_valuation_eq ψ hψ
  have : IsLocalHom (φ ≫ CommRingCat.ofHom ψ).hom := by
    rw [CommRingCat.hom_comp, CommRingCat.hom_ofHom]
    infer_instance
  have hc : (ofSpec νL (Spec.map (φ ≫ CommRingCat.ofHom ψ) ≫ Y.fromSpecStalk y)).centre =
      (ofSpec νK (Spec.map φ ≫ Y.fromSpecStalk y)).centre := by
    change (Spec.map (φ ≫ CommRingCat.ofHom ψ) ≫ Y.fromSpecStalk y) (closedPoint _) =
      (Spec.map φ ≫ Y.fromSpecStalk y) (closedPoint _)
    rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, Spec_closedPoint, Spec_closedPoint]
  refine ext_of_germ hc fun U hU s => ?_
  rw [ofSpec_seminorm, ofSpec_seminorm]
  have e1 := congrArg (fun f => f.hom s)
    (Scheme.germ_stalkClosedPointTo_Spec_fromSpecStalk (φ ≫ CommRingCat.ofHom ψ) U.1 hU)
  have hU' : (ofSpec νK (Spec.map φ ≫ Y.fromSpecStalk y)).centre ∈ U.1 := hc ▸ hU
  have e2 := congrArg (fun f => f.hom s)
    (Scheme.germ_stalkClosedPointTo_Spec_fromSpecStalk φ U.1 hU')
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at e1 e2
  erw [e1, e2]
  rw [CommRingCat.hom_ofHom, hψ]

/-- Base change of the valuation ring does not change the point of `Y^beth` given by a morphism
`l : Spec K° ⟶ Y`: if `ψ : K° → L°` is a map of valuation rings with `ν_L ∘ ψ = ν_K`, then
`Spec L° ⟶ Spec K° ⟶ Y` gives the same point as `l`. -/
theorem ofSpec_SpecMap_comp {K L : Type u} [Field K] [Field L] (νK : Valuation K ℝ≥0)
    (νL : Valuation L ℝ≥0) (ψ : νK.valuationSubring →+* νL.valuationSubring)
    (hψ : ∀ x, νL (ψ x) = νK x) (l : Spec (CommRingCat.of νK.valuationSubring) ⟶ Y) :
    ofSpec νL (Spec.map (CommRingCat.ofHom ψ) ≫ l) = ofSpec νK l := by
  rw [← Scheme.Spec_stalkClosedPointTo_fromSpecStalk l, ← Category.assoc, ← Spec.map_comp]
  exact ofSpec_SpecMap_comp_fromSpecStalk νK νL ψ hψ _

variable (p : Y ⟶ X) (v : BethPoint Y)

/-- The restriction of `v` along `p` has the seminorm of `v` composed with the map of local rings. -/
theorem stalkValuation_comap :
    (v.comap p).stalkValuation = v.stalkValuation.comap (p.stalkMap v.centre).hom :=
  Valuation.ext fun _ => rfl

/-- The kernel of the seminorm of the restriction of `v` is the preimage of the kernel for `v`. -/
theorem supp_stalkValuation_comap :
    (v.comap p).stalkValuation.supp = v.stalkValuation.supp.comap (p.stalkMap v.centre).hom :=
  Ideal.ext fun _ => Iff.rfl

/-- The map `𝒪_{X,p(c)} / ker → 𝒪_{Y,c} / ker` of the quotients by the kernels of the seminorms of
the restriction of `v` along `p` and of `v`. It is injective. -/
noncomputable def quotMap :
    X.presheaf.stalk (v.comap p).centre ⧸ (v.comap p).stalkValuation.supp →+*
      Y.presheaf.stalk v.centre ⧸ v.stalkValuation.supp :=
  Ideal.quotientMap _ (p.stalkMap v.centre).hom (supp_stalkValuation_comap p v).le

/-- The map of quotients is injective. -/
theorem quotMap_injective : Function.Injective (quotMap p v) :=
  Ideal.quotientMap_injective' (supp_stalkValuation_comap p v).ge

/-- The map of quotients followed by the inclusion into `κ(ξ_v)` is injective. -/
theorem algebraMap_comp_quotMap_injective :
    Function.Injective ((algebraMap _ v.ValuationField).comp (quotMap p v)) :=
  (IsFractionRing.injective _ _).comp (quotMap_injective p v)

/-- The map of fields `κ(ξ_{p w}) → κ(ξ_w)` induced by `p`. -/
noncomputable def fieldMap : (v.comap p).ValuationField →+* v.ValuationField :=
  IsFractionRing.lift (algebraMap_comp_quotMap_injective p v)

/-- The map of fields is compatible with the maps from the local rings. -/
theorem fieldMap_toField (a : X.presheaf.stalk (v.comap p).centre) :
    fieldMap p v ((v.comap p).toField a) = v.toField ((p.stalkMap v.centre).hom a) := by
  rw [fieldMap, toField, RingHom.comp_apply, IsFractionRing.lift_algebraMap]
  rfl

/-- The map of fields preserves the valuations. -/
theorem valuation_fieldMap (x : (v.comap p).ValuationField) :
    v.valuation (fieldMap p v x) = (v.comap p).valuation x := by
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective
    (X.presheaf.stalk (v.comap p).centre ⧸ (v.comap p).stalkValuation.supp) x
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
  have h (c : X.presheaf.stalk (v.comap p).centre) :
      algebraMap _ (v.comap p).ValuationField
        (Ideal.Quotient.mk (v.comap p).stalkValuation.supp c) = (v.comap p).toField c :=
    rfl
  rw [map_div₀, map_div₀, map_div₀, h, h, fieldMap_toField, fieldMap_toField, valuation_toField,
    valuation_toField, valuation_toField, valuation_toField, stalkValuation_comap]
  rfl

/-- The map of valuation rings `κ(ξ_{p w})° → κ(ξ_w)°` induced by `p`. -/
noncomputable def valuationRingMap : (v.comap p).valuationRing →+* v.valuationRing :=
  ((fieldMap p v).comp (v.comap p).valuationRing.subtype).codRestrict v.valuationRing fun x => by
    rw [RingHom.comp_apply, Valuation.mem_valuationSubring_iff, ValuationSubring.coe_subtype,
      valuation_fieldMap]
    exact x.2

/-- The map of valuation rings is the restriction of the map of fields. -/
@[simp]
theorem coe_valuationRingMap (x : (v.comap p).valuationRing) :
    (valuationRingMap p v x : v.ValuationField) = fieldMap p v x :=
  rfl

/-- The map of valuation rings preserves the valuations. -/
theorem valuation_valuationRingMap (x : (v.comap p).valuationRing) :
    v.valuation (valuationRingMap p v x) = (v.comap p).valuation x :=
  valuation_fieldMap p v x

set_option backward.isDefEq.respectTransparency false in
/-- `Spec κ(ξ_w)° ⟶ Y ⟶ X` factors through the morphism of the restriction of `w` along `p`. -/
theorem toSpec_comp :
    v.toSpec ≫ p = Spec.map (CommRingCat.ofHom (valuationRingMap p v)) ≫ (v.comap p).toSpec := by
  rw [toSpec, toSpec, Category.assoc, ← Scheme.SpecMap_stalkMap_fromSpecStalk, ← Spec.map_comp_assoc,
    ← Spec.map_comp_assoc]
  congr 2
  ext a
  simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply,
    coe_toValuationRing, coe_valuationRingMap]
  exact (fieldMap_toField p v a).symm

set_option backward.isDefEq.respectTransparency false in
/-- The key step of the injectivity in Theorem 7.3.5. Let `p : Y ⟶ X` be separated and an
isomorphism over an open set `U` that contains the complement of `V(π)`, and let `v` be a point of
`Y^beth` whose restriction `w` has `|π|_w ≠ 0`. If `l : Spec κ(ξ_w)° ⟶ Y` lifts the morphism of
`w`, then `v` is the point given by `l`. The morphism of `v` and the base change of `l` are two lifts
of the same square, which agree on the generic point because `p` is an isomorphism over `U`, so they
are equal by the valuative criterion for the separated map `p`. -/
theorem eq_ofSpec_of_lift [IsSeparated p] {U : X.Opens} [IsIso (p ∣_ U)] {π : X.IdealSheafData}
    (hU : (π.support : Set X)ᶜ ⊆ U) (hv : (v.comap p).idealNorm π ≠ 0)
    (l : Spec (CommRingCat.of (v.comap p).valuationRing) ⟶ Y) (hl : l ≫ p = (v.comap p).toSpec) :
    v = ofSpec (v.comap p).valuation l := by
  set ψ := CommRingCat.ofHom (valuationRingMap p v)
  have hring : CommRingCat.ofHom (algebraMap (v.comap p).valuationRing (v.comap p).ValuationField) ≫
      CommRingCat.ofHom (fieldMap p v) =
      ψ ≫ CommRingCat.ofHom (algebraMap v.valuationRing v.ValuationField) := by
    ext x
    rfl
  have hgen : Spec.map (CommRingCat.ofHom (algebraMap v.valuationRing v.ValuationField)) ≫
      Spec.map ψ ≫ (v.comap p).toSpec =
      Spec.map (CommRingCat.ofHom (fieldMap p v)) ≫ (v.comap p).toSpecField := by
    rw [← map_toSpec, ← Spec.map_comp_assoc, ← Spec.map_comp_assoc, hring]
  have hlift : Spec.map (CommRingCat.ofHom (algebraMap v.valuationRing v.ValuationField)) ≫
      Spec.map ψ ≫ l =
      Spec.map (CommRingCat.ofHom (algebraMap v.valuationRing v.ValuationField)) ≫ v.toSpec := by
    refine eq_of_comp_eq_of_isIso_morphismRestrict p (U := U) ?_ ?_
    · rw [Category.assoc, Category.assoc, Category.assoc, hl, toSpec_comp]
    · rw [Category.assoc, Category.assoc, hl, hgen]
      rintro _ ⟨t, rfl⟩
      exact (v.comap p).range_toSpecField_subset hv |>.trans hU ⟨_, rfl⟩
  have hU' : ValuativeCriterion.Uniqueness p := IsSeparated.valuativeCriterion p
  let S : ValuativeCommSq p :=
    { R := v.valuationRing
      K := v.ValuationField
      i₁ := Spec.map (CommRingCat.ofHom (algebraMap v.valuationRing v.ValuationField)) ≫ v.toSpec
      i₂ := Spec.map ψ ≫ (v.comap p).toSpec
      commSq := ⟨by rw [Category.assoc, toSpec_comp]⟩ }
  have := hU' S
  let L₁ : S.commSq.LiftStruct := ⟨v.toSpec, rfl, toSpec_comp p v⟩
  let L₂ : S.commSq.LiftStruct := ⟨Spec.map ψ ≫ l, hlift, by rw [Category.assoc, hl]⟩
  have h₁₂ : v.toSpec = Spec.map ψ ≫ l := congrArg CommSq.LiftStruct.l (Subsingleton.elim L₁ L₂)
  calc v = ofSpec v.valuation v.toSpec := (ofSpec_toSpec v).symm
    _ = ofSpec v.valuation (Spec.map ψ ≫ l) := by rw [h₁₂]
    _ = ofSpec (v.comap p).valuation l :=
      ofSpec_SpecMap_comp _ _ (valuationRingMap p v) (valuation_valuationRingMap p v) l

end BethPoint

namespace LinkPoint

variable {π : X.IdealSheafData}

/-- The injectivity half of Theorem 7.3.5: if `p : Y ⟶ X` is separated, universally closed and an
isomorphism over an open set `U` that contains the complement of `V(π)`, then two points of
`L(Y, π 𝒪_Y)` with the same restriction are equal. Both are the point given by a lift of the
morphism of their common restriction. -/
theorem comap_injective (p : Y ⟶ X) [IsSeparated p] [UniversallyClosed p] {U : X.Opens}
    [IsIso (p ∣_ U)] (hU : (π.support : Set X)ᶜ ⊆ U) : Function.Injective (comap (π := π) p) := by
  intro v₁ v₂ h
  have hw : (comap p v₁).idealNorm π ≠ 0 := by
    rw [(comap p v₁).idealNorm_boundary]
    exact (Real.exp_pos _).ne'
  obtain ⟨l, hl⟩ := (comap p v₁).toBethPoint.exists_toSpec_lift p hU hw
  have key : ∀ v : LinkPoint Y (π.comap p), comap p v = comap p v₁ →
      v.toBethPoint = BethPoint.ofSpec (comap p v₁).valuation l := by
    intro v hv
    have hv' := congrArg LinkPoint.toBethPoint hv
    simp only [comap_toBethPoint] at hv'
    have hw' : (v.toBethPoint.comap p).idealNorm π ≠ 0 := by
      rw [hv']
      exact hw
    revert l
    rw [comap_toBethPoint, ← hv']
    intro l hl
    exact BethPoint.eq_ofSpec_of_lift p v.toBethPoint hU hw' l hl
  have hb : v₁.toBethPoint = v₂.toBethPoint := (key v₁ rfl).trans (key v₂ h.symm).symm
  obtain ⟨v₁, h₁⟩ := v₁
  obtain ⟨v₂, h₂⟩ := v₂
  dsimp only at hb
  subst hb
  rfl

/-- Theorem 7.3.5: if `p : Y ⟶ X` is separated, universally closed and an isomorphism over an open
set that contains the complement of `V(π)`, the restriction map `L(Y, π 𝒪_Y) → L(X, π)` is a
bijection. -/
theorem comap_bijective (p : Y ⟶ X) [IsSeparated p] [UniversallyClosed p] {U : X.Opens}
    [IsIso (p ∣_ U)] (hU : (π.support : Set X)ᶜ ⊆ U) : Function.Bijective (comap (π := π) p) :=
  ⟨comap_injective p hU, comap_surjective p hU⟩

/-- Theorem 7.3.5: if moreover `Y` is quasi-compact and locally Noetherian and `X` is locally
Noetherian, the restriction map is a homeomorphism `L(Y, π 𝒪_Y) ≃ L(X, π)`, a continuous bijection
from a compact space to a Hausdorff space. -/
noncomputable def comapHomeomorph (p : Y ⟶ X) [IsSeparated p] [UniversallyClosed p] {U : X.Opens}
    [IsIso (p ∣_ U)] (hU : (π.support : Set X)ᶜ ⊆ U) [CompactSpace Y] [IsLocallyNoetherian Y]
    [IsLocallyNoetherian X] : LinkPoint Y (π.comap p) ≃ₜ LinkPoint X π :=
  (continuous_comap p).homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ (comap_bijective p hU))

/-- The homeomorphism of Theorem 7.3.5 is the restriction map. -/
@[simp]
theorem comapHomeomorph_apply (p : Y ⟶ X) [IsSeparated p] [UniversallyClosed p] {U : X.Opens}
    [IsIso (p ∣_ U)] (hU : (π.support : Set X)ᶜ ⊆ U) [CompactSpace Y] [IsLocallyNoetherian Y]
    [IsLocallyNoetherian X] (v : LinkPoint Y (π.comap p)) : comapHomeomorph p hU v = comap p v :=
  rfl

end LinkPoint

end Injective

section Tubes

namespace LinkPoint

variable {π : X.IdealSheafData}

/-- The points of `L(X, π)` that lift along `p` to a point of `Y^beth` centred in `F` are the
restrictions of the points of `L(Y, π 𝒪_Y)` centred in `F`. -/
theorem image_comap_setOf_centre_mem (p : Y ⟶ X) (F : Set Y) :
    comap (π := π) p '' {v | v.centre ∈ F} =
      {w | ∃ v : BethPoint Y, v.LiesOver p w.toBethPoint ∧ v.centre ∈ F} := by
  ext w
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨v.toBethPoint, BethPoint.liesOver_comap p v.toBethPoint, hv⟩
  · rintro ⟨v, hv, hF⟩
    obtain ⟨v', rfl, hw⟩ := exists_comap_eq_of_liesOver hv
    exact ⟨v', hF, hw⟩

variable (p : Y ⟶ X) [IsSeparated p] [UniversallyClosed p] {U : X.Opens} [IsIso (p ∣_ U)]
  (hU : (π.support : Set X)ᶜ ⊆ U) [CompactSpace Y] [IsLocallyNoetherian Y] [IsLocallyNoetherian X]
include hU

/-- Proposition 7.3.8(1) for a model `p : Y ⟶ X`, that is, `p` separated, universally closed and an
isomorphism over an open set that contains the complement of `V(π)`, with `Y` quasi-compact and `X`,
`Y` locally Noetherian: the tube of a closed set `F` of `Y`, the set of points of `L(X, π)` that
lift to a point of `Y^beth` centred in `F`, is open. It is the image of the open tube of `F` in
`L(Y, π 𝒪_Y)` under the homeomorphism of Theorem 7.3.5. -/
theorem isOpen_setOf_liesOver_centre_mem {F : Set Y} (hF : IsClosed F) :
    IsOpen {w : LinkPoint X π | ∃ v : BethPoint Y, v.LiesOver p w.toBethPoint ∧ v.centre ∈ F} := by
  rw [← image_comap_setOf_centre_mem]
  exact (comapHomeomorph p hU).isOpenMap _ (isOpen_tube_of_isClosed hF)

/-- Proposition 7.3.8(2) for a model `p : Y ⟶ X`: the tube of an open set `V` of `Y` is closed in
`L(X, π)`. -/
theorem isClosed_setOf_liesOver_centre_mem {V : Set Y} (hV : IsOpen V) :
    IsClosed {w : LinkPoint X π | ∃ v : BethPoint Y, v.LiesOver p w.toBethPoint ∧ v.centre ∈ V} := by
  rw [← image_comap_setOf_centre_mem]
  exact (comapHomeomorph p hU).isClosedMap _ (isClosed_tube_of_isOpen hV)

/-- Proposition 7.3.8(1) for a model `p : Y ⟶ X` and a closed point `y₀` of `Y`: the tube of `y₀`
is open in `L(X, π)`. -/
theorem isOpen_setOf_liesOver_centre_eq {y₀ : Y} (hy₀ : IsClosed ({y₀} : Set Y)) :
    IsOpen {w : LinkPoint X π | ∃ v : BethPoint Y, v.LiesOver p w.toBethPoint ∧ v.centre = y₀} :=
  isOpen_setOf_liesOver_centre_mem p hU hy₀

end LinkPoint

end Tubes

section Model

/-- Definition 7.3.1, pair: `(X, π)` is a pair over the field `k`, for the structure morphism
`f : X ⟶ Spec k`. The scheme `X` is reduced, separated and of finite type over `k`, the boundary
`V(π)` has empty interior, and it contains the singular locus of `X`. -/
structure IsPair {k : Type u} [Field k] (f : X ⟶ Spec (CommRingCat.of k))
    (π : X.IdealSheafData) : Prop where
  isReduced : IsReduced X
  isSeparated : IsSeparated f
  locallyOfFiniteType : LocallyOfFiniteType f
  quasiCompact : QuasiCompact f
  interior_support : interior (π.support : Set X) = ∅
  compl_regularLocus_subset : (regularLocus X)ᶜ ⊆ π.support

/-- Definition 7.3.1, model: `p : Y ⟶ X` is a model of `(X, π)`. The map `p` is proper, `Y` is
reduced, `p` is an isomorphism over the complement `U` of `V(π)`, and `p⁻¹(U)` is dense in `Y`. -/
structure IsModel (p : Y ⟶ X) (π : X.IdealSheafData) : Prop where
  isProper : IsProper p
  isReduced : IsReduced Y
  isIso_restrict : IsIso (p ∣_ supportCompl π)
  dense_preimage : Dense ((p ⁻¹ᵁ supportCompl π : Y.Opens) : Set Y)

namespace IsModel

variable {p : Y ⟶ X} {π : X.IdealSheafData}

/-- Theorem 7.3.5 for a model `p` of `(X, π)`: the restriction map `L(Y, π 𝒪_Y) → L(X, π)` is a
bijection. -/
theorem comap_bijective (hp : IsModel p π) : Function.Bijective (LinkPoint.comap (π := π) p) :=
  haveI := hp.isProper
  haveI := hp.isIso_restrict
  LinkPoint.comap_bijective p (U := supportCompl π) fun _ hx => hx

/-- Theorem 7.3.5(3) for a model `p` of `(X, π)` with `X` quasi-compact and locally Noetherian: the
restriction map is a homeomorphism `L(Y, π 𝒪_Y) ≃ L(X, π)`. The scheme `Y` is quasi-compact and
locally Noetherian, being proper over `X`. -/
noncomputable def comapHomeomorph (hp : IsModel p π) [CompactSpace X] [IsLocallyNoetherian X] :
    LinkPoint Y (π.comap p) ≃ₜ LinkPoint X π :=
  haveI := hp.isProper
  haveI := hp.isIso_restrict
  haveI : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace p
  haveI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian p
  LinkPoint.comapHomeomorph p (U := supportCompl π) fun _ hx => hx

/-- The homeomorphism of Theorem 7.3.5 for a model is the restriction map. -/
@[simp]
theorem comapHomeomorph_apply (hp : IsModel p π) [CompactSpace X] [IsLocallyNoetherian X]
    (v : LinkPoint Y (π.comap p)) : hp.comapHomeomorph v = LinkPoint.comap p v :=
  rfl

end IsModel

end Model

end Singularity
