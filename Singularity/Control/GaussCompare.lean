/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Control.CommonRefinement
import Singularity.Control.GaussChoice
import Singularity.Frames.CubeRestrict

/-!
# Comparing two choices of data along a local factorization

This file builds the map of local rings in Proposition 9.3.8(a) of Volume 10 of the handbook and proves Proposition 9.3.8(b) on elements, item (G.3c) of the plan for Statement P on issue #1432.

Let `X` be integral and locally Noetherian with integrally closed local rings, `π` an ideal sheaf with nowhere dense support, `I₁` and `I₂` admissible for `π`, and `w` a point of `L(X, π)`. Let `c₁` and `c₂` be choices of data for the Gauss points of `I₁` and `I₂` at `w` (`GaussChoice`), with normalized blowups `f : Y ⟶ X` and `g : Z ⟶ X` and points `w₁` of `Y^beth` and `w₂` of `Z^beth` over `w`, with centres `y` and `x`. Suppose that `f` factors through `g` near `y`: there are an open set `W ∋ y` of `Y` and `k : W ⟶ Z` with `k ≫ g = W.ι ≫ f`, as in Proposition 9.3.8(a).

The restriction of `w₁` to `W`, pushed along `k`, lies over `w` on `Z`, and so does `w₂`. A point of a normalized blowup along an admissible ideal over a point of `L(X, π)` is unique (`BethPoint.eq_of_liesOver_of_isNormalizedBlowup`), so the two points are equal and `k(y) = x` (`GaussChoice.map_centre_eq`). The stalk map of `k` at `y` is then a local map `φ : 𝒪_{Z,x} → 𝒪_{Y,y}` (`GaussChoice.stalkHom`). It is injective: `Y` and `Z` are integral, `f` and `g` are isomorphisms off the supports of `I₁` and `I₂`, which do not contain the generic point of `X`, so `k` maps the generic point of `W` to the generic point of `Z`, and the stalk map of such a morphism of integral schemes is compatible with the map of function fields, which is injective. The inverse image of an ideal sheaf `J` of `X` at `y` is the image under `φ` of its inverse image at `x`, by `W.ι ≫ f = k ≫ g`.

If the Gauss points of `c₁` and `c₂` agree as points of `L(X, π)`, then `η₁(φ g) = η₂(g)` for the Gauss seminorms `η₁` and `η₂` (`GaussChoice.gaussSeminorm_stalkHom`). The point of `Y^beth` given by `η₁` at `y`, restricted to `W` and pushed along `k`, lies over the common Gauss point on `Z`, so it is the point given by `η₂` at `x`. On the germ of a section, the seminorm of such a point at its centre is the seminorm it was built from (`BethPoint.seminorm_germ_ofStalk`). The Gauss point of a `GaussPointOnLink` is the Gauss point of any choice of data (`GaussPointOnLink.point_toBethPoint_eq_gaussBeth`), so this applies to it.

## Main definitions

* `GaussChoice.stalkHom`: the map `φ : 𝒪_{Z,x} → 𝒪_{Y,y}` of local rings given by `k`.

## Main results

* `GaussChoice.gaussSeminorm_eq`: the Gauss seminorm of a choice of data is the seminorm `taylorGaussSeminorm` of its log Taylor map.
* `stalkMap_injective_of_apply_genericPoint`: a morphism of integral schemes that maps the generic point to the generic point is injective on local rings.
* `GaussChoice.map_centre_eq`: `k(y) = x`.
* `GaussChoice.isLocalHom_stalkHom`, `GaussChoice.stalkHom_injective`: `φ` is local and injective.
* `GaussChoice.pullbackIdealAt_stalkHom`: `J 𝒪_{Y,y} = φ(J 𝒪_{Z,x}) 𝒪_{Y,y}` for every ideal sheaf `J` of `X`.
* `GaussChoice.stalkHom_spec`: the three properties of `φ` together.
* `BethPoint.seminorm_germ_ofStalk`: the seminorm of the point `ofStalk x η` at its centre on the germ of a section is `η` of its germ at `x`.
* `GaussPointOnLink.point_toBethPoint_eq_gaussBeth`: the Gauss point of a `GaussPointOnLink` is the Gauss point of any choice of data.
* `GaussChoice.gaussSeminorm_stalkHom`: Proposition 9.3.8(b) on elements, `η₁ ∘ φ = η₂` when the Gauss points agree.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace Singularity

/-- A morphism `k : V ⟶ Z` of integral schemes that maps the generic point of `V` to the generic point of `Z` is injective on local rings. The stalk map at a point `y` followed by the specialization to the generic point of `V` is the specialization to the generic point of `Z` followed by the stalk map there. The first is injective since the local ring of `Z` at `k(y)` is a subring of the function field, and the second since the function field of `Z` is a field. -/
theorem stalkMap_injective_of_apply_genericPoint {V Z : Scheme.{u}} [IsIntegral V] [IsIntegral Z]
    (k : V ⟶ Z) (hk : k (genericPoint V) = genericPoint Z) (y : V) :
    Function.Injective (k.stalkMap y).hom := by
  have hfield : ∀ {z : Z} (_ : z = genericPoint Z)
      (φ : Z.presheaf.stalk z →+* V.presheaf.stalk (genericPoint V)), Function.Injective φ := by
    rintro z rfl φ
    exact (φ : Z.functionField →+* _).injective
  have hspec : ∀ {z : Z} (_ : z = genericPoint Z) (h : z ⤳ k y),
      Function.Injective (Z.presheaf.stalkSpecializes h).hom := by
    rintro z rfl h
    exact IsFractionRing.injective (Z.presheaf.stalk (k y)) Z.functionField
  rw [injective_iff_map_eq_zero]
  intro a ha
  have hs : genericPoint V ⤳ y := (genericPoint_spec V).specializes trivial
  have e := k.stalkSpecializes_stalkMap_apply (genericPoint V) y hs a
  rw [ha, map_zero] at e
  exact hspec hk _ (hfield hk (k.stalkMap _).hom (e.trans (by rw [map_zero, map_zero])))

namespace BethPoint

variable {X : Scheme.{u}}

/-- The seminorm of `ofStalk x η` at its centre, on the germ of a section `s` over any open set `V ∋ x`, is `η` of the germ of `s` at `x`. On the chosen affine open set `U` this is the definition. In general, the local ring at `x` is a localization of `Γ(X, U)`, so `s_x t_x = b_x` for sections `b` and `t` over `U` with `t_x` a unit. The centre is a generization of `x`, so the same identity holds at the centre, and `η(t_x) ≠ 0` since `t_x` is a unit. -/
theorem seminorm_germ_ofStalk {x : X} (η : MulRingSeminorm (X.presheaf.stalk x))
    (hη : ∀ f, η f ≤ 1) {V : X.Opens} (hx : x ∈ V) (h : (ofStalk x η hη).centre ∈ V)
    (s : Γ(X, V)) :
    (ofStalk x η hη).seminorm ((X.presheaf.germ V _ h).hom s) =
      η ((X.presheaf.germ V x hx).hom s) := by
  set U := (exists_affineOpens_mem x).choose
  have hxU : x ∈ U.1 := (exists_affineOpens_mem x).choose_spec
  have hcU : (ofStalk x η hη).centre ∈ U.1 := ofSeminorm_centre_mem _ _ _
  have hP : ∀ f : Γ(X, U.1), (ofStalk x η hη).seminorm ((X.presheaf.germ U.1 _ hcU).hom f) =
      η ((X.presheaf.germ U.1 x hxU).hom f) := fun f => ofSeminorm_germ _ _ _ hcU f
  have hsp : (ofStalk x η hη).centre ⤳ x := centre_ofStalk_specializes x η hη
  have hgerm : ∀ {O : X.Opens} (hO : x ∈ O) (f : Γ(X, O)),
      (X.presheaf.stalkSpecializes hsp).hom ((X.presheaf.germ O x hO).hom f) =
        (X.presheaf.germ O _ (hsp.mem_open O.isOpen hO)).hom f := fun hO f => by
    rw [← CommRingCat.comp_apply, TopCat.Presheaf.germ_stalkSpecializes]
  let _ : Algebra Γ(X, U.1) (X.presheaf.stalk x) := X.presheaf.algebra_section_stalk ⟨x, hxU⟩
  have : IsLocalization.AtPrime (X.presheaf.stalk x) (U.2.primeIdealOf ⟨x, hxU⟩).asIdeal :=
    U.2.isLocalization_stalk ⟨x, hxU⟩
  obtain ⟨⟨b, t⟩, e⟩ := IsLocalization.mk'_surjective
    (U.2.primeIdealOf ⟨x, hxU⟩).asIdeal.primeCompl ((X.presheaf.germ V x hx).hom s)
  change IsLocalization.mk' (X.presheaf.stalk x) b t = _ at e
  have e₁ : (X.presheaf.germ V x hx).hom s * (X.presheaf.germ U.1 x hxU).hom t =
      (X.presheaf.germ U.1 x hxU).hom b := by
    rw [← e]
    exact IsLocalization.mk'_spec _ _ _
  have hne : η ((X.presheaf.germ U.1 x hxU).hom t) ≠ 0 := by
    have hu : IsUnit ((X.presheaf.germ U.1 x hxU).hom t) :=
      IsLocalization.map_units (X.presheaf.stalk x) t
    obtain ⟨v, hv⟩ := hu.exists_right_inv
    intro h0
    have := congrArg η hv
    rw [map_mul, h0, zero_mul, map_one] at this
    exact zero_ne_one this
  have e₂ := congrArg (X.presheaf.stalkSpecializes hsp).hom e₁
  rw [map_mul, hgerm, hgerm, hgerm] at e₂
  have e₃ := congrArg (ofStalk x η hη).seminorm e₂
  rw [map_mul, hP, hP, ← e₁, map_mul] at e₃
  exact mul_right_cancel₀ hne e₃

end BethPoint

/-- The Gauss point `η_I(w)` of a `GaussPointOnLink` is the Gauss point of any choice of data for `I` at `w`: both have `|J| = |Tc_R(J R)|_{w'}` for every ideal sheaf `J`, and a point of `X^beth` is determined by these values. -/
theorem GaussPointOnLink.point_toBethPoint_eq_gaussBeth {p : ℕ} {X : Scheme.{u}}
    [IsLocallyNoetherian X] {π : X.IdealSheafData} (G : GaussPointOnLink p π)
    {I : X.IdealSheafData} {w : LinkPoint X π} (hI : IsAdmissible π I)
    (hw : IsGoodAt p π I w.toBethPoint) (c : GaussChoice p π I w.toBethPoint) :
    (G.point I w hI hw).toBethPoint = c.gaussBeth :=
  BethPoint.eq_of_idealNorm_eq fun J => by
    rw [c.idealNorm_gaussBeth]
    exact G.idealNorm_eq_norm_taylorCoeffIdeal I w hI hw J c.isNormalizedBlowup c.liesOver c.chart
      c.isAbsolutePBasis c.isLogTaylorMap

namespace GaussChoice

section Seminorm

variable {X : Scheme.{u}} {p : ℕ} {π I : X.IdealSheafData} {w : BethPoint X}

/-- The Gauss seminorm of a choice of data is the seminorm `taylorGaussSeminorm` of the seminorm of the point and the log Taylor map. -/
theorem gaussSeminorm_eq (c : GaussChoice p π I w) [IsLocallyNoetherian c.Y]
    (f : c.Y.presheaf.stalk c.point.centre) :
    c.gaussSeminorm f =
      taylorGaussSeminorm c.point.seminorm c.τ c.point.le_one c.isLogTaylorMap.constantCoeff_eq f :=
  rfl

end Seminorm

variable {X : Scheme.{u}} {p : ℕ} {π I₁ I₂ : X.IdealSheafData} {w : LinkPoint X π}

/-- Proposition 9.3.8(a): if `k : W ⟶ Z` on an open set `W` around the centre `y` of the point `w₁` of `c₁` satisfies `k ≫ g = W.ι ≫ f`, then `k(y)` is the centre `x` of the point `w₂` of `c₂`. The restriction of `w₁` to `W`, pushed along `k`, lies over `w` on `Z`, so it is `w₂`. -/
theorem map_centre_eq [IsIntegral X] [IsLocallyNoetherian X]
    (hX : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) (hI₂ : IsAdmissible π I₂)
    (c₁ : GaussChoice p π I₁ w.toBethPoint) (c₂ : GaussChoice p π I₂ w.toBethPoint)
    {W : c₁.Y.Opens} (hW : c₁.point.centre ∈ W) {k : W.toScheme ⟶ c₂.Y}
    (hk : k ≫ c₂.f = W.ι ≫ c₁.f) : k ⟨c₁.point.centre, hW⟩ = c₂.point.centre := by
  have h₁ : (c₁.point.restrictOpen W hW).LiesOver (k ≫ c₂.f) w.toBethPoint := by
    rw [hk]
    exact (c₁.point.liesOver_restrictOpen W hW).comp c₁.liesOver
  have h₂ : ((c₁.point.restrictOpen W hW).comap k).LiesOver c₂.f w.toBethPoint := by
    have h := BethPoint.liesOver_comap c₂.f ((c₁.point.restrictOpen W hW).comap k)
    rwa [← BethPoint.comap_comp, ← h₁.eq_comap] at h
  exact congrArg BethPoint.centre
    (BethPoint.eq_of_liesOver_of_isNormalizedBlowup hX hI₂ c₂.isNormalizedBlowup h₂ c₂.liesOver)

/-- The map `φ : 𝒪_{Z,x} → 𝒪_{Y,y}` of local rings of Proposition 9.3.8(a), for `k : W ⟶ Z` on an open set `W ∋ y` with `k(y) = x`: the stalk map of `k` at `y`, read on the local ring of `Y`. -/
noncomputable def stalkHom (c₁ : GaussChoice p π I₁ w.toBethPoint)
    (c₂ : GaussChoice p π I₂ w.toBethPoint) {W : c₁.Y.Opens} (hW : c₁.point.centre ∈ W)
    (k : W.toScheme ⟶ c₂.Y) (hx : k ⟨c₁.point.centre, hW⟩ = c₂.point.centre) :
    c₂.Y.presheaf.stalk c₂.point.centre →+* c₁.Y.presheaf.stalk c₁.point.centre :=
  (W.stalkIso ⟨_, hW⟩).hom.hom.comp ((k.stalkMap ⟨_, hW⟩).hom.comp
    (c₂.Y.presheaf.stalkSpecializes (specializes_of_eq hx)).hom)

/-- The map `φ` is local: it is a stalk map, followed by an isomorphism of local rings and preceded by the identification of the local rings at two equal points. -/
theorem isLocalHom_stalkHom (c₁ : GaussChoice p π I₁ w.toBethPoint)
    (c₂ : GaussChoice p π I₂ w.toBethPoint) {W : c₁.Y.Opens} (hW : c₁.point.centre ∈ W)
    {k : W.toScheme ⟶ c₂.Y} (hx : k ⟨c₁.point.centre, hW⟩ = c₂.point.centre) :
    IsLocalHom (stalkHom c₁ c₂ hW k hx) := by
  have hspec : ∀ {a b : c₂.Y} (h : a = b),
      IsLocalHom (c₂.Y.presheaf.stalkSpecializes (specializes_of_eq h)).hom := by
    rintro a b rfl
    rw [TopCat.Presheaf.stalkSpecializes_refl]
    infer_instance
  have := hspec hx
  have := isLocalHom_of_iso (W.stalkIso ⟨_, hW⟩)
  have : IsLocalHom (k.stalkMap ⟨_, hW⟩).hom := k.prop _
  have : IsLocalHom ((k.stalkMap ⟨_, hW⟩).hom.comp
      (c₂.Y.presheaf.stalkSpecializes (specializes_of_eq hx)).hom) :=
    RingHom.isLocalHom_comp _ _
  exact RingHom.isLocalHom_comp _ _

/-- The map `φ` is injective. `Y` and `Z` are integral, and `k` maps the generic point of `W` to the generic point of `Z`: both `k` of the generic point of `W` and the generic point of `Z` map to the generic point of `X`, which lies off the support of `I₂`, and `g` is an isomorphism there. -/
theorem stalkHom_injective [IsIntegral X] [IsLocallyNoetherian X]
    (hX : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    (hπ : IsNowhereDense (π.support : Set X)) (hI₁ : IsAdmissible π I₁)
    (hI₂ : IsAdmissible π I₂)
    (c₁ : GaussChoice p π I₁ w.toBethPoint) (c₂ : GaussChoice p π I₂ w.toBethPoint)
    {W : c₁.Y.Opens} (hW : c₁.point.centre ∈ W) {k : W.toScheme ⟶ c₂.Y}
    (hk : k ≫ c₂.f = W.ι ≫ c₁.f) (hx : k ⟨c₁.point.centre, hW⟩ = c₂.point.centre) :
    Function.Injective (stalkHom c₁ c₂ hW k hx) := by
  have := c₁.isNormalizedBlowup.isIntegral hX (hπ.mono hI₁)
  have := c₂.isNormalizedBlowup.isIntegral hX (hπ.mono hI₂)
  have : Nonempty W := ⟨⟨_, hW⟩⟩
  have hX₀ : closure ({genericPoint X} : Set X) ∈ irreducibleComponents X := by
    rw [irreducibleComponents_eq_singleton, Set.mem_singleton_iff]
    exact (genericPoint_spec X).def
  have hgen' : ∀ {V : Scheme.{u}} [IsIntegral V] {ρ : V ⟶ X}, PreservesGenericPoints ρ →
      ρ (genericPoint V) = genericPoint X := by
    intro V _ ρ hρ
    have h := hρ (genericPoint V) (by
      rw [irreducibleComponents_eq_singleton, Set.mem_singleton_iff]
      exact (genericPoint_spec V).def)
    rw [irreducibleComponents_eq_singleton, Set.mem_singleton_iff] at h
    exact (isGenericPoint_def.2 h).eq (genericPoint_spec X)
  have hgen : k (genericPoint W) = genericPoint c₂.Y := by
    have h₁ : c₁.f (W.ι (genericPoint W)) = genericPoint X := by
      rw [genericPoint_eq_of_isOpenImmersion W.ι]
      exact hgen' c₁.isNormalizedBlowup.preservesGenericPoints
    have h₂ := hgen' c₂.isNormalizedBlowup.preservesGenericPoints
    have h₃ : c₂.f (k (genericPoint W)) = genericPoint X := by
      rw [← Scheme.Hom.comp_apply, hk, Scheme.Hom.comp_apply, h₁]
    have hU : genericPoint X ∈ supportCompl I₂ :=
      notMem_of_isNowhereDense_of_closure_mem_irreducibleComponents hX₀ I₂.support.isClosed
        (hπ.mono hI₂)
    have := c₂.isNormalizedBlowup.isIso_restrict_supportCompl hX
    have e : (c₂.f ∣_ supportCompl I₂)
        ⟨k (genericPoint W), (c₂.f.mem_preimage).2 (h₃ ▸ hU)⟩ =
        (c₂.f ∣_ supportCompl I₂) ⟨genericPoint c₂.Y, (c₂.f.mem_preimage).2 (h₂ ▸ hU)⟩ :=
      Subtype.ext ((morphismRestrict_base_coe _ _ _).trans
        (h₃.trans (h₂.symm.trans (morphismRestrict_base_coe c₂.f (supportCompl I₂)
          ⟨genericPoint c₂.Y, (c₂.f.mem_preimage).2 (h₂ ▸ hU)⟩).symm)))
    exact congrArg Subtype.val ((c₂.f ∣_ supportCompl I₂).isOpenEmbedding.injective e)
  have hspec : ∀ {a b : c₂.Y} (h : a = b),
      Function.Injective (c₂.Y.presheaf.stalkSpecializes (specializes_of_eq h)).hom := by
    rintro a b rfl
    rw [TopCat.Presheaf.stalkSpecializes_refl]
    exact (ConcreteCategory.bijective_of_isIso (𝟙 _)).injective
  exact (ConcreteCategory.bijective_of_isIso (W.stalkIso ⟨_, hW⟩).hom).injective.comp
    ((stalkMap_injective_of_apply_genericPoint k hgen _).comp (hspec hx))

/-- The inverse image of an ideal sheaf `J` of `X` at `y` is the ideal generated by the image under `φ` of its inverse image at `x`, since `W.ι ≫ f = k ≫ g`. -/
theorem pullbackIdealAt_stalkHom (c₁ : GaussChoice p π I₁ w.toBethPoint)
    (c₂ : GaussChoice p π I₂ w.toBethPoint) {W : c₁.Y.Opens} (hW : c₁.point.centre ∈ W)
    {k : W.toScheme ⟶ c₂.Y} (hk : k ≫ c₂.f = W.ι ≫ c₁.f)
    (hx : k ⟨c₁.point.centre, hW⟩ = c₂.point.centre) (J : X.IdealSheafData) :
    pullbackIdealAt c₁.f J c₁.point.centre =
      (pullbackIdealAt c₂.f J c₂.point.centre).map (stalkHom c₁ c₂ hW k hx) := by
  rw [stalkHom, ← Ideal.map_map, ← Ideal.map_map, ← pullbackIdealAt_eq_map_stalkSpecializes,
    ← pullbackIdealAt_map_stalkIso c₁.f J W ⟨c₁.point.centre, hW⟩, ← hk]
  exact congrArg (Ideal.map _) (pullbackIdealAt_comp k c₂.f J _)

/-- Proposition 9.3.8(a): the map `φ : 𝒪_{Z,x} → 𝒪_{Y,y}` is local and injective, and `J 𝒪_{Y,y} = φ(J 𝒪_{Z,x}) 𝒪_{Y,y}` for every ideal sheaf `J` of `X`. -/
theorem stalkHom_spec [IsIntegral X] [IsLocallyNoetherian X]
    (hX : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    (hπ : IsNowhereDense (π.support : Set X)) (hI₁ : IsAdmissible π I₁)
    (hI₂ : IsAdmissible π I₂)
    (c₁ : GaussChoice p π I₁ w.toBethPoint) (c₂ : GaussChoice p π I₂ w.toBethPoint)
    {W : c₁.Y.Opens} (hW : c₁.point.centre ∈ W) {k : W.toScheme ⟶ c₂.Y}
    (hk : k ≫ c₂.f = W.ι ≫ c₁.f) (hx : k ⟨c₁.point.centre, hW⟩ = c₂.point.centre) :
    IsLocalHom (stalkHom c₁ c₂ hW k hx) ∧ Function.Injective (stalkHom c₁ c₂ hW k hx) ∧
      ∀ J : X.IdealSheafData, pullbackIdealAt c₁.f J c₁.point.centre =
        (pullbackIdealAt c₂.f J c₂.point.centre).map (stalkHom c₁ c₂ hW k hx) :=
  ⟨isLocalHom_stalkHom c₁ c₂ hW hx, stalkHom_injective hX hπ hI₁ hI₂ c₁ c₂ hW hk hx,
    pullbackIdealAt_stalkHom c₁ c₂ hW hk hx⟩

/-- Proposition 9.3.8(b) at the level of elements: if the Gauss points of `c₁` and `c₂` agree as points of `L(X, π)`, then `η₁(φ g) = η₂(g)` for every `g` in the local ring of `Z` at `x`. Let `P₁` and `P₂` be the points `ofStalk` of the two Gauss seminorms on `Y` and `Z`. The restriction of `P₁` to `W`, pushed along `k`, and `P₂` both lie over the Gauss point of `c₂` along `g`, so they are equal. Write `g` as the germ at `x` of a section `s` over an open set `V`; then both sides are the value of `k^* s` at `P₁` (`BethPoint.seminorm_germ_ofStalk`). -/
theorem gaussSeminorm_stalkHom [IsIntegral X] [IsLocallyNoetherian X]
    (hX : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) (hI₂ : IsAdmissible π I₂)
    (c₁ : GaussChoice p π I₁ w.toBethPoint) (c₂ : GaussChoice p π I₂ w.toBethPoint)
    {W : c₁.Y.Opens} (hW : c₁.point.centre ∈ W) {k : W.toScheme ⟶ c₂.Y}
    (hk : k ≫ c₂.f = W.ι ≫ c₁.f) (hx : k ⟨c₁.point.centre, hW⟩ = c₂.point.centre)
    (hη : c₁.gaussBeth = c₂.gaussBeth) (hηπ : c₂.gaussBeth.idealNorm π = Real.exp (-1))
    (g : c₂.Y.presheaf.stalk c₂.point.centre) :
    c₁.gaussSeminorm (stalkHom c₁ c₂ hW k hx g) = c₂.gaussSeminorm g := by
  set P₁ := BethPoint.ofStalk c₁.point.centre c₁.gaussSeminorm c₁.gaussSeminorm_le_one
  set P₂ := BethPoint.ofStalk c₂.point.centre c₂.gaussSeminorm c₂.gaussSeminorm_le_one
  have hcW : P₁.centre ∈ W := (BethPoint.centre_ofStalk_specializes c₁.point.centre
    c₁.gaussSeminorm c₁.gaussSeminorm_le_one).mem_open W.isOpen hW
  let L : LinkPoint X π := ⟨c₂.gaussBeth, hηπ⟩
  have h₁ : (P₁.restrictOpen W hcW).LiesOver (k ≫ c₂.f) L.toBethPoint := by
    rw [hk]
    refine (P₁.liesOver_restrictOpen W hcW).comp ?_
    change P₁.LiesOver c₁.f c₂.gaussBeth
    rw [← hη]
    exact BethPoint.liesOver_comap c₁.f P₁
  have h₂ : ((P₁.restrictOpen W hcW).comap k).LiesOver c₂.f L.toBethPoint := by
    have h := BethPoint.liesOver_comap c₂.f ((P₁.restrictOpen W hcW).comap k)
    rwa [← BethPoint.comap_comp, ← h₁.eq_comap] at h
  have hP : (P₁.restrictOpen W hcW).comap k = P₂ :=
    BethPoint.eq_of_liesOver_of_isNormalizedBlowup hX hI₂ c₂.isNormalizedBlowup h₂
      (BethPoint.liesOver_comap c₂.f P₂)
  obtain ⟨V, hxV, s, rfl⟩ := c₂.Y.presheaf.exists_germ_eq g
  have chain : ∀ (q : W.toScheme) (hq : k q ∈ V),
      (W.stalkIso q).hom.hom ((k.stalkMap q).hom ((c₂.Y.presheaf.germ V (k q) hq).hom s)) =
        (c₁.Y.presheaf.germ (W.ι ''ᵁ (k ⁻¹ᵁ V)) q.1 ⟨q, hq, rfl⟩).hom (k.app V s) := by
    intro q hq
    rw [Scheme.Hom.germ_stalkMap_apply, ← CommRingCat.comp_apply]
    exact congrArg (fun φ : _ ⟶ c₁.Y.presheaf.stalk q.1 => φ.hom (k.app V s))
      (W.germ_stalkIso_hom (V := k ⁻¹ᵁ V) q hq)
  have hyV : k ⟨c₁.point.centre, hW⟩ ∈ V := by
    rw [hx]
    exact hxV
  have hkc : k ⟨P₁.centre, hcW⟩ ∈ V := by
    have h := congrArg BethPoint.centre hP
    change k ⟨P₁.centre, hcW⟩ = P₂.centre at h
    rw [h]
    exact (BethPoint.centre_ofStalk_specializes c₂.point.centre c₂.gaussSeminorm
      c₂.gaussSeminorm_le_one).mem_open V.isOpen hxV
  have hm : P₁.centre ∈ W.ι ''ᵁ (k ⁻¹ᵁ V) := ⟨⟨P₁.centre, hcW⟩, hkc, rfl⟩
  have hm₁ : c₁.point.centre ∈ W.ι ''ᵁ (k ⁻¹ᵁ V) := ⟨⟨c₁.point.centre, hW⟩, hyV, rfl⟩
  have hs : (c₂.Y.presheaf.stalkSpecializes (specializes_of_eq hx)).hom
      ((c₂.Y.presheaf.germ V _ hxV).hom s) = (c₂.Y.presheaf.germ V _ hyV).hom s := by
    rw [← CommRingCat.comp_apply, TopCat.Presheaf.germ_stalkSpecializes]
  have hφ : stalkHom c₁ c₂ hW k hx ((c₂.Y.presheaf.germ V _ hxV).hom s) =
      (c₁.Y.presheaf.germ _ _ hm₁).hom (k.app V s) := by
    rw [stalkHom, RingHom.comp_apply, RingHom.comp_apply, hs]
    exact chain _ hyV
  have e : ((P₁.restrictOpen W hcW).comap k).seminorm ((c₂.Y.presheaf.germ V _ hkc).hom s) =
      P₁.seminorm ((c₁.Y.presheaf.germ _ _ hm).hom (k.app V s)) :=
    congrArg P₁.seminorm (chain _ hkc)
  have e₂ : ∀ (Q : BethPoint c₂.Y) (_ : Q = P₂) (hQ : Q.centre ∈ V),
      Q.seminorm ((c₂.Y.presheaf.germ V _ hQ).hom s) =
        c₂.gaussSeminorm ((c₂.Y.presheaf.germ V _ hxV).hom s) := by
    rintro Q rfl hQ
    exact BethPoint.seminorm_germ_ofStalk _ _ hxV hQ s
  exact (congrArg c₁.gaussSeminorm hφ).trans
    ((BethPoint.seminorm_germ_ofStalk c₁.gaussSeminorm c₁.gaussSeminorm_le_one hm₁ hm
      (k.app V s)).symm.trans (e.symm.trans (e₂ _ hP hkc)))

end GaussChoice

end Singularity
