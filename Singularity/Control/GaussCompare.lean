/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Control.CommonRefinement
import Singularity.Control.GaussChoice
import Singularity.Frames.CubeRestrict

/-!
# Comparing two choices of data along a local factorization

This file builds the map of local rings in Proposition 9.3.8(a) of Volume 10 of the handbook, item (G.3c) of the plan for Statement P on issue #1432.

Let `X` be integral and locally Noetherian with integrally closed local rings, `π` an ideal sheaf with nowhere dense support, `I₁` and `I₂` admissible for `π`, and `w` a point of `L(X, π)`. Let `c₁` and `c₂` be choices of data for the Gauss points of `I₁` and `I₂` at `w` (`GaussChoice`), with normalized blowups `f : Y ⟶ X` and `g : Z ⟶ X` and points `w₁` of `Y^beth` and `w₂` of `Z^beth` over `w`, with centres `y` and `x`. Suppose that `f` factors through `g` near `y`: there are an open set `W ∋ y` of `Y` and `k : W ⟶ Z` with `k ≫ g = W.ι ≫ f`, as in Proposition 9.3.8(a).

The restriction of `w₁` to `W`, pushed along `k`, lies over `w` on `Z`, and so does `w₂`. A point of a normalized blowup along an admissible ideal over a point of `L(X, π)` is unique (`BethPoint.eq_of_liesOver_of_isNormalizedBlowup`), so the two points are equal and `k(y) = x` (`GaussChoice.map_centre_eq`). The stalk map of `k` at `y` is then a local map `φ : 𝒪_{Z,x} → 𝒪_{Y,y}` (`GaussChoice.stalkHom`). It is injective: `Y` and `Z` are integral, `f` and `g` are isomorphisms off the supports of `I₁` and `I₂`, which do not contain the generic point of `X`, so `k` maps the generic point of `W` to the generic point of `Z`, and the stalk map of such a morphism of integral schemes is compatible with the map of function fields, which is injective. The inverse image of an ideal sheaf `J` of `X` at `y` is the image under `φ` of its inverse image at `x`, by `W.ι ≫ f = k ≫ g`.

## Main definitions

* `GaussChoice.stalkHom`: the map `φ : 𝒪_{Z,x} → 𝒪_{Y,y}` of local rings given by `k`.

## Main results

* `GaussChoice.gaussSeminorm_eq`: the Gauss seminorm of a choice of data is the seminorm `taylorGaussSeminorm` of its log Taylor map.
* `stalkMap_injective_of_apply_genericPoint`: a morphism of integral schemes that maps the generic point to the generic point is injective on local rings.
* `GaussChoice.map_centre_eq`: `k(y) = x`.
* `GaussChoice.isLocalHom_stalkHom`, `GaussChoice.stalkHom_injective`: `φ` is local and injective.
* `GaussChoice.pullbackIdealAt_stalkHom`: `J 𝒪_{Y,y} = φ(J 𝒪_{Z,x}) 𝒪_{Y,y}` for every ideal sheaf `J` of `X`.
* `GaussChoice.stalkHom_spec`: the three properties of `φ` together.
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

end GaussChoice

end Singularity
