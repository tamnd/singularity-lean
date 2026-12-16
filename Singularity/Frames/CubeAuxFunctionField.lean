/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.BlowupFrame
import Singularity.Frames.CubeAuxOrigin
import Singularity.Frames.DirectionConclusion
import Singularity.Frames.StableDescent

/-!
# Function field values over a point of the base change

Let `q : X_T ⟶ X_S` be a map of cube frames, `Y` the base change along `q` of a normalized blowup `Y₀` of `X_S`, and `y` a point of `Y`. The map `g : Y ⟶ Y₀` sends the generic point to the generic point, so it carries the function field of `Y₀` into that of `Y`, compatibly with `K_S ⟶ K_T`. So `g` carries a germ with value `ι(f) ∏ t_v^(n_v)` to a germ with the same value, and the `t_u` of `Y` are the coordinates `t_u` of `X_T` (item 7d.3 of Statement P).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory Limits IsLocalRing

universe u

namespace Singularity

/-- A base change of `𝔸(n; Z) ⟶ Z` between irreducible schemes maps the generic point to the generic point, since it is surjective. -/
private theorem apply_genericPoint_of_isPullback {n : Type u} {P X Z : Scheme.{u}}
    [IrreducibleSpace P] [IrreducibleSpace X] {a : P ⟶ 𝔸(n; Z)} {b : P ⟶ X} {c : X ⟶ Z}
    (h : IsPullback a b (𝔸(n; Z) ↘ Z) c) : b (genericPoint P) = genericPoint X := by
  have : Surjective b := MorphismProperty.of_isPullback (P := @Surjective) h inferInstance
  have hg := (genericPoint_spec P).image b.continuous
  rw [Set.image_univ_of_surjective b.surjective, closure_univ] at hg
  exact hg.eq (genericPoint_spec X)

/-- Two maps out of `K(X)` that extend the maps of local rings along two factorizations of one morphism `W ⟶ X` agree. -/
private theorem comp_eq_comp_of_comp_algebraMap {W X Y₁ Y₂ : Scheme.{u}} [IsIntegral W]
    [IsIntegral X] [IsIntegral Y₁] [IsIntegral Y₂] {a₁ : W ⟶ Y₁} {b₁ : Y₁ ⟶ X} {a₂ : W ⟶ Y₂}
    {b₂ : Y₂ ⟶ X} (h : a₁ ≫ b₁ = a₂ ≫ b₂) (w : W) {κ₁ : X.functionField →+* Y₁.functionField}
    {ν₁ : Y₁.functionField →+* W.functionField} {κ₂ : X.functionField →+* Y₂.functionField}
    {ν₂ : Y₂.functionField →+* W.functionField}
    (hκ₁ : κ₁.comp (algebraMap _ _) = (algebraMap _ _).comp (b₁.stalkMap (a₁ w)).hom)
    (hν₁ : ν₁.comp (algebraMap _ _) = (algebraMap _ _).comp (a₁.stalkMap w).hom)
    (hκ₂ : κ₂.comp (algebraMap _ _) = (algebraMap _ _).comp (b₂.stalkMap (a₂ w)).hom)
    (hν₂ : ν₂.comp (algebraMap _ _) = (algebraMap _ _).comp (a₂.stalkMap w).hom) :
    ν₁.comp κ₁ = ν₂.comp κ₂ := by
  have e₁ (x : X.presheaf.stalk ((a₁ ≫ b₁) w)) :
      ν₁ (κ₁ (algebraMap _ _ x)) = algebraMap _ _ (((a₁ ≫ b₁).stalkMap w).hom x) := by
    rw [Scheme.Hom.stalkMap_comp]
    exact (congrArg ν₁ (DFunLike.congr_fun hκ₁ x)).trans
      (DFunLike.congr_fun hν₁ ((b₁.stalkMap (a₁ w)).hom x))
  have e₂ (x : X.presheaf.stalk ((a₂ ≫ b₂) w)) :
      ν₂ (κ₂ (algebraMap _ _ x)) = algebraMap _ _ (((a₂ ≫ b₂).stalkMap w).hom x) := by
    rw [Scheme.Hom.stalkMap_comp]
    exact (congrArg ν₂ (DFunLike.congr_fun hκ₂ x)).trans
      (DFunLike.congr_fun hν₂ ((b₂.stalkMap (a₂ w)).hom x))
  rw [h] at e₁
  exact IsLocalization.ringHom_ext (nonZeroDivisors (X.presheaf.stalk ((a₂ ≫ b₂) w)))
    (RingHom.ext fun x => (e₁ x).trans (e₂ x).symm)

namespace LinkFrame.CubeFrame

variable {k : Type u} [Field k] {A : LinkFrame.{u} k} {S T : Finset Patching.Var}
  {C : A.CubeFrame T} {C₀ : A.CubeFrame S} {q : C.frame.X ⟶ C₀.frame.X}

/-- **Function field values over a point of the base change (item 7d.3).** Let `y` be a point of the base change `Y` of `Y₀` along `q`. Then `g : Y ⟶ Y₀` carries `x` with image `ι(f) ∏ t_v^(n_v)` in `K(Y₀)` to an element with image `ι(f) ∏ t_v^(n_v)` in `K(Y)`, and the `t_u` of `Y` are the coordinates `t_u` of `X_T`. -/
theorem Restricts.functionField_pullback_fst (hq : C.Restricts C₀ q) (hS : S ⊆ T)
    {Ξ₀ : C₀.frame.X.IdealSheafData} (hΞ₀ : C₀.frame.IsStable Ξ₀) {Y₀ : Scheme.{u}}
    {f₀ : Y₀ ⟶ C₀.frame.X} (hf₀ : IsNormalizedBlowup f₀ Ξ₀) (y : ↥(pullback f₀ q)) :
    haveI := isIntegral_of_isNormalizedBlowup hΞ₀ hf₀
    haveI := isIntegral_of_isNormalizedBlowup (hq.isStable (stalkIdeal_comap Ξ₀ q) hΞ₀)
      (isNormalizedBlowup_pullback_snd hq hf₀)
    (∀ (x : Y₀.presheaf.stalk (pullback.fst f₀ q y)) (g : A.X.functionField) (n : S → ℤ),
      algebraMap _ Y₀.functionField x =
          blowupFieldEquiv hΞ₀ hf₀ (C₀.ι g * ∏ v, C₀.coordFn v ^ n v) →
        algebraMap _ (pullback f₀ q).functionField (((pullback.fst f₀ q).stalkMap y).hom x) =
          blowupFieldEquiv (hq.isStable (stalkIdeal_comap Ξ₀ q) hΞ₀)
            (isNormalizedBlowup_pullback_snd hq hf₀)
            (C.ι g * ∏ v : S, C.coordFn ⟨v, hS v.2⟩ ^ n v)) ∧
    (∀ u : ULift.{u} ↥(T \ S), algebraMap _ (pullback f₀ q).functionField
        ((pullback f₀ q).presheaf.germ ⊤ y trivial
          ((pullback.snd f₀ q).appTop (C.coord ⟨u.down, (Finset.mem_sdiff.1 u.down.2).1⟩))) =
      blowupFieldEquiv (hq.isStable (stalkIdeal_comap Ξ₀ q) hΞ₀)
        (isNormalizedBlowup_pullback_snd hq hf₀)
        (C.coordFn ⟨u.down, (Finset.mem_sdiff.1 u.down.2).1⟩)) := by
  have := isIntegral_of_isNormalizedBlowup hΞ₀ hf₀
  have hJ := hq.isStable (stalkIdeal_comap Ξ₀ q) hΞ₀
  have hf' := isNormalizedBlowup_pullback_snd hq hf₀
  have := isIntegral_of_isNormalizedBlowup hJ hf'
  have hκ := functionFieldMap_comp_algebraMap
    (apply_genericPoint_of_isPullback hq.isPullback_sdiffCoords)
  have hgη := apply_genericPoint_of_isPullback ((IsPullback.of_hasPullback f₀ q).flip.paste_horiz
    hq.isPullback_sdiffCoords)
  refine ⟨fun x g' n hx => ?_, fun u => ?_⟩
  · have := DFunLike.congr_fun (comp_eq_comp_of_comp_algebraMap (pullback.condition (f := f₀)
      (g := q)) y
      (blowupFieldEquiv_comp_algebraMap hΞ₀ hf₀ _) (functionFieldMap_comp_algebraMap hgη y) (hκ _)
      (blowupFieldEquiv_comp_algebraMap hJ hf' y)) (C₀.ι g' * ∏ v, C₀.coordFn v ^ n v)
    simp only [RingHom.comp_apply, RingEquiv.coe_toRingHom] at this
    rw [← functionFieldMap_algebraMap hgη, hx, this]
    congr 1
    rw [map_mul, map_prod, ← hq.comp_ι hκ]
    congr 1
    exact Finset.prod_congr rfl fun v _ => by
      rw [map_zpow₀]; exact congrArg (· ^ n v) (hq.map_coord hκ v (hS v.2))
  · have : Nonempty (⊤ : C.frame.X.Opens) := ⟨⟨pullback.snd f₀ q y, trivial⟩⟩
    have h0 := Scheme.algebraMap_germ_eq_germToFunctionField C.frame.X (U := ⊤)
      (x := pullback.snd f₀ q y) trivial (C.coord ⟨u.down, (Finset.mem_sdiff.1 u.down.2).1⟩)
    exact (congrArg (algebraMap _ (pullback f₀ q).functionField)
      (Scheme.Hom.germ_stalkMap_apply (pullback.snd f₀ q) ⊤ y trivial _)).symm.trans
      ((blowupFieldEquiv_algebraMap hJ hf' y _).symm.trans (congrArg (blowupFieldEquiv hJ hf') h0))

end LinkFrame.CubeFrame

end Singularity
