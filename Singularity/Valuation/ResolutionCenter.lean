/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Alteration.Basic
import Singularity.Scheme.Reduction
import Singularity.Valuation.CenterExists
import Singularity.Monomialization.Valuation.ValuativeCriterion

/-!
# A resolution gives local uniformization

This file proves Proposition 2.1.3 of Volume 10 of the handbook. Let `X` be an integral scheme
with function field `K` and let `π : Y ⟶ X` be a resolution (`Singularity.IsResolution`). Then `Y`
is integral with function field `K`, and every valuation ring of `K` that has a centre on `X` has a
centre on `Y`, which is a regular point. If `X` is proper over a field `k`, every valuation ring of
`K` that contains `k` has a centre on `Y`, which is a regular point: every valuation of `K/k` is
uniformized on `Y`.

The two function fields are identified by the map `φ : K(X) → K(Y)` of `π`
(`Singularity.IsResolution.functionFieldMap`). The resolution maps the generic point `η_Y` of `Y`
to the generic point `η_X` of `X`, and `φ` is the map of stalks `𝒪_{X,η_X} → 𝒪_{Y,η_Y}`. It is an
isomorphism, because `π` is an isomorphism over the regular locus, which contains `η_X`. A valuation
ring `V` of `K(Y)` corresponds to the valuation ring `V.comap φ` of `K(X)`, and every valuation ring
of `K(X)` is of this form.

The proof is the one of the book. The source is integral by `Singularity.IsResolution.isIntegral`.
Let `x` be a centre of `V.comap φ` on `X`. It gives a morphism `Spec (V.comap φ) ⟶ X` that extends
the generic point (`Singularity.Scheme.specToCenter`). Together with `Spec V ⟶ Spec (V.comap φ)`
and the generic point `Spec K(Y) ⟶ Y` it forms a valuative square over `π`. The valuative criterion
of properness gives a lift `Spec V ⟶ Y`, and the image of the closed point is a centre of `V`
(`Singularity.Scheme.isCenter_of_fac`). It is a regular point because `Y` is regular. If `X` is
proper over `k`, the valuation ring has a centre on `X` by Proposition 1.4.4 of Volume 3
(`Singularity.Scheme.exists_isCenter`), and the first part applies.

The book takes `X` separated and of finite type over `k`. The proof does not use it: a centre on
`Y` exists for every resolution of an integral scheme. For separated `X` the centre is unique, by
Theorem 4.2.3(a) (`Singularity.Monomialization.subsingleton_isCenter_of_isSeparated`).

## Main results

* `Singularity.IsResolution.apply_genericPoint`: `π` maps the generic point to the generic point.
* `Singularity.IsResolution.functionFieldMap` and `Singularity.IsResolution.isIso_functionFieldMap`:
  Proposition 2.1.3, the function field of `Y` is `K`.
* `Singularity.IsResolution.bijective_comap_functionFieldMap`: the valuation rings of `K(Y)` are the
  valuation rings of `K(X)`.
* `Singularity.IsResolution.exists_isCenter_of_isCenter`: Proposition 2.1.3, a valuation with a
  centre on `X` has a centre on `Y`, which is a regular point.
* `Singularity.IsResolution.exists_isCenter_of_isProper`: Proposition 2.1.3, last claim. If `X` is
  proper over `k`, every valuation of `K/k` is uniformized on `Y`.
-/

open CategoryTheory AlgebraicGeometry Singularity.Scheme

universe u

namespace Singularity

/-- A specialization between two equal points gives an isomorphism of stalks. -/
theorem isIso_stalkSpecializes_of_eq {X : AlgebraicGeometry.Scheme.{u}} {x y : X} (e : x = y) :
    IsIso (X.presheaf.stalkSpecializes (specializes_of_eq e)) := by
  subst e
  rw [TopCat.Presheaf.stalkSpecializes_refl]
  infer_instance

namespace IsResolution

variable {X Y : AlgebraicGeometry.Scheme.{u}} [IsIntegral X] [IsIntegral Y] {π : Y ⟶ X}

/-- **The generic point goes to the generic point.** A resolution of an integral scheme maps the
generic point of the source to the generic point of the target, since it is dominant. -/
theorem apply_genericPoint (hπ : IsResolution π) : π (genericPoint Y) = genericPoint X := by
  have := hπ.isAlteration.dominant
  exact apply_genericPoint_of_isDominant π

/-- The map `K(X) → K(Y)` of a resolution of integral schemes: the map of stalks at the generic
point of `Y`, which lies over the generic point of `X`. -/
noncomputable def functionFieldMap (hπ : IsResolution π) : X.functionField ⟶ Y.functionField :=
  X.presheaf.stalkSpecializes (specializes_of_eq hπ.apply_genericPoint) ≫
    π.stalkMap (genericPoint Y)

/-- **The function field of `Y` is `K`** (Proposition 2.1.3 of Volume 10). The map
`K(X) → K(Y)` of a resolution is an isomorphism, since the resolution is an isomorphism over the
regular locus, which contains the generic point. -/
theorem isIso_functionFieldMap (hπ : IsResolution π) : IsIso hπ.functionFieldMap := by
  obtain ⟨U, hUeq, hiso⟩ := hπ.isIso_over
  have hU : π (genericPoint Y) ∈ U := by
    rw [hπ.apply_genericPoint, ← SetLike.mem_coe, hUeq]
    exact Singularity.IsResolution.genericPoint_mem_regularLocus
  have := Reduction.isIso_stalkMap_of_isIso_restrict π U _ hU
  have := isIso_stalkSpecializes_of_eq hπ.apply_genericPoint
  unfold functionFieldMap
  infer_instance

/-- The isomorphism `K(X) ≅ K(Y)` of a resolution of integral schemes. -/
noncomputable def functionFieldIso (hπ : IsResolution π) : X.functionField ≅ Y.functionField :=
  haveI := hπ.isIso_functionFieldMap
  asIso hπ.functionFieldMap

/-- The valuation rings of `K(Y)` are the valuation rings of `K(X)`: the map `V ↦ V.comap φ` is a
bijection. -/
theorem bijective_comap_functionFieldMap (hπ : IsResolution π) :
    Function.Bijective fun V : ValuationSubring Y.functionField =>
      V.comap hπ.functionFieldMap.hom := by
  have h1 : ∀ a, hπ.functionFieldIso.inv.hom (hπ.functionFieldMap.hom a) = a := fun a => by
    change (hπ.functionFieldIso.hom ≫ hπ.functionFieldIso.inv).hom a = a
    rw [Iso.hom_inv_id]
    rfl
  have h2 : ∀ b, hπ.functionFieldMap.hom (hπ.functionFieldIso.inv.hom b) = b := fun b => by
    change (hπ.functionFieldIso.inv ≫ hπ.functionFieldIso.hom).hom b = b
    rw [Iso.inv_hom_id]
    rfl
  refine ⟨fun V W h => ?_, fun W => ⟨W.comap hπ.functionFieldIso.inv.hom, ?_⟩⟩
  · ext b
    have := SetLike.ext_iff.1 h (hπ.functionFieldIso.inv.hom b)
    simp only [ValuationSubring.mem_comap, h2] at this
    exact this
  · ext a
    rw [ValuationSubring.mem_comap, ValuationSubring.mem_comap, h1]

/-- **The centre on the resolution** (Proposition 2.1.3 of Volume 10). Let `π : Y ⟶ X` be a
resolution of integral schemes and `V` a valuation ring of `K(Y)`, that is, of `K`. If `V` has a
centre `x` on `X`, then `V` has a centre `y` on `Y`, and `y` is a regular point. -/
theorem exists_isCenter_of_isCenter (hπ : IsResolution π) (V : ValuationSubring Y.functionField)
    {x : X} (hx : IsCenter (V.comap hπ.functionFieldMap.hom) x) :
    ∃ y : Y, IsCenter V y ∧ y ∈ regularLocus Y := by
  have := hπ.proper
  let ψ : CommRingCat.of (V.comap hπ.functionFieldMap.hom) ⟶ CommRingCat.of V :=
    CommRingCat.ofHom (hπ.functionFieldMap.hom.restrict _ V fun _ ha => ha)
  have key : ψ ≫ CommRingCat.ofHom (algebraMap V Y.functionField) =
      CommRingCat.ofHom (algebraMap (V.comap hπ.functionFieldMap.hom) X.functionField) ≫
        hπ.functionFieldMap := by
    ext a
    rfl
  have hsq : Y.fromSpecStalk (genericPoint Y) ≫ π =
      Spec.map (CommRingCat.ofHom (algebraMap V Y.functionField)) ≫
        Spec.map ψ ≫ specToCenter hx := by
    rw [← Category.assoc, ← Spec.map_comp, key, Spec.map_comp, Category.assoc, specToCenter_fac,
      functionFieldMap, Spec.map_comp, Category.assoc,
      AlgebraicGeometry.Scheme.SpecMap_stalkSpecializes_fromSpecStalk,
      AlgebraicGeometry.Scheme.SpecMap_stalkMap_fromSpecStalk]
  let sq : ValuativeCommSq π :=
    { R := V
      K := Y.functionField
      i₁ := Y.fromSpecStalk (genericPoint Y)
      i₂ := Spec.map ψ ≫ specToCenter hx
      commSq := ⟨hsq⟩ }
  obtain ⟨l⟩ := ((Monomialization.valuativeCriterion_of_isProper π).existence sq).exists_lift
  exact ⟨_, isCenter_of_fac l.l l.fac_left, hπ.regular _⟩

/-- **Resolution gives local uniformization** (Proposition 2.1.3 of Volume 10, last claim). Let
`π : Y ⟶ X` be a resolution of an integral scheme `X` that is proper over a field `k`, and let `V`
be a valuation ring of `K(Y)`, that is, of `K`, that contains `k`. Then `V` has a centre on `Y`, and
it is a regular point: `V` is uniformized on `Y`. -/
theorem exists_isCenter_of_isProper (hπ : IsResolution π) {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) [IsProper p] (V : ValuationSubring Y.functionField)
    (hV : ∀ a : k, hπ.functionFieldMap.hom (structureMap p a) ∈ V) :
    ∃ y : Y, IsCenter V y ∧ y ∈ regularLocus Y := by
  obtain ⟨x, hx⟩ := exists_isCenter p (V.comap hπ.functionFieldMap.hom) hV
  exact hπ.exists_isCenter_of_isCenter V hx

end IsResolution

end Singularity
