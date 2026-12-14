/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.SchemeCenter

/-!
# Centres on separated and proper models

Theorem 4.2.3 of Volume 10 of the handbook, the valuative criteria. Let `X` be a model of `K/k` and `v` a valuation of `K` trivial on `k`. (a) If `X` is separated over `k`, then `v` has at most one centre on `X`. (b) If `X` is proper over `k`, then `v` has exactly one centre on `X`. More generally, if `f : Y ⟶ X` is proper, every valuative square over `f` has exactly one lift.

## Centres are morphisms

Let `X` be an integral scheme with function field `K`, and `V` a valuation ring of `K`. A centre of `V` is `Singularity.Scheme.IsCenter`. As in the discussion before the theorem in the book, the centres of `V` on `X` are the images of the closed point under the morphisms `Spec V ⟶ X` that extend the inclusion `Spec K ⟶ X` of the generic point (`isCenter_iff_exists_fac`). One direction is `Singularity.Scheme.specToCenter`, and the other is `Singularity.Scheme.isCenter_of_fac`.

## The criteria

The general statement (`valuativeCriterion_of_isProper`) is the valuative criterion of properness of Mathlib, `AlgebraicGeometry.IsProper.eq_valuativeCriterion`, which needs no noetherian hypothesis. The book takes `X` over `Spec k`. We take `X` over any separated scheme `S`, with the structure morphism `p : X ⟶ S`. A valuation ring `V` of `K` over `S` is a morphism `i : Spec V ⟶ S` that agrees with `p` on the generic point. For `S = Spec k` such a morphism is `Spec` of a ring map `k ⟶ V`, which says that `v` is trivial on `k` (`existsUnique_isCenter_of_isProper_spec`).

* (a) is `subsingleton_isCenter_of_isSeparated`: if `p` is separated, there is at most one centre. No morphism `i` is needed. It reduces to `Singularity.Scheme.eq_of_isCenter`, since `X` is then separated.
* (b) is `existsUnique_isCenter_of_isProper`: if `p` is proper, the valuative square of `i` has a lift `Spec V ⟶ X`, whose closed point is a centre, and the centre is unique by (a).

## Main results

* `Singularity.Monomialization.valuativeCriterion_of_isProper`: every valuative square over a proper morphism has exactly one lift.
* `Singularity.Monomialization.isCenter_iff_exists_fac`: the centres are the morphisms `Spec V ⟶ X` that extend the generic point.
* `Singularity.Monomialization.subsingleton_isCenter_of_isSeparated`: **Theorem 4.2.3(a).**
* `Singularity.Monomialization.existsUnique_isCenter_of_isProper`: **Theorem 4.2.3(b).**
* `Singularity.Monomialization.existsUnique_isCenter_of_isProper_spec`: Theorem 4.2.3(b) over `Spec k`.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing Singularity.Scheme

universe u

namespace Singularity.Monomialization

/-- **The valuative criterion of properness.** If `f : Y ⟶ X` is proper, every valuative square over `f` has exactly one lift. This is the last sentence of Theorem 4.2.3 of Volume 10, from `AlgebraicGeometry.IsProper.eq_valuativeCriterion`. -/
theorem valuativeCriterion_of_isProper {X Y : AlgebraicGeometry.Scheme.{u}} (f : Y ⟶ X)
    [IsProper f] : ValuativeCriterion f := by
  have h : (ValuativeCriterion ⊓ @QuasiCompact ⊓ @QuasiSeparated ⊓ @LocallyOfFiniteType) f := by
    rw [← IsProper.eq_valuativeCriterion]
    infer_instance
  exact h.1.1.1

variable {X S : AlgebraicGeometry.Scheme.{u}} [IsIntegral X]

/-- **Centres are morphisms.** A point `x` of `X` is a centre of `V` if and only if it is the image of the closed point under a morphism `Spec V ⟶ X` that extends the inclusion of the generic point. -/
theorem isCenter_iff_exists_fac {V : ValuationSubring X.functionField} {x : X} :
    IsCenter V x ↔ ∃ g : Spec (CommRingCat.of V) ⟶ X,
      Spec.map (CommRingCat.ofHom (algebraMap V X.functionField)) ≫ g =
        X.fromSpecStalk (genericPoint X) ∧ g (closedPoint (CommRingCat.of V)) = x := by
  constructor
  · intro h
    exact ⟨specToCenter h, specToCenter_fac h, specToCenter_closedPoint h⟩
  · rintro ⟨g, hg, rfl⟩
    exact isCenter_of_fac g hg

/-- **Theorem 4.2.3(a).** If `X` is separated over a separated scheme `S`, for instance over `Spec k`, then a valuation ring of the function field has at most one centre on `X`. -/
theorem subsingleton_isCenter_of_isSeparated [S.IsSeparated] (p : X ⟶ S) [IsSeparated p]
    (V : ValuationSubring X.functionField) : {x : X | IsCenter V x}.Subsingleton := by
  have : X.IsSeparated := ⟨by rw [← terminal.comp_from p]; infer_instance⟩
  exact fun _ hx _ hy => eq_of_isCenter hx hy

/-- **Theorem 4.2.3(b).** Let `X` be proper over a separated scheme `S`, and let `V` be a valuation ring of the function field `K` with a morphism `i : Spec V ⟶ S` that agrees with `X ⟶ S` on `Spec K`. Then `V` has exactly one centre on `X`. -/
theorem existsUnique_isCenter_of_isProper [S.IsSeparated] (p : X ⟶ S) [IsProper p]
    {V : ValuationSubring X.functionField} (i : Spec (CommRingCat.of V) ⟶ S)
    (hi : X.fromSpecStalk (genericPoint X) ≫ p =
      Spec.map (CommRingCat.ofHom (algebraMap V X.functionField)) ≫ i) :
    ∃! x : X, IsCenter V x := by
  let sq : ValuativeCommSq p :=
    { R := V
      K := X.functionField
      i₁ := X.fromSpecStalk (genericPoint X)
      i₂ := i
      commSq := ⟨hi⟩ }
  obtain ⟨l⟩ := ((valuativeCriterion_of_isProper p).existence sq).exists_lift
  have hc : IsCenter V (l.l (closedPoint (CommRingCat.of V))) := isCenter_of_fac l.l l.fac_left
  exact ⟨_, hc, fun y hy => subsingleton_isCenter_of_isSeparated p V hy hc⟩

/-- **Theorem 4.2.3(b) over `Spec k`.** Let `X` be proper over `Spec k`, and let `V` be a valuation ring of the function field `K` that contains `k`: the map `k ⟶ K` of `X` factors through `φ : k ⟶ V`. Then `V` has exactly one centre on `X`. -/
theorem existsUnique_isCenter_of_isProper_spec {k : CommRingCat.{u}} (p : X ⟶ Spec k)
    [IsProper p] {V : ValuationSubring X.functionField} (φ : k ⟶ CommRingCat.of V)
    (hφ : X.fromSpecStalk (genericPoint X) ≫ p =
      Spec.map (φ ≫ CommRingCat.ofHom (algebraMap V X.functionField))) :
    ∃! x : X, IsCenter V x :=
  existsUnique_isCenter_of_isProper p (Spec.map φ) (by rw [hφ, Spec.map_comp])

end Singularity.Monomialization
