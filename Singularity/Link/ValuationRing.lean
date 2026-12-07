/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.AlgebraicGeometry.Stalk
import Mathlib.RingTheory.Valuation.ExtendToLocalization
import Mathlib.RingTheory.Valuation.Quotient
import Mathlib.RingTheory.Valuation.ValuationSubring
import Singularity.Link.Separation

/-!
# Points of `X^beth` and morphisms from valuation rings

This file proves the part of Proposition 7.1.5 of Volume 10 that the normalized link needs: a point `w` of `X^beth` is a morphism `Spec κ(ξ_w)° ⟶ X` from the spectrum of a valuation ring, and a morphism from the same valuation ring to a scheme `Y` over `X` gives a point of `Y^beth` over `w`.

A point `w` of `X^beth` (`Singularity.BethPoint`) is a centre `x` and a multiplicative seminorm on `𝒪_{X,x}`, bounded by `1` and smaller than `1` on the maximal ideal. Its kernel is a prime ideal `𝔭` of `𝒪_{X,x}`, the point `ξ_w`, and the seminorm is an absolute value on the field `κ(ξ_w) = Frac(𝒪_{X,x} / 𝔭)`. Its valuation ring `κ(ξ_w)°` contains the image of `𝒪_{X,x}`, and the map `𝒪_{X,x} → κ(ξ_w)°` is local because the seminorm is smaller than `1` on the maximal ideal. This gives the morphism `Spec κ(ξ_w)° ⟶ Spec 𝒪_{X,x} ⟶ X`.

## Main definitions

* `Singularity.BethPoint.ValuationField w`: the field `κ(ξ_w)`, the fraction field of the quotient of the local ring at the centre by the kernel of the seminorm.
* `Singularity.BethPoint.valuation w`: the absolute value of `w` on `κ(ξ_w)`, as a valuation with values in `ℝ≥0`.
* `Singularity.BethPoint.valuationRing w`: its valuation ring `κ(ξ_w)°`.
* `Singularity.BethPoint.toSpec w`: the morphism `Spec κ(ξ_w)° ⟶ X`, which sends the closed point to the centre.
* `Singularity.BethPoint.toSpecField w`: the morphism `Spec κ(ξ_w) ⟶ X`.
* `Singularity.BethPoint.ofSpec v l`: the point of `Y^beth` given by a valuation `v` of a field `K` with values in `ℝ≥0` and a morphism `l : Spec K° ⟶ Y`. Its centre is the image of the closed point.

## Main results

* `Singularity.BethPoint.seminorm_eq_valuation`: the seminorm of `w` is the valuation of `w` on the image of the local ring.
* `Singularity.BethPoint.toSpec_closedPoint`: the closed point goes to the centre.
* `Singularity.BethPoint.map_toSpec`: `Spec κ(ξ_w) ⟶ Spec κ(ξ_w)° ⟶ X` is `toSpecField w`.
* `Singularity.BethPoint.liesOver_ofSpec`: if `l : Spec κ(ξ_w)° ⟶ Y` lifts `toSpec w` along `p : Y ⟶ X`, then `ofSpec w.valuation l` lies over `w`. This is the step from the valuative criterion to points of the link.
* `Singularity.BethPoint.ofSpec_toSpec`: the point given by `toSpec w` is `w`.

## The choices

The book defines `X^beth` by the morphisms `Spec κ(ξ_w)° ⟶ X`. The Lean structure records the centre and the seminorm on the local ring, which is the form of Proposition 7.1.5(4). This file goes back from the Lean form to morphisms, which is the direction that the valuative criterion needs. The field `κ(ξ_w)` is built from the local ring at the centre, not from the residue field of the scheme at `ξ_w`, which is the same field.
-/

open AlgebraicGeometry CategoryTheory IsLocalRing

open scoped NNReal

universe u

namespace Singularity

section ValuationSeminorm

variable {K B : Type*} [Field K] [CommRing B]

/-- The multiplicative seminorm `b ↦ v(ψ b)` on `B`, for a ring map `ψ : B → K` and a valuation
`v` of `K` with values in `ℝ≥0`. -/
noncomputable def seminormOfValuation (v : Valuation K ℝ≥0) (ψ : B →+* K) : MulRingSeminorm B where
  toFun b := v (ψ b)
  map_zero' := by simp
  add_le' a b := by
    rw [map_add]
    exact_mod_cast (v.map_add _ _).trans (max_le_add_of_nonneg zero_le zero_le)
  neg' a := by simp
  map_one' := by simp
  map_mul' a b := by simp

@[simp]
theorem seminormOfValuation_apply (v : Valuation K ℝ≥0) (ψ : B →+* K) (b : B) :
    seminormOfValuation v ψ b = v (ψ b) :=
  rfl

/-- An element of the valuation ring of `v` has valuation smaller than `1` exactly when it is in
the maximal ideal. -/
theorem valuation_lt_one_iff_mem_maximalIdeal (v : Valuation K ℝ≥0) (r : v.valuationSubring) :
    v r < 1 ↔ r ∈ maximalIdeal v.valuationSubring := by
  rw [ValuationSubring.valuation_lt_one_iff,
    (Valuation.isEquiv_valuation_valuationSubring v).lt_one_iff_lt_one]

end ValuationSeminorm

namespace BethPoint

variable {X Y : Scheme.{u}} (w : BethPoint X)

/-- The seminorm of `w` as a valuation of the local ring at the centre, with values in `ℝ≥0`. It is
ultrametric because the seminorm is bounded by `1`. -/
noncomputable def stalkValuation : Valuation (X.presheaf.stalk w.centre) ℝ≥0 where
  toFun a := ⟨w.seminorm a, apply_nonneg _ _⟩
  map_zero' := NNReal.eq (map_zero w.seminorm)
  map_one' := NNReal.eq (map_one w.seminorm)
  map_mul' a b := NNReal.eq (map_mul w.seminorm a b)
  map_add_le_max' a b := by
    change w.seminorm (a + b) ≤ max (w.seminorm a) (w.seminorm b)
    exact seminorm_add_le_max w.seminorm w.le_one a b

@[simp]
theorem coe_stalkValuation (a : X.presheaf.stalk w.centre) :
    (w.stalkValuation a : ℝ) = w.seminorm a :=
  rfl

/-- The field `κ(ξ_w)`: the fraction field of the quotient of the local ring at the centre by the
kernel of the seminorm. -/
abbrev ValuationField : Type u :=
  FractionRing (X.presheaf.stalk w.centre ⧸ w.stalkValuation.supp)

/-- The map from the local ring at the centre to `κ(ξ_w)`. -/
noncomputable def toField : X.presheaf.stalk w.centre →+* w.ValuationField :=
  (algebraMap (X.presheaf.stalk w.centre ⧸ w.stalkValuation.supp) w.ValuationField).comp
    (Ideal.Quotient.mk _)

theorem nonZeroDivisors_le_primeCompl :
    nonZeroDivisors (X.presheaf.stalk w.centre ⧸ w.stalkValuation.supp) ≤
      (w.stalkValuation.onQuot le_rfl).supp.primeCompl := by
  intro s hs hs'
  rw [Valuation.supp_quot_supp] at hs'
  exact nonZeroDivisors.ne_zero hs hs'

/-- The absolute value of `w` on `κ(ξ_w)`, as a valuation with values in `ℝ≥0`. -/
noncomputable def valuation : Valuation w.ValuationField ℝ≥0 :=
  (w.stalkValuation.onQuot le_rfl).extendToLocalization w.nonZeroDivisors_le_primeCompl
    w.ValuationField

theorem valuation_toField (a : X.presheaf.stalk w.centre) :
    w.valuation (w.toField a) = w.stalkValuation a := by
  rw [valuation, toField, RingHom.comp_apply, Valuation.extendToLocalization_apply_map_apply]
  rfl

/-- The seminorm of `w` is the valuation of `w` on the image of the local ring at the centre. -/
theorem seminorm_eq_valuation (a : X.presheaf.stalk w.centre) :
    w.seminorm a = w.valuation (w.toField a) := by
  rw [valuation_toField, coe_stalkValuation]

/-- The valuation ring `κ(ξ_w)°` of `w`. -/
noncomputable abbrev valuationRing : ValuationSubring w.ValuationField :=
  w.valuation.valuationSubring

/-- The map from the local ring at the centre to the valuation ring `κ(ξ_w)°`. -/
noncomputable def toValuationRing : X.presheaf.stalk w.centre →+* w.valuationRing :=
  w.toField.codRestrict w.valuationRing fun a => by
    rw [Valuation.mem_valuationSubring_iff, valuation_toField, ← NNReal.coe_le_coe,
      coe_stalkValuation, NNReal.coe_one]
    exact w.le_one a

@[simp]
theorem coe_toValuationRing (a : X.presheaf.stalk w.centre) :
    (w.toValuationRing a : w.ValuationField) = w.toField a :=
  rfl

instance isLocalHom_toValuationRing : IsLocalHom w.toValuationRing := by
  refine ⟨fun a ha => ?_⟩
  by_contra hna
  have hlt : w.seminorm a < 1 := w.lt_one a hna
  rw [seminorm_eq_valuation, ← coe_toValuationRing] at hlt
  have hm := (valuation_lt_one_iff_mem_maximalIdeal w.valuation _).mp (by exact_mod_cast hlt)
  exact hm ha

/-- The morphism `Spec κ(ξ_w)° ⟶ X` of the point `w`: the map of the local ring at the centre to
the valuation ring, followed by `Spec 𝒪_{X,x} ⟶ X`. -/
noncomputable def toSpec : Spec (CommRingCat.of w.valuationRing) ⟶ X :=
  Spec.map (CommRingCat.ofHom w.toValuationRing) ≫ X.fromSpecStalk w.centre

/-- The morphism `Spec κ(ξ_w) ⟶ X` of the point `w`. -/
noncomputable def toSpecField : Spec (CommRingCat.of w.ValuationField) ⟶ X :=
  Spec.map (CommRingCat.ofHom w.toField) ≫ X.fromSpecStalk w.centre

instance isLocalHom_ofHom_toValuationRing :
    IsLocalHom (CommRingCat.ofHom w.toValuationRing).hom :=
  w.isLocalHom_toValuationRing

set_option backward.isDefEq.respectTransparency false in
/-- The closed point of `Spec κ(ξ_w)°` goes to the centre of `w`. -/
theorem toSpec_closedPoint :
    w.toSpec (closedPoint (CommRingCat.of w.valuationRing)) = w.centre :=
  congrArg Sigma.fst ((SpecToEquivOfLocalRing X (CommRingCat.of w.valuationRing)).apply_symm_apply
    ⟨w.centre, CommRingCat.ofHom w.toValuationRing, inferInstance⟩)

/-- `Spec κ(ξ_w) ⟶ Spec κ(ξ_w)° ⟶ X` is the morphism `Spec κ(ξ_w) ⟶ X` of `w`. -/
theorem map_toSpec :
    Spec.map (CommRingCat.ofHom (algebraMap w.valuationRing w.ValuationField)) ≫ w.toSpec =
      w.toSpecField := by
  rw [toSpec, ← Category.assoc, ← Spec.map_comp]
  rfl

/-- The point of `Y^beth` given by a valuation `v` of a field `K` with values in `ℝ≥0` and a
morphism `l : Spec K° ⟶ Y` from the spectrum of its valuation ring. The centre is the image of
the closed point, and the seminorm is `v` on the local ring there. -/
noncomputable def ofSpec {K : Type u} [Field K] (v : Valuation K ℝ≥0)
    (l : Spec (CommRingCat.of v.valuationSubring) ⟶ Y) : BethPoint Y where
  centre := l (closedPoint (CommRingCat.of v.valuationSubring))
  seminorm := seminormOfValuation v (v.valuationSubring.subtype.comp (Scheme.stalkClosedPointTo l).hom)
  le_one b := by
    rw [seminormOfValuation_apply, ← NNReal.coe_one, NNReal.coe_le_coe]
    exact ((Scheme.stalkClosedPointTo l).hom b).2
  lt_one b hb := by
    rw [seminormOfValuation_apply, ← NNReal.coe_one, NNReal.coe_lt_coe]
    exact (valuation_lt_one_iff_mem_maximalIdeal v _).mpr
      (map_nonunit (Scheme.stalkClosedPointTo l).hom b hb)

theorem ofSpec_seminorm {K : Type u} [Field K] (v : Valuation K ℝ≥0)
    (l : Spec (CommRingCat.of v.valuationSubring) ⟶ Y) (b : Y.presheaf.stalk (l (closedPoint _))) :
    (ofSpec v l).seminorm b = v ((Scheme.stalkClosedPointTo l).hom b) :=
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The germ of a section `s` over `U` at the image of the closed point, followed by the map of
`g = toSpec w` on stalks, is the image of the germ at the centre in `κ(ξ_w)°`. The morphism `g` is
a variable so that the point at which the germ is taken can be rewritten. -/
theorem stalkClosedPointTo_germ_of_eq (g : Spec (CommRingCat.of w.valuationRing) ⟶ X)
    (hg : g = w.toSpec) (U : X.Opens) (hU : g (closedPoint _) ∈ U) (s : Γ(X, U)) :
    (Scheme.stalkClosedPointTo g).hom (X.presheaf.germ U _ hU s) =
      w.toValuationRing (X.presheaf.germ U w.centre
        (by rw [← w.toSpec_closedPoint, ← hg]; exact hU) s) := by
  subst hg
  exact congrArg (fun φ => φ.hom s)
    (Scheme.germ_stalkClosedPointTo_Spec_fromSpecStalk (CommRingCat.ofHom w.toValuationRing) U hU)

set_option backward.isDefEq.respectTransparency false in
/-- If `l : Spec κ(ξ_w)° ⟶ Y` lifts the morphism of `w` along `p : Y ⟶ X`, then the point of
`Y^beth` given by `l` lies over `w`. -/
theorem liesOver_ofSpec {p : Y ⟶ X} (l : Spec (CommRingCat.of w.valuationRing) ⟶ Y)
    (hl : l ≫ p = w.toSpec) : (ofSpec w.valuation l).LiesOver p w := by
  have hc : p (ofSpec w.valuation l).centre = w.centre := by
    change (l ≫ p) (closedPoint (CommRingCat.of w.valuationRing)) = w.centre
    rw [hl]
    exact w.toSpec_closedPoint
  refine ⟨hc, fun U hU s => ?_⟩
  have h2 : (l ≫ p) (closedPoint (CommRingCat.of w.valuationRing)) ∈ U := by
    rw [hl, toSpec_closedPoint]
    exact hU
  have key := stalkClosedPointTo_germ_of_eq w (l ≫ p) hl U h2 s
  have e2 : (Scheme.stalkClosedPointTo (l ≫ p)).hom (X.presheaf.germ U _ h2 s) =
      (Scheme.stalkClosedPointTo l).hom
        (Y.presheaf.germ (p ⁻¹ᵁ U) (l (closedPoint (CommRingCat.of w.valuationRing))) h2
          (p.app U s)) := by
    rw [Scheme.stalkClosedPointTo_comp]
    exact congrArg (Scheme.stalkClosedPointTo l).hom (Scheme.Hom.germ_stalkMap_apply p U _ h2 s)
  show (w.valuation ((Scheme.stalkClosedPointTo l).hom
    (Y.presheaf.germ (p ⁻¹ᵁ U) (l (closedPoint (CommRingCat.of w.valuationRing))) h2
      (p.app U s)) : w.ValuationField) : ℝ) = _
  rw [← e2, key, coe_toValuationRing, ← seminorm_eq_valuation]

/-- The point of `X^beth` given by the morphism `toSpec w` is `w`. -/
theorem ofSpec_toSpec : ofSpec w.valuation w.toSpec = w := by
  refine ext_of_germ (w.toSpec_closedPoint : (ofSpec w.valuation w.toSpec).centre = w.centre)
    fun U hU s => ?_
  rw [seminorm_eq_valuation w, ← coe_toValuationRing,
    ← stalkClosedPointTo_germ_of_eq w w.toSpec rfl U.1 hU s]
  rfl

end BethPoint

end Singularity
