/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.AlgebraicGeometry.ValuativeCriterion
import Singularity.Valuation.T8BridgeScheme

/-!
# Centers of valuations along a map of integral schemes

This file is a part of the Lean work on Target T8. It proves one step of box S5b of milestone S16 (#686). The file `Singularity/Valuation/T8BridgeScheme.lean` turns K1 into a map `σ : W ⟶ X` of integral schemes with function field `K`, which is the identity in `K` on the stalks (`Singularity.T8ModelSchemeData.IsKMap`). This file proves two facts about such a map. They are the scheme side of Proposition 12.14.11 and of Step 4 of the proof of Theorem 12.14.14 of Volume 9 of the handbook.

1. Centers lift along `σ` if `σ` is universally closed. Let `V` be a valuation ring of `K` that dominates the stalk of `X` at `x`. Then there is a point `w` of `W` over `x`, and `V` dominates the stalk of `W` at `w`.
2. Over an open set where `σ` is an isomorphism, the stalk of `W` at `w` and the stalk of `X` at `σ w` are the same subring of `K`.

The proof of the first fact is the valuative criterion of Mathlib. The point `x` and the map of its stalk to `V` give a map `Spec V ⟶ X`. The generic point of `W` gives a map `Spec K ⟶ W`. The square commutes because `σ` is the identity in `K`. A lift `Spec V ⟶ W` sends the closed point to `w`. The map `Spec 𝒪_{W,w} ⟶ W` is a monomorphism, so the lift is the identity in `K` on the stalk at `w`.

## Main definitions

* `Dominates V φ`: the valuation ring `V` of `K` dominates the ring map `φ : R → K`. The image of `φ` is in `V`, and `φ` sends the nonunits of `R` to the maximal ideal of `V`.

## Main results

* `map_genericPoint_of_isKMap`: a map of integral schemes that is the identity in `K` sends the generic point to the generic point.
* `exists_dominates_of_universallyClosed`: the first fact.
* `range_stalkValue_le_of_isKMap`: the stalk of `X` at `σ w` is in the stalk of `W` at `w`, as subrings of `K`.
* `range_stalkValue_eq_of_isIso`: the second fact.
* `dominates_of_range_eq_centerLocalRing`: a valuation ring `V` that contains a chart `A` dominates each ring map onto the local ring of `A` at the center of `V`.
* `exists_center_of_universallyClosed`: the two facts in the language of models. Let `x` be a point of `X` whose stalk is the local ring of a chart `A ⊆ V` at the center of `V`. Then there is a point `w` over `x`, and `V` dominates the stalk at `w`, which contains this local ring. If `σ w` lies over the open set where `σ` is an isomorphism, the stalk at `w` is this local ring.

## The choices

The domination is a property of a ring map `φ : R → K`, not of a subring of `K`. The stalks of a scheme map to `K` by `Singularity.T8TraceIdeal.stalkValue`, and the image of this map is the local ring of the point in `K`. The map `σ` is asked to be universally closed. A proper map is universally closed. The map `σ` need not be separated for the existence of a center.

## What is not proved

This file does not identify the image of the stalk of the scheme of a model at a point with the local ring of the point (`Singularity.T8ModelSchemeData.modelLocalRing`). With this identification, `exists_center_of_universallyClosed` applies to the scheme of a model and its center points.

## References

* [Har] R. Hartshorne, *Algebraic geometry*, Graduate Texts in Mathematics 52, 1977, Chapter II, Section 4.
* The handbook, Volume 9, Proposition 12.14.11 and Theorem 12.14.14.
-/

open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

namespace Singularity.T8BridgeProper

open T8ModelSchemeData T8TraceIdeal T8BridgeScheme T8Models

variable {K : Type u} [Field K]

/-! ### Domination -/

section Dominates

/-- The valuation ring `V` of `K` dominates the ring map `φ : R → K`: the image of `φ` is in `V`, and `φ` sends each nonunit of `R` to the maximal ideal of `V`. -/
def Dominates {R : Type*} [CommRing R] (V : ValuationSubring K) (φ : R →+* K) : Prop :=
  (∀ y, φ y ∈ V) ∧ ∀ y, ¬ IsUnit y → V.valuation (φ y) < 1

variable {R : Type*} [CommRing R] {V : ValuationSubring K} {φ : R →+* K}

/-- A ring map with values in `V` that is a local map to `V` is dominated by `V`. -/
theorem dominates_of_isLocalHom (ψ : R →+* V) [IsLocalHom ψ] (h : ∀ y, (ψ y : K) = φ y) :
    Dominates V φ := by
  refine ⟨fun y => h y ▸ (ψ y).2, fun y hy => ?_⟩
  rw [← h]
  refine ((V.valuation_le_one_iff _).mpr (ψ y).2).lt_of_ne fun h1 => hy ?_
  exact isUnit_of_map_unit ψ y ((V.valuation_eq_one_iff (ψ y)).mpr h1)

/-- The map to `V` of a ring map that `V` dominates. -/
def toValuationSubring (h : Dominates V φ) : R →+* V :=
  φ.codRestrict V h.1

@[simp]
theorem coe_toValuationSubring (h : Dominates V φ) (y : R) :
    (toValuationSubring h y : K) = φ y :=
  rfl

/-- The map to `V` of a ring map that `V` dominates is a local map. -/
instance isLocalHom_toValuationSubring (h : Dominates V φ) :
    IsLocalHom (toValuationSubring h) := by
  refine ⟨fun y hy => ?_⟩
  by_contra hny
  have h1 := (V.valuation_eq_one_iff _).mp hy
  rw [coe_toValuationSubring] at h1
  exact (h.2 y hny).ne h1

end Dominates

/-! ### The generic point -/

section Generic

variable {W X : Scheme.{u}} [IsIntegral W] [IsIntegral X] (eW : W.functionField ≃+* K)
  (e : X.functionField ≃+* K) (σ : W ⟶ X)

/-- **A `K`-map sends the generic point to the generic point.** Let `σ : W ⟶ X` be a map of integral schemes that is the identity in `K` on the stalks. Then `σ` sends the generic point of `W` to the generic point of `X`. Otherwise a section `f` near `x = σ ξ` vanishes at `x` but not at the generic point of `X`. Its germ at `x` is a nonunit, so its image in the function field of `W` is zero, but its value in `K` is not zero. -/
theorem map_genericPoint_of_isKMap (hσ : IsKMap (stalkValue eW) (stalkValue e) σ) :
    σ (genericPoint W) = genericPoint X := by
  have h2 : genericPoint X ⤳ σ (genericPoint W) := (genericPoint_spec X).specializes trivial
  by_contra hne
  have hξ : genericPoint X ∉ closure {σ (genericPoint W)} := fun h =>
    hne ((specializes_iff_mem_closure.mpr h).antisymm h2).eq
  let O : X.Opens := ⟨(closure {σ (genericPoint W)})ᶜ, isClosed_closure.isOpen_compl⟩
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (σ (genericPoint W))) isOpen_univ
  obtain ⟨f, hfO, hξf⟩ := hU.exists_basicOpen_le (V := O) ⟨genericPoint X, hξ⟩
    (genericPoint_mem hxU)
  have hxf : σ (genericPoint W) ∉ X.basicOpen f := fun h => hfO h (subset_closure rfl)
  -- The germ of `f` at `σ ξ` is a nonunit.
  have hnu : ¬ IsUnit (X.presheaf.germ U _ hxU f) := fun h =>
    hxf ((X.mem_basicOpen f _ hxU).mpr h)
  -- Its image in the function field of `W` is zero.
  have h0 : σ.stalkMap (genericPoint W) (X.presheaf.germ U _ hxU f) = 0 := by
    by_contra h0
    have hu : IsUnit (σ.stalkMap (genericPoint W) (X.presheaf.germ U _ hxU f) :
        W.functionField) := isUnit_iff_ne_zero.mpr h0
    exact hnu (isUnit_of_map_unit (σ.stalkMap (genericPoint W)).hom _ hu)
  -- Its value in `K` is not zero.
  have hval := hσ (genericPoint W) (X.presheaf.germ U _ hxU f)
  rw [h0, map_zero] at hval
  have hu : IsUnit (X.presheaf.germ U _ (genericPoint_mem hxU) f) :=
    (X.mem_basicOpen f _ _).mp hξf
  have h1 := congrArg (fun g => g f) (stalkValue_germ e U hxU)
  have h2 := congrArg (fun g => g f) (stalkValue_germ e U (genericPoint_mem hxU))
  simp only [RingHom.comp_apply] at h1 h2
  rw [h1, ← h2] at hval
  exact (hu.map (stalkValue e (genericPoint X))).ne_zero hval.symm

end Generic

/-! ### The existence of centers -/

section Existence

variable {W X : Scheme.{u}} [IsIntegral W] [IsIntegral X] {eW : W.functionField ≃+* K}
  {e : X.functionField ≃+* K} {σ : W ⟶ X}

set_option backward.isDefEq.respectTransparency false in
/-- **Centers lift along a universally closed `K`-map.** Let `σ : W ⟶ X` be a universally closed map of integral schemes that is the identity in `K` on the stalks. Let `V` be a valuation ring of `K` that dominates the stalk of `X` at `x`. Then there is a point `w` of `W` with `σ w = x`, and `V` dominates the stalk of `W` at `w`.

The point `x` and the map of its stalk to `V` give a map `Spec V ⟶ X`. The generic point of `W` gives a map `Spec K ⟶ W`. The valuative criterion gives a lift `Spec V ⟶ W`, and `w` is the image of the closed point. -/
theorem exists_dominates_of_universallyClosed [UniversallyClosed σ]
    (hσ : IsKMap (stalkValue eW) (stalkValue e) σ) {V : ValuationSubring K} {x : X}
    (hV : Dominates V (stalkValue e x)) :
    ∃ w : W, σ w = x ∧ Dominates V (stalkValue eW w) := by
  have hsp : σ (genericPoint W) ⤳ x := by
    rw [map_genericPoint_of_isKMap eW e σ hσ]
    exact (genericPoint_spec X).specializes trivial
  have hE : ValuativeCriterion.Existence σ := by
    have h : (ValuativeCriterion.Existence ⊓ @QuasiCompact) σ := by
      rw [← UniversallyClosed.eq_valuativeCriterion]
      infer_instance
    exact h.1
  let φ : X.presheaf.stalk x ⟶ CommRingCat.of V := CommRingCat.ofHom (toValuationSubring hV)
  have : IsLocalHom φ.hom := isLocalHom_toValuationSubring hV
  let i₁ : Spec (CommRingCat.of K) ⟶ W :=
    Spec.map (CommRingCat.ofHom eW.toRingHom) ≫ W.fromSpecStalk (genericPoint W)
  let i₂ : Spec (CommRingCat.of V) ⟶ X := Spec.map φ ≫ X.fromSpecStalk x
  have hw : i₁ ≫ σ = Spec.map (CommRingCat.ofHom (algebraMap V K)) ≫ i₂ := by
    simp only [i₁, i₂, Category.assoc]
    rw [← Scheme.SpecMap_stalkMap_fromSpecStalk,
      ← Scheme.SpecMap_stalkSpecializes_fromSpecStalk hsp, ← Spec.map_comp_assoc,
      ← Spec.map_comp_assoc, ← Spec.map_comp_assoc]
    congr 2
    ext y
    simp only [φ, CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom]
    change eW _ = ((toValuationSubring hV y : V) : K)
    rw [coe_toValuationSubring, ← stalkValue_genericPoint, hσ, stalkValue_stalkSpecializes]
  obtain ⟨l, hl₁, hl₂⟩ : ∃ l : Spec (CommRingCat.of V) ⟶ W,
      Spec.map (CommRingCat.ofHom (algebraMap V K)) ≫ l = i₁ ∧ l ≫ σ = i₂ := by
    obtain ⟨l, hl₁, hl₂⟩ := (hE ⟨V, K, i₁, i₂, ⟨hw⟩⟩).exists_lift
    exact ⟨l, hl₁, hl₂⟩
  refine ⟨l (closedPoint (CommRingCat.of V)), ?_, ?_⟩
  · rw [← Scheme.Hom.comp_apply, hl₂, Scheme.Hom.comp_apply, Spec_closedPoint,
      Scheme.fromSpecStalk_closedPoint]
  · -- The lift is the identity in `K` on the stalk at `w`.
    set w := l (closedPoint (CommRingCat.of V))
    have hξw : genericPoint W ⤳ w := (genericPoint_spec W).specializes trivial
    let ψ := Scheme.stalkClosedPointTo l
    have hl : Spec.map ψ ≫ W.fromSpecStalk w = l := Scheme.Spec_stalkClosedPointTo_fromSpecStalk l
    have hψ : ψ ≫ CommRingCat.ofHom (algebraMap V K) =
        W.presheaf.stalkSpecializes hξw ≫ CommRingCat.ofHom eW.toRingHom := by
      apply Spec.map_injective
      rw [← cancel_mono (W.fromSpecStalk w), Spec.map_comp, Spec.map_comp, Category.assoc,
        Category.assoc, hl, Scheme.SpecMap_stalkSpecializes_fromSpecStalk]
      exact hl₁
    refine dominates_of_isLocalHom ψ.hom fun y => ?_
    have := congrArg (fun g => g.hom y) hψ
    simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom] at this
    exact this

end Existence

/-! ### Over an open set where the map is an isomorphism -/

section Iso

variable {W X : Scheme.{u}} [IsIntegral W] [IsIntegral X] {eW : W.functionField ≃+* K}
  {e : X.functionField ≃+* K} {σ : W ⟶ X}

/-- The stalk of `X` at `σ w` is in the stalk of `W` at `w`, as subrings of `K`. -/
theorem range_stalkValue_le_of_isKMap (hσ : IsKMap (stalkValue eW) (stalkValue e) σ) (w : W) :
    (stalkValue e (σ w)).range ≤ (stalkValue eW w).range := by
  rintro _ ⟨y, rfl⟩
  exact ⟨σ.stalkMap w y, hσ w y⟩

omit [IsIntegral W] [IsIntegral X] in
/-- The stalk map of `σ` at a point over an open set where `σ` is an isomorphism is an isomorphism. -/
theorem isIso_stalkMap_of_mem (O : X.Opens) [IsIso (σ ∣_ O)] {w : W} (hw : σ w ∈ O) :
    IsIso (σ.stalkMap w) := by
  let x : (σ ⁻¹ᵁ O).toScheme := ⟨w, hw⟩
  have : IsOpenImmersion (σ ∣_ O) := IsOpenImmersion.of_isIso _
  have : IsIso ((σ ∣_ O).stalkMap x) := inferInstance
  exact ((MorphismProperty.isomorphisms _).arrow_mk_iso_iff (morphismRestrictStalkMap σ O x)).mp
    this

/-- **The stalks over the open set where `σ` is an isomorphism.** Let `σ : W ⟶ X` be a map of integral schemes that is the identity in `K` on the stalks, and an isomorphism over an open set `O`. If `σ w ∈ O`, then the stalk of `W` at `w` and the stalk of `X` at `σ w` are the same subring of `K`. -/
theorem range_stalkValue_eq_of_isIso (hσ : IsKMap (stalkValue eW) (stalkValue e) σ)
    (O : X.Opens) [IsIso (σ ∣_ O)] {w : W} (hw : σ w ∈ O) :
    (stalkValue eW w).range = (stalkValue e (σ w)).range := by
  refine le_antisymm ?_ (range_stalkValue_le_of_isKMap hσ w)
  have := isIso_stalkMap_of_mem O hw
  have hsurj := ((ConcreteCategory.isIso_iff_bijective (σ.stalkMap w)).mp inferInstance).2
  rintro _ ⟨y, rfl⟩
  obtain ⟨z, rfl⟩ := hsurj y
  exact ⟨z, (hσ w z).symm⟩

end Iso

/-! ### The language of models -/

section Model

variable {k : Type u} [Field k] [Algebra k K]

/-- **The center of `V` on a chart dominates.** Let `A ⊆ V` be a chart. If the image of a ring map `φ : R → K` is the local ring of `A` at the center of `V`, and `φ` is injective, then `V` dominates `φ`. A nonunit of the local ring is `a / s` with `a` in the center of `V` and `s` a unit of `V`. -/
theorem dominates_of_range_eq_centerLocalRing {R : Type*} [CommRing R] {φ : R →+* K}
    (hφ : Function.Injective φ) {V : ValuationSubring K} {A : Subalgebra k K}
    (hAV : ∀ a : A, (a : K) ∈ V) (h : (φ.range : Set K) = centerLocalRing V A) :
    Dominates V φ := by
  have hmem : ∀ y, φ y ∈ centerLocalRing V A := fun y => h ▸ ⟨y, rfl⟩
  refine ⟨fun y => centerLocalRing_subset_valuationSubring hAV (hmem y), fun y hy => ?_⟩
  obtain ⟨a, ha, s, hs, hs0, hsV, hya⟩ := hmem y
  have hsv : V.valuation s = 1 := by
    have h1 := (V.valuation_le_one_iff _).mpr (hAV ⟨s, hs⟩)
    have h2 := (V.valuation_le_one_iff _).mpr hsV
    rw [map_inv₀] at h2
    exact le_antisymm h1 ((inv_le_one₀ (zero_lt_iff.mpr ((V.valuation.ne_zero_iff).mpr hs0))).mp
      h2)
  have hav : V.valuation a < 1 := by
    refine ((V.valuation_le_one_iff _).mpr (hAV ⟨a, ha⟩)).lt_of_ne fun ha1 => hy ?_
    have ha0 : a ≠ 0 := fun h0 => by simp [h0] at ha1
    have haV : a⁻¹ ∈ V := by
      rw [← V.valuation_le_one_iff, map_inv₀, ha1, inv_one]
    -- The inverse `s / a` of `φ y` is in the local ring.
    obtain ⟨z, hz⟩ : s / a ∈ (φ.range : Set K) := h ▸ ⟨s, hs, a, ha, ha0, haV, rfl⟩
    refine isUnit_iff_exists_inv.mpr ⟨z, hφ ?_⟩
    rw [map_mul, map_one, hz, hya, div_mul_div_comm, mul_comm a s,
      div_self (mul_ne_zero hs0 ha0)]
  rw [hya, map_div₀, hsv, div_one]
  exact hav

variable {W X : Scheme.{u}} [IsIntegral W] [IsIntegral X] {eW : W.functionField ≃+* K}
  {e : X.functionField ≃+* K} {σ : W ⟶ X}

/-- **Centers in the language of models.** Let `σ : W ⟶ X` be a universally closed map of integral schemes that is the identity in `K` on the stalks. Let `A ⊆ V` be a chart, and let `x` be a point of `X` whose stalk is the local ring of `A` at the center of `V`. Then there is a point `w` of `W` over `x`, such that `V` dominates the stalk of `W` at `w`, and this stalk contains the local ring of `A` at the center of `V`. If `σ` is an isomorphism over an open set `O` that contains `x`, then the stalk at `w` is the local ring of `A` at the center of `V`. -/
theorem exists_center_of_universallyClosed [UniversallyClosed σ]
    (hσ : IsKMap (stalkValue eW) (stalkValue e) σ) {V : ValuationSubring K} {A : Subalgebra k K}
    (hAV : ∀ a : A, (a : K) ∈ V) {x : X}
    (hx : ((stalkValue e x).range : Set K) = centerLocalRing V A) :
    ∃ w : W, σ w = x ∧ Dominates V (stalkValue eW w) ∧
      centerLocalRing V A ⊆ ((stalkValue eW w).range : Set K) ∧
      ∀ (O : X.Opens) [IsIso (σ ∣_ O)], x ∈ O →
        ((stalkValue eW w).range : Set K) = centerLocalRing V A := by
  obtain ⟨w, rfl, hw⟩ := exists_dominates_of_universallyClosed hσ
    (dominates_of_range_eq_centerLocalRing (stalkValue_injective e x) hAV hx)
  refine ⟨w, rfl, hw, hx ▸ range_stalkValue_le_of_isKMap hσ w, fun O _ hO => ?_⟩
  rw [range_stalkValue_eq_of_isIso hσ O hO, hx]

end Model

end Singularity.T8BridgeProper
