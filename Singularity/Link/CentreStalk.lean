/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Link.CentreCriterion
import Singularity.Link.ValuationRing

/-!
# The centre criterion on the local ring: Proposition 7.1.5(1)

Proposition 7.1.5(1) of Volume 10, for points of `X^an`. Let `w` be a point of `X^an` and `x` a
point of `X`. If `ξ_w` is a generization of `x`, the local ring `𝒪_{X,x}` maps to `𝒪_{X,ξ_w}` and
to `κ(ξ_w)` (`Singularity.stalkToResidueField`), so `|f|_w` is defined for `f ∈ 𝒪_{X,x}`. The
canonical morphism `Spec κ(ξ_w) ⟶ X` extends to a morphism `Spec κ(ξ_w)° ⟶ X` that sends the
closed point to `x` exactly when `ξ_w` is a generization of `x`, `|f|_w ≤ 1` for all
`f ∈ 𝒪_{X,x}`, and `𝔪_x = {f : |f|_w < 1}` (`Singularity.AnPoint.IsCentre`,
`Singularity.AnPoint.exists_isExtension_iff_isCentre`).

The proof follows the book, through the local ring at `x` rather than an affine open set. A
morphism `h : Spec κ(ξ_w)° ⟶ X` that sends the closed point to `x` is the composite of
`Spec κ(ξ_w)° ⟶ Spec 𝒪_{X,x}` for a local homomorphism `ψ : 𝒪_{X,x} → κ(ξ_w)°` with the canonical
morphism `Spec 𝒪_{X,x} ⟶ X` (`AlgebraicGeometry.SpecToEquivOfLocalRing`). The morphism `h` extends
`Spec κ(ξ_w) ⟶ X` exactly when `ψ` followed by the inclusion `κ(ξ_w)° ⊆ κ(ξ_w)` is the map
`𝒪_{X,x} → κ(ξ_w)`, and then the conditions say that `ψ` is local.

With Proposition 7.1.5(2) this describes the centre `red_X(w)` (`Singularity.AnPoint.red_eq_iff`).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

namespace Singularity

variable {X : Scheme.{u}}

/-- The map `𝒪_{X,x} → 𝒪_{X,ξ} → κ(ξ)` for a generization `ξ` of `x`. -/
noncomputable def stalkToResidueField {ξ x : X} (h : ξ ⤳ x) :
    X.presheaf.stalk x →+* X.residueField ξ :=
  (X.residue ξ).hom.comp (X.presheaf.stalkSpecializes h).hom

/-- The image of the germ at `x` of a section `g` in `κ(ξ)` is the value of `g` at `ξ`. -/
theorem stalkToResidueField_germ {ξ x : X} (h : ξ ⤳ x) {U : X.Opens} (hx : x ∈ U)
    (g : Γ(X, U)) :
    stalkToResidueField h (X.presheaf.germ U x hx g) =
      (X.evaluation U ξ (h.mem_open U.isOpen hx)).hom g :=
  congrArg (fun F => (X.residue ξ).hom (F.hom g))
    (TopCat.Presheaf.germ_stalkSpecializes X.presheaf hx h)

/-- The germ of a section of `Spec R` over an open set equal to `Spec R`, at the image of the closed
point under `Spec.map φ`, followed by the map on stalks, is `φ` of its germ at the closed point. -/
theorem stalkClosedPointTo_Spec_map_germ_of_eq_top {R S : CommRingCat.{u}} [IsLocalRing R]
    [IsLocalRing S] (φ : R ⟶ S) (V : (Spec R).Opens) (hV : V = ⊤)
    (h₁ : Spec.map φ (closedPoint S) ∈ V) (h₀ : closedPoint R ∈ V) (t : Γ(Spec R, V)) :
    Scheme.stalkClosedPointTo (Spec.map φ) ((Spec R).presheaf.germ V _ h₁ t) =
      φ ((stalkClosedPointIso R).hom ((Spec R).presheaf.germ V _ h₀ t)) := by
  subst hV
  exact (congrArg (fun F => F.hom t) (Scheme.germ_stalkClosedPointTo_Spec φ)).trans
    (congrArg φ.hom (congrArg (fun F => F.hom t) (germ_stalkClosedPointIso_hom R)).symm)

/-- The germ of a section at the image of the closed point under `Spec S ⟶ Spec R ⟶ X`, for a map
`φ : R ⟶ S` of local rings that need not be local, is `φ` of its germ at the image of the closed
point of `Spec R`. -/
theorem stalkClosedPointTo_comp_germ {R S : CommRingCat.{u}} [IsLocalRing R] [IsLocalRing S]
    (φ : R ⟶ S) (f : Spec R ⟶ X) {U : X.Opens} (hU : f (closedPoint R) ∈ U)
    (hU' : f (Spec.map φ (closedPoint S)) ∈ U) (g : Γ(X, U)) :
    Scheme.stalkClosedPointTo (Spec.map φ ≫ f)
        (X.presheaf.germ U (f (Spec.map φ (closedPoint S))) hU' g) =
      φ (Scheme.stalkClosedPointTo f (X.presheaf.germ U _ hU g)) := by
  refine (congrArg (fun F => F.hom (X.presheaf.germ U _ hU' g))
    (Scheme.stalkClosedPointTo_comp (Spec.map φ) f)).trans ?_
  refine (congrArg (Scheme.stalkClosedPointTo (Spec.map φ)).hom
    (Scheme.Hom.germ_stalkMap_apply f U _ hU' g)).trans ?_
  refine Eq.trans ?_ (congrArg φ.hom (congrArg (stalkClosedPointIso R).hom
    (Scheme.Hom.germ_stalkMap_apply f U _ hU g))).symm
  exact stalkClosedPointTo_Spec_map_germ_of_eq_top φ _
    (Scheme.preimage_eq_top_of_closedPoint_mem f hU) hU' hU (f.app U g)

/-- The germ of a section at `ξ` under `Spec κ(ξ) ⟶ X` is its value in `κ(ξ)`. The morphism is a
variable so that the point at which the germ is taken can be rewritten. -/
theorem stalkClosedPointTo_germ_of_eq_fromSpecResidueField {ξ : X}
    (g' : Spec (X.residueField ξ) ⟶ X) (hg : g' = X.fromSpecResidueField ξ) {U : X.Opens}
    (hU : g' (closedPoint (X.residueField ξ)) ∈ U) (s : Γ(X, U)) :
    Scheme.stalkClosedPointTo g' (X.presheaf.germ U _ hU s) =
      X.evaluation U ξ (by
        subst hg
        rw [← Scheme.fromSpecResidueField_apply ξ (closedPoint (X.residueField ξ))]
        exact hU) s := by
  subst hg
  have : IsLocalHom (X.residue ξ).hom :=
    inferInstanceAs (IsLocalHom (IsLocalRing.residue (X.presheaf.stalk ξ)))
  exact congrArg (fun F => F.hom s)
    (Scheme.germ_stalkClosedPointTo_Spec_fromSpecStalk (X.residue ξ) U hU)

namespace AnPoint

variable (w : AnPoint X)

/-- The conditions of Proposition 7.1.5(1) of Volume 10 for `x` to be the centre of `w`: `ξ_w` is a
generization of `x`, `|f|_w ≤ 1` for all `f ∈ 𝒪_{X,x}`, and `𝔪_x = {f : |f|_w < 1}`. -/
def IsCentre (x : X) : Prop :=
  ∃ h : w.point ⤳ x, (∀ f, w.absValue (stalkToResidueField h f) ≤ 1) ∧
    ∀ f, w.absValue (stalkToResidueField h f) < 1 ↔ f ∈ maximalIdeal (X.presheaf.stalk x)

/-- For `r` in `κ(ξ_w)°`, `|r|_w < 1` exactly when `r` is in the maximal ideal of `κ(ξ_w)°`. -/
theorem absValue_lt_one_iff (r : w.valuationRing) :
    w.absValue (r : X.residueField w.point) < 1 ↔ r ∈ maximalIdeal w.valuationRing := by
  rw [← valuation_lt_one_iff_mem_maximalIdeal w.valuation r, ← NNReal.coe_lt_coe,
    NNReal.coe_one]
  exact Iff.rfl

/-- **Proposition 7.1.5(1)** of Volume 10: the canonical morphism `Spec κ(ξ_w) ⟶ X` extends to a
morphism `Spec κ(ξ_w)° ⟶ X` that sends the closed point to `x` if and only if `ξ_w` is a
generization of `x`, `|f|_w ≤ 1` for all `f ∈ 𝒪_{X,x}`, and `𝔪_x = {f : |f|_w < 1}`. -/
theorem exists_isExtension_iff_isCentre (x : X) :
    (∃ h, w.IsExtension h ∧ h (closedPoint (CommRingCat.of w.valuationRing)) = x) ↔
      w.IsCentre x := by
  constructor
  · rintro ⟨h, hh, rfl⟩
    set alg := CommRingCat.ofHom (algebraMap w.valuationRing (X.residueField w.point))
    set c := closedPoint (X.residueField w.point)
    have hξ : h (Spec.map alg c) = w.point := by
      have e := Scheme.Hom.comp_apply (Spec.map alg) h c
      rw [hh] at e
      exact e.symm.trans (Scheme.fromSpecResidueField_apply _ _)
    have hsp' : h (Spec.map alg c) ⤳ h (closedPoint (CommRingCat.of w.valuationRing)) :=
      (specializes_closedPoint _).map h.continuous
    have hsp : w.point ⤳ h (closedPoint (CommRingCat.of w.valuationRing)) :=
      (specializes_of_eq hξ.symm).trans hsp'
    set ψ := Scheme.stalkClosedPointTo h
    have key : ∀ f, ((ψ f : w.valuationRing) : X.residueField w.point) =
        stalkToResidueField hsp f := by
      intro f
      obtain ⟨U, hU, g, rfl⟩ := X.presheaf.exists_germ_eq f
      have hU' : h (Spec.map alg c) ∈ U := hsp'.mem_open U.isOpen hU
      refine (stalkClosedPointTo_comp_germ alg h hU hU' g).symm.trans ?_
      rw [stalkToResidueField_germ]
      exact stalkClosedPointTo_germ_of_eq_fromSpecResidueField _ hh hU' g
    refine ⟨hsp, fun f => ?_, fun f => ?_⟩
    · rw [← key]
      exact (mem_valuationSubring_valuation w).1 (ψ f).2
    · rw [← key, absValue_lt_one_iff, mem_maximalIdeal, mem_nonunits_iff, mem_maximalIdeal,
        mem_nonunits_iff, isUnit_map_iff]
  · rintro ⟨hsp, hle, hlt⟩
    have hφ : ∀ f, stalkToResidueField hsp f ∈ w.valuationRing := fun f =>
      (mem_valuationSubring_valuation w).2 (hle f)
    let φ : X.presheaf.stalk x ⟶ CommRingCat.of w.valuationRing :=
      CommRingCat.ofHom ((stalkToResidueField hsp).codRestrict w.valuationRing hφ)
    have : IsLocalHom φ.hom := by
      refine ⟨fun f hf => ?_⟩
      by_contra hnu
      have hm : f ∈ maximalIdeal (X.presheaf.stalk x) := hnu
      have h1 := (absValue_lt_one_iff w (φ.hom f)).1 ((hlt f).2 hm)
      exact h1 hf
    refine ⟨Spec.map φ ≫ X.fromSpecStalk x, ?_, ?_⟩
    · have e : φ ≫ CommRingCat.ofHom (algebraMap w.valuationRing (X.residueField w.point)) =
          X.presheaf.stalkSpecializes hsp ≫ X.residue w.point := by
        ext f
        rfl
      rw [IsExtension, ← Category.assoc, ← Spec.map_comp, e, Spec.map_comp, Category.assoc,
        Scheme.SpecMap_stalkSpecializes_fromSpecStalk]
      rfl
    · exact (Scheme.Hom.comp_apply _ _ _).trans
        ((congrArg (fun p => X.fromSpecStalk x p) (Spec_closedPoint (f := φ))).trans
          Scheme.fromSpecStalk_closedPoint)

/-- `w` lies in `X^beth` exactly when some point `x` of `X` satisfies the conditions of Proposition
7.1.5(1). -/
theorem isBeth_iff_exists_isCentre : w.IsBeth ↔ ∃ x, w.IsCentre x := by
  constructor
  · rintro ⟨h, hh⟩
    exact ⟨_, (w.exists_isExtension_iff_isCentre _).1 ⟨h, hh, rfl⟩⟩
  · rintro ⟨x, hx⟩
    obtain ⟨h, hh, -⟩ := (w.exists_isExtension_iff_isCentre x).2 hx
    exact ⟨h, hh⟩

/-- **Proposition 7.1.5(2)** of Volume 10, the last assertion: if `X` is separated and `w` lies in
`X^beth`, then `x = red_X(w)` if and only if the three conditions of (1) hold. -/
theorem red_eq_iff [X.IsSeparated] (hw : w.IsBeth) (x : X) : w.red hw = x ↔ w.IsCentre x := by
  rw [← exists_isExtension_iff_isCentre]
  constructor
  · rintro rfl
    exact ⟨hw.choose, hw.choose_spec, rfl⟩
  · rintro ⟨h, hh, rfl⟩
    exact w.red_eq hh

end AnPoint

end Singularity
