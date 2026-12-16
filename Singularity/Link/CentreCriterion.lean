/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.AlgebraicGeometry.ValuativeCriterion
import Singularity.Link.RankOne

/-!
# The centre criterion: Proposition 7.1.5(2), (3) and (5)

Proposition 7.1.5 of Volume 10. Let `w` be a point of `X^an`, write `κ = κ(ξ_w)` and
`κ° = {a : |a|_w ≤ 1}` for its valuation ring (`Singularity.AnPoint.valuationRing`). The point `w`
lies in `X^beth` if the canonical morphism `Spec κ ⟶ X` extends to a morphism
`Spec κ° ⟶ X` (`Singularity.AnPoint.IsExtension`, `Singularity.AnPoint.IsBeth`), and its centre
`red_X(w)` is the image of the closed point.

2. If `X` is separated, the extension is unique (`Singularity.AnPoint.IsExtension.eq`), so
   `red_X(w)` is well defined (`Singularity.AnPoint.red`, `Singularity.AnPoint.red_eq`).
3. If `X` is proper over a field `k`, every point of `X^an` trivial on `k` lies in `X^beth`
   (`Singularity.AnPoint.isBeth_of_universallyClosed`). This uses only that `X ⟶ Spec k` is
   universally closed, through the existence part of the valuative criterion
   (`Singularity.AnPoint.exists_isExtension_of_universallyClosed`).
5. For an open `U ⊆ X`, an extension whose closed point lies in `U` factors through `U`, and then
   `ξ_w ∈ U` (`Singularity.AnPoint.exists_lift_of_red_mem`); conversely an extension through `U`
   has its closed point in `U`. So `U^beth = red_X⁻¹(U)`, and `red_U` is `red_X` read in `U`.

The proofs are those of the book. For (2) two extensions are two lifts in a valuative square over
`X ⟶ Spec ℤ`, which is separated, so they agree by the valuative criterion of separatedness. The
book asks `X` to be separated over `k`; this implies that `X` is separated over `Spec ℤ`. For (5),
every point of `Spec κ°` specializes to the closed point, and open sets are stable under
generization.

## The other parts

Part (1), through the local ring at the centre, is
`Singularity.AnPoint.exists_isExtension_iff_isCentre` in `Singularity.Link.CentreStalk`. Part (4)
is `Singularity.AnPoint.bethEquiv` in `Singularity.Link.CentreBijection`. Part (5) for points of
`U^an`, with `U^an` identified with the points of `X^an` over `U`, is
`Singularity.AnPoint.isBeth_iff_red_mem` and `Singularity.AnPoint.red_map` in
`Singularity.Link.CentreOpen`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing

universe u

namespace Singularity

namespace AnPoint

variable {X : Scheme.{u}} (w : AnPoint X)

/-- The valuation ring `κ(ξ_w)° = {a : |a|_w ≤ 1}` of a point `w` of `X^an`. -/
noncomputable abbrev valuationRing : ValuationSubring (X.residueField w.point) :=
  w.valuation.valuationSubring

/-- A morphism `h : Spec κ(ξ_w)° ⟶ X` extends the canonical morphism `Spec κ(ξ_w) ⟶ X`. -/
def IsExtension (h : Spec (CommRingCat.of w.valuationRing) ⟶ X) : Prop :=
  Spec.map (CommRingCat.ofHom (algebraMap w.valuationRing (X.residueField w.point))) ≫ h =
    X.fromSpecResidueField w.point

/-- The point `w` lies in `X^beth`: the canonical morphism `Spec κ(ξ_w) ⟶ X` extends to
`Spec κ(ξ_w)°`. -/
def IsBeth : Prop :=
  ∃ h : Spec (CommRingCat.of w.valuationRing) ⟶ X, w.IsExtension h

/-- **Proposition 7.1.5(2)** of Volume 10: if `X` is separated, an extension of
`Spec κ(ξ_w) ⟶ X` to `Spec κ(ξ_w)°` is unique. -/
theorem IsExtension.eq [X.IsSeparated] {h h' : Spec (CommRingCat.of w.valuationRing) ⟶ X}
    (hh : w.IsExtension h) (hh' : w.IsExtension h') : h = h' := by
  have hU : ValuativeCriterion.Uniqueness (terminal.from X) :=
    IsSeparated.valuativeCriterion (terminal.from X)
  let S : ValuativeCommSq (terminal.from X) :=
    { R := w.valuationRing
      K := X.residueField w.point
      i₁ := X.fromSpecResidueField w.point
      i₂ := terminal.from _
      commSq := ⟨terminal.hom_ext _ _⟩ }
  have := hU S
  let L₁ : S.commSq.LiftStruct := ⟨h, hh, terminal.hom_ext _ _⟩
  let L₂ : S.commSq.LiftStruct := ⟨h', hh', terminal.hom_ext _ _⟩
  exact congrArg CommSq.LiftStruct.l (Subsingleton.elim L₁ L₂)

/-- The centre `red_X(w)` of a point `w` of `X^beth`: the image of the closed point of
`Spec κ(ξ_w)°` under an extension. -/
noncomputable def red (hw : w.IsBeth) : X :=
  hw.choose (closedPoint (CommRingCat.of w.valuationRing))

/-- **Proposition 7.1.5(2)** of Volume 10: if `X` is separated, the centre `red_X(w)` is the image of
the closed point under any extension. -/
theorem red_eq [X.IsSeparated] {h : Spec (CommRingCat.of w.valuationRing) ⟶ X}
    (hh : w.IsExtension h) : w.red ⟨h, hh⟩ = h (closedPoint (CommRingCat.of w.valuationRing)) := by
  have e := IsExtension.eq w (Exists.choose_spec (⟨h, hh⟩ : w.IsBeth)) hh
  exact congrArg (fun g => g (closedPoint (CommRingCat.of w.valuationRing))) e

/-- The existence part of the valuative criterion at `w`: if `f : X ⟶ S` is universally closed and
`Spec κ(ξ_w) ⟶ X ⟶ S` extends to `g : Spec κ(ξ_w)° ⟶ S`, then `Spec κ(ξ_w) ⟶ X` extends to
`Spec κ(ξ_w)°` over `g`. -/
theorem exists_isExtension_of_universallyClosed {S : Scheme.{u}} (f : X ⟶ S) [UniversallyClosed f]
    (g : Spec (CommRingCat.of w.valuationRing) ⟶ S)
    (hg : Spec.map (CommRingCat.ofHom (algebraMap w.valuationRing (X.residueField w.point))) ≫ g =
      X.fromSpecResidueField w.point ≫ f) :
    ∃ h : Spec (CommRingCat.of w.valuationRing) ⟶ X, w.IsExtension h ∧ h ≫ f = g := by
  have hE : ValuativeCriterion.Existence f := by
    have h := ‹UniversallyClosed f›
    rw [UniversallyClosed.eq_valuativeCriterion] at h
    exact h.1
  let Sq : ValuativeCommSq f :=
    { R := w.valuationRing
      K := X.residueField w.point
      i₁ := X.fromSpecResidueField w.point
      i₂ := g
      commSq := ⟨hg.symm⟩ }
  obtain ⟨⟨l, hl₁, hl₂⟩⟩ := (hE Sq).exists_lift
  exact ⟨l, hl₁, hl₂⟩

/-- **Proposition 7.1.5(3)** of Volume 10: let `f : X ⟶ Spec k` be universally closed, for instance
proper, and let `|·|_w` be trivial on `k`, that is `|c|_w = 1` for `c ≠ 0` in `k`, where `k` maps
to `κ(ξ_w)` through `Spec κ(ξ_w) ⟶ X ⟶ Spec k`. Then `w` lies in `X^beth`. -/
theorem isBeth_of_universallyClosed {k : Type u} [Field k] (f : X ⟶ Spec (CommRingCat.of k))
    [UniversallyClosed f]
    (hk : ∀ c : k, c ≠ 0 →
      w.absValue ((Spec.preimage (X.fromSpecResidueField w.point ≫ f)).hom c) = 1) :
    w.IsBeth := by
  set φ := Spec.preimage (X.fromSpecResidueField w.point ≫ f)
  have hφ : ∀ c, φ.hom c ∈ w.valuationRing := by
    intro c
    rw [mem_valuationSubring_valuation]
    rcases eq_or_ne c 0 with rfl | hc
    · rw [map_zero, AbsoluteValue.map_zero]
      exact zero_le_one
    · exact (hk c hc).le
  let ψ : k →+* w.valuationRing := φ.hom.codRestrict w.valuationRing hφ
  have hcomp : CommRingCat.ofHom ψ ≫
      CommRingCat.ofHom (algebraMap w.valuationRing (X.residueField w.point)) = φ := by
    ext c
    rfl
  obtain ⟨h, hh, -⟩ := w.exists_isExtension_of_universallyClosed f (Spec.map (CommRingCat.ofHom ψ))
    (by rw [← Spec.map_comp, hcomp, Spec.map_preimage])
  exact ⟨h, hh⟩

/-- Every point of `Spec κ(ξ_w)°` specializes to the closed point, so a morphism
`Spec κ(ξ_w)° ⟶ X` whose closed point lies in an open set `U` lands in `U`. -/
theorem range_subset_of_closedPoint_mem (h : Spec (CommRingCat.of w.valuationRing) ⟶ X)
    {U : X.Opens} (hU : h (closedPoint (CommRingCat.of w.valuationRing)) ∈ U) :
    Set.range h ⊆ U := by
  rintro _ ⟨t, rfl⟩
  exact ((specializes_closedPoint t).map h.continuous).mem_open U.2 hU

/-- The point `ξ_w` is in the image of every extension. -/
theorem point_mem_range {h : Spec (CommRingCat.of w.valuationRing) ⟶ X} (hh : w.IsExtension h) :
    w.point ∈ Set.range h := by
  let s : Spec (CommRingCat.of (X.residueField w.point)) := closedPoint _
  have e := Scheme.Hom.comp_apply
    (Spec.map (CommRingCat.ofHom (algebraMap w.valuationRing (X.residueField w.point)))) h s
  rw [hh] at e
  exact ⟨_, e.symm.trans (Scheme.fromSpecResidueField_apply _ _)⟩

/-- **Proposition 7.1.5(5)** of Volume 10: let `U ⊆ X` be open and `h` an extension of
`Spec κ(ξ_w) ⟶ X` whose closed point lies in `U`. Then `ξ_w ∈ U` and `h` factors through `U`. -/
theorem exists_lift_of_red_mem {h : Spec (CommRingCat.of w.valuationRing) ⟶ X}
    (hh : w.IsExtension h) {U : X.Opens}
    (hU : h (closedPoint (CommRingCat.of w.valuationRing)) ∈ U) :
    w.point ∈ U ∧ ∃ h' : Spec (CommRingCat.of w.valuationRing) ⟶ U, h' ≫ U.ι = h := by
  have hr := w.range_subset_of_closedPoint_mem h hU
  refine ⟨hr (w.point_mem_range hh), IsOpenImmersion.lift U.ι h ?_, IsOpenImmersion.lift_fac _ _ _⟩
  rwa [Scheme.Opens.range_ι]

/-- **Proposition 7.1.5(5)** of Volume 10, converse: a morphism `Spec κ(ξ_w)° ⟶ U` followed by the
inclusion of `U` sends the closed point into `U`, to the image of the closed point in `U`. -/
theorem red_comp_ι_mem {U : X.Opens} (h' : Spec (CommRingCat.of w.valuationRing) ⟶ U) :
    (h' ≫ U.ι) (closedPoint (CommRingCat.of w.valuationRing)) ∈ U := by
  have hr : (h' ≫ U.ι) (closedPoint (CommRingCat.of w.valuationRing)) ∈ Set.range U.ι :=
    ⟨_, (Scheme.Hom.comp_apply h' U.ι _).symm⟩
  rwa [Scheme.Opens.range_ι] at hr

end AnPoint

end Singularity
