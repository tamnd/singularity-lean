/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Link.AffineLink
import Singularity.Link.BethAn
import Singularity.Link.CentreStalk

/-!
# Points of `X^beth` and seminorms on local rings: Proposition 7.1.5(4)

Proposition 7.1.5(4) of Volume 10, for points of `X^an`. For `X` separated, the map
`w ↦ (red_X(w), |·|_w on 𝒪_{X,red_X(w)})` is a bijection from `X^beth` onto the set of pairs
`(x, |·|)` with `x ∈ X` and `|·|` a multiplicative seminorm on `𝒪_{X,x}` bounded by `1` with
`𝔪_x = {f : |f| < 1}`. Lean records such a pair as a `Singularity.BethPoint`, so the statement is an
equivalence `{w : AnPoint X // w.IsBeth} ≃ BethPoint X` (`Singularity.AnPoint.bethEquiv`).

* `Singularity.AnPoint.toBethPoint`: the pair `(x, |·|_w on 𝒪_{X,x})` of a point `w` of `X^an` and a
  point `x` that satisfies the conditions of Proposition 7.1.5(1).
* `Singularity.AnPoint.toBethPoint_toAnPoint` and `Singularity.BethPoint.toAnPoint_toBethPoint`:
  the two constructions are inverse to each other. The first is the surjectivity in the book: the
  kernel of the seminorm is the prime of a generization `ξ` of `x`, and the seminorm comes from an
  absolute value on `κ(ξ)`. The second is the injectivity: the restriction of `|·|_w` to `𝒪_{X,x}`
  determines `ξ_w` and `|·|_w` (`Singularity.AnPoint.ext_of_absValue_stalk`).
* `Singularity.AnPoint.isBeth_iff_mem_range`: `X^beth` is the image of
  `Singularity.BethPoint.toAnPoint`, with no separation hypothesis.
-/

open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

namespace Singularity

variable {X : Scheme.{u}}

/-- On an affine open set `U` containing `ξ`, every element `z` of `κ(ξ)` is a quotient
`z = b(ξ) / s(ξ)` of values of sections `b`, `s` over `U` with `s(ξ) ≠ 0`, since `𝒪_{X,ξ}` is a
localization of `Γ(X, U)`. -/
theorem exists_mul_evaluation_eq {U : X.Opens} (hU : IsAffineOpen U) {ξ : X} (hξ : ξ ∈ U)
    (z : X.residueField ξ) :
    ∃ b s : Γ(X, U), (X.evaluation U ξ hξ).hom s ≠ 0 ∧
      z * (X.evaluation U ξ hξ).hom s = (X.evaluation U ξ hξ).hom b := by
  let _ : Algebra Γ(X, U) (X.presheaf.stalk ξ) := (X.presheaf.germ U ξ hξ).hom.toAlgebra
  have : IsLocalization.AtPrime (X.presheaf.stalk ξ) (hU.primeIdealOf ⟨ξ, hξ⟩).asIdeal :=
    hU.isLocalization_stalk ⟨ξ, hξ⟩
  obtain ⟨t, rfl⟩ := X.residue_surjective ξ z
  obtain ⟨⟨b, s⟩, ht⟩ :=
    IsLocalization.mk'_surjective (hU.primeIdealOf ⟨ξ, hξ⟩).asIdeal.primeCompl t
  have hs : IsUnit (algebraMap Γ(X, U) (X.presheaf.stalk ξ) s) :=
    IsLocalization.map_units _ s
  have hspec := IsLocalization.mk'_spec (X.presheaf.stalk ξ) b s
  rw [show IsLocalization.mk' (X.presheaf.stalk ξ) b s = t from ht] at hspec
  refine ⟨b, s, (hs.map (X.residue ξ).hom).ne_zero, ?_⟩
  exact (map_mul (X.residue ξ).hom _ _).symm.trans (congrArg (X.residue ξ).hom hspec)

/-- A point `p` of `Spec 𝒪_{X,x}` whose prime is the kernel of `𝒪_{X,x} → κ(ξ)`, for a generization
`ξ` of `x`, maps to `ξ` in `X`. -/
theorem fromSpecStalk_eq_of_forall_mem_iff {ξ x : X} (h : ξ ⤳ x) (p : Spec (X.presheaf.stalk x))
    (hp : ∀ f, f ∈ p.asIdeal ↔ stalkToResidueField h f = 0) : X.fromSpecStalk x p = ξ := by
  have e : p = Spec.map (X.presheaf.stalkSpecializes h) (closedPoint (X.presheaf.stalk ξ)) := by
    refine PrimeSpectrum.ext (Ideal.ext fun f => (hp f).trans ?_)
    exact residue_eq_zero_iff _
  subst e
  exact (Scheme.Hom.comp_apply _ _ _).symm.trans
    ((congrArg (fun g : Spec (X.presheaf.stalk ξ) ⟶ X => g (closedPoint (X.presheaf.stalk ξ)))
      (Scheme.SpecMap_stalkSpecializes_fromSpecStalk h)).trans Scheme.fromSpecStalk_closedPoint)

namespace AnPoint

/-- Two points of `X^an` over the same point of `X` are equal if their absolute values agree on the
image of a local ring `𝒪_{X,x}` with `ξ_w` a generization of `x`. -/
theorem ext_of_absValue_stalk {w w' : AnPoint X} (hp : w.point = w'.point) {x : X}
    (h : w.point ⤳ x) (h' : w'.point ⤳ x)
    (hv : ∀ f, w.absValue (stalkToResidueField h f) = w'.absValue (stalkToResidueField h' f)) :
    w = w' := by
  obtain ⟨ξ, v, hv₁⟩ := w
  obtain ⟨ξ', v', hv₁'⟩ := w'
  obtain rfl : ξ = ξ' := hp
  obtain ⟨V, hxV⟩ := exists_affineOpens_mem x
  have hξV : ξ ∈ V.1 := h.mem_open V.1.isOpen hxV
  have key : ∀ g : Γ(X, V.1),
      v ((X.evaluation V.1 ξ hξV).hom g) = v' ((X.evaluation V.1 ξ hξV).hom g) := by
    intro g
    have e := hv (X.presheaf.germ V.1 x hxV g)
    rw [stalkToResidueField_germ] at e
    exact e
  have hvv : v = v' := by
    ext z
    obtain ⟨b, s, hs, hz⟩ := exists_mul_evaluation_eq V.2 hξV z
    have h1 := congrArg v hz
    have h2 := congrArg v' hz
    rw [map_mul] at h1 h2
    rw [← key b, ← key s] at h2
    have hne : v ((X.evaluation V.1 ξ hξV).hom s) ≠ 0 := fun h0 =>
      hs ((AbsoluteValue.eq_zero v).1 h0)
    exact mul_right_cancel₀ hne (h1.trans h2.symm)
  subst hvv
  rfl

end AnPoint

namespace BethPoint

/-- The absolute value of the point `ξ_w` of `X^an` of a point `w` of `X^beth`, on the image of the
local ring at the centre, is the seminorm of `w`. -/
theorem absValue_toAnPoint (b : BethPoint X) (f : X.presheaf.stalk b.centre) :
    b.toAnPoint.absValue (stalkToResidueField b.toAnPoint_point_specializes f) = b.seminorm f := by
  obtain ⟨U, hU, g, rfl⟩ := X.presheaf.exists_germ_eq f
  rw [stalkToResidueField_germ, ← AnPoint.value_of_mem, value_toAnPoint b hU,
    sectionValue_of_mem hU]

/-- The centre of a point `w` of `X^beth` satisfies the conditions of Proposition 7.1.5(1) for the
point `ξ_w` of `X^an`. -/
theorem toAnPoint_isCentre (b : BethPoint X) : b.toAnPoint.IsCentre b.centre := by
  refine ⟨b.toAnPoint_point_specializes, fun f => ?_, fun f => ?_⟩
  · rw [absValue_toAnPoint]
    exact b.le_one f
  · rw [absValue_toAnPoint, seminorm_lt_one_iff, mem_maximalIdeal, mem_nonunits_iff]

/-- The point `ξ_w` of `X^an` of a point `w` of `X^beth` lies in `X^beth`. -/
theorem toAnPoint_isBeth (b : BethPoint X) : b.toAnPoint.IsBeth :=
  (b.toAnPoint.isBeth_iff_exists_isCentre).2 ⟨_, b.toAnPoint_isCentre⟩

/-- For `X` separated, the centre `red_X` of the point `ξ_w` of `X^an` is the centre of `w`. -/
theorem red_toAnPoint [X.IsSeparated] (b : BethPoint X) :
    b.toAnPoint.red b.toAnPoint_isBeth = b.centre :=
  (b.toAnPoint.red_eq_iff b.toAnPoint_isBeth _).2 b.toAnPoint_isCentre

end BethPoint

namespace AnPoint

variable (w : AnPoint X)

/-- The multiplicative seminorm `f ↦ |f|_w` on `𝒪_{X,x}`, for `ξ_w` a generization of `x`. -/
noncomputable def stalkSeminorm {x : X} (h : w.point ⤳ x) :
    MulRingSeminorm (X.presheaf.stalk x) where
  toFun f := w.absValue (stalkToResidueField h f)
  map_zero' := by rw [map_zero, AbsoluteValue.map_zero]
  add_le' f g := by
    rw [map_add]
    exact w.absValue.add_le _ _
  neg' f := by rw [map_neg, AbsoluteValue.map_neg]
  map_one' := by rw [map_one, AbsoluteValue.map_one]
  map_mul' f g := by rw [map_mul, AbsoluteValue.map_mul]

theorem stalkSeminorm_apply {x : X} (h : w.point ⤳ x) (f : X.presheaf.stalk x) :
    w.stalkSeminorm h f = w.absValue (stalkToResidueField h f) :=
  rfl

/-- The pair `(x, |·|_w on 𝒪_{X,x})` of Proposition 7.1.5(4) of Volume 10, as a point of `X^beth`,
for a point `x` that satisfies the conditions of Proposition 7.1.5(1). -/
noncomputable def toBethPoint {x : X} (hx : w.IsCentre x) : BethPoint X where
  centre := x
  seminorm := w.stalkSeminorm hx.choose
  le_one := hx.choose_spec.1
  lt_one f hf := (hx.choose_spec.2 f).2 hf

theorem toBethPoint_centre {x : X} (hx : w.IsCentre x) : (w.toBethPoint hx).centre = x :=
  rfl

/-- The point of `X^an` of the pair `(x, |·|_w on 𝒪_{X,x})` is `w`: the kernel of the seminorm is
the prime of `ξ_w` in `𝒪_{X,x}`, and the absolute value on `κ(ξ_w)` is determined by the seminorm.
This is the surjectivity in Proposition 7.1.5(4) of Volume 10. -/
theorem toBethPoint_toAnPoint {x : X} (hx : w.IsCentre x) : (w.toBethPoint hx).toAnPoint = w := by
  set b := w.toBethPoint hx
  set q := AnPoint.ofSeminorm _ b.seminorm b.isNonarchimedean
  have hq : ∀ f, f ∈ q.point.asIdeal ↔ stalkToResidueField hx.choose f = 0 := by
    intro f
    have e := congrArg (fun v : MulRingSeminorm (X.presheaf.stalk x) => v f)
      (AnPoint.toSeminorm_ofSeminorm _ b.seminorm b.isNonarchimedean)
    rw [← specResidue_eq_zero_iff, ← AbsoluteValue.eq_zero q.absValue,
      ← AbsoluteValue.eq_zero w.absValue]
    exact ⟨fun h0 => e.symm.trans h0, fun h0 => e.trans h0⟩
  exact ext_of_absValue_stalk (fromSpecStalk_eq_of_forall_mem_iff hx.choose q.point hq)
    b.toAnPoint_point_specializes hx.choose fun f => b.absValue_toAnPoint f

/-- `X^beth` is the image of `BethPoint.toAnPoint`: a point `w` of `X^an` lies in `X^beth` exactly
when it is the point `ξ_b` of some `b : BethPoint X`. -/
theorem isBeth_iff_mem_range : w.IsBeth ↔ w ∈ Set.range (BethPoint.toAnPoint (X := X)) := by
  constructor
  · intro hw
    obtain ⟨x, hx⟩ := (w.isBeth_iff_exists_isCentre).1 hw
    exact ⟨w.toBethPoint hx, w.toBethPoint_toAnPoint hx⟩
  · rintro ⟨b, rfl⟩
    exact b.toAnPoint_isBeth

end AnPoint

namespace BethPoint

/-- The pair of the point `ξ_w` of `X^an` of a point `w` of `X^beth` at the centre of `w` is `w`.
This is the injectivity in Proposition 7.1.5(4) of Volume 10. -/
theorem toAnPoint_toBethPoint (b : BethPoint X) {x : X} (hx : b.toAnPoint.IsCentre x)
    (h : x = b.centre) : b.toAnPoint.toBethPoint hx = b := by
  subst h
  exact ext_of_germ rfl fun _ _ _ => b.absValue_toAnPoint _

end BethPoint

namespace AnPoint

/-- **Proposition 7.1.5(4)** of Volume 10: for `X` separated, `w ↦ (red_X(w), |·|_w)` with `|·|_w`
restricted to `𝒪_{X,red_X(w)}` is a bijection from `X^beth` onto the pairs `(x, |·|)` of a point
`x` and a multiplicative seminorm on `𝒪_{X,x}` bounded by `1` with `𝔪_x = {f : |f| < 1}`, which
are the points of `BethPoint X`. -/
noncomputable def bethEquiv [X.IsSeparated] : {w : AnPoint X // w.IsBeth} ≃ BethPoint X where
  toFun w := w.1.toBethPoint ((w.1.red_eq_iff w.2 _).1 rfl)
  invFun b := ⟨b.toAnPoint, b.toAnPoint_isBeth⟩
  left_inv w := Subtype.ext (w.1.toBethPoint_toAnPoint _)
  right_inv b := b.toAnPoint_toBethPoint _ b.red_toAnPoint

/-- The centre of `bethEquiv w` is `red_X(w)`. -/
theorem bethEquiv_centre [X.IsSeparated] (w : {w : AnPoint X // w.IsBeth}) :
    (bethEquiv w).centre = w.1.red w.2 :=
  rfl

/-- The seminorm of `bethEquiv w` is `f ↦ |f|_w` on `𝒪_{X,red_X(w)}`. -/
theorem bethEquiv_seminorm [X.IsSeparated] (w : {w : AnPoint X // w.IsBeth})
    (h : w.1.point ⤳ w.1.red w.2) (f : X.presheaf.stalk (w.1.red w.2)) :
    (bethEquiv w).seminorm f = w.1.absValue (stalkToResidueField h f) :=
  rfl

end AnPoint

namespace BethPoint

/-- For `X` separated, a point of `X^beth` is determined by its point `ξ_w` of `X^an`. -/
theorem toAnPoint_injective [X.IsSeparated] :
    Function.Injective (BethPoint.toAnPoint (X := X)) := fun _ _ h =>
  AnPoint.bethEquiv.symm.injective (Subtype.ext h)

end BethPoint

end Singularity
