/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Large
import Singularity.Charts.Proof.MoveExtend
import Singularity.Charts.Proof.ThetaInterface

/-!
# Points and point classes

A point of a subfield `L` of `Ω = κ((t^ℝ))` is an isometric ring hom `P : L →+* Ω`
(`Charts.IsIsometricEmbedding`); it need not fix the ground field `k`. Two points are near when
`P'` is `ϑ`-near `P` on `L` (`Charts.PointNear`) for some `ϑ < 1`. Nearness is an equivalence
relation, by the ultrametric inequality, and its classes are the point classes on which the
letters of the move system act.

Isometric automorphisms `g` of `Ω` act on points by composition, `g • P = g ∘ P`, and this
action respects nearness, so it descends to point classes.

## Main results

* `Charts.PointNear.absVal_eq`: a point `ϑ`-near `P` with `ϑ < 1` has the absolute values of `P`.
* `Charts.IsNear.refl`, `Charts.IsNear.symm`, `Charts.IsNear.trans`, `Charts.nearSetoid`.
* `Charts.PointClass`: the point classes of `L`.
* The action of `Charts.isometryGroup` on `Charts.IsoPoint L` and on `Charts.PointClass L`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

universe u

namespace Singularity.Charts

noncomputable section

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

local notation "Ω" => HahnSeries ℝ κ

variable (L : IntermediateField k (HahnSeries ℝ κ))

/-- The points of `L`: isometric ring homs `L →+* Ω`. -/
def IsoPoint := {P : L →+* Ω // IsIsometricEmbedding P}

/-- Two ring homs of `L` are near: `PointNear L ϑ P Q` for some `ϑ < 1`. -/
def IsNear (P Q : L →+* Ω) : Prop :=
  ∃ ϑ : ℝ≥0, ϑ < 1 ∧ PointNear L ϑ P Q

variable {L}

/-- A ring hom `ϑ`-near `P` with `ϑ < 1` takes the absolute values of `P`. -/
theorem PointNear.absVal_eq {ϑ : ℝ≥0} (hϑ : ϑ < 1) {P Q : L →+* Ω} (h : PointNear L ϑ P Q)
    (f : L) : absVal (Q f) = absVal (P f) := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  have hP : P f ≠ 0 := (map_ne_zero P).2 hf
  refine Valuation.map_eq_of_sub_lt _ ((h f).trans_lt ?_)
  exact mul_lt_of_lt_one_left ((absVal (κ := κ)).pos_iff.2 hP) hϑ

theorem IsNear.absVal_eq {P Q : L →+* Ω} (h : IsNear L P Q) (f : L) :
    absVal (Q f) = absVal (P f) :=
  h.choose_spec.2.absVal_eq h.choose_spec.1 f

theorem IsNear.refl (P : L →+* Ω) : IsNear L P P :=
  ⟨0, zero_lt_one, fun f => by simp⟩

theorem IsNear.symm {P Q : L →+* Ω} (h : IsNear L P Q) : IsNear L Q P := by
  obtain ⟨ϑ, hϑ, hPQ⟩ := h
  refine ⟨ϑ, hϑ, fun f => ?_⟩
  rw [Valuation.map_sub_swap, hPQ.absVal_eq hϑ f]
  exact hPQ f

theorem IsNear.trans {P Q R : L →+* Ω} (h : IsNear L P Q) (h' : IsNear L Q R) :
    IsNear L P R := by
  obtain ⟨ϑ, hϑ, hPQ⟩ := h
  obtain ⟨ϑ', hϑ', hQR⟩ := h'
  refine ⟨max ϑ ϑ', max_lt hϑ hϑ', fun f => ?_⟩
  have e : R f - P f = (R f - Q f) + (Q f - P f) := by ring
  rw [e]
  refine ((absVal (κ := κ)).map_add _ _).trans (max_le ?_ ?_)
  · rw [← hPQ.absVal_eq hϑ f]
    exact (hQR f).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) zero_le)
  · exact (hPQ f).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) zero_le)

variable (L)

/-- Nearness on the points of `L`. -/
instance nearSetoid : Setoid (IsoPoint L) where
  r P Q := IsNear L P.1 Q.1
  iseqv := ⟨fun P => IsNear.refl P.1, IsNear.symm, IsNear.trans⟩

/-- The point classes of `L`. The letters of the move system act on these. -/
def PointClass := Quotient (nearSetoid L)

/-- The inclusion of `L` is a point. -/
def IsoPoint.incl : IsoPoint L :=
  ⟨L.val.toRingHom, fun _ => rfl⟩

variable {L}

/-- The class of a point. -/
def IsoPoint.cls (P : IsoPoint L) : PointClass L := Quotient.mk _ P

theorem IsoPoint.cls_eq_cls {P Q : IsoPoint L} : P.cls = Q.cls ↔ IsNear L P.1 Q.1 :=
  Quotient.eq

/-- An isometric automorphism composed with a point is a point. -/
def IsoPoint.comp (g : Ω ≃+* Ω) (hg : IsIsometric g) (P : IsoPoint L) : IsoPoint L :=
  ⟨g.toRingHom.comp P.1, fun f => (hg _).trans (P.2 f)⟩

instance : MulAction (isometryGroup (κ := κ)) (IsoPoint L) where
  smul g P := P.comp g.1 g.2
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

theorem isometryGroup_smul_apply (g : isometryGroup (κ := κ)) (P : IsoPoint L) (f : L) :
    (g • P).1 f = (g : Ω ≃+* Ω) (P.1 f) := rfl

/-- Isometries preserve nearness, with the same constant. -/
theorem PointNear.comp {ϑ : ℝ≥0} {P Q : L →+* Ω} (h : PointNear L ϑ P Q) {g : Ω ≃+* Ω}
    (hg : IsIsometric g) : PointNear L ϑ (g.toRingHom.comp P) (g.toRingHom.comp Q) := by
  intro f
  change absVal (g (Q f) - g (P f)) ≤ ϑ * absVal (g (P f))
  rw [← map_sub, hg, hg]
  exact h f

theorem IsNear.comp {P Q : L →+* Ω} (h : IsNear L P Q) {g : Ω ≃+* Ω} (hg : IsIsometric g) :
    IsNear L (g.toRingHom.comp P) (g.toRingHom.comp Q) :=
  let ⟨ϑ, hϑ, h⟩ := h
  ⟨ϑ, hϑ, h.comp hg⟩

instance : MulAction (isometryGroup (κ := κ)) (PointClass L) where
  smul g := Quotient.map (g • ·) fun _ _ h => IsNear.comp h g.2
  one_smul x := Quotient.inductionOn x fun _ => rfl
  mul_smul _ _ x := Quotient.inductionOn x fun _ => rfl

theorem isometryGroup_smul_cls (g : isometryGroup (κ := κ)) (P : IsoPoint L) :
    g • P.cls = (g • P).cls := rfl

end

end Singularity.Charts
