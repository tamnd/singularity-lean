/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Letter.Spec.Defs
import Singularity.Charts.Letter.Spec.SetupPieces

/-!
# Pieces of the setup with a Henselian inverse

Part S5c-2b-1 of block B3.4b (the Henselian specialization of a letter) in the proof of
Statement C (issue #1435). Small facts used to assemble the setup: a generic tuple of block
constants and a last tuple gives a generic tuple of constant parameters, which is then a Gauss
point over the image of the point; points of an attached system with the same graded data have
the same leading terms; and the values of a unit-ball generating set at a same-graded point, when
they are Hensel values, make a transport base.

## Main definitions

* `Singularity.Charts.Letter.TransportBase.ofHenselValues`: the transport base at `(P₀, c₀)` with
  end point `W`, when the values of a unit-ball generating set at `W` are Hensel values.

## Main results

* `Singularity.Words.IsGenericTupleOver.snoc_sumElim`: the block constants followed by one entry of
  a generic tuple `Sum.elim α₀ dv` are generic.
* `Singularity.Charts.Letter.isGaussPoint_constParams`: generic constant parameters are a Gauss
  point over the image of the point.
* `Singularity.Charts.Letter.IsAttachedSystem.sameGraded_of_grade_eq`: points with the same graded
  data have the same leading terms.
-/

open MvPolynomial

universe u

namespace Singularity.Words

/-- The block constants followed by one entry of a generic tuple `Sum.elim α₀ dv` are generic. -/
theorem IsGenericTupleOver.snoc_sumElim {F κ : Type*} [Field F] [Field κ] [Algebra F κ]
    {B : Set κ} {M N : ℕ} {α₀ : Fin M → κ} {dv : Fin N → κ}
    (h : IsGenericTupleOver F B (Sum.elim α₀ dv)) (j₀ : Fin N) :
    IsGenericTupleOver F B (Fin.snoc (α := fun _ => κ) α₀ (dv j₀)) := by
  have := h.comp (Fin.snoc (α := fun _ => Fin M ⊕ Fin N) Sum.inl (Sum.inr j₀))
    (Fin.snoc_injective_of_injective Sum.inl_injective fun ⟨_, h⟩ => Sum.inl_ne_inr h)
  rwa [Fin.comp_snoc] at this

end Singularity.Words

namespace Singularity.Charts.Letter

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {K : IntermediateField k (HahnSeries ℝ κ)}

/-- Constant parameters generic over the residues of `P₀` are a Gauss point over the image
of `P₀`. -/
theorem isGaussPoint_constParams {n : ℕ} {P₀ : K →ₐ[k] HahnSeries ℝ κ} {α₀ : Fin n → κ}
    {t₀ : κ}
    (h : Words.IsGenericTupleOver k (residueFieldImage P₀) (Fin.snoc (α := fun _ => κ) α₀ t₀)) :
    LargeField.IsGaussPoint absVal P₀.fieldRange.toSubfield (constParams α₀ t₀) := by
  rw [constParams_eq]
  exact (isGaussTuple_C_of_algebraicIndependent P₀ h).isGaussPoint

/-- In an attached system, points with the same graded data have the same leading terms. -/
theorem IsAttachedSystem.sameGraded_of_grade_eq {I : Type*} {N n : ℕ}
    {E : I → IntermediateField k (HahnSeries ℝ κ)} {T : ∀ i, GaussFamily (E i) K N}
    {S : Words.MoveSystem k κ (isometricAut k κ) (PointClassOver K) (GradedEmbedding K) I N n}
    (hS : IsAttachedSystem T S) {P Q : pointsOver K}
    (h : S.grade (mkPointClassOver P) = S.grade (mkPointClassOver Q)) : SameGraded P.1 Q.1 := by
  rw [hS.1, hS.1] at h
  exact IsoPoint.gcls_eq_gcls.1 (Subtype.ext_iff.1 h)

/-- The transport base at the Gauss point `(P₀, c₀)` with end point `W` and denominator
`rename castSucc U₀`, when the values at `W` of a unit-ball generating set are Hensel values. -/
noncomputable def TransportBase.ofHenselValues {n : ℕ} (U₀ : MvPolynomial (Fin n) (unitBall K))
    (P₀ W : K →ₐ[k] HahnSeries ℝ κ) (c₀ : Fin (n + 1) → HahnSeries ℝ κ)
    (hadm : IsAdmissibleAt (map (unitBall K).subtype (rename Fin.castSucc U₀)) P₀ c₀)
    (hg : LargeField.IsGaussPoint absVal P₀.fieldRange.toSubfield c₀) (hs : SameGraded P₀ W)
    {A : Finset K} (hA : IsUnitBallGenerating K A)
    (hW : ∀ a ∈ A, IsHenselValue (rename Fin.castSucc U₀) P₀ c₀ (W a)) :
    TransportBase K (rename Fin.castSucc (map (unitBall K).subtype U₀)) :=
  have hadm' : IsAdmissibleAt (rename Fin.castSucc (map (unitBall K).subtype U₀)) P₀ c₀ :=
    map_rename (unitBall K).subtype Fin.castSucc U₀ ▸ hadm
  { P₀ := P₀, c₀ := c₀, adm := hadm', gauss := hg, W₀ := W, sg := hs
    frac := frac_of_isHenselValue (map_rename (unitBall K).subtype Fin.castSucc U₀) hadm' hA hW }

end Singularity.Charts.Letter
