/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Letter.ActionData
import Singularity.Charts.Letter.Equivariant.Family
import Singularity.Charts.Letter.Lipschitz.Action
import Singularity.Charts.Letter.System.Transformed
import Singularity.Charts.Proof.Words.FiberAction

/-!
# The attached move system at points

Block B3.5b of round R1 of Statement C (issue #1435). Let `S` be a move system on the classes of
points of `K` over `k` attached to Gauss families `T`. This file reads off properties of `S` at
points: the graded data of `S` only sees the leading terms of a point, moves whose transformed
embeddings keep the leading terms preserve the index, and additive action data of an isometric
family give the three inputs of `NonemptyRhoOfAdditive`.

## Main results

* `IsAttachedSystem.grade_eq_of_sameGraded`: points with the same leading terms have the same
  graded data.
* `IsAttachedSystem.exists_isTransformedEmbedding_C`: a legal move of the class of a point is the
  class of a transformed embedding by the constant lift of the parameters.
* `IsAttachedSystem.movePreservesIndex_of_sameGraded`: if the transformed embeddings of `T t` in
  the direction `true` keep the leading terms, the move `(t, true)` preserves the index.
* `movePreservesIndex_of_isGradedTrivial`: the moves of a graded-trivial isometric family preserve
  the index.
* `PreservesSameGraded.of_isInverseAction`: the inverse of an action that keeps the leading terms
  keeps them too.
* `AdditiveActionData.movePreservesIndex`, `AdditiveActionData.mv_mv_eq_mv`,
  `AdditiveActionData.exists_mv_ne`: additive action data at `(t₀, j₀)` give an index-preserving
  move that adds along `j₀` and moves some class.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open Set

universe u

namespace Singularity.Charts.Letter

open Monomialization

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {K : IntermediateField k (HahnSeries ℝ κ)} {I : Type*} {N n : ℕ}

section Attached

variable {E : I → IntermediateField k (HahnSeries ℝ κ)} {T : ∀ i, GaussFamily (E i) K N}
  {S : Words.MoveSystem k κ (isometricAut k κ) (PointClassOver K) (GradedEmbedding K) I N n}

/-- **EQ2.2.** In an attached system, points with the same leading terms have the same graded
data: both are the graded class of the point. -/
theorem IsAttachedSystem.grade_eq_of_sameGraded (hS : IsAttachedSystem T S) {P Q : pointsOver K}
    (h : SameGraded P.1 Q.1) : S.grade (mkPointClassOver P) = S.grade (mkPointClassOver Q) := by
  rw [hS.1, hS.1]
  exact Subtype.ext (IsoPoint.gcls_eq_gcls.2 h)

/-- A legal move of the class of a point `P` in an attached system is the class of a transformed
embedding of `P` by the constants `C c_j`. -/
theorem IsAttachedSystem.exists_isTransformedEmbedding_C (hS : IsAttachedSystem T S) (i : I)
    (b : Bool) (P : pointsOver K) {c : Fin N → κ} (hc : S.IsLegal (mkPointClassOver P) c) :
    ∃ Q : pointsOver K, (T i).IsTransformedEmbedding b (fun j => HahnSeries.C (c j)) P Q ∧
      S.mv (i, b) c (mkPointClassOver P) = mkPointClassOver Q := by
  have hres : (fun j => residue (HahnSeries.C (c j) : HahnSeries ℝ κ)) = c :=
    funext fun j => residue_C _
  obtain ⟨Q, hQ, hmv⟩ := hS.2.2.2.2 i b P (fun j => HahnSeries.C (c j))
    (fun j => absVal_C_le_one _) (by rw [hres]; exact hc)
  rw [hres] at hmv
  exact ⟨Q, hQ, hmv⟩

/-- **EQ2.3.** If every transformed embedding of `T t` in the direction `true` between points
keeps the leading terms, the move `(t, true)` of an attached system preserves the index. -/
theorem IsAttachedSystem.movePreservesIndex_of_sameGraded (hS : IsAttachedSystem T S) (t : I)
    (h : ∀ (a' : Fin N → HahnSeries ℝ κ) (Q Q' : pointsOver K),
      (T t).IsTransformedEmbedding true a' Q Q' → SameGraded Q.1 Q'.1) :
    S.MovePreservesIndex t := by
  intro y c hc
  obtain ⟨P, rfl⟩ := exists_eq_mkPointClassOver y
  obtain ⟨Q, hQ, hmv⟩ := hS.exists_isTransformedEmbedding_C t true P hc
  rw [hmv]
  exact (hS.grade_eq_of_sameGraded (h _ P Q hQ)).symm

end Attached

/-- **EQ2.4.** The moves of a graded-trivial isometric family preserve the index of an attached
system of the Gauss families: a transformed embedding `Q'` of `Q` differs from `Q` at `f` by the
image of `g f - f` under an isometric embedding, and `|g f - f| < |f| = |Q f|`. -/
theorem movePreservesIndex_of_isGradedTrivial {a : Fin N → HahnSeries ℝ κ}
    (ha : IsGaussTuple K a 1) {FF : I → Bridge.IsometricFamily K a}
    {S : Words.MoveSystem k κ (isometricAut k κ) (PointClassOver K) (GradedEmbedding K) I N n}
    (hS : IsAttachedSystem (fun t => (FF t).toGaussFamily ha) S) {t : I}
    (h : (FF t).IsGradedTrivial) : S.MovePreservesIndex t := by
  refine hS.movePreservesIndex_of_sameGraded t fun a' Q Q' hQ' f hf => ?_
  obtain ⟨j, hj, hjι, -, hQ'f⟩ := hQ'
  have hf0 : (f : HahnSeries ℝ κ) ≠ 0 := fun h0 => hf (Subtype.ext h0)
  have e : Q'.1 f - Q.1 f = j (((FF t).toGaussFamily ha).Φ (((FF t).toGaussFamily ha).ι f) -
      ((FF t).toGaussFamily ha).ι f) := by
    rw [map_sub, hjι, hQ'f]
    rfl
  show absVal (Q'.1 f - Q.1 f) < absVal (Q.1 f)
  rw [e, hj]
  exact (h f f.2 hf0).trans_eq (Q.2 f).symm

/-- **EQ2.7.** If `ℓ` keeps the leading terms and `ℓi` is its inverse, then `ℓi` keeps the
leading terms: `ℓi.act P s` is a point, and `ℓ` takes it back to `P`. -/
theorem PreservesSameGraded.of_isInverseAction {e : ℕ} {ℓ ℓi : HenselianPointAction K e}
    (h : PreservesSameGraded ℓ) (hinv : IsInverseAction ℓ ℓi) : PreservesSameGraded ℓi :=
  fun P s hP hs => by
    have h' := h (ℓi.act P s) s (ℓi.isPt_act hP hs) hs
    rw [(hinv P s hP hs).2] at h'
    exact HasSameLeadingTerms.symm h'

section Additive

variable {a : Fin N → HahnSeries ℝ κ} {FF : I → Bridge.IsometricFamily K a}
  {S : Words.MoveSystem k κ (isometricAut k κ) (PointClassOver K) (GradedEmbedding K) I N n}
  {t₀ : I} {j₀ : Fin N}

/-- A transformed embedding in the direction `true` for the Gauss family of `FF t₀` is the action
of the letter of additive action data at `(t₀, j₀)`, by the main form of EQ1.6. -/
theorem AdditiveActionData.eq_act_of_isTransformedEmbedding (hL : IsLarge k κ) (hK : K.FG)
    (ha : IsGaussTuple K a 1) (D : AdditiveActionData (FF t₀) j₀)
    {a' : Fin N → HahnSeries ℝ κ} {Q Q' : pointsOver K}
    (h : ((FF t₀).toGaussFamily ha).IsTransformedEmbedding true a' Q Q') :
    Q'.1 = D.ℓ.act Q.1 ![a' j₀] := by
  simpa using D.act_eq true a' Q Q' Q.2
    ((Bridge.IsometricFamily.toGaussFamily_isTransformedEmbedding_iff (FF t₀) ha hL hK).1 h)

/-- **EQ2.6, index.** Additive action data at `(t₀, j₀)` make the move `(t₀, true)` preserve
the index, since the letter `ℓ` keeps the leading terms. -/
theorem AdditiveActionData.movePreservesIndex (hL : IsLarge k κ) (hK : K.FG)
    (ha : IsGaussTuple K a 1) (hS : IsAttachedSystem (fun t => (FF t).toGaussFamily ha) S)
    (D : AdditiveActionData (FF t₀) j₀) : S.MovePreservesIndex t₀ :=
  hS.movePreservesIndex_of_sameGraded t₀ fun a' Q Q' h => by
    rw [D.eq_act_of_isTransformedEmbedding hL hK ha h]
    exact D.gr Q.1 ![a' j₀] Q.2 fun _ => by simpa using h.absVal_le_one j₀

/-- **EQ2.6, addition.** Under additive action data at `(t₀, j₀)`, two moves `(t₀, true)` by
jointly legal tuples `c`, `c'` give the move by any legal `c''` with `c''_{j₀} = c_{j₀} + c'_{j₀}`:
with constant lifts, the two moves act by `C c_{j₀}` and then `C c'_{j₀}`, which is near acting
by their sum. -/
theorem AdditiveActionData.mv_mv_eq_mv (hL : IsLarge k κ) (hK : K.FG)
    (ha : IsGaussTuple K a 1) (hS : IsAttachedSystem (fun t => (FF t).toGaussFamily ha) S)
    (D : AdditiveActionData (FF t₀) j₀) :
    ∀ y (c c' c'' : Fin N → κ), AlgebraicIndependent (S.defField (S.grade y)) (Sum.elim c c') →
      S.IsLegal y c'' → c'' j₀ = c j₀ + c' j₀ →
      S.mv (t₀, true) c' (S.mv (t₀, true) c y) = S.mv (t₀, true) c'' y := by
  intro y c c' c'' hcc' hc'' hj
  obtain ⟨P, rfl⟩ := exists_eq_mkPointClassOver y
  have hg := Words.isGenericTupleOver_sumElim_iff.1
    ((Words.isGenericTupleOver_intermediateField_iff _).2 hcc')
  have hc : S.IsLegal (mkPointClassOver P) c := S.isLegal_iff_isGenericTupleOver.2 hg.1
  obtain ⟨Q₁, h₁, e₁⟩ := hS.exists_isTransformedEmbedding_C t₀ true P hc
  have hc' : S.IsLegal (mkPointClassOver Q₁) c' := by
    rw [← e₁]
    exact S.isLegal_iff_isGenericTupleOver.2
      (hg.2.of_subset_closure (S.defField_move_subset_closure _ hc))
  obtain ⟨Q₂, h₂, e₂⟩ := hS.exists_isTransformedEmbedding_C t₀ true Q₁ hc'
  obtain ⟨Q₃, h₃, e₃⟩ := hS.exists_isTransformedEmbedding_C t₀ true P hc''
  rw [e₁, e₂, e₃, mkPointClassOver_eq_iff, D.eq_act_of_isTransformedEmbedding hL hK ha h₂,
    D.eq_act_of_isTransformedEmbedding hL hK ha h₁, D.eq_act_of_isTransformedEmbedding hL hK ha h₃]
  have hadd := D.add P.1 (HahnSeries.C (c' j₀)) (HahnSeries.C (c j₀)) P.2 (absVal_C_le_one _)
    (absVal_C_le_one _)
  rwa [← map_add, add_comm, ← hj] at hadd

/-- **EQ2.6, a nontrivial move.** Under additive action data at `(t₀, j₀)`, the move `(t₀, true)`
by the residues of `a` moves the class of the inclusion of `K`: the move is the class of
`ℓ.act K.val ![a j₀]`, which is not near the inclusion. -/
theorem AdditiveActionData.exists_mv_ne (hL : IsLarge k κ) (hK : K.FG)
    (ha : IsGaussTuple K a 1) (hS : IsAttachedSystem (fun t => (FF t).toGaussFamily ha) S)
    (D : AdditiveActionData (FF t₀) j₀) :
    ∃ y c, S.IsLegal y c ∧ S.mv (t₀, true) c y ≠ y := by
  set T := (FF t₀).toGaussFamily ha
  set P₀ : pointsOver K := ⟨K.val, fun _ => rfl⟩
  -- The tuple `a` itself gives a transformed embedding of the inclusion.
  have hT : T.IsTransformedEmbedding true a K.val
      ((henselizationField (adjoinTuple K a)).val.comp ((T.Φ : _ →ₐ[k] _).comp T.ι)) :=
    ⟨(henselizationField (adjoinTuple K a)).val, fun _ => rfl, fun _ => rfl, fun _ => rfl,
      fun _ => rfl⟩
  have hD : IntermediateField.adjoin k (residueFieldImage P₀.1) =
      S.defField (S.grade (mkPointClassOver P₀)) := by
    rw [← hS.2.1 P₀]
    exact IntermediateField.adjoin_self k _
  have hleg : S.IsLegal (mkPointClassOver P₀) fun j => residue (a j) := by
    have := hT.algebraicIndependent_left
    rwa [hD] at this
  obtain ⟨Q, hQ, hmv⟩ := hS.2.2.2.2 t₀ true P₀ a hT.absVal_le_one hleg
  refine ⟨_, _, hleg, fun h => D.ne ?_⟩
  rw [hmv, mkPointClassOver_eq_iff, D.eq_act_of_isTransformedEmbedding hL hK ha hQ] at h
  exact IsNear.symm h

end Additive

end Singularity.Charts.Letter
