/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Letter.Spec.ClassAdditive
import Singularity.Charts.Letter.Spec.TransportFacts

/-!
# The class map at generic constants

Part G2b of block B3.4b (the Henselian specialization of a letter) in the proof of Statement C
(issue #1435). At the initial constants `(α₀, t₀)` of a word transport base, the class map sends
the class of the base point to the shape word run there. The group moves both sides, so the class
map is the shape word at every tuple generic over the defining field.

## Main results

* `Words.MoveSystem.smul_evalShape`: a legal shape run moves with the group.
* `WordTransportBase.classMap_initialParams_eq_evalShape`: the class map at the initial constants.
* `WordTransportBase.genericClassMap_of`: for a good shape, with `κ` algebraically closed, the
  class map is the shape word at generic constants.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPolynomial NNReal

universe u

namespace Singularity.Words.MoveSystem

variable {F κ 𝒜 Y Ξ I J : Type*} [Field F] [Field κ] [Algebra F κ] [Group 𝒜] [MulAction 𝒜 Y]
  [MulAction 𝒜 Ξ] {N n : ℕ} {S : MoveSystem F κ 𝒜 Y Ξ I N n} {i₀ : I} {j₀ : Fin N}
  {R : S.AdditiveFamily i₀ j₀} {sh : List (ShapeLetter I J)}

/-- A legal run of a shape moves with the group: `g` moves the constants by its residue map. -/
theorem smul_evalShape {y} (g : 𝒜) {α : J → Fin N → κ} {s : κ}
    (h : IsLegalShape R sh α s y) :
    g • evalShape R sh α s y = evalShape R sh (fun j i => S.res g (α j i)) (S.res g s) (g • y) := by
  rw [evalShape, (IsLegalWord.smul g h).2, List.map_map, evalShape]
  congr 1
  exact List.map_congr_left fun t _ => Letter.map_instantiate (S.res g) α s t

end Singularity.Words.MoveSystem

namespace Singularity.Charts.Letter

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

local notation "Ω" => HahnSeries ℝ κ

variable {K : IntermediateField k (HahnSeries ℝ κ)} {I : Type*} {N n : ℕ}
  {E : I → IntermediateField k (HahnSeries ℝ κ)} {T : ∀ i, GaussFamily (E i) K N}
  {S : Words.MoveSystem k κ (isometricAut k κ) (PointClassOver K) (GradedEmbedding K) I N n}
  {i₀ : I} {j₀ : Fin N} {R : S.AdditiveFamily i₀ j₀} {M : ℕ} {sh : Words.Shape I M}
  (hc : IsAttachedSystem T S) (St : WordTransportBase S R sh)

namespace WordTransportBase

/-- The class map at the initial constants sends the class of the base point to the shape word
run there. -/
theorem classMap_initialParams_eq_evalShape :
    St.classMap hc St.α₀ St.t₀ (mkPointClassOver ⟨St.B.P₀, St.hP₀⟩) =
      Words.MoveSystem.evalShape R sh (fun i j => St.α₀ (finProdFinEquiv (i, j))) St.t₀
        (mkPointClassOver ⟨St.B.P₀, St.hP₀⟩) := by
  rw [← St.hev]
  have hA : IsAdmissibleAt (rename Fin.castSucc St.Ũ) St.B.P₀ (constParams St.α₀ St.t₀) :=
    St.hc₀ ▸ St.B.adm
  have hW : St.B.transport hA = St.B.W₀ := by
    have key : ∀ c (_ : St.B.c₀ = c) (h : IsAdmissibleAt (rename Fin.castSucc St.Ũ) St.B.P₀ c),
        St.B.transport h = St.B.transport St.B.adm := by
      rintro _ rfl _
      rfl
    exact (key _ St.hc₀ hA).trans St.B.transport_self
  have hd : aeval St.α₀ (St.reducedDenominator hc (mkPointClassOver ⟨St.B.P₀, St.hP₀⟩)) ≠ 0 := by
    rw [← St.residue_evalAt_constParams hc St.hP₀ rfl St.α₀ St.t₀]
    intro h0
    have h1 := absVal_sub_C_residue_lt_one hA.abs_eval.le
    rw [h0, map_zero, sub_zero, hA.abs_eval] at h1
    exact lt_irrefl _ h1
  have hr := St.isAdmissibleAt_constParams hc (representative_mem_pointsOver _)
    (congrArg S.grade (mkPointClassOver_representative _)) hd St.t₀
  obtain ⟨ϑ, hϑ, hn⟩ := mkPointClassOver_eq_iff.1 (mkPointClassOver_representative
    (mkPointClassOver ⟨St.B.P₀, St.hP₀⟩))
  have hN := St.B.pointNear_transport hr hA hn fun i => by simp
  rw [hW] at hN
  have hp : IsPt (St.B.transport hr) := fun f =>
    (PointNear.absVal_eq hϑ hN f).symm.trans (mem_pointsOver.1 St.hW₀ f)
  rw [classMap, dite_eq_left hd, dite_eq_left hp]
  exact mkPointClassOver_eq_iff.2 ⟨ϑ, hϑ, hN⟩

/-- For a good shape, with `κ` algebraically closed, the class map is the shape word at every tuple
generic over the defining field. -/
theorem genericClassMap_of [IsAlgClosed κ] (hsh : Words.IsGoodShape S R sh) :
    St.GenericClassMap hc := by
  have hsg : St.B.SameGradedTransport := fun _ _ h => St.B.sameGraded_transport h
  have hnear : St.B.PointNearTransport := fun _ _ _ _ h h' _ hQ hc' =>
    St.B.pointNear_transport h h' hQ hc'
  have hcomp : St.B.TransportComp := fun g _ _ h h' => St.B.transport_comp h g h'
  have hadm : AdmissibleAtComp (rename Fin.castSucc St.Ũ) := fun g _ _ h => h.comp g
  intro y α s hα
  have hgen : Words.IsGenericTupleOver k
      (S.defField (S.grade (mkPointClassOver ⟨St.B.P₀, St.hP₀⟩)) : Set κ)
      (Fin.snoc (α := fun _ => κ) St.α₀ St.t₀) := by
    rw [hc.2.1]
    exact St.gen
  obtain ⟨g, rfl⟩ := S.trans (mkPointClassOver ⟨St.B.P₀, St.hP₀⟩) y
  have h1 := hgen.image (S.res g)
  rw [← S.coe_defField_smul, ← S.grade_smul] at h1
  obtain ⟨τ, e1, e2⟩ := h1.exists_algEquiv_map_eq hα
  obtain ⟨g', hg, hres⟩ := S.lift _ τ fun c hc' =>
    e1 c ((AlgebraicIndependent.matroid k κ).subset_closure _ (Set.subset_univ _) hc')
  have e : ∀ i, S.res (g' * g) (Fin.snoc (α := fun _ => κ) St.α₀ St.t₀ i) =
      Fin.snoc (α := fun _ => κ) α s i := fun i => by
    rw [map_mul, hres]
    exact e2 i
  have eα : α = fun i => S.res (g' * g) (St.α₀ i) :=
    funext fun i => by simpa using (e i.castSucc).symm
  have es : s = S.res (g' * g) St.t₀ := by simpa using (e (Fin.last _)).symm
  have hy : (g' * g) • mkPointClassOver ⟨St.B.P₀, St.hP₀⟩ =
      g • mkPointClassOver ⟨St.B.P₀, St.hP₀⟩ := by
    rw [mul_smul, hg]
  have hL := (hsh _ _ (isGenericFamilyOver_blocks_of_snoc hgen)).isLegalShape St.t₀
  subst eα es
  rw [← hy, ← St.classMap_smul hc hsg hnear hcomp hadm (g' * g) St.α₀ St.t₀,
    St.classMap_initialParams_eq_evalShape hc,
    Words.MoveSystem.smul_evalShape (g' * g) hL]

end WordTransportBase

end Singularity.Charts.Letter
