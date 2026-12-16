/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Algebra.Dimension.AlgebraicMatroid
import Singularity.Charts.Letter.System.ClassOver
import Singularity.Monomialization.Abhyankar.Inequality

/-!
# The grade, the defining field and the graded-trivial subgroup over `k`

Block B3.2b of round R1 of Statement C (issue #1435), item 2b-2: the fields `grade`, `defField`
and `Gp` of the move system on the classes over `k`, and the axioms `grade_smul`,
`defField_smul`, `res_fix`, `Gp_normal`, `Gp_res`, `Gp_grade` and `Gp_trans` for them. Item
2b-2b adds the axiom `defField_fin`, which follows from Abhyankar's inequality.

Each comes from its counterpart for the classes residually over `k` in
`Singularity/Charts/Proof/MoveOverK.lean`, through `PointClassOver.toKClass`,
`GradedEmbedding.toKGraded` and `isometricAut.toKIso`. Only `Gp_trans` needs more: the
graded-trivial automorphism of `IsoPoint.exists_gradedTrivial_of_hasSameLeadingTerms` carries a
point over `k` exactly to another, so it fixes `k` and is an isometric `k`-automorphism.

## Main definitions

* `grade`: the graded class of a class over `k`.
* `defField`: the defining field of a graded class over `k`, the residue field of a
  representative.
* `Gp`: the graded-trivial isometric `k`-automorphisms.

## Main results

* `coe_defField_mk`: the defining field of the graded class of `P` is the set of residues of the
  values of `P` of absolute value at most `1`.
* `defField_fin`: for `K` essentially of finite type over `k`, the defining field has finite rank
  in the algebraic matroid of `κ` over `k` (item 2b-2b, from Abhyankar's inequality).
* `Gp_trans`: two classes over `k` with the same grade differ by an element of `Gp`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

universe u

namespace Singularity.Charts.Letter

noncomputable section

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

variable {K : IntermediateField k (HahnSeries ℝ κ)}

/-! ### The grade -/

/-- The grade of a class over `k`: its graded class. -/
def grade (y : PointClassOver K) : GradedEmbedding K :=
  ⟨PointClass.grade y.1, by
    obtain ⟨P, hP⟩ := y.2
    exact ⟨P, by rw [← hP]; rfl⟩⟩

theorem grade_mkPointClassOver (P : pointsOver K) :
    grade (mkPointClassOver P) = mkGradedEmbedding P :=
  rfl

theorem grade_smul (g : isometricAut k κ) (y : PointClassOver K) :
    grade (g • y) = g • grade y :=
  Subtype.ext (PointClass.grade_smul (isometricAut.toIso g) y.1)

theorem toKGraded_grade (y : PointClassOver K) : (grade y).toKGraded = kGrade y.toKClass :=
  rfl

/-! ### The defining field -/

/-- The defining field of a graded class over `k`: the residue field of a representative. -/
def defField (ξ : GradedEmbedding K) : IntermediateField k κ :=
  kDefField ξ.toKGraded

theorem mem_defField_mk {P : pointsOver K} {c : κ} :
    c ∈ defField (mkGradedEmbedding P) ↔ c ∈ residueFieldOver P := by
  change c ∈ pointResidueField K (toIsoPoint P) ↔ _
  rw [← toSubfield_residueFieldOver P]
  exact Iff.rfl

/-- The defining field of the graded class of `P` is the set of residues of the values of `P` of
absolute value at most `1`. -/
theorem coe_defField_mk (P : pointsOver K) :
    (defField (mkGradedEmbedding P) : Set κ) = residueFieldImage P.1 :=
  Set.ext fun _ => mem_defField_mk

theorem defField_smul (g : isometricAut k κ) (ξ : GradedEmbedding K) {t : κ}
    (ht : t ∈ defField ξ) : isometricAut.res g t ∈ defField (g • ξ) := by
  rw [defField, GradedEmbedding.toKGraded_smul]
  exact kDefField_smul (isometricAut.toKIso g) ξ.toKGraded ht

/-- The stabilizer of a graded class over `k` fixes its defining field. -/
theorem res_fix (g : isometricAut k κ) (ξ : GradedEmbedding K) (h : g • ξ = ξ) {t : κ}
    (ht : t ∈ defField ξ) : isometricAut.res g t = t :=
  kRes_fix (isometricAut.toKIso g) ξ.toKGraded
    (by rw [← GradedEmbedding.toKGraded_smul, h]) ht

/-- **The defining field has finite rank.** For `K` essentially of finite type over `k`, the
defining field of a graded class over `k` has finite rank in the algebraic matroid of `κ` over `k`.
For a representative `P`, Abhyankar's inequality bounds the residue transcendence degree of the
image of `P` by `trdeg_k K`, which is finite; a finite transcendence basis of the field generated
by the residues then spans every residue of a value of `P`. -/
theorem defField_fin [Algebra.EssFiniteType k K] (ξ : GradedEmbedding K) :
    (AlgebraicIndependent.matroid k κ).IsRkFinite (defField ξ : Set κ) := by
  obtain ⟨P, rfl⟩ := exists_eq_mkGradedEmbedding ξ
  set A := IntermediateField.adjoin k (residueSet P.1.fieldRange)
  have hA : Algebra.trdeg k A < Cardinal.aleph0 :=
    (le_add_self.trans (Monomialization.lift_ratRank_add_residueTrdeg_le _)).trans_lt
      ((AlgEquiv.ofInjectiveField P.1).trdeg_eq.symm.trans_lt (trdeg_lt_aleph0 k K))
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis k A
  have hfin : s.Finite := Cardinal.lt_aleph0_iff_set_finite.1 (hs.cardinalMk_eq_trdeg.trans_lt hA)
  refine ((AlgebraicIndependent.matroid k κ).isRkFinite_of_finite
    (hfin.image A.val)).closure.subset ?_
  rw [coe_defField_mk]
  rintro _ ⟨y, hy, rfl⟩
  have hyA : residue (P.1 y) ∈ A :=
    IntermediateField.subset_adjoin k _ ⟨P.1 y, ⟨AlgHom.mem_fieldRange.2 ⟨y, rfl⟩, hy⟩, rfl⟩
  refine Dimension.map_mem_closure_algebraicMatroid (x := ⟨_, hyA⟩) A.val Subtype.val_injective ?_
  rw [(AlgebraicIndependent.matroid_isBase_iff.2 hs).closure_eq]
  trivial

/-! ### The graded-trivial subgroup -/

variable (k κ) in
/-- The graded-trivial isometric `k`-automorphisms. -/
def Gp : Subgroup (isometricAut k κ) :=
  (grTrivialAut k κ).subgroupOf (isometricAut k κ)

theorem mem_Gp {g : isometricAut k κ} : g ∈ Gp k κ ↔ isometricAut.toKIso g ∈ kGp k κ := by
  rw [mem_kGp]
  exact Iff.rfl

theorem Gp_eq_comap : Gp k κ = (kGp k κ).comap isometricAut.toKIso :=
  Subgroup.ext fun _ => mem_Gp

theorem Gp_normal : (Gp k κ).Normal := by
  rw [Gp_eq_comap]
  exact kGp_normal.comap _

theorem Gp_res {g : isometricAut k κ} (hg : g ∈ Gp k κ) : isometricAut.res g = 1 :=
  kGp_res (mem_Gp.1 hg)

theorem Gp_grade {g : isometricAut k κ} (hg : g ∈ Gp k κ) (ξ : GradedEmbedding K) :
    g • ξ = ξ :=
  GradedEmbedding.toKGraded_injective (by
    rw [GradedEmbedding.toKGraded_smul]
    exact kGp_grade (mem_Gp.1 hg) _)

/-- Two classes over `k` with the same grade differ by a graded-trivial isometric
`k`-automorphism. -/
theorem Gp_trans {p : ℕ} [Fact p.Prime] [CharP k p] [IsAlgClosed κ]
    (h0 : Cardinal.aleph0 < Algebra.trdeg k κ) (y z : PointClassOver K)
    (h : grade y = grade z) : ∃ g ∈ Gp k κ, g • y = z := by
  haveI : CharP κ p := charP_of_injective_algebraMap (algebraMap k κ).injective p
  obtain ⟨P, rfl⟩ := exists_eq_mkPointClassOver y
  obtain ⟨Q, rfl⟩ := exists_eq_mkPointClassOver z
  have e : (toIsoPoint P).gcls = (toIsoPoint Q).gcls := congrArg Subtype.val h
  obtain ⟨ρ, hρ, hρP⟩ :=
    IsoPoint.exists_gradedTrivial_of_hasSameLeadingTerms h0 (IsoPoint.gcls_eq_gcls.1 e)
  let gi : isometryGroup (κ := κ) := ⟨ρ, gradedTrivial_le_isometryGroup hρ⟩
  have hgP : gi • toIsoPoint P = toIsoPoint Q := Subtype.ext hρP
  refine ⟨isometricAut.ofSmulEq hgP, mem_Gp.2 (mem_kGp.2 ?_), ?_⟩
  · change ((isometricAut.toIso (isometricAut.ofSmulEq hgP) : isometryGroup (κ := κ)) :
      HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) ∈ gradedTrivial
    rw [isometricAut.toIso_ofSmulEq]
    exact hρ
  · rw [smul_mkPointClassOver, smulPt_ofSmulEq]

end

end Singularity.Charts.Letter
