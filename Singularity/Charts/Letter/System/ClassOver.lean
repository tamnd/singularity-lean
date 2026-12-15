/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Letter.System.Transport

/-!
# The points over `k` in ring form

Block B3.2b of round R1 of Statement C (issue #1435), item 2b-1, part 2: the points over `k` of
`Singularity/Charts/Letter/Defs.lean`, compared with the points residually over `k` of
`Singularity/Charts/Proof/MoveOverK.lean`.

A point over `k` is residually over `k`, so the classes and graded classes over `k` are classes
and graded classes residually over `k`. The residues of the values of absolute value at most `1`
of a point over `k` form a field over `k`: the residue field of the point.

## Main definitions

* `PointClassOver.toKClass`, `GradedEmbedding.toKGraded`: the classes over `k` as classes
  residually over `k`.
* `residueFieldOver`: the residue field of a point over `k`.

## Main results

* `toSubfield_residueFieldOver`: the residue field is the residue field of the point in ring form.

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

/-! ### Classes over `k` as classes residually over `k` -/

/-- A point over `k` is residually over `k`. -/
theorem toIsoPoint_isResOverK (P : pointsOver K) : (toIsoPoint P).IsResOverK := fun c => by
  change residue (P.1 (algebraMap k K c)) = _
  rw [AlgHom.commutes, HahnSeries.algebraMap_apply]
  exact Monomialization.residue_C _

theorem PointClassOver.coe_smul (g : isometricAut k κ) (y : PointClassOver K) :
    (g • y).1 = isometricAut.toIso g • y.1 :=
  rfl

theorem GradedEmbedding.coe_smul (g : isometricAut k κ) (x : GradedEmbedding K) :
    (g • x).1 = isometricAut.toIso g • x.1 :=
  rfl

/-- A class over `k` as a class residually over `k`. -/
def PointClassOver.toKClass (y : PointClassOver K) : KClass K :=
  ⟨y.1, by
    obtain ⟨P, hP⟩ := y.2
    exact ⟨toIsoPoint P, toIsoPoint_isResOverK P, hP⟩⟩

/-- A graded class over `k` as a graded class residually over `k`. -/
def GradedEmbedding.toKGraded (x : GradedEmbedding K) : KGraded K :=
  ⟨x.1, by
    obtain ⟨P, hP⟩ := x.2
    exact ⟨toIsoPoint P, toIsoPoint_isResOverK P, hP⟩⟩

theorem PointClassOver.toKClass_injective :
    Function.Injective (PointClassOver.toKClass (K := K)) := fun _ _ h =>
  Subtype.ext (congrArg (fun z : KClass K => (z : PointClass K)) h)

theorem GradedEmbedding.toKGraded_injective :
    Function.Injective (GradedEmbedding.toKGraded (K := K)) := fun _ _ h =>
  Subtype.ext (congrArg (fun z : KGraded K => (z : GradedClass K)) h)

theorem PointClassOver.toKClass_smul (g : isometricAut k κ) (y : PointClassOver K) :
    (g • y).toKClass = isometricAut.toKIso g • y.toKClass :=
  rfl

theorem GradedEmbedding.toKGraded_smul (g : isometricAut k κ) (x : GradedEmbedding K) :
    (g • x).toKGraded = isometricAut.toKIso g • x.toKGraded :=
  rfl

/-! ### The residue field of a point over `k` -/

/-- The residue field of a point `P` over `k`: the residues of the values of `P` of absolute
value at most `1`, a field over `k`. -/
def residueFieldOver (P : pointsOver K) : IntermediateField k κ where
  carrier := residueFieldImage P.1
  mul_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    refine ⟨f * g, ?_, ?_⟩
    · rw [map_mul, map_mul]
      exact mul_le_one' hf hg
    · rw [map_mul, Monomialization.residue_mul hf hg]
  add_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    refine ⟨f + g, ?_, ?_⟩
    · rw [map_add]
      exact (absVal.map_add _ _).trans (max_le hf hg)
    · rw [map_add, Monomialization.residue_add]
  algebraMap_mem' c := by
    refine ⟨algebraMap k K c, ?_, ?_⟩ <;> rw [AlgHom.commutes, HahnSeries.algebraMap_apply]
    · exact absVal_C_le_one _
    · exact Monomialization.residue_C _
  inv_mem' := by
    rintro _ ⟨f, hf, rfl⟩
    by_cases h0 : residue (P.1 f) = 0
    · rw [h0, inv_zero]
      refine ⟨0, ?_, ?_⟩ <;> rw [map_zero]
      · rw [map_zero]
        exact zero_le_one
      · rfl
    have h1 : absVal (P.1 f) = 1 :=
      le_antisymm hf (not_lt.1 fun h => h0 (Monomialization.residue_eq_zero_of_absVal_lt_one h))
    have hP0 : P.1 f ≠ 0 := fun h => by simp [h] at h1
    have hi : absVal (P.1 f⁻¹) ≤ 1 := by rw [map_inv₀, map_inv₀, h1, inv_one]
    refine ⟨f⁻¹, hi, eq_inv_of_mul_eq_one_left ?_⟩
    rw [← Monomialization.residue_mul hi hf, ← map_mul, inv_mul_cancel₀ fun h => hP0 (by
      rw [h, map_zero]), map_one]
    exact Monomialization.residue_C 1

theorem mem_residueFieldOver {P : pointsOver K} {c : κ} :
    c ∈ residueFieldOver P ↔ c ∈ residueFieldImage P.1 :=
  Iff.rfl

theorem coe_residueFieldOver (P : pointsOver K) :
    (residueFieldOver P : Set κ) = residueFieldImage P.1 :=
  rfl

/-- The residue field of a point over `k` is the residue field of the point in ring form. -/
theorem toSubfield_residueFieldOver (P : pointsOver K) :
    (residueFieldOver P).toSubfield = pointResidueField K (toIsoPoint P) := by
  refine le_antisymm (fun c hc => ?_) (Subfield.closure_le.2 ?_)
  · obtain ⟨f, hf, rfl⟩ := hc
    rcases hf.lt_or_eq with h | h
    · rw [Monomialization.residue_eq_zero_of_absVal_lt_one h]
      exact zero_mem _
    · exact Subfield.subset_closure ⟨f, h, rfl⟩
  · rintro _ ⟨f, hf, rfl⟩
    exact ⟨f, hf.le, rfl⟩

end

end Singularity.Charts.Letter
