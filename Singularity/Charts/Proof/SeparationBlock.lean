/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.SeparationRadius

/-!
# T2′ on the non-tight block

Step (S1′-II) of the proof of Statement C (Volume 10, Section 21.3, issue #1435). Split the axes
of a datum as `z = (z_T, z_I)`, with `z_T` the tight axes and `z_I` the non-tight ones. The
non-tight block of a column is bounded by T2′ over the field `C(z_T)` with the tuple `z_I`. This
file shows that the separation radii do not change under that base change, so T2′ over `C(z_T)`
bounds the moves of `z_I` by the distance to `C(z_T)^alg`, which is the condition (S1′-II).

## Main results

* `Charts.adjoinTuple_adjoinTuple_append`: `C(z_T)(z_I) = C(z_T, z_I)`.
* `Charts.sepRadius_adjoinTuple_append`: the radius of a non-tight axis over `C(z_T)` is its
  radius in the full tuple.
* `Charts.absVal_aeval_add_sub_le_distance_block`: T2′ on the block,
  `|P(z_I + Y) - P(z_I)| ≤ dist(P(z_I), C(z_T)^alg)` for every polynomial `P` over `C(z_T)`.
-/

open NNReal MvPolynomial

universe u

namespace Singularity.Charts

open Monomialization

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- Adjoining `x` and then `y` is adjoining the union of their ranges. -/
theorem adjoinTuple_adjoinTuple_eq_adjoin (C : IntermediateField k (HahnSeries ℝ κ)) {ι ι' : Type*}
    (x : ι → HahnSeries ℝ κ) (y : ι' → HahnSeries ℝ κ) :
    adjoinTuple (adjoinTuple C x) y =
      IntermediateField.adjoin k ((C : Set (HahnSeries ℝ κ)) ∪ (Set.range x ∪ Set.range y)) := by
  refine le_antisymm (IntermediateField.adjoin_le_iff.2 ?_) (IntermediateField.adjoin_le_iff.2 ?_)
  · refine Set.union_subset ?_ ?_
    · exact IntermediateField.adjoin_le_iff.2 ((Set.union_subset_union_right _
        Set.subset_union_left).trans (IntermediateField.subset_adjoin _ _))
    · exact (Set.subset_union_right.trans Set.subset_union_right).trans
        (IntermediateField.subset_adjoin _ _)
  · refine Set.union_subset ?_ (Set.union_subset ?_ ?_)
    · exact (Set.subset_union_left.trans (IntermediateField.subset_adjoin _ _)).trans
        (Set.subset_union_left.trans (IntermediateField.subset_adjoin _ _))
    · exact (Set.subset_union_right.trans (IntermediateField.subset_adjoin _ _)).trans
        (Set.subset_union_left.trans (IntermediateField.subset_adjoin _ _))
    · exact Set.subset_union_right.trans (IntermediateField.subset_adjoin _ _)

/-- The range of an appended tuple is the union of the ranges. -/
theorem range_fin_append {α : Type*} {t n : ℕ} (zT : Fin t → α) (zI : Fin n → α) :
    Set.range (Fin.append zT zI) = Set.range zT ∪ Set.range zI := by
  ext x
  simp only [Set.mem_union, Set.mem_range]
  constructor
  · rintro ⟨j, rfl⟩
    induction j using Fin.addCases with
    | left a => exact Or.inl ⟨a, (Fin.append_left _ _ _).symm⟩
    | right b => exact Or.inr ⟨b, (Fin.append_right _ _ _).symm⟩
  · rintro (⟨a, rfl⟩ | ⟨b, rfl⟩)
    · exact ⟨Fin.castAdd n a, Fin.append_left _ _ _⟩
    · exact ⟨Fin.natAdd t b, Fin.append_right _ _ _⟩

/-- Adjoining `z_T` and then `z_I` is adjoining the appended tuple. -/
theorem adjoinTuple_adjoinTuple_append (C : IntermediateField k (HahnSeries ℝ κ)) {t n : ℕ}
    (zT : Fin t → HahnSeries ℝ κ) (zI : Fin n → HahnSeries ℝ κ) :
    adjoinTuple (adjoinTuple C zT) zI = adjoinTuple C (Fin.append zT zI) := by
  rw [adjoinTuple_adjoinTuple_eq_adjoin, adjoinTuple, range_fin_append]

/-- The other axes of `z_I` at `i`, together with `z_T`, are the other axes of the appended
tuple at `Fin.natAdd t i`. -/
theorem range_append_ne {t n : ℕ} (zT : Fin t → HahnSeries ℝ κ) (zI : Fin n → HahnSeries ℝ κ)
    (i : Fin n) :
    Set.range zT ∪ Set.range (fun j : {j : Fin n // j ≠ i} => zI j) =
      Set.range (fun j : {j : Fin (t + n) // j ≠ Fin.natAdd t i} => Fin.append zT zI j) := by
  ext x
  simp only [Set.mem_union, Set.mem_range, Subtype.exists]
  constructor
  · rintro (⟨a, rfl⟩ | ⟨b, hb, rfl⟩)
    · refine ⟨Fin.castAdd n a, fun h => ?_, Fin.append_left _ _ _⟩
      have h' := congrArg Fin.val h
      rw [Fin.val_castAdd, Fin.val_natAdd] at h'
      have := a.isLt
      omega
    · exact ⟨Fin.natAdd t b, fun h => hb ((Fin.natAdd_inj t).1 h), Fin.append_right _ _ _⟩
  · rintro ⟨j, hj, rfl⟩
    induction j using Fin.addCases with
    | left a => exact Or.inl ⟨a, (Fin.append_left _ _ _).symm⟩
    | right b =>
      exact Or.inr ⟨b, by rintro rfl; exact hj rfl, (Fin.append_right _ _ _).symm⟩

/-- The radius of a non-tight axis over `C(z_T)` is its radius in the full tuple. -/
theorem sepRadius_adjoinTuple_append (C : IntermediateField k (HahnSeries ℝ κ)) {t n : ℕ}
    (zT : Fin t → HahnSeries ℝ κ) (zI : Fin n → HahnSeries ℝ κ) (i : Fin n) :
    sepRadius (adjoinTuple C zT) zI i = sepRadius C (Fin.append zT zI) (Fin.natAdd t i) := by
  unfold sepRadius
  rw [adjoinTuple_adjoinTuple_eq_adjoin, range_append_ne, Fin.append_right]
  rfl

/-- T2′ on the non-tight block: translating only `z_I` by a Gauss tuple within the radii moves
`P(z_I)` by at most its distance to `C(z_T)^alg`. With (S1′-II) this bounds row `i` of the
non-tight block of a column. -/
theorem absVal_aeval_add_sub_le_distance_block [IsAlgClosed κ]
    {C : IntermediateField k (HahnSeries ℝ κ)} {t n : ℕ} {zT : Fin t → HahnSeries ℝ κ}
    {zI Y : Fin n → HahnSeries ℝ κ} {ρ : Fin n → ℝ≥0}
    (hz : ∀ i, ρ i ≤ sepRadius C (Fin.append zT zI) (Fin.natAdd t i))
    (hY : IsGaussTuple (algHull (adjoinTuple C (Fin.append zT zI))) Y ρ)
    (P : MvPolynomial (Fin n) (adjoinTuple C zT)) :
    absVal (aeval (zI + Y) P - aeval zI P) ≤
      distance (algHull (adjoinTuple C zT)) (aeval zI P) := by
  rw [← adjoinTuple_adjoinTuple_append] at hY
  exact absVal_aeval_add_sub_le_distance
    (fun i => (hz i).trans_eq (sepRadius_adjoinTuple_append C zT zI i).symm) hY P

end Singularity.Charts
