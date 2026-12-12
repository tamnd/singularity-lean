/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.HahnModel
import Singularity.Charts.LargeExtension
import Singularity.Charts.Proof.ColumnRankBound

/-!
# The rank bound from algebraic residues

The rank bound in the proof of Statement C (Volume 10, Section 21.3, issue #1435) under the
hypothesis that every column entry `s_i` has a residue algebraic over the residue field of `M`,
where `M` is algebraic over `B(y_1, …, y_n)`. This hypothesis replaces the orbit invariance of
`rank_le_of_orbitInvariant`: if `r` of the residues are algebraically independent over the residue
field of `B`, then `r ≤ n`.

## Main results

* `Charts.exists_mem_algHull_residue_eq_of_isAlgebraic`: over an algebraically closed `κ`, every
  residue algebraic over the residue field of `M` is the residue of an element of `M^alg` of
  absolute value at most `1`.
* `Charts.card_le_of_residue_isAlgebraic`: the rank bound for `M` algebraic over `B(y)`.
* `Charts.rank_le_of_residue_isAlgebraic`: the rank bound for `M = B(y)`.
* `Charts.rank_le_of_distance_algHull_eq_zero`: the finite fibres form, where each `s_i` lies at
  distance `0` from `B(y)^alg`.

## The proof

The residue field of `M^alg` is algebraically closed, since `M^alg` is, and it contains the residue
field of `M`. So each residue `res(s_i)` is the residue of some `c_i ∈ M^alg` with `|c_i| ≤ 1`.
The `c_i` lie at distance `0` from `M^alg` and have the residues of the `s_i`, so P2c applies to
them.
-/

open NNReal

universe u

namespace Singularity.Charts

open Monomialization

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- Over an algebraically closed `κ`, a residue algebraic over the residue field of `M` is the
residue of an element of `M^alg` of absolute value at most `1`. -/
theorem exists_mem_algHull_residue_eq_of_isAlgebraic [IsAlgClosed κ]
    {M : IntermediateField k (HahnSeries ℝ κ)} {a : κ}
    (ha : IsAlgebraic (IntermediateField.adjoin k (residueSet M)) a) :
    ∃ c ∈ algHull M, absVal c ≤ 1 ∧ residue c = a := by
  have : IsAlgClosed (HahnSeries ℝ κ) := isAlgClosed_model.1
  have : IsAlgClosed (algHull M) := isAlgClosed_algebraicClosure M
  have : IsAlgClosed (algHull M).toSubfield := isAlgClosed_toSubfield
  set R := residueSubfield (algHull M).toSubfield
  have hkR : ∀ x : k, algebraMap k κ x ∈ R := fun x =>
    ⟨algebraMap k (HahnSeries ℝ κ) x, (algHull M).algebraMap_mem x,
      by rw [HahnSeries.algebraMap_apply]; exact absVal_C_le_one _,
      by rw [HahnSeries.algebraMap_apply]; exact Monomialization.residue_C _⟩
  have hle : IntermediateField.adjoin k (residueSet M) ≤ R.toIntermediateField hkR := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨f, ⟨hf, hf1⟩, rfl⟩
    exact ⟨f, le_algHull M hf, hf1, rfl⟩
  obtain ⟨c, hc, hc1, hca⟩ := mem_residueSubfield.1 <|
    mem_residueSubfield_of_isAlgebraic (S := (algHull M).toSubfield)
      (algebraMap (IntermediateField.adjoin k (residueSet M)) κ).injective (fun b => hle b.2) ha
  exact ⟨c, hc, hc1, hca⟩

/-- **The rank bound from algebraic residues.** Let `M` be algebraic over `B(y_1, …, y_n)`, and
let `s_1, …, s_r` have residues algebraic over the residue field of `M`. If the residues are
algebraically independent over the residue field of `B`, then `r ≤ n`. No bound on `|s_i|` is
needed, since only the residues enter. -/
theorem card_le_of_residue_isAlgebraic [IsAlgClosed κ] {B M : IntermediateField k (HahnSeries ℝ κ)}
    {n : ℕ} (y : Fin n → HahnSeries ℝ κ) (hy : ∀ f ∈ M, IsAlgebraic (adjoinTuple B y) f)
    {r : ℕ} (s : Fin r → HahnSeries ℝ κ)
    (hres : ∀ i, IsAlgebraic (IntermediateField.adjoin k (residueSet M)) (residue (s i)))
    (hind : AlgebraicIndependent (IntermediateField.adjoin k (residueSet B)) (residue ∘ s)) :
    r ≤ n := by
  choose c hcM hc1 hcs using fun i => exists_mem_algHull_residue_eq_of_isAlgebraic (hres i)
  refine card_le_of_residue_algebraicIndependent y hy c hc1
    (fun i => distance_eq_zero_of_mem (hcM i)) ?_
  rwa [show residue ∘ c = residue ∘ s from funext hcs]

/-- **(Sep2-alg) gives rank at most `n`.** If every `s_i` has a residue algebraic over the residue
field of `B(y_1, …, y_n)`, then at most `n` of the residues are algebraically independent over the
residue field of `B`. -/
theorem rank_le_of_residue_isAlgebraic [IsAlgClosed κ] {B : IntermediateField k (HahnSeries ℝ κ)}
    {n : ℕ} (y : Fin n → HahnSeries ℝ κ) {r : ℕ} (s : Fin r → HahnSeries ℝ κ)
    (hres : ∀ i, IsAlgebraic (IntermediateField.adjoin k (residueSet (adjoinTuple B y)))
      (residue (s i)))
    (hind : AlgebraicIndependent (IntermediateField.adjoin k (residueSet B)) (residue ∘ s)) :
    r ≤ n :=
  card_le_of_residue_isAlgebraic y (fun f hf => isAlgebraic_algebraMap (⟨f, hf⟩ : adjoinTuple B y))
    s hres hind

/-- **Finite fibres.** If every `s_i` has absolute value at most `1` and lies at distance `0` from
`B(y_1, …, y_n)^alg`, then at most `n` of the residues are algebraically independent over the
residue field of `B`. -/
theorem rank_le_of_distance_algHull_eq_zero [IsAlgClosed κ]
    {B : IntermediateField k (HahnSeries ℝ κ)} {n : ℕ} (y : Fin n → HahnSeries ℝ κ) {r : ℕ}
    (s : Fin r → HahnSeries ℝ κ) (hs1 : ∀ i, absVal (s i) ≤ 1)
    (hs : ∀ i, distance (algHull (adjoinTuple B y)) (s i) = 0)
    (hind : AlgebraicIndependent (IntermediateField.adjoin k (residueSet B)) (residue ∘ s)) :
    r ≤ n :=
  rank_le_of_residue_isAlgebraic y s
    (fun i => isAlgebraic_residue_of_distance_algHull_eq_zero (hs1 i) (hs i)) hind

end Singularity.Charts
