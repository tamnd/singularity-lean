/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.Abhyankar.Henselization
import Singularity.Monomialization.Abhyankar.ResidueField
import Singularity.Monomialization.Chart.GaussInvariants

/-!
# The invariants of `l(T)` for a terminal pair

Lemma 14.2.3 of Volume 10 of the handbook in full. Let `(l, T)` be a terminal pair for a function field `K` in `Ω`. Then `T` is transcendental over `l`, `l(T)` is a function field in `Ω` with `trdeg_k l(T) = trdeg_k K`, and `|l(T)^×| = |K^×| = |(K^h)^×|` and `κ_{l(T)} = κ_K = κ_{K^h}`. So `l`, `l(T)`, `K` and `K^h` have the same rational rank and the same residue transcendence degree.

## Main results

* `valueGroup_eq_of_henselization_eq`, `residueField_eq_of_henselization_eq`: subfields of `Ω` with the same henselization have the same value group and the same residue field.
* `IsTerminalPair.isFunctionFieldIn_adjoinOne`, `IsTerminalPair.trdeg_adjoinOne`, `IsTerminalPair.valueGroup_adjoinOne`, `IsTerminalPair.residueField_adjoinOne`: the parts of Lemma 14.2.3 on `l(T)`.
* `IsTerminalPair.invariants`: Lemma 14.2.3.

## The proof

The proof is the book's. The henselization `F^h` of Definition 20.2.5 (a) consists of limits of elements of `F` (H1). So an element `z ≠ 0` of `F^h` has `c ∈ F` with `|z - c| < |z|`, hence `|c| = |z|`, and an element `z` of `F^h` with `|z| ≤ 1` has `c ∈ F` with `|z - c| < 1`, hence `|c| ≤ 1` and `c̄ = z̄`. Applied to `K ⊆ K^h = l(T)^h` and `l(T) ⊆ l(T)^h = K^h`, this gives `|l(T)^×| = |K^×|` and `κ_{l(T)} = κ_K`. For the henselization `K^h = henselizationIn K` of Definition 4.5.1 the same argument is `valueGroup_henselizationIn` and `residueField_henselizationIn`, and `K^h` is algebraic over `K`, so it has the rational rank and the residue transcendence degree of `K`. The transcendence of `T` and the equalities of rational rank and residue transcendence degree for `l(T)` are in `Induction/Relative.lean`.

## Deviations from the book

The field `K^h` in the displayed equalities is the henselization `henselizationIn K` of Definition 4.5.1. The statements on it ask that `Ω` be algebraically closed, which Proposition 14.1.1(a) gives for `κ` algebraically closed; then it is the henselization of Definition 20.2.5 (a) used in Definition 14.2.1 (`Singularity.Charts.henselization_eq_henselizationIn`). The statements on `l(T)` and `K` do not need this.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

universe u

namespace Singularity.Monomialization

open Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {F G K l : IntermediateField k (HahnSeries ℝ κ)} {T : HahnSeries ℝ κ}

/-- If every element of `F` lies in the henselization `G^h`, then `|F^×| ⊆ |G^×|`: an element `z ≠ 0` of `F` has `c ∈ G` with `|z - c| < |z|`, so `|c| = |z|`. -/
theorem valueGroup_le_of_subset_henselization
    (h : (F : Set (HahnSeries ℝ κ)) ⊆ Charts.henselization G) : valueGroup F ≤ valueGroup G := by
  rintro _ ⟨z, hz, hz0, rfl⟩
  obtain ⟨c, hc, hzc⟩ := (h hz).2 (absVal z) ((Valuation.pos_iff _).2 hz0)
  have h' := absVal.map_sub_eq_of_lt_left hzc
  rw [sub_sub_cancel] at h'
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [map_zero, eq_comm, Valuation.zero_iff] at h'
    exact hz0 h'
  exact ⟨c, hc, hc0, order_eq_of_absVal_eq hc0 hz0 h'⟩

/-- If every element of `F` lies in the henselization `G^h`, then `κ_F ⊆ κ_G`: an element `z` of `F` with `|z| ≤ 1` has `c ∈ G` with `|z - c| < 1`, so `|c| ≤ 1` and `c̄ = z̄`. -/
theorem residueField_le_of_subset_henselization
    (h : (F : Set (HahnSeries ℝ κ)) ⊆ Charts.henselization G) :
    residueField F ≤ residueField G := by
  rintro _ ⟨z, ⟨hz, hz1⟩, rfl⟩
  obtain ⟨c, hc, hzc⟩ := (h hz).2 1 one_pos
  refine ⟨c, ⟨hc, ?_⟩, (residue_eq_of_absVal_sub_lt_one hzc).symm⟩
  simpa using absVal.map_sub_le hz1 hzc.le

/-- A subfield lies in every henselization equal to its own. -/
theorem subset_henselization_of_eq (h : Charts.henselization F = Charts.henselization G) :
    (F : Set (HahnSeries ℝ κ)) ⊆ Charts.henselization G := fun _ hx => by
  rw [← h]
  exact mem_henselization hx

/-- Subfields of `Ω` with the same henselization have the same value group. -/
theorem valueGroup_eq_of_henselization_eq (h : Charts.henselization F = Charts.henselization G) :
    valueGroup F = valueGroup G :=
  le_antisymm (valueGroup_le_of_subset_henselization (subset_henselization_of_eq h))
    (valueGroup_le_of_subset_henselization (subset_henselization_of_eq h.symm))

/-- Subfields of `Ω` with the same henselization have the same residue field. -/
theorem residueField_eq_of_henselization_eq
    (h : Charts.henselization F = Charts.henselization G) : residueField F = residueField G :=
  le_antisymm (residueField_le_of_subset_henselization (subset_henselization_of_eq h))
    (residueField_le_of_subset_henselization (subset_henselization_of_eq h.symm))

/-- The henselization `K^h` has the rational rank of `K`, since it is algebraic over `K`. -/
theorem ratRank_henselizationIn (K : IntermediateField k (HahnSeries ℝ κ)) :
    ratRank (henselizationIn K) = ratRank K :=
  ratRank_eq_of_isAlgebraic (le_henselizationIn K) fun _ hy =>
    isAlgebraic_of_mem_henselizationIn hy

/-- The henselization `K^h` has the residue transcendence degree of `K`, since it is algebraic over `K`. -/
theorem residueTrdeg_henselizationIn (K : IntermediateField k (HahnSeries ℝ κ)) :
    Charts.residueTrdeg (henselizationIn K) = Charts.residueTrdeg K :=
  residueTrdeg_eq_of_isAlgebraic (le_henselizationIn K) fun _ hy =>
    isAlgebraic_of_mem_henselizationIn hy

namespace IsTerminalPair

/-- Lemma 14.2.3: for a terminal pair `(l, T)`, `l(T)` is a function field in `Ω`. -/
theorem isFunctionFieldIn_adjoinOne (hlT : IsTerminalPair K l T) :
    IsFunctionFieldIn (adjoinOne l T) :=
  _root_.Singularity.Monomialization.isFunctionFieldIn_adjoinOne hlT.isFunctionFieldIn T

/-- Lemma 14.2.3: for a terminal pair `(l, T)` for `K`, `trdeg_k l(T) = trdeg_k K`. -/
theorem trdeg_adjoinOne (hlT : IsTerminalPair K l T) :
    Algebra.trdeg k (adjoinOne l T) = Algebra.trdeg k K := by
  rw [trdeg_adjoinOne_of_transcendental hlT.transcendental, hlT.trdeg_add_one]

/-- Lemma 14.2.3: for a terminal pair `(l, T)` for `K`, `|l(T)^×| = |K^×|`. -/
theorem valueGroup_adjoinOne (hlT : IsTerminalPair K l T) :
    valueGroup (adjoinOne l T) = valueGroup K :=
  valueGroup_eq_of_henselization_eq hlT.henselization_eq

/-- Lemma 14.2.3: for a terminal pair `(l, T)` for `K`, `κ_{l(T)} = κ_K`. -/
theorem residueField_adjoinOne (hlT : IsTerminalPair K l T) :
    residueField (adjoinOne l T) = residueField K :=
  residueField_eq_of_henselization_eq hlT.henselization_eq

/-- **Lemma 14.2.3**: let `(l, T)` be a terminal pair for `K`, and let `Ω` be algebraically closed. Then `T` is transcendental over `l`, `l(T)` is a function field in `Ω` with `trdeg_k l(T) = trdeg_k K`, `|l(T)^×| = |K^×| = |(K^h)^×|` and `κ_{l(T)} = κ_K = κ_{K^h}`, and `l`, `l(T)`, `K` and `K^h` have the same rational rank and the same residue transcendence degree. -/
theorem invariants [IsAlgClosed (HahnSeries ℝ κ)] (hlT : IsTerminalPair K l T) :
    Transcendental l T ∧ IsFunctionFieldIn (adjoinOne l T) ∧
      Algebra.trdeg k (adjoinOne l T) = Algebra.trdeg k K ∧
      valueGroup (adjoinOne l T) = valueGroup K ∧
      valueGroup K = valueGroup (henselizationIn K) ∧
      residueField (adjoinOne l T) = residueField K ∧
      residueField K = residueField (henselizationIn K) ∧
      ratRank l = ratRank (adjoinOne l T) ∧ ratRank (adjoinOne l T) = ratRank K ∧
      ratRank K = ratRank (henselizationIn K) ∧
      Charts.residueTrdeg l = Charts.residueTrdeg (adjoinOne l T) ∧
      Charts.residueTrdeg (adjoinOne l T) = Charts.residueTrdeg K ∧
      Charts.residueTrdeg K = Charts.residueTrdeg (henselizationIn K) :=
  ⟨hlT.transcendental, hlT.isFunctionFieldIn_adjoinOne, hlT.trdeg_adjoinOne,
    hlT.valueGroup_adjoinOne, (valueGroup_henselizationIn K).symm, hlT.residueField_adjoinOne,
    (residueField_henselizationIn K).symm, hlT.ratRank_adjoinOne.symm,
    hlT.ratRank_adjoinOne.trans hlT.ratRank_eq, (ratRank_henselizationIn K).symm,
    hlT.residueTrdeg_adjoinOne.symm, hlT.residueTrdeg_adjoinOne.trans hlT.residueTrdeg_eq,
    (residueTrdeg_henselizationIn K).symm⟩

end IsTerminalPair

end Singularity.Monomialization
