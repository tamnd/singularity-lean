/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T1Proof
import Singularity.Valuation.T6AbhyankarCell
import Singularity.Valuation.T6CompleteCase
import Singularity.Valuation.T6RankReduction

/-!
# The assembly of Target T6

This file is box A7 and Level 7 of Target T6 of the milestone S15 (issue #687). Target T6 is the table of the cells of local uniformization in dimension 4. The file puts the merged boxes together. It gives the main theorems of Target T6 with the cited and the open parts as named hypotheses, and it lists the table of the cells as one theorem for each cell.

Local uniformization in characteristic `p` and dimension 4 is open. This file does not prove it. The main theorems reduce it to the statements K2, K3 and the ground field, and to cited theorems of the literature. K2 is proved in Lean (`Singularity.T3KernelTwo.localUniformizationDefectOneNotFinitelyGenerated_holds`). This is a result of this project, and no reader outside the project has checked it. K3 and the ground field statement are open.

## Main results

* `Singularity.T6Proof.rankOneReductionOverField_of_lt`: arrow (a) over one fixed field `k` of characteristic `p`. Local uniformization in each transcendence degree `m < n` over all fields of characteristic `p` gives `Singularity.RankOneReductionOverField k n`.
* `Singularity.T6Proof.localUniformizationFour_of_fourCells`: the form of `Singularity.localUniformizationFour_of_cells` without the hypothesis `hred`.
* `Singularity.T6Proof.localUniformizationCellAlgClosed_four_zero`: the cell `(4, 0)` over an algebraically closed field. Proved, with no hypothesis.
* `Singularity.T6Proof.localUniformizationCellAlgClosed_three_one`: the cell `(3, 1)` over an algebraically closed field, from the kernel K2. The finitely generated part is Target T1, which is proved. K2 is proved in Lean, and the cell is `Singularity.T3KernelTwo.localUniformizationCellAlgClosed_three_one_holds`.
* `Singularity.T6Proof.localUniformizationCellAlgClosed_two_two`: the cell `(2, 2)` over an algebraically closed field, from the cited complete case and the open kernel K3.
* `Singularity.T6Proof.localUniformizationCellAlgClosed_one_three`: the cell `(1, 3)` over an algebraically closed field, from the cited complete case and the open kernel K3.
* `Singularity.T6Proof.localUniformizationAlgClosedFour_of_cellTable`: the table `Singularity.T6CellTableFour` gives local uniformization in dimension 4 over the algebraically closed fields of each prime characteristic.
* `Singularity.T6Proof.localUniformizationFour_of_cellTable`: the table and the open ground field statement give `LocalUniformizationFour`.

## The proof

1. **Arrow (a).** `Singularity.T6RankReduction.hasLocalUniformization_of_ringKrullDim_eq_one_imp` (box A1) works over one field `k`. It uses local uniformization in lower transcendence degree over the other fields that the proof meets, such as the residue fields of a coarsening. In transcendence degree less than 4 these fields are covered by `Singularity.localUniformizationInDim_lt_four`, which uses the cited theorems of Lipman and of Cossart and Piltant. So the hypothesis `RankOneReductionOverField k 4` of `Singularity.localUniformizationAlgClosedFour_of_cellTable_of_arrows` holds for each field `k` of prime characteristic, and the main theorems do not have it.
2. **Arrow (b).** The proved reduction `Singularity.hasLocalUniformization_of_residueTrdeg_ne_zero` (box A2) treats a residue field that is not algebraic over `k`. It is a step of `Singularity.localUniformizationAlgClosedInDim_of_cells`.
3. **The cells.** The cell `(4, 0)` is `Singularity.localUniformizationCellAlgClosed_abhyankar_holds` (box A3). The cell `(3, 1)` is Target T1 (`Singularity.T1Proof.localUniformizationDefectOneFinitelyGeneratedFour_holds`, box A6) for a finitely generated value group, and K2 for the other value groups. The cells `(2, 2)` and `(1, 3)` are the cited complete case (box A5) and K3.
4. **The ground field.** The open statement `Singularity.LocalUniformizationOfAlgClosedFour` changes the algebraically closed fields to all fields of characteristic `p`.

## The hypotheses that stay

The main theorems take the table `Singularity.T6CellTableFour`, and the theorem over all fields takes the ground field statement in addition.

* Cited: `Singularity.LocalUniformizationTrdegTwo` (Lipman, Volume 5, Proposition 3.1.2), `Singularity.localUniformization_three` (Cossart and Piltant [CP08, CP09, CP19]), and `Singularity.LocalUniformizationCompleteCase` ([KK09, Theorem 1.5], Volume 9, Theorem 2.7.7).
* Proved in Lean in another file: `Singularity.LocalUniformizationDefectOneNotFinitelyGenerated p 3` (kernel K2, Volume 9, Conjecture 2.7.11), by `Singularity.T3KernelTwo.localUniformizationDefectOneNotFinitelyGenerated_holds`. This is a result of this project, and no reader outside the project has checked it. `Singularity.T3KernelTwo.localUniformizationAlgClosedFour_of_kernelThree` and `Singularity.T3KernelTwo.localUniformizationFour_of_kernelThree` are the main theorems without K2.
* Open: `Singularity.LocalUniformizationNotCompleteCell p r s` for `(r, s) = (2, 2)` and `(1, 3)` (kernel K3, Volume 9, Conjecture 2.7.12), and `Singularity.LocalUniformizationOfAlgClosedFour` (the ground field, Volume 9, Remark 3.43.13).

The theorem over an algebraically closed field uses other fields only in transcendence degree less than 4, where the cited theorems hold over all fields. The theorem over all fields needs the ground field statement, because the cells over a field that is not algebraically closed are open (Volume 9, Remark 3.43.13). `Singularity.T6Proof.localUniformizationFour_of_fourCells` is the other form: it takes the four cells over all fields.

## What is not proved

* Local uniformization in characteristic `p` and dimension 4 is open. Target T6 in dimension 4 is not proved. The main theorems are conditional on the statements K2, K3 and the ground field. K2 is proved in Lean in `Singularity/Valuation/T3KernelTwo.lean`. K3 and the ground field statement are open.
* The cited theorems are not proved in Lean.
* Layer II, the patching in dimension 4, is Target T8 (#686). A result on local uniformization does not give resolution.

## References

* Volume 9, Chapter 13 of the handbook: Section 13.10 (the table and the main theorem), Section 13.11 (what stays open) and Section 13.12 (the formal proof).
* Volume 9, Section 2.7 (the cells and the kernels) and Section 3.43 (the reduction to rank 1, Proposition 3.43.8 and Remark 3.43.13).
* [CP08] V. Cossart and O. Piltant, *Resolution of singularities of threefolds in positive characteristic I*, J. Algebra 320 (2008).
* [CP09] V. Cossart and O. Piltant, *Resolution of singularities of threefolds in positive characteristic II*, J. Algebra 321 (2009).
* [CP19] V. Cossart and O. Piltant, *Resolution of singularities of arithmetical threefolds*, J. Algebra 529 (2019).
* [KK09] H. Knaf and F.-V. Kuhlmann, *Every place admits local uniformization in a finite extension of the function field*, Adv. Math. 221 (2009), Theorem 1.5.
-/

universe u

namespace Singularity

namespace T6Proof

variable {p n : ℕ}

section Reduction

/-- **Arrow (a) over one fixed field.** Assume local uniformization in each transcendence degree `m < n` over all fields of characteristic `p`. Then for each field `k` of characteristic `p`, the reduction to rank 1 over `k` in transcendence degree `n` holds (`Singularity.RankOneReductionOverField k n`). The proof is `Singularity.T6RankReduction.hasLocalUniformization_of_ringKrullDim_eq_one_imp` (Volume 9, Proposition 3.43.8). -/
theorem rankOneReductionOverField_of_lt (hlow : ∀ m < n, LocalUniformizationInDim.{u} p m)
    (k : Type u) [Field k] [CharP k p] : RankOneReductionOverField.{u} k n := by
  intro hrk K _ _ hK htr V _ _
  exact T6RankReduction.hasLocalUniformization_of_ringKrullDim_eq_one_imp hlow hK htr V
    (hrk K hK htr.le V)

/-- **Arrow (a) over one fixed field in transcendence degree 4.** For a prime `p`, the theorem of Lipman and the theorem of Cossart and Piltant give `Singularity.RankOneReductionOverField k 4` for each field `k` of characteristic `p`. Both theorems are cited. -/
theorem rankOneReductionOverField_four (htwo : LocalUniformizationTrdegTwo.{u})
    (hthree : localUniformization_three.{u}) (hp : p.Prime) (k : Type u) [Field k] [CharP k p] :
    RankOneReductionOverField.{u} k 4 :=
  rankOneReductionOverField_of_lt (localUniformizationInDim_lt_four p hp htwo hthree) k

/-- **Local uniformization over the algebraically closed fields from the cells, without `hred`.** This is `Singularity.localUniformizationAlgClosedInDim_of_cells` with the hypothesis `hred` proved by `rankOneReductionOverField_of_lt`. -/
theorem localUniformizationAlgClosedInDim_of_lt_of_cells
    (hlow : ∀ m < n, LocalUniformizationInDim.{u} p m)
    (hcell : ∀ r s : ℕ, r + s = n → 1 ≤ r → LocalUniformizationCellAlgClosed.{u} p r s) :
    LocalUniformizationAlgClosedInDim.{u} p n :=
  localUniformizationAlgClosedInDim_of_cells (fun k _ _ _ => rankOneReductionOverField_of_lt hlow k)
    hlow hcell

/-- **Local uniformization over all fields from the cells, without `hred`.** This is `Singularity.localUniformizationInDim_of_cells` with the hypothesis `hred` proved by `Singularity.T6RankReduction.rankOneReductionInDim_holds`. -/
theorem localUniformizationInDim_of_lt_of_cells (hlow : ∀ m < n, LocalUniformizationInDim.{u} p m)
    (hcell : ∀ r s : ℕ, r + s = n → 1 ≤ r → LocalUniformizationCell.{u} p r s) :
    LocalUniformizationInDim.{u} p n :=
  localUniformizationInDim_of_cells (T6RankReduction.rankOneReductionInDim_holds p n) hlow hcell

/-- **`LocalUniformizationFour` from the four cells, without `hred`.** This is `Singularity.localUniformizationFour_of_cells` with the hypothesis `hred` proved by `Singularity.T6RankReduction.rankOneReductionInDim_holds`. Assume the theorem of Lipman (`htwo`, cited), the theorem of Cossart and Piltant (`hthree`, cited), and, for each prime `p`, the four cells `(4, 0)`, `(3, 1)`, `(2, 2)` and `(1, 3)` over all fields of characteristic `p`. Then `LocalUniformizationFour` holds. The cells over all fields are open, so this theorem does not prove local uniformization in dimension 4. -/
theorem localUniformizationFour_of_fourCells (htwo : LocalUniformizationTrdegTwo.{u})
    (hthree : localUniformization_three.{u})
    (h40 : ∀ p : ℕ, p.Prime → LocalUniformizationAbhyankarCell.{u} p 4)
    (h31 : ∀ p : ℕ, p.Prime → LocalUniformizationDefectOneCell.{u} p 3)
    (h22 : ∀ p : ℕ, p.Prime → LocalUniformizationCell.{u} p 2 2)
    (h13 : ∀ p : ℕ, p.Prime → LocalUniformizationCell.{u} p 1 3) :
    LocalUniformizationFour.{u} :=
  localUniformizationFour_of_cells (fun p _ => T6RankReduction.rankOneReductionInDim_holds p 4)
    htwo hthree h40 h31 h22 h13

end Reduction

section Table

/-- **The cell `(4, 0)`: proved.** For a prime `p`, the Abhyankar cell `(4, 0)` over the algebraically closed fields of characteristic `p` has local uniformization, with no hypothesis. This is `Singularity.localUniformizationCellAlgClosed_abhyankar_holds` (box A3). -/
theorem localUniformizationCellAlgClosed_four_zero (hp : p.Prime) :
    LocalUniformizationCellAlgClosed.{u} p 4 0 :=
  haveI := Fact.mk hp
  localUniformizationCellAlgClosed_abhyankar_holds p 4

/-- **The cell `(3, 1)` from the kernel K2.** For a prime `p`, the kernel K2 (`Singularity.LocalUniformizationDefectOneNotFinitelyGenerated p 3`) gives the cell `(3, 1)` over the algebraically closed fields of characteristic `p`. The finitely generated part is Target T1, proved by `Singularity.T1Proof.localUniformizationDefectOneFinitelyGeneratedFour_holds` (box A6). K2 is proved in Lean (`Singularity.T3KernelTwo.localUniformizationDefectOneNotFinitelyGenerated_holds`), and the cell is `Singularity.T3KernelTwo.localUniformizationCellAlgClosed_three_one_holds`. -/
theorem localUniformizationCellAlgClosed_three_one (hp : p.Prime)
    (hk2 : LocalUniformizationDefectOneNotFinitelyGenerated.{u} p 3) :
    LocalUniformizationCellAlgClosed.{u} p 3 1 :=
  haveI := Fact.mk hp
  localUniformizationCellAlgClosed_defectOne
    (T1Proof.localUniformizationDefectOneFinitelyGeneratedFour_holds p) hk2

/-- **The cell `(2, 2)`: cited in the complete case, open otherwise.** The complete case ([KK09, Theorem 1.5], cited) and the kernel K3 for `(2, 2)` (open) give the cell `(2, 2)` over the algebraically closed fields of characteristic `p` (box A5). -/
theorem localUniformizationCellAlgClosed_two_two (hc : LocalUniformizationCompleteCase.{u} p)
    (hk3 : LocalUniformizationNotCompleteCell.{u} p 2 2) :
    LocalUniformizationCellAlgClosed.{u} p 2 2 :=
  T6CompleteCase.localUniformizationCellAlgClosed_of_completeCell
    (T6CompleteCase.localUniformizationCompleteCell_two_two hc) hk3

/-- **The cell `(1, 3)`: cited in the complete case, open otherwise.** The complete case ([KK09, Theorem 1.5], cited) and the kernel K3 for `(1, 3)` (open) give the cell `(1, 3)` over the algebraically closed fields of characteristic `p` (box A5). The complete case contains the valuations with value group `ℤ` (`Singularity.T6CompleteCase.isCompleteCase_of_rationalRank_eq_one_of_finite`). -/
theorem localUniformizationCellAlgClosed_one_three (hc : LocalUniformizationCompleteCase.{u} p)
    (hk3 : LocalUniformizationNotCompleteCell.{u} p 1 3) :
    LocalUniformizationCellAlgClosed.{u} p 1 3 :=
  T6CompleteCase.localUniformizationCellAlgClosed_of_completeCell
    (T6CompleteCase.localUniformizationCompleteCell_one_three hc) hk3

/-- **The table gives the four cells of dimension 4.** For a prime `p`, the table `Singularity.T6CellTableFour` gives each cell `(r, s)` with `r + s = 4` and `1 ≤ r` over the algebraically closed fields of characteristic `p`. Unlike `Singularity.localUniformizationCellAlgClosed_four_of_cellTable`, it does not take Target T1 as a hypothesis. -/
theorem localUniformizationCellAlgClosed_of_cellTable (h : T6CellTableFour.{u}) (hp : p.Prime) :
    ∀ r s : ℕ, r + s = 4 → 1 ≤ r → LocalUniformizationCellAlgClosed.{u} p r s := by
  intro r s hrs hr
  obtain rfl : s = 4 - r := by omega
  have hr4 : r ≤ 4 := by omega
  interval_cases r
  · exact localUniformizationCellAlgClosed_one_three (h.complete p hp) (h.k3 p hp 1 3 rfl (by norm_num))
  · exact localUniformizationCellAlgClosed_two_two (h.complete p hp) (h.k3 p hp 2 2 rfl le_rfl)
  · exact localUniformizationCellAlgClosed_three_one hp (h.k2 p hp)
  · exact localUniformizationCellAlgClosed_four_zero hp

end Table

section Main

/-- **Target T6 over an algebraically closed field, conditional.** Assume the table `Singularity.T6CellTableFour`. Its fields are the theorem of Lipman in transcendence degree 2 (cited), the theorem of Cossart and Piltant in transcendence degree 3 (cited), the complete case [KK09, Theorem 1.5] (cited), the kernel K2 for the cell `(3, 1)` (proved in Lean in `Singularity/Valuation/T3KernelTwo.lean`) and the kernel K3 for the cells `(2, 2)` and `(1, 3)` (open). Then for each prime `p`, local uniformization holds in transcendence degree 4 over the algebraically closed fields of characteristic `p`.

Arrows (a) and (b), the cell `(4, 0)` and Target T1 are proved inside the theorem. K3 is open, so this theorem does not prove local uniformization in dimension 4. `Singularity.T3KernelTwo.localUniformizationAlgClosedFour_of_kernelThree` is this theorem without K2. -/
theorem localUniformizationAlgClosedFour_of_cellTable (h : T6CellTableFour.{u}) :
    ∀ p : ℕ, p.Prime → LocalUniformizationAlgClosedInDim.{u} p 4 := fun p hp =>
  localUniformizationAlgClosedInDim_of_lt_of_cells (localUniformizationInDim_lt_four p hp h.two h.three)
    (localUniformizationCellAlgClosed_of_cellTable h hp)

/-- **Target T6 over all fields, conditional.** Assume the table `Singularity.T6CellTableFour` and the ground field statement `Singularity.LocalUniformizationOfAlgClosedFour` (open, Volume 9, Remark 3.43.13). Then `LocalUniformizationFour` holds. This is `localUniformizationAlgClosedFour_of_cellTable` with the ground field statement. The table and the ground field statement have open parts, so this theorem does not prove local uniformization in dimension 4. `Singularity.T3KernelTwo.localUniformizationFour_of_kernelThree` is this theorem without K2. -/
theorem localUniformizationFour_of_cellTable (h : T6CellTableFour.{u})
    (hground : LocalUniformizationOfAlgClosedFour.{u}) : LocalUniformizationFour.{u} :=
  fun p hp => hground p hp (localUniformizationAlgClosedFour_of_cellTable h p hp)

end Main

end T6Proof

end Singularity
