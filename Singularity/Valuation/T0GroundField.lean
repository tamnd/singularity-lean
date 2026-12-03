/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T0Assembly
import Singularity.Valuation.T0DefectOne
import Singularity.Valuation.T6AbhyankarCell
import Singularity.Valuation.T6RankReduction

/-!
# The ground field and the sharp kernels of Target T0

This file is Level 3 of the Lean work on Target T0 (milestone S17, issue #702), box B5, with the sharp form of the kernels. Target T0 is resolution of singularities in characteristic `p` and dimension 4 (`Singularity.ResolutionDimFourCharP`). T0 with no hypothesis is the open problem `Res(p, 4)`. This file does not prove it.

Box B5 passes from the cells over the algebraically closed fields to the cells over each field of characteristic `p`. The change of the ground field is kernel G, the statement `Singularity.LocalUniformizationOfAlgClosedFour` of Target T6 (milestone #687, item C3). It is open. The cells over the algebraically closed fields, with the reduction to rank 1 over them, give local uniformization in dimension 4 over the algebraically closed fields (`Singularity.localUniformizationAlgClosedInDim_of_cells`). Kernel G then gives it over each field, and so it gives each cell over each field.

The reduction to rank 1 is not a hypothesis. Over a fixed field `k` of characteristic `p` in transcendence degree 4 (`Singularity.RankOneReductionOverField k 4`, arrow (a) of Target T6), it follows from the cited theorems in transcendence degree 2 and 3 and Proposition 3.43.8 of Volume 9 of the handbook, proved on main (`Singularity.T6RankReduction.hasLocalUniformization_of_ringKrullDim_eq_one_imp`). This is `rankOneReductionOverField_four`.

## The sharp kernels

The structure `T0KernelsFourSharp` has the hypotheses of `Singularity.T0Statements.T0KernelsFour` with the parts that are proved on main taken out.

* The reduction to rank 1 is not a field (`rankOneReductionOverField_four`).
* The cell `(4, 0)` is not a field. Over the algebraically closed fields it is proved on main (`Singularity.localUniformizationCellAlgClosed_abhyankar_holds`), and kernel G gives it over each field.
* The field for the cell `(3, 1)` is Target T3 only (`Singularity.LocalUniformizationWildCorankOne p 3`). The part with a finitely generated value group is Target T1, and the tame part is Target T2. Both are proved on main (`Singularity/Valuation/T0DefectOne.lean`). Target T3 is a part of kernel K2, and for a prime `p` it is equal to kernel K2 (`Singularity.T0DefectOne.localUniformizationDefectOneNotFinitelyGenerated_iff_wild`).
* The fields for the cells `(2, 2)` and `(1, 3)` are over the algebraically closed fields only.
* The change of the ground field is one field, kernel G.

The structure holds if and only if `T0KernelsFour` holds (`t0KernelsFourSharp_iff`). So it is not stronger and not weaker than `T0KernelsFour`. Its fields are smaller statements.

## Main results

* `rankOneReductionOverField_four`: arrow (a) of Target T6 over each field of characteristic `p` in transcendence degree 4, from the cited theorems in transcendence degree 2 and 3.
* `localUniformizationCellAlgClosed_four_of_kernels`: Target T3 and the cells `(2, 2)` and `(1, 3)` over the algebraically closed fields give each cell `(r, 4 - r)` with `1 ≤ r` over them.
* `localUniformizationAlgClosedInDim_four_of_kernels`: with the cited theorems in transcendence degree 2 and 3, they give local uniformization in dimension 4 over the algebraically closed fields.
* `localUniformizationCell_of_algClosedInDim_of_ground`, `localUniformizationCell_four_of_kernels`: each cell over each field from kernel G (box B5).
* `localUniformizationInDim_iff_algClosed_and_ground`: local uniformization over each field is the same as local uniformization over the algebraically closed fields with kernel G (Volume 9, Proposition 14.5.4 of the handbook).
* `T0KernelsFourSharp`, `T0KernelsFourSharp.toKernelsFour`, `T0KernelsFourSharp.of_kernelsFour`, `t0KernelsFourSharp_iff`: the sharp kernels and their equivalence with `T0KernelsFour`.
* `T0KernelsFourSharp.of_cellTable`: the table of Target T6 with kernel G and the patching statement gives the sharp kernels.
* `resolutionDimFourCharP_of_sharpKernels`: the sharp kernels give Target T0.

## What is not proved

This file does not prove `T0KernelsFourSharp`. The fields `twoDim` and `threeDim` are cited theorems. The fields `k2`, `cell22`, `cell13`, `ground` and `patch` are open.

## References

* Volume 9, Section 2.7, Section 3.43, Section 14.5 and Section 14.8 of the handbook (Proposition 3.43.8, Proposition 14.5.4 and Proposition 14.8.4).
-/

universe u

namespace Singularity.T0GroundField

open T0Statements T0DefectOne

variable {p : ℕ}

/-- **Arrow (a) of Target T6 in transcendence degree 4 over a fixed field** (Volume 9, Proposition 3.43.8 of the handbook). Let `p` be a prime and let `k` be a field of characteristic `p`. Assume the cited theorems in transcendence degree 2 and 3. Then `Singularity.RankOneReductionOverField k 4` holds. They give local uniformization in each transcendence degree less than 4 over each field of characteristic `p` (`Singularity.localUniformizationInDim_lt_four`), and `Singularity.T6RankReduction.hasLocalUniformization_of_ringKrullDim_eq_one_imp` reduces a valuation of a function field of transcendence degree 4 over `k` to the case of rank 1. -/
theorem rankOneReductionOverField_four (hp : p.Prime) (htwo : LocalUniformizationTrdegTwo.{u})
    (hthree : localUniformization_three.{u}) (k : Type u) [Field k] [CharP k p] :
    RankOneReductionOverField.{u} k 4 := fun hrk K _ _ hK htr V _ _ =>
  T6RankReduction.hasLocalUniformization_of_ringKrullDim_eq_one_imp
    (localUniformizationInDim_lt_four p hp htwo hthree) hK htr V (hrk K hK htr.le V)

/-- **The cells of dimension 4 over the algebraically closed fields** (box B4 of #702). Let `p` be a prime. Target T3 in the cell `(3, 1)` and the cells `(2, 2)` and `(1, 3)` over the algebraically closed fields give each cell `(r, s)` with `r + s = 4` and `1 ≤ r` over them. The cell `(4, 0)` is `Singularity.localUniformizationCellAlgClosed_abhyankar_holds`, and the cell `(3, 1)` is `Singularity.T0DefectOne.localUniformizationCellAlgClosed_defectOne_of_wild`. -/
theorem localUniformizationCellAlgClosed_four_of_kernels (hp : p.Prime)
    (hwild : LocalUniformizationWildCorankOne.{u} p 3)
    (h22 : LocalUniformizationCellAlgClosed.{u} p 2 2)
    (h13 : LocalUniformizationCellAlgClosed.{u} p 1 3) :
    ∀ r s : ℕ, r + s = 4 → 1 ≤ r → LocalUniformizationCellAlgClosed.{u} p r s := by
  have : Fact p.Prime := ⟨hp⟩
  intro r s hrs hr
  obtain rfl : s = 4 - r := by omega
  have hr4 : r ≤ 4 := by omega
  interval_cases r
  · exact h13
  · exact h22
  · exact localUniformizationCellAlgClosed_defectOne_of_wild hp hwild
  · exact localUniformizationCellAlgClosed_abhyankar_holds p 4

/-- **Local uniformization in dimension 4 over the algebraically closed fields from the kernels.** Let `p` be a prime. Assume the cited theorems in transcendence degree 2 and 3, Target T3 for `r = 3`, and the cells `(2, 2)` and `(1, 3)` over the algebraically closed fields. Then local uniformization holds in transcendence degree 4 over the algebraically closed fields of characteristic `p`. The reduction to rank 1 is `rankOneReductionOverField_four`. -/
theorem localUniformizationAlgClosedInDim_four_of_kernels (hp : p.Prime)
    (htwo : LocalUniformizationTrdegTwo.{u}) (hthree : localUniformization_three.{u})
    (hwild : LocalUniformizationWildCorankOne.{u} p 3)
    (h22 : LocalUniformizationCellAlgClosed.{u} p 2 2)
    (h13 : LocalUniformizationCellAlgClosed.{u} p 1 3) :
    LocalUniformizationAlgClosedInDim.{u} p 4 :=
  localUniformizationAlgClosedInDim_of_cells
    (fun k _ _ _ => rankOneReductionOverField_four hp htwo hthree k)
    (localUniformizationInDim_lt_four p hp htwo hthree)
    (localUniformizationCellAlgClosed_four_of_kernels hp hwild h22 h13)

/-- **Local uniformization over each field is the case of the algebraically closed fields with kernel G** (Volume 9, Proposition 14.5.4 of the handbook). Local uniformization in transcendence degree `n` over each field of characteristic `p` holds if and only if it holds over the algebraically closed fields of characteristic `p` and the change of the ground field holds in transcendence degree `n`. -/
theorem localUniformizationInDim_iff_algClosed_and_ground {n : ℕ} :
    LocalUniformizationInDim.{u} p n ↔ LocalUniformizationAlgClosedInDim.{u} p n ∧
      (LocalUniformizationAlgClosedInDim.{u} p n → LocalUniformizationInDim.{u} p n) :=
  ⟨fun h => ⟨LocalUniformizationAlgClosedInDim.of_localUniformizationInDim h, fun _ => h⟩,
    fun h => h.2 h.1⟩

/-- **Each cell over each field from the algebraically closed fields and kernel G** (box B5 of #702). Let `r + s = n`. Local uniformization in transcendence degree `n` over the algebraically closed fields of characteristic `p`, with the change of the ground field in transcendence degree `n`, gives the cell `(r, s)` over each field of characteristic `p`. -/
theorem localUniformizationCell_of_algClosedInDim_of_ground {n r s : ℕ} (hrs : r + s = n)
    (hac : LocalUniformizationAlgClosedInDim.{u} p n)
    (hG : LocalUniformizationAlgClosedInDim.{u} p n → LocalUniformizationInDim.{u} p n) :
    LocalUniformizationCell.{u} p r s := by
  subst hrs
  exact localUniformizationCell_of_localUniformizationInDim (hG hac)

/-- **The cells of dimension 4 over each field from the kernels and kernel G** (box B5 of #702). Let `p` be a prime. The hypotheses of `localUniformizationAlgClosedInDim_four_of_kernels` with kernel G (`Singularity.LocalUniformizationOfAlgClosedFour`, item C3 of Target T6) give each cell `(r, s)` with `r + s = 4` over each field of characteristic `p`. -/
theorem localUniformizationCell_four_of_kernels (hp : p.Prime)
    (htwo : LocalUniformizationTrdegTwo.{u}) (hthree : localUniformization_three.{u})
    (hwild : LocalUniformizationWildCorankOne.{u} p 3)
    (h22 : LocalUniformizationCellAlgClosed.{u} p 2 2)
    (h13 : LocalUniformizationCellAlgClosed.{u} p 1 3)
    (hG : LocalUniformizationOfAlgClosedFour.{u}) :
    ∀ r s : ℕ, r + s = 4 → LocalUniformizationCell.{u} p r s := fun _ _ hrs =>
  localUniformizationCell_of_algClosedInDim_of_ground hrs
    (localUniformizationAlgClosedInDim_four_of_kernels hp htwo hthree hwild h22 h13) (hG p hp)

/-- **The sharp kernels of Target T0** (issue #702, boxes B3 to B5). The hypotheses of `Singularity.T0Statements.T0KernelsFour`, with the parts that are proved on main taken out. The reduction to rank 1 is proved (`rankOneReductionOverField_four`), the cell `(4, 0)` is proved over the algebraically closed fields, and Targets T1 and T2 are proved. So the cells are over the algebraically closed fields and the field for the cell `(3, 1)` is Target T3 only. The change of the ground field is the one field `ground`. The structure holds if and only if `T0KernelsFour` holds (`t0KernelsFourSharp_iff`). Some fields are open, so the structure is not proved. -/
structure T0KernelsFourSharp : Prop where
  /-- Cited. The theorem of Lipman in transcendence degree 2 (Volume 5, Proposition 3.1.2 of the handbook, `Singularity.LocalUniformizationTrdegTwo`). It is not proved in Lean. -/
  twoDim : LocalUniformizationTrdegTwo.{u}
  /-- Cited. The theorem of Cossart and Piltant in transcendence degree 3 [CP08, CP09, CP19] (`Singularity.localUniformization_three`). It is not proved in Lean. -/
  threeDim : localUniformization_three.{u}
  /-- Open. Target T3 (milestone #673) for `r = 3`: the part of kernel K2 where no `3` elements of the value group are independent modulo `p` (`Singularity.LocalUniformizationWildCorankOne p 3`). The value group is not finitely generated there. The rest of the cell `(3, 1)` over the algebraically closed fields is Targets T1 and T2, proved on main. -/
  k2 : ∀ p : ℕ, p.Prime → LocalUniformizationWildCorankOne.{u} p 3
  /-- Open kernel K3. The cell `(2, 2)` over the algebraically closed fields of characteristic `p` (`Singularity.LocalUniformizationCellAlgClosed p 2 2`). -/
  cell22 : ∀ p : ℕ, p.Prime → LocalUniformizationCellAlgClosed.{u} p 2 2
  /-- Open kernel K3. The cell `(1, 3)` over the algebraically closed fields of characteristic `p` (`Singularity.LocalUniformizationCellAlgClosed p 1 3`). -/
  cell13 : ∀ p : ℕ, p.Prime → LocalUniformizationCellAlgClosed.{u} p 1 3
  /-- Open kernel G. The change of the ground field in transcendence degree 4 (`Singularity.LocalUniformizationOfAlgClosedFour`, Target T6, milestone #687, item C3). -/
  ground : LocalUniformizationOfAlgClosedFour.{u}
  /-- Open. The patching statement in dimension 4 (`Singularity.resolution_of_localUniformization_four`). -/
  patch : resolution_of_localUniformization_four.{u}

namespace T0KernelsFourSharp

/-- **The sharp kernels give local uniformization in dimension 4 over the algebraically closed fields.** -/
theorem localUniformizationAlgClosedFour (h : T0KernelsFourSharp.{u}) (p : ℕ) (hp : p.Prime) :
    LocalUniformizationAlgClosedInDim.{u} p 4 :=
  localUniformizationAlgClosedInDim_four_of_kernels hp h.twoDim h.threeDim (h.k2 p hp)
    (h.cell22 p hp) (h.cell13 p hp)

/-- **The sharp kernels give local uniformization in dimension 4**, with kernel G. -/
theorem localUniformizationFour (h : T0KernelsFourSharp.{u}) : LocalUniformizationFour.{u} :=
  fun p hp => h.ground p hp (h.localUniformizationAlgClosedFour p hp)

/-- **The sharp kernels give each cell of dimension 4 over each field** (box B5 of #702). -/
theorem cell (h : T0KernelsFourSharp.{u}) (p : ℕ) (hp : p.Prime) :
    ∀ r s : ℕ, r + s = 4 → LocalUniformizationCell.{u} p r s := fun _ _ hrs =>
  localUniformizationCell_of_algClosedInDim_of_ground hrs (h.localUniformizationAlgClosedFour p hp)
    (h.ground p hp)

/-- **The sharp kernels give `T0KernelsFour`.** They give local uniformization in dimension 4 (`localUniformizationFour`), and `Singularity.T0Statements.T0KernelsFour.of_layers` applies. -/
theorem toKernelsFour (h : T0KernelsFourSharp.{u}) : T0KernelsFour.{u} :=
  T0KernelsFour.of_layers h.twoDim h.threeDim h.localUniformizationFour h.patch

/-- **`T0KernelsFour` gives the sharp kernels.** `T0KernelsFour` gives local uniformization in dimension 4, and this gives each field of the sharp kernels. -/
theorem of_kernelsFour (h : T0KernelsFour.{u}) : T0KernelsFourSharp.{u} where
  twoDim := h.twoDim
  threeDim := h.threeDim
  k2 p hp := localUniformizationWildCorankOne_of_cellAlgClosed
    (LocalUniformizationCellAlgClosed.of_cell (h.cell31 p hp))
  cell22 p hp := LocalUniformizationCellAlgClosed.of_cell (h.cell22 p hp)
  cell13 p hp := LocalUniformizationCellAlgClosed.of_cell (h.cell13 p hp)
  ground p hp _ := h.localUniformizationFour p hp
  patch := h.patch

/-- **The table of Target T6 gives the sharp kernels.** The table `Singularity.T6CellTableFour`, with kernel G and the patching statement, gives `T0KernelsFourSharp`. Kernel K2 of the table gives Target T3 (`Singularity.T0DefectOne.localUniformizationWildCorankOne_of_notFinitelyGenerated`), and the complete case with kernel K3 gives the cells `(2, 2)` and `(1, 3)` over the algebraically closed fields. Arrow (a) is not needed (`rankOneReductionOverField_four`). -/
theorem of_cellTable (h : T6CellTableFour.{u}) (hG : LocalUniformizationOfAlgClosedFour.{u})
    (hP : resolution_of_localUniformization_four.{u}) : T0KernelsFourSharp.{u} where
  twoDim := h.two
  threeDim := h.three
  k2 p hp := localUniformizationWildCorankOne_of_notFinitelyGenerated (h.k2 p hp)
  cell22 p hp := localUniformizationCellAlgClosed_of_completeCase (h.complete p hp)
    (h.k3 p hp 2 2 rfl le_rfl)
  cell13 p hp := localUniformizationCellAlgClosed_of_completeCase (h.complete p hp)
    (h.k3 p hp 1 3 rfl (by norm_num))
  ground := hG
  patch := hP

end T0KernelsFourSharp

/-- **The sharp kernels are `T0KernelsFour`.** -/
theorem t0KernelsFourSharp_iff : T0KernelsFourSharp.{u} ↔ T0KernelsFour.{u} :=
  ⟨T0KernelsFourSharp.toKernelsFour, T0KernelsFourSharp.of_kernelsFour⟩

/-- **Target T0 from the sharp kernels** (issue #702). The sharp kernels give `T0KernelsFour` (`T0KernelsFourSharp.toKernelsFour`), and `Singularity.T0Assembly.resolutionDimFourCharP_of_kernels` applies. Some fields of the sharp kernels are open, so this theorem does not prove Target T0. -/
theorem resolutionDimFourCharP_of_sharpKernels (h : T0KernelsFourSharp.{u}) :
    ResolutionDimFourCharP.{u} :=
  T0Assembly.resolutionDimFourCharP_of_kernels h.toKernelsFour

end Singularity.T0GroundField
