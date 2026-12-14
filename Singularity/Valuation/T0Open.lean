/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T0GroundField
import Singularity.Valuation.T3KernelTwo

/-!
# The open kernels of Target T0

This file is a step of the Lean work on Target T0 (milestone S17, issue #702). Target T0 is resolution of singularities in characteristic `p` and dimension 4 (`Singularity.ResolutionDimFourCharP`). T0 with no hypothesis is the open problem `Res(p, 4)`. This file does not prove it.

The structure `Singularity.T0GroundField.T0KernelsFourSharp` has the field `k2`, Target T3 for `r = 3` (`Singularity.LocalUniformizationWildCorankOne p 3`). Target T3 is proved on main for each `p` and each `r` (`Singularity.T3Main.localUniformizationWildCorankOne_holds`). So the field `k2` is not a hypothesis. `Singularity.T3KernelTwo.t0KernelsFourSharp_of_kernels` gives the sharp kernels from the other fields. This file puts the other fields in one structure.

## The open kernels

The structure `T0OpenKernelsFour` has the fields of `T0KernelsFourSharp` without `k2`.

* `twoDim` and `threeDim` are the cited theorems of Lipman and of Cossart and Piltant.
* `cell22` and `cell13` are the cells `(2, 2)` and `(1, 3)` over the algebraically closed fields. They are open (kernel K3 with the complete case).
* `ground` is kernel G, the change of the ground field in transcendence degree 4. It is open.
* `patch` is kernel P, the patching statement in dimension 4. It is open.

The structure `T0OpenKernelsFourK3` splits each of the cells `(2, 2)` and `(1, 3)` into the complete case of Knaf and Kuhlmann (`Singularity.LocalUniformizationCompleteCase`, [KK09, Theorem 1.5], cited) and kernel K3 (`Singularity.LocalUniformizationNotCompleteCell`, open).

## Main results

* `T0OpenKernelsFour.toSharp`, `T0OpenKernelsFour.of_sharp`, `t0OpenKernelsFour_iff`: the open kernels are equivalent to `T0KernelsFourSharp`.
* `t0OpenKernelsFour_iff_kernelsFour`: the open kernels are equivalent to `T0KernelsFour`.
* `resolutionDimFourCharP_of_openKernels`: the open kernels give Target T0.
* `T0OpenKernelsFourK3.toOpenKernels`, `t0OpenKernelsFourK3_iff`: the split form gives the open kernels, and it is equivalent to the open kernels with the complete case.
* `resolutionDimFourCharP_of_openKernelsK3`: the split form gives Target T0.

## What is not proved

This file does not prove `T0OpenKernelsFour` or `T0OpenKernelsFourK3`. The fields `twoDim`, `threeDim` and `complete` are cited theorems, and they are not proved in Lean. The fields `cell22`, `cell13`, `k3_22`, `k3_13`, `ground` and `patch` are open.

## References

* Volume 9, Section 2.7 and Section 14.5 of the handbook.
* [KK09] H. Knaf and F.-V. Kuhlmann, *Every place admits local uniformization in a finite extension of the function field*, Adv. Math. 221 (2009), Theorem 1.5.
-/

universe u

namespace Singularity.T0Open

open T0Statements T0GroundField

/-- **The open kernels of Target T0** (issue #702). The fields of `Singularity.T0GroundField.T0KernelsFourSharp` without the field `k2`. Target T3 is proved on main (`Singularity.T3Main.localUniformizationWildCorankOne_holds`), so it is not a field. The structure holds if and only if `T0KernelsFourSharp` holds (`t0OpenKernelsFour_iff`). Some fields are open, so the structure is not proved. -/
structure T0OpenKernelsFour : Prop where
  /-- Cited. The theorem of Lipman in transcendence degree 2 (Volume 5, Proposition 3.1.2 of the handbook, `Singularity.LocalUniformizationTrdegTwo`). It is not proved in Lean. -/
  twoDim : LocalUniformizationTrdegTwo.{u}
  /-- Cited. The theorem of Cossart and Piltant in transcendence degree 3 [CP08, CP09, CP19] (`Singularity.localUniformization_three`). It is not proved in Lean. -/
  threeDim : localUniformization_three.{u}
  /-- Open kernel K3 with the complete case. The cell `(2, 2)` over the algebraically closed fields of characteristic `p` (`Singularity.LocalUniformizationCellAlgClosed p 2 2`). -/
  cell22 : ∀ p : ℕ, p.Prime → LocalUniformizationCellAlgClosed.{u} p 2 2
  /-- Open kernel K3 with the complete case. The cell `(1, 3)` over the algebraically closed fields of characteristic `p` (`Singularity.LocalUniformizationCellAlgClosed p 1 3`). -/
  cell13 : ∀ p : ℕ, p.Prime → LocalUniformizationCellAlgClosed.{u} p 1 3
  /-- Open kernel G. The change of the ground field in transcendence degree 4 (`Singularity.LocalUniformizationOfAlgClosedFour`, Target T6, milestone #687, item C3). -/
  ground : LocalUniformizationOfAlgClosedFour.{u}
  /-- Open kernel P. The patching statement in dimension 4 (`Singularity.resolution_of_localUniformization_four`, Target T8, milestone #686). -/
  patch : resolution_of_localUniformization_four.{u}

namespace T0OpenKernelsFour

/-- **The open kernels give the sharp kernels.** The field `k2` of `T0KernelsFourSharp` is Target T3 for `r = 3`, and `Singularity.T3Main.localUniformizationWildCorankOne_holds` proves it. This is `Singularity.T3KernelTwo.t0KernelsFourSharp_of_kernels`. -/
theorem toSharp (h : T0OpenKernelsFour.{u}) : T0KernelsFourSharp.{u} :=
  T3KernelTwo.t0KernelsFourSharp_of_kernels h.twoDim h.threeDim h.cell22 h.cell13 h.ground h.patch

/-- **The sharp kernels give the open kernels.** The open kernels are the sharp kernels without one field. -/
theorem of_sharp (h : T0KernelsFourSharp.{u}) : T0OpenKernelsFour.{u} where
  twoDim := h.twoDim
  threeDim := h.threeDim
  cell22 := h.cell22
  cell13 := h.cell13
  ground := h.ground
  patch := h.patch

end T0OpenKernelsFour

/-- **The open kernels are the sharp kernels.** `T0OpenKernelsFour` holds if and only if `Singularity.T0GroundField.T0KernelsFourSharp` holds. -/
theorem t0OpenKernelsFour_iff : T0OpenKernelsFour.{u} ↔ T0KernelsFourSharp.{u} :=
  ⟨T0OpenKernelsFour.toSharp, T0OpenKernelsFour.of_sharp⟩

/-- **The open kernels are `T0KernelsFour`.** This is `t0OpenKernelsFour_iff` with `Singularity.T0GroundField.t0KernelsFourSharp_iff`. -/
theorem t0OpenKernelsFour_iff_kernelsFour : T0OpenKernelsFour.{u} ↔ T0KernelsFour.{u} :=
  t0OpenKernelsFour_iff.trans t0KernelsFourSharp_iff

/-- **Target T0 from the open kernels** (issue #702). The open kernels give the sharp kernels (`T0OpenKernelsFour.toSharp`), and `Singularity.T0GroundField.resolutionDimFourCharP_of_sharpKernels` applies. Some fields of the open kernels are open, so this theorem does not prove Target T0. -/
theorem resolutionDimFourCharP_of_openKernels (h : T0OpenKernelsFour.{u}) :
    ResolutionDimFourCharP.{u} :=
  resolutionDimFourCharP_of_sharpKernels h.toSharp

/-- **The open kernels of Target T0 with kernel K3 split off** (issue #702). The fields of `T0OpenKernelsFour`, with each of the cells `(2, 2)` and `(1, 3)` split into the complete case of Knaf and Kuhlmann (cited) and kernel K3 (open). The complete case with kernel K3 gives each cell (`Singularity.localUniformizationCellAlgClosed_of_completeCase`). Some fields are open, so the structure is not proved. -/
structure T0OpenKernelsFourK3 : Prop where
  /-- Cited. The theorem of Lipman in transcendence degree 2 (Volume 5, Proposition 3.1.2 of the handbook, `Singularity.LocalUniformizationTrdegTwo`). It is not proved in Lean. -/
  twoDim : LocalUniformizationTrdegTwo.{u}
  /-- Cited. The theorem of Cossart and Piltant in transcendence degree 3 [CP08, CP09, CP19] (`Singularity.localUniformization_three`). It is not proved in Lean. -/
  threeDim : localUniformization_three.{u}
  /-- Cited. The complete case of Knaf and Kuhlmann over the algebraically closed fields of characteristic `p` ([KK09, Theorem 1.5], Volume 9, Theorem 2.7.7 of the handbook, `Singularity.LocalUniformizationCompleteCase`). It is not proved in Lean. -/
  complete : ∀ p : ℕ, p.Prime → LocalUniformizationCompleteCase.{u} p
  /-- Open kernel K3 in the cell `(2, 2)`. The valuations of the cell `(2, 2)` over the algebraically closed fields of characteristic `p` that are not in the complete case (`Singularity.LocalUniformizationNotCompleteCell p 2 2`). -/
  k3_22 : ∀ p : ℕ, p.Prime → LocalUniformizationNotCompleteCell.{u} p 2 2
  /-- Open kernel K3 in the cell `(1, 3)`. The valuations of the cell `(1, 3)` over the algebraically closed fields of characteristic `p` that are not in the complete case (`Singularity.LocalUniformizationNotCompleteCell p 1 3`). -/
  k3_13 : ∀ p : ℕ, p.Prime → LocalUniformizationNotCompleteCell.{u} p 1 3
  /-- Open kernel G. The change of the ground field in transcendence degree 4 (`Singularity.LocalUniformizationOfAlgClosedFour`, Target T6, milestone #687, item C3). -/
  ground : LocalUniformizationOfAlgClosedFour.{u}
  /-- Open kernel P. The patching statement in dimension 4 (`Singularity.resolution_of_localUniformization_four`, Target T8, milestone #686). -/
  patch : resolution_of_localUniformization_four.{u}

namespace T0OpenKernelsFourK3

/-- **The split form gives the open kernels.** The complete case and kernel K3 give the cells `(2, 2)` and `(1, 3)` over the algebraically closed fields (`Singularity.localUniformizationCellAlgClosed_of_completeCase`). -/
theorem toOpenKernels (h : T0OpenKernelsFourK3.{u}) : T0OpenKernelsFour.{u} where
  twoDim := h.twoDim
  threeDim := h.threeDim
  cell22 p hp := localUniformizationCellAlgClosed_of_completeCase (h.complete p hp) (h.k3_22 p hp)
  cell13 p hp := localUniformizationCellAlgClosed_of_completeCase (h.complete p hp) (h.k3_13 p hp)
  ground := h.ground
  patch := h.patch

/-- **The open kernels with the complete case give the split form.** Kernel K3 is a restriction of the cell (`Singularity.LocalUniformizationNotCompleteCell.of_cellAlgClosed`). -/
theorem of_openKernels (h : T0OpenKernelsFour.{u})
    (hc : ∀ p : ℕ, p.Prime → LocalUniformizationCompleteCase.{u} p) : T0OpenKernelsFourK3.{u} where
  twoDim := h.twoDim
  threeDim := h.threeDim
  complete := hc
  k3_22 p hp := LocalUniformizationNotCompleteCell.of_cellAlgClosed (h.cell22 p hp)
  k3_13 p hp := LocalUniformizationNotCompleteCell.of_cellAlgClosed (h.cell13 p hp)
  ground := h.ground
  patch := h.patch

/-- **The split form gives the sharp kernels.** -/
theorem toSharp (h : T0OpenKernelsFourK3.{u}) : T0KernelsFourSharp.{u} :=
  h.toOpenKernels.toSharp

end T0OpenKernelsFourK3

/-- **The split form is the open kernels with the complete case.** `T0OpenKernelsFourK3` holds if and only if `T0OpenKernelsFour` and the complete case of Knaf and Kuhlmann for each prime `p` hold. -/
theorem t0OpenKernelsFourK3_iff : T0OpenKernelsFourK3.{u} ↔
    T0OpenKernelsFour.{u} ∧ ∀ p : ℕ, p.Prime → LocalUniformizationCompleteCase.{u} p :=
  ⟨fun h => ⟨h.toOpenKernels, h.complete⟩, fun h => T0OpenKernelsFourK3.of_openKernels h.1 h.2⟩

/-- **Target T0 from the split form** (issue #702). The split form gives the open kernels (`T0OpenKernelsFourK3.toOpenKernels`), and `resolutionDimFourCharP_of_openKernels` applies. The fields `k3_22`, `k3_13`, `ground` and `patch` are open, so this theorem does not prove Target T0. -/
theorem resolutionDimFourCharP_of_openKernelsK3 (h : T0OpenKernelsFourK3.{u}) :
    ResolutionDimFourCharP.{u} :=
  resolutionDimFourCharP_of_openKernels h.toOpenKernels

end Singularity.T0Open
