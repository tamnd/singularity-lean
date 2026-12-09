/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Alteration.Statement
import Singularity.Valuation.T0CoreProblem
import Singularity.Valuation.T0Induction

/-!
# The assembly of Target T0

This file is Level 4 of the Lean work on Target T0 (milestone S17, issue #702), boxes A1, A3 and A4. Target T0 is resolution of singularities in characteristic `p` and dimension 4: `Singularity.ResolutionDimFourCharP` in `Singularity/Statements/Main.lean`.

T0 with no hypothesis is the open problem `Res(p, 4)`, and this file does not prove it. The file proves T0 from one structure of named statements, `Singularity.T0Statements.T0KernelsFour`, with no other hypothesis. Each field of the structure is a theorem of the literature (cited), a target of this project with a milestone, or an open kernel. The fields `cell31`, `cell22`, `cell13` and `patch` are open in characteristic `p`. Box A2 of #702, T0 with no hypothesis, stays open until each kernel is proved.

## Main results

* `resolutionInDim_of_kernels`: `ResolutionInDim p n` from `T0KernelsInDim p n`, for each `p` and `n` (box A3).
* `resolutionDimFourCharP_of_kernels`: `ResolutionDimFourCharP` from `T0KernelsFour` (box A1).
* `regularAlterationInDim_of_kernels`, `regularAlterationInDimFour_of_kernels`: regular alterations of integral varieties in dimension `n` and in dimension 4 from the kernels (box A4).
* `purelyInseparableHypersurfaceResolution_of_kernels`, `purelyInseparableHypersurfaceResolution_four_of_kernels`: the core problem P1 in dimension `n` for `p ≠ 0` and in dimension 4 for a prime `p`, from the kernels (box A4).

## The proof

Let `p` be a prime. Layer I is local uniformization in each transcendence degree `m ≤ 4`. The transcendence degrees 0 and 1 are proved, 2 and 3 are the cited fields `twoDim` and `threeDim`, and 4 is `Singularity.localUniformizationFour_of_cells` with the reduction to rank 1 and the four cells. Layer II, the field `patch`, takes Layer I and gives `ResolutionInDim p 4`. In dimension `n` the proof is the same, with the induction `Singularity.T0Induction.localUniformizationInDim_le_of_kernels` for Layer I and the field `patch` of `T0KernelsInDim p n` for Layer II.

## What is not proved

This file proves only the assembly. It does not prove a field of `T0KernelsFour` or of `T0KernelsInDim`. The kernels of T0 are K2 (the cell `(3, 1)` with a value group that is not finitely generated), K3 (the cells `(2, 2)` and `(1, 3)` outside the complete case), G (the ground field) and P (the patching in dimension 4). K2 is proved in Lean over the algebraically closed fields (`Singularity.T3KernelTwo.localUniformizationDefectOneNotFinitelyGenerated_holds`). This is a result of this project, and no reader outside the project has checked it. K3, G and P are open. For `n ≥ 5` the cells with `s ≥ 2` and the patching in dimension `n` are also open.
-/

universe u

namespace Singularity.T0Assembly

open T0Statements T0Induction

/-- **Resolution in dimension `n` from the kernels in dimension `n`** (box A3 of #702). For each `p` and `n`, the named statements `T0KernelsInDim p n` give `ResolutionInDim p n`. Layer I is `Singularity.T0Induction.localUniformizationInDim_le_of_kernels`, and Layer II is the field `patch`. -/
theorem resolutionInDim_of_kernels {p n : ℕ} (h : T0KernelsInDim.{u} p n) :
    ResolutionInDim.{u} p n :=
  h.patch (localUniformizationInDim_le_of_kernels h)

/-- **Target T0 from the kernels** (box A1 of #702). The named statements `T0KernelsFour` give `ResolutionDimFourCharP`: for each prime `p`, each variety of dimension at most 4 over a field of characteristic `p` has a resolution. There is no other hypothesis. The fields `cell31`, `cell22`, `cell13` and `patch` are open, so this theorem does not prove T0. -/
theorem resolutionDimFourCharP_of_kernels (h : T0KernelsFour.{u}) : ResolutionDimFourCharP.{u} :=
  fun p hp => resolutionInDim_of_kernels (h.toInDim p hp)

/-- **Regular alterations in dimension `n` from the kernels in dimension `n`** (box A4 of #702). Each integral variety of dimension at most `n` over a field of characteristic `p` has a regular alteration. This is `Singularity.regularAlterationInDim_of_resolutionInDim` with `resolutionInDim_of_kernels`. -/
theorem regularAlterationInDim_of_kernels {p n : ℕ} (h : T0KernelsInDim.{u} p n) :
    RegularAlterationInDim.{u} p n :=
  regularAlterationInDim_of_resolutionInDim (resolutionInDim_of_kernels h)

/-- **Regular alterations in dimension 4 from the kernels of Target T0** (box A4 of #702). For each prime `p`, each integral variety of dimension at most 4 over a field of characteristic `p` has a regular alteration. -/
theorem regularAlterationInDimFour_of_kernels (h : T0KernelsFour.{u}) (p : ℕ) (hp : p.Prime) :
    RegularAlterationInDim.{u} p 4 :=
  regularAlterationInDim_of_resolutionInDim (resolutionDimFourCharP_of_kernels h p hp)

/-- **The core problem P1 in dimension `n` from the kernels in dimension `n`** (box A4 of #702). For `p ≠ 0`, each reduced hypersurface `z ^ p + g(x_1, ..., x_n) = 0` over a field of characteristic `p` has a resolution. This is `Singularity.purelyInseparableHypersurfaceResolution_of_resolutionInDim` with `resolutionInDim_of_kernels`. -/
theorem purelyInseparableHypersurfaceResolution_of_kernels {p n : ℕ} (hp : p ≠ 0)
    (h : T0KernelsInDim.{u} p n) : PurelyInseparableHypersurfaceResolution.{u} p n :=
  purelyInseparableHypersurfaceResolution_of_resolutionInDim hp (resolutionInDim_of_kernels h)

/-- **The core problem P1 in dimension 4 from the kernels of Target T0** (box A4 of #702). For a prime `p`, each reduced hypersurface `z ^ p + g(x_1, ..., x_4) = 0` over a field of characteristic `p` has a resolution. This is `Singularity.purelyInseparableHypersurfaceResolution_four` with `resolutionDimFourCharP_of_kernels`. -/
theorem purelyInseparableHypersurfaceResolution_four_of_kernels (h : T0KernelsFour.{u}) (p : ℕ)
    (hp : p.Prime) : PurelyInseparableHypersurfaceResolution.{u} p 4 :=
  purelyInseparableHypersurfaceResolution_four (resolutionDimFourCharP_of_kernels h) p hp

end Singularity.T0Assembly
