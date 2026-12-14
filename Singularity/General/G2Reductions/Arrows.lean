/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.General.Targets
import Singularity.General.G2Reductions.QuasiOrdinary
import Singularity.General.G5DegreeP.Model
import Singularity.Valuation.T6RankReduction

/-!
# The arrows of G2 that have a Lean form

This file proves the statement `Singularity.General.G2` of `Singularity/General/Targets.lean`: the conjunction of the arrows G2.1, G2.2, two arrows of G2.3, and G2.6. Each arrow is proved in another file. This file collects them.

* Target: G2.
* Handbook: the archived Volume 10 (handbook tag archive/vol10-2026-12-07), Chapter 2 (Reductions).
* Status: proved. The axioms are `propext`, `Classical.choice` and `Quot.sound`.
* Source: note 20 of the target tree, G2; tracking issue #1233.

## Main results

* `G2_holds`: the statement `Singularity.General.G2`. Its parts are `Singularity.T0OpenInDim.resolutionInDim_of_openKernelsInDim` (G2.1), `Singularity.T6RankReduction.rankOneReductionInDim_holds` (G2.2), `Singularity.General.localUniformizationCellAlgClosed_of_regularCenterPthRootStep` and `Singularity.General.regularCenterPthRootStep_of_algClosedInDim` (G2.3), and `Singularity.General.discr_X_pow_char_add` (G2.6).
-/

universe u

namespace Singularity.General

/-- **G2 holds.** Each part is an arrow that another file proves. -/
theorem G2_holds : G2.{u} :=
  ⟨fun _ _ hp h => T0OpenInDim.resolutionInDim_of_openKernelsInDim hp h,
    fun p n => T6RankReduction.rankOneReductionInDim_holds p n,
    fun _ _ _ hp htem h5 => localUniformizationCellAlgClosed_of_regularCenterPthRootStep hp htem h5,
    fun _ _ hp h => regularCenterPthRootStep_of_algClosedInDim hp h,
    fun p hp R _ _ a b => by
      have := Fact.mk hp
      exact discr_X_pow_char_add p a b⟩

end Singularity.General
