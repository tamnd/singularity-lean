/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Challenge.Base
import Challenge.KangarooExample
import Challenge.KangarooCounterexample
import Challenge.CurveRuns
import Challenge.LocalUniformizationCells
import Challenge.T6Statements
import Challenge.T7Statements

/-!
# The challenge of the comparator

This file is the challenge of `lake comparator` (spec 14, row Q4). It states again, with `sorry`, the theorems of the package that prove a statement of `Singularity/Statements/`. The module `Challenge.Base` imports the statement files, and the Mathlib files that `Singularity/Valuation/Abhyankar/Basic.lean`, `Singularity/Valuation/ZariskiRiemann.lean`, `Singularity/Valuation/KeyPolynomial/Basic.lean`, `Singularity/Threefold/Polyhedron/Basic.lean`, `Singularity/Invariant/Order.lean`, `Singularity/Invariant/Residual.lean`, `Singularity/Invariant/RigidLayer.lean`, `Singularity/Invariant/LogJacobian.lean`, `Singularity/Invariant/Newton.lean`, `Singularity/Invariant/FrobeniusNewton.lean`, `Singularity/Algebra/MvHasse.lean` and `Singularity/Alteration/Basic.lean`, `Singularity/Valuation/LatticeLemma.lean`, `Singularity/Valuation/LatticeLemmaOrdered.lean`, `Singularity/Valuation/LocalUniformizationMonomial.lean`, `Singularity/Valuation/Uniformization/MonomialGroundField.lean`, `Singularity/Valuation/EtaleRegular.lean`, `Singularity/Valuation/EtaleGenerator.lean`, `Singularity/Valuation/Extension/EtaleGeneratorExistence.lean`, `Singularity/Valuation/Uniformization/MonomialFiniteExtension.lean`, `Singularity/Valuation/DegreePTowers.lean`, `Singularity/Valuation/InertiaField.lean` and `Singularity/Valuation/AbhyankarSubfield.lean` import. A statement that uses a definition of the package states this definition again, with the same name and the same body. The file `comparator.json` names these theorems, and the comparator checks that the theorems of the same names in `Singularity` have the same types, use only the permitted axioms, and are accepted by the kernel.

The challenge has more than one module, as the library has. The comparator compares each definition that a statement uses with the definition of the same name in the library, and the auxiliary proofs that Lean makes for a definition are part of it. Lean names such a proof after the first definition of the module that needs it. So the challenge puts the definitions in modules as the library does, and the auxiliary proofs get the same names:

* `Challenge/Base.lean`: the main part.
* `Challenge/KangarooExample.lean`, `Challenge/KangarooCounterexample.lean` and `Challenge/CurveRuns.lean`: the examples of Volume 7, Sections 3.11 and 3.12 of the handbook.
* `Challenge/LocalUniformizationCells.lean`, `Challenge/T6Statements.lean` and `Challenge/T7Statements.lean`: the general targets.

The last three modules state again the assembly G2.1 (`T0OpenInDim.resolutionInDim_of_openKernelsInDim`), the theorems `General.G0_of_G4_G7_G8`, `General.G5_of_G4`, `General.discr_X_pow_char_add` and `General.G2_holds`, with the definitions that their statements use: `rationalRank`, `residueTrdeg`, `LocalUniformizationAlgClosedInDim`, `LocalUniformizationCellAlgClosed`, `LocalUniformizationRankOneInDim`, `RankOneReductionInDim`, `RegularCenterPthRootStep`, `T0Statements.PatchInDim`, `T0OpenInDim.T0OpenKernelsInDim` and the targets `General.G0`, `G2`, `G4`, `G5`, `G7` and `G8`. The comparator checks that each of these definitions has the same body in the library. `General.G0` is a definition, so it is checked this way and is not in `theorem_names`.

This file is not part of the library `Singularity`, and no module of the library imports it. Do not change a statement here without the same change in the proof.
-/
