/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.General.Targets
import Singularity.General.G2Reductions
import Singularity.General.G3Known
import Singularity.General.G4LayerI
import Singularity.General.G5DegreeP
import Singularity.General.G6Defect
import Singularity.General.G7GroundField
import Singularity.General.G8Patching
import Singularity.General.G9Descent
import Singularity.General.G10Invariants
import Singularity.General.G11Arcs

/-!
# Resolution in every dimension

This is the root file of the folder `Singularity/General`, the Lean work on the target tree G0 to G12 for resolution of singularities in characteristic `p` in every dimension. It imports the index `Singularity.General.Targets` and each folder `Singularity/General/Gk<Name>` of a top level target. The folders are `Singularity/General/G2Reductions` (G2), `Singularity/General/G3Known` (G3), `Singularity/General/G4LayerI` (G4), `Singularity/General/G5DegreeP` (G5), `Singularity/General/G6Defect` (G6), `Singularity/General/G7GroundField` (G7), `Singularity/General/G8Patching` (G8), `Singularity/General/G9Descent` (G9), `Singularity/General/G10Invariants` (G10) and `Singularity/General/G11Arcs` (G11). The module `Singularity.General.G6Defect.Statements` states the data of a degree `p` step with defect, the statements G6.1 to G6.4 and the two gaps of note 33; G6.1(c) and Gap 1 are false in general (note 38). The module `Singularity.General.G7GroundField.Statements` states the ground field hypothesis GF and its layers and halves. The module `Singularity.General.G8Patching.PatchStep` states the step form of the patching statement and proves that it gives `Patch(p, n)` (note 31, Lemma 3.1). The module `Singularity.General.G8Patching.CodimTwo` proves the algebraic layer of the codimension 2 lemma (note 31, Lemma 3.5). The module `Singularity.General.G10Invariants.Statements` states Cossart's problem `IB_n`, the monomial case, the degree `p` covers and `Singularity.General.G10`. The module `Singularity.General.G11Arcs.PthPower` proves the arcs of `z ^ p = f` (G11.3(a)) and states `Singularity.General.G11`. The module `Singularity.General.G3Known.KnownInputs` states the known inputs G3.1 to G3.13 as the structure `KnownInputs` and states `Singularity.General.G3`.

* Target: G0, G1.1.
* Handbook: Volume 10, Chapter 0.
* Status: index, and G11.3(a) proved in Lean.
* Source: the target tree, tracking issue #1227.
-/
