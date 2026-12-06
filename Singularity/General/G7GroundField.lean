/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.General.G7GroundField.Statements
import Singularity.General.G7GroundField.Implications
import Singularity.General.G7GroundField.EtaleDescent

/-!
# Target G7 (ground field)

This is the root file of the folder `Singularity/General/G7GroundField`, the Lean work on target G7 of the target tree: the ground field step `GF_m(p)` in every transcendence degree `m`.

* `Singularity.General.G7GroundField.Statements`: the statements `GroundFieldInDim` (global form), `GroundFieldAtField` and `GroundFieldPointwiseInDim` (pointwise form), the two layers `GroundFieldAcPerfInDim` and `GroundFieldPerfAllInDim`, and the two descents `DescentInsInDim` (G7.2.2) and `DescentGalInDim` (G7.2.1).
* `Singularity.General.G7GroundField.Implications`: the easy relations between these statements, the case `m ≤ 3`, and the link between `Singularity.General.G7` and the field `ground` of the assembly.
* `Singularity.General.G7GroundField.EtaleDescent`: for a flat local map `R → S` with `m S = n` and a bijective residue map, `R / m^N ≅ S / n^N`, and the ideals with radical the maximal ideal correspond (note 32, Lemma 3.4; sub-target G7.2.1).

* Target: G7.
* Handbook: Volume 10, Chapter 7.
* Status: statements; open for each `m ≥ 4`.
* Source: the target tree, Section 8 (G7); tracking issue #1238.
-/
