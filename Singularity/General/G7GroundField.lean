/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.General.G7GroundField.Statements
import Singularity.General.G7GroundField.Implications
import Singularity.General.G7GroundField.EtaleDescent
import Singularity.General.G7GroundField.SolvableReduction
import Singularity.General.G7GroundField.SeparableResidue
import Singularity.General.G7GroundField.SeparableBaseChange
import Singularity.General.G7GroundField.InseparableModel

/-!
# Target G7 (ground field)

This is the root file of the folder `Singularity/General/G7GroundField`, the Lean work on target G7 of the target tree: the ground field step `GF_m(p)` in every transcendence degree `m`.

* `Singularity.General.G7GroundField.Statements`: the statements `GroundFieldInDim` (global form), `GroundFieldAtField` and `GroundFieldPointwiseInDim` (pointwise form), the two layers `GroundFieldAcPerfInDim` and `GroundFieldPerfAllInDim`, and the two descents `DescentInsInDim` (G7.2.2) and `DescentGalInDim` (G7.2.1).
* `Singularity.General.G7GroundField.Implications`: the easy relations between these statements, the case `m ≤ 3`, and the link between `Singularity.General.G7` and the field `ground` of the assembly.
* `Singularity.General.G7GroundField.EtaleDescent`: for a flat local map `R → S` with `m S = n` and a bijective residue map, `R / m^N ≅ S / n^N`, and the ideals with radical the maximal ideal correspond (note 32, Lemma 3.4; sub-target G7.2.1).
* `Singularity.General.G7GroundField.SolvableReduction`: the descent along a finite Galois extension with a solvable group, or over a finite field, reduces to steps of prime degree (note 32, Proposition 3.8; sub-target G7.2.1).
* `Singularity.General.G7GroundField.SeparableResidue`: for a separable residue field, `k ∩ κ^p = k^p`, so each step `k ⊆ k(a^{1/p})` is inert and `a ∉ K^p`; a rational place has `k` algebraically closed in `K` (note 32, Lemma 4.5 and Lemma 5.4(b); sub-target G7.2.2).
* `Singularity.General.G7GroundField.SeparableBaseChange`: the local step of note 32, Lemma 5.1 (separable base change of a uniformizing model), from the named hypothesis `RegularAscent` ([Mat, Theorem 23.7 (ii)]; sub-target G7.4).
* `Singularity.General.G7GroundField.InseparableModel`: the theorem of Kimura and Niitsuma as the named hypothesis `KimuraNiitsuma`, and the directions (1 ⇒ 2), (2 ⇒ 1) and (4 ⇒ 1) of note 32, Theorem 4.3 (sub-target G7.2.2).

* Target: G7.
* Handbook: the archived Volume 10 (handbook tag archive/vol10-2026-12-07), Chapter 7 (The ground field).
* Status: statements; open for each `m ≥ 4`.
* Source: the target tree, Section 8 (G7); tracking issue #1238.
-/
