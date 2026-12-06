/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.General.G10Invariants.Statements
import Singularity.General.G10Invariants.Moh

/-!
# Target G10 (invariants)

This is the root file of the folder `Singularity/General/G10Invariants`, the Lean work on target G10 of the target tree: resolution by an invariant, Cossart's problem `IB_n`, the monomial case and the degree `p` covers in every dimension.

* `Singularity.General.G10Invariants.Statements`: the statements `CossartIBInDim` (G10.1), `ContainmentInDim` (G10.3), `MonomialCaseInDim` (G10.5), `DegreePCoverResolutionInDim` and `PIResolutionInDim` (G10.9), `InvariantResolutionInDim`, and the top statement `Singularity.General.G10`.
* `Singularity.General.G10Invariants.Moh`: Moh's bound `d' ≤ d + p ^ (e - 1)` in every dimension (G10.8), `MohBoundInDim p n`, and its proof `mohBoundInDim_holds`.

* Target: G10.
* Handbook: Volume 10, Chapter 10.
* Status: statements, open for each `n ≥ 4`; Moh's bound (G10.8) proved.
* Source: the target tree, Section 11 (G10); tracking issue #1241.
-/
