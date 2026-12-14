/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.General.G4LayerI.Kernels
import Singularity.General.G4LayerI.Parts
import Singularity.General.G4LayerI.PartCount

/-!
# G4. Layer I

This is the root file of the folder `Singularity/General/G4LayerI`, the Lean work on target G4 (Layer I: local uniformization over the algebraically closed fields in every dimension, with the cells and their parts). The statement `Singularity.General.G4` is in `Singularity/General/Targets.lean`.

* Target: G4.
* Handbook: the archived Volume 10 (handbook tag archive/vol10-2026-12-07), Chapter 4 (Layer I).
* Status: G4 is open for each `m ≥ 4`.
* Source: the target tree, tracking issue #1235.

## Files

* `Kernels.lean`: the kernels K2 and K3 in every dimension, the complete part of the cells as a separate hypothesis, and their relation to G4 and to the assembly.
* `Parts.lean`: the cells `(r, s)` with `2 ≤ s` and their parts (the complete part, `Z(r, s)` and `N(r, s)`), the trichotomy, and K3 as local uniformization on the open parts.
* `PartCount.lean`: the count of the cells and of the open parts, `2m - 5` open parts in dimension `m` and `(n - 3)(n - 1)` in the dimensions `4 ≤ m ≤ n`.
-/
