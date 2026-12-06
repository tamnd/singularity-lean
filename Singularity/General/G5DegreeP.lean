/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.General.G5DegreeP.ValuativeFoliation

/-!
# G5. The degree p step

This is the root file of the folder `Singularity/General/G5DegreeP`, the Lean work on target G5 (the degree `p` step: the ascent along one purely inseparable step of degree `p`, for each `p` and `m`). It imports each module of the folder. The statement `Singularity.General.G5` is not yet in `Singularity/General/Targets.lean` (issue G5-1).

* Target: G5.
* Handbook: Volume 10, Chapter 5.
* Status: G5 is open for each `m ≥ 4`. G5.1 and G5.2 are stated. G5.2 is a conjecture [Q].
* Source: notes 02 and 20 of the target tree, tracking issue #1236.

## Files

* `ValuativeFoliation.lean`: `p`-closed derivations and foliations, the saturation, the smooth and the multiplicative final forms, the statements `InsDescInDim` (G5.1) and `ValFolInDim` (G5.2), and the arrow `insDesc_of_valFol` (G5.2 gives G5.1) from three named hypotheses.
-/
