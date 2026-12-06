/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.General.G9Descent.Statements

/-!
# G9. Descent and alterations

This is the root file of the folder `Singularity/General/G9Descent`, the Lean work on target G9 (resolution through regular alterations and descent along the steps of order `p`). It imports each module of the folder. The statement `Singularity.General.G9` is in `Singularity/General/Targets.lean`. It is the order `p` reduction core G9.5(a)' for `ℤ/p` in valuative local form.

* Target: G9.
* Handbook: Volume 10, Chapter 9.
* Status: open. G9.5(a)' is a conjecture [Q].
* Source: notes 20 and 41 of the target tree, tracking issue #1240.

## Files

* `Statements.lean`: the ideal of the fixed point scheme, the states (E1) and (T), and the statement `ZModPReductionInDim` (G9.5(a)'). The file is in `manifests/statements.sha256`.
-/
