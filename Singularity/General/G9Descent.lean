/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.General.G9Descent.Statements
import Singularity.General.G9Descent.Group
import Singularity.General.G9Descent.NoCanonical
import Singularity.General.G9Descent.Fan

/-!
# G9. Descent and alterations

This is the root file of the folder `Singularity/General/G9Descent`, the Lean work on target G9 (resolution through regular alterations and descent along the steps of order `p`). It imports each module of the folder. The statement `Singularity.General.G9` is in `Singularity/General/Targets.lean`. It is the order `p` reduction core G9.5(a)' for `ℤ/p` in valuative local form.

* Target: G9.
* Handbook: the archived Volume 10 (handbook tag archive/vol10-2026-12-07), Chapter 9 (Descent and alterations).
* Status: open. G9.5(a)' is a conjecture [Q].
* Source: notes 20 and 41 of the target tree, tracking issue #1240.

## Files

* `Statements.lean`: the ideal of the fixed point scheme, the states (E1) and (T), and the statement `ZModPReductionInDim` (G9.5(a)'). The file is in `manifests/statements.sha256`.
* `Group.lean`: the Sylow normal form, the condition (NpS) on the `p`-elements, and the complement of a normal `p`-Sylow subgroup (note 41, Lemmas 1.1, 1.3 and 1.4; handbook Lemmas 9.1.2, 9.1.4 and 9.1.5). Issue #1351.
* `NoCanonical.lean`: a subgroup of `(ℤ/p)^2` that is stable under multiplication by a generator of `𝔽_{p^2}^*` is `0` or everything, so no rule compatible with isomorphisms picks a subgroup of order `p` (note 41, Proposition 1.12; handbook Proposition 9.1.17). Issue #1352.
* `Fan.lean`: Theorem 2.6 of note 41 (handbook Theorem 9.2.9) as a statement on fans. For `p ≥ 5` and `ρ ≠ 1`, each smooth subdivision of the quadrant has a cone without a special ray. Issue #1353.
-/
