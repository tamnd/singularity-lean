/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.General.G8Patching.PatchStep
import Singularity.General.G8Patching.CodimTwo

/-!
# Target G8 (patching)

This is the root file of the folder `Singularity/General/G8Patching`, the Lean work on target G8 of the target tree: the patching statement `Patch(p, n)` in every dimension `n`.

* `Singularity.General.G8Patching.PatchStep`: the step form `PatchStepInDim p n` and the proof that the step forms in the dimensions `4 ≤ m ≤ n` give `Patch(p, m)` for each `m ≤ n` (note 31, Lemma 3.1).
* `Singularity.General.G8Patching.CodimTwo`: the algebraic layer of the codimension 2 lemma (note 31, Lemma 3.5, Steps 1, 2 and 4) and the first part of note 31, Corollary 3.6, in topological form (G8.2).

* Target: G8.
* Handbook: Volume 10, Chapter 8.
* Status: the step form and its relation to `Patch(p, n)` are proved. The algebraic layer of the codimension 2 lemma is proved, and its base change (note 31, Lemma 3.5, Step 3) is open. `Patch(p, n)` is open for each `n ≥ 4`.
* Source: the target tree, Section 9 (G8); note 31; tracking issue #1239.
-/
