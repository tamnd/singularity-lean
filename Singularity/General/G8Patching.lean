/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.General.G8Patching.PatchStep
import Singularity.General.G8Patching.CodimTwo
import Singularity.General.G8Patching.ProjectiveStep
import Singularity.General.G8Patching.HImpliesRes

/-!
# Target G8 (patching)

This is the root file of the folder `Singularity/General/G8Patching`, the Lean work on target G8 of the target tree: the patching statement `Patch(p, n)` in every dimension `n`.

* `Singularity.General.G8Patching.PatchStep`: the step form `PatchStepInDim p n` and the proof that the step forms in the dimensions `4 ≤ m ≤ n` give `Patch(p, m)` for each `m ≤ n` (note 31, Lemma 3.1).
* `Singularity.General.G8Patching.CodimTwo`: the algebraic layer of the codimension 2 lemma (note 31, Lemma 3.5, Steps 1, 2 and 4) and the first part of note 31, Corollary 3.6, in topological form (G8.2).
* `Singularity.General.G8Patching.ProjectiveStep`: the projective form `H(p, n)` of resolution, the projective step `PatchStepProjInDim p n`, the per-field statements of note 45, Section 1.3, and the projective induction of note 45, Corollary 8.3 (G8-21, nodes G8.10 and G8.11 of note 45). The induction is proved in Lean from named hypotheses: [CP19, Proposition 4.4] and [Lip78] as cited inputs, and Theorems 6.2 and 7.1 of note 45 as named propositions.
* `Singularity.General.G8Patching.HImpliesRes`: the proof of Theorem 7.1 of note 45 (`H_n(K)` gives `Res_n(K)`) from one cited standard fact, `ExtensionOfModification` (the extension of a modification over a regular open set). It also proves that an integral affine scheme of finite type over a field is quasi-projective.

* Target: G8.
* Handbook: the archived Volume 10 (handbook tag archive/vol10-2026-12-07), Chapter 8 (Patching).
* Status: the step form and its relation to `Patch(p, n)` are proved. The algebraic layer of the codimension 2 lemma is proved, and its base change (note 31, Lemma 3.5, Step 3) is open. The projective induction (note 45, Corollary 8.3) is proved from named hypotheses. Theorem 7.1 of note 45 is proved from the cited fact `ExtensionOfModification`. `Patch(p, n)` is open for each `n ≥ 4`.
* Source: the target tree, Section 9 (G8); notes 31 and 45; tracking issue #1239.
-/
