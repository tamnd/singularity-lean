/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.Extension.Defect
import Singularity.Valuation.Extension.EtaleLemma
import Singularity.Valuation.Extension.HenselizationCompositum
import Singularity.Valuation.Extension.HenselizationImmediate

/-!
# Extensions of valuations

This module collects the files on extensions of valuations of Volume 3, Chapter 3 of the handbook: the fundamental inequality, the decomposition and inertia fields, and the henselization. The milestone issue tamnd/singularity#6 plans this folder.

## Files

* `Singularity.Valuation.Extension.Defect`: Volume 3, Definition 3.2.1 and Volume 5, Section 1.3. The ramification index `e`, the residue degree `f` and the defect `d = n / (e f)` of a finite extension of subfields of a valued field, the inequality `e f ≤ n`, the tower laws, and `d = 1` if and only if `n = e f`.
* `Singularity.Valuation.Extension.EtaleLemma`: Volume 5, Lemma 1.3.3. The étale lemma from the henselization: if the residue extension is separable and `[H(K) : H] ≤ f` for the henselization `H`, then `K/F` has an étale generator, and local uniformization goes up from `W ∩ F` to `W ∩ K`.
* `Singularity.Valuation.Extension.HenselizationCompositum`: Volume 3, Section 3.4, Volume 3, Definition 3.2.1 and Volume 5, Lemma 1.3.3. The henselization of an algebraic extension `K/F` is the compositum `H K` with the henselization `H` of `F`, the degree formula `[K^h : F^h] = e f d`, and the étale lemma from `e = 1`, `d = 1` and a separable residue extension.
* `Singularity.Valuation.Extension.HenselizationImmediate`: Volume 3, Chapter 3 and Volume 5, Lemma 1.3.3. The henselization is immediate, it meets each Galois extension in the decomposition field, and an algebraic extension of a henselian field has exactly one valuation ring over the base.

The older files on this topic are still in `Singularity/Valuation`. A refactor PR moves them.
-/
