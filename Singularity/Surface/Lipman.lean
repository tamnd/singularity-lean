/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Surface.Lipman.Cores
import Singularity.Surface.Lipman.Rational
import Singularity.Surface.Lipman.Resolution
import Singularity.Surface.Lipman.NormalRationalCores
import Singularity.Surface.Lipman.BlowupRationalCore
import Singularity.Surface.Lipman.IsolatedSingular
import Singularity.Surface.Lipman.NormalSurface
import Singularity.Surface.Lipman.NormalSurfaceExcellent

/-!
# The theorem of Lipman and rational singularities

This module collects the files on the theorem of Lipman on surfaces and on rational singularities, Volume 4, Chapter 2 of the handbook (Sections 2.1, 2.2 and 2.3), with steps of Chapters 1 and 3 (Sections 1.1, 1.2 and 3.1). The files prove the algebraic, numerical and affine steps of the results. The scheme theory and the cohomology around these steps are not in Lean.

## Files

* `Singularity.Surface.Lipman.Cores`: the numerical cores of the intersection numbers and of the embedded resolution of curves (Definitions 1.1.8, 2.1.1 and 2.3.8, Corollaries 1.1.9 and 3.1.9, Remarks 1.1.10 and 2.3.3, and Theorem 3.1.8, part 1).
* `Singularity.Surface.Lipman.Rational`: the algebra and length steps of the results on rational singularities (Lemma 2.1.2, part 1, Proposition 2.1.7, Proposition 2.1.9, part 2, and Corollary 2.1.10, part 2).
* `Singularity.Surface.Lipman.Resolution`: the algebra and length steps of the theorem of Lipman (Propositions 2.2.2 and 2.2.6).
* `Singularity.Surface.Lipman.NormalRationalCores`: the affine steps of one round of the process of Lipman (Corollary 1.2.5 and Remark 2.2.3), and the definition of rational singularities with sheaf cohomology (Definition 2.1.3).
* `Singularity.Surface.Lipman.BlowupRationalCore`: the ring theoretic cores of blowups, normalization and rational singularities (Definitions 1.1.1, 1.1.4 and 1.2.1, Example 2.2.4, Lemma 2.3.9, part 2, and the ring steps of Lemmas 2.1.5, 2.1.8 and 2.2.5).
* `Singularity.Surface.Lipman.IsolatedSingular`: the singular points of a normal surface form a finite set of closed points, for an affine scheme (Lemma 1.2.3 and Theorem 1.2.4).
* `Singularity.Surface.Lipman.NormalSurface`: the same results for Noetherian schemes, and the finiteness of the normalization of an integral scheme that is locally of finite type over a field (Theorem 1.2.2, part 1, Lemma 1.2.3 and Theorem 1.2.4).
* `Singularity.Surface.Lipman.NormalSurfaceExcellent`: the openness of the regular locus of an excellent scheme, and Theorem 1.2.4 for each normal excellent surface with no hypothesis (the last sentence of Theorem 1.2.4).
-/
