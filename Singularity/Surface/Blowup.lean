/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Surface.Blowup.Proj
import Singularity.Surface.Blowup.Exceptional

/-!
# The blowup of an ideal

This module collects the files on the blowup of an ideal of Volume 4, Section 1.1 of the handbook: the Rees algebra, its charts, and the blowup as `Proj` of the Rees algebra.

## Files

* `Singularity.Surface.Blowup.Proj`: Volume 4, Definition 1.1.1 and Lemma 1.1.3, parts 1 and 2, as statements on schemes for an affine base. The blowup of `Spec A` along `I` is `Proj` of the Rees algebra, the open set `D₊(x t)` is `Spec A[I/x]`, and if `I = (x_i)` these charts cover the blowup.
* `Singularity.Surface.Blowup.Exceptional`: Volume 4, Lemma 1.1.3, part 3 and Theorem 1.1.2, part 1, as statements on schemes for an affine base. The inverse image of `I` on the blowup is an ideal sheaf, and on the chart `Spec A[I/x]` it is the ideal sheaf of `(x)`, where `x` is a nonzerodivisor.

The algebraic files on the Rees algebra and its charts are still in `Singularity/Algebra` (`Singularity.Algebra.ReesAwayChart`, `Singularity.Algebra.ReesAwayOverlap`). Parts 2 and 3 of Theorem 1.1.2 are not in this module yet.
-/
