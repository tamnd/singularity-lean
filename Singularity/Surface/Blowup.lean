/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Surface.Blowup.Proj
import Singularity.Surface.Blowup.Exceptional
import Singularity.Surface.Blowup.Regular
import Singularity.Surface.Blowup.ExceptionalPoints

/-!
# The blowup of an ideal

This module collects the files on the blowup of an ideal of Volume 4, Section 1.1 of the handbook: the Rees algebra, its charts, and the blowup as `Proj` of the Rees algebra. It also has the points of the exceptional curve of Volume 4, Theorem 3.1.8.

## Files

* `Singularity.Surface.Blowup.Proj`: Volume 4, Definition 1.1.1 and Lemma 1.1.3, parts 1 and 2, as statements on schemes for an affine base. The blowup of `Spec A` along `I` is `Proj` of the Rees algebra, the open set `D₊(x t)` is `Spec A[I/x]`, and if `I = (x_i)` these charts cover the blowup.
* `Singularity.Surface.Blowup.Exceptional`: Volume 4, Lemma 1.1.3, part 3 and Theorem 1.1.2, part 1, as statements on schemes for an affine base. The inverse image of `I` on the blowup is an ideal sheaf, and on the chart `Spec A[I/x]` it is the ideal sheaf of `(x)`, where `x` is a nonzerodivisor.
* `Singularity.Surface.Blowup.Regular`: Volume 4, Theorem 1.1.7, parts 1 and 2, for the base `Spec R` of a regular local ring `R`. The blowup at the maximal ideal is a regular scheme, and the homogeneous coordinate ring `S / 𝔪 S` of the exceptional divisor is the polynomial ring `κ[X_0, ..., X_d]`, which is `κ[X_0, X_1]` for `dim R = 2`.
* `Singularity.Surface.Blowup.ExceptionalPoints`: Volume 4, Theorem 3.1.8, the points of the exceptional curve `E` and the rules of Steps 3 and 4 of the proof, as statements on points of the blowup. The points of the charts glue to the points of `E`, and for a regular local ring of dimension 2 a regular curve `V(a)` through the center meets `E` at one point.

The algebraic files on the Rees algebra and its charts are still in `Singularity/Algebra` (`Singularity.Algebra.ReesAwayChart`, `Singularity.Algebra.ReesAwayOverlap`). Parts 2 and 3 of Theorem 1.1.2, part 3 of Theorem 1.1.7 and the isomorphism of schemes `E ≅ ℙ¹_κ` are not in this module yet. The statements of Theorem 3.1.8 on `E` are on points of the blowup, not on subschemes.
-/
