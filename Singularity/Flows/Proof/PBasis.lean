/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.PBasis.AlmostOrthogonal
import Singularity.Flows.Proof.PBasis.Graded
import Singularity.Flows.Proof.PBasis.FibreConjugate
import Singularity.Flows.Proof.PBasis.FibreSeparation
import Singularity.Flows.Proof.PBasis.FirstBreak
import Singularity.Flows.Proof.PBasis.FirstBreakMap
import Singularity.Flows.Proof.PBasis.GradedCount
import Singularity.Flows.Proof.PBasis.Monomial
import Singularity.Flows.Proof.PBasis.NormForm
import Singularity.Flows.Proof.PBasis.Orthonormal
import Singularity.Flows.Proof.PBasis.ResidueVandermonde
import Singularity.Flows.Proof.PBasis.SeparableAdjoin
import Singularity.Flows.Proof.PBasis.SeparatedBasis
import Singularity.Flows.Proof.PBasis.TaylorAdjoin
import Singularity.Flows.Proof.PBasis.TaylorBound

/-!
# `p`-bases in the proof of Statement F

Orthogonal and orthonormal `p`-bases of spherically complete fields (`PBasis/Orthonormal.lean`), almost orthogonal `p`-bases of absolutely thick fields (`PBasis/AlmostOrthogonal.lean`), the Hasse derivative bounds along them (`PBasis/TaylorBound.lean`), the count of a `p`-basis graded by the value group and the residue field under the hypothesis of Statement F (`PBasis/Graded.lean`), and the lower bound `e'(v) + s'(v) ≤ s` for a graded `p`-basis with `s` members (`PBasis/GradedCount.lean`). An orthonormal `p`-basis stays one in a separable extension with a basis that is orthogonal together with its `p`-th powers (`PBasis/SeparableAdjoin.lean`). Given `n` distinct points of `k^N`, some `n` monomials have a nonzero determinant of their values at the points (`PBasis/ResidueVandermonde.lean`). With them, a basis made of monomials in finitely many points exists when the embeddings over a closed subfield are separated at the scale of the points (`PBasis/SeparatedBasis.lean`). The fibres of the base map are separated, which gives that separation (`PBasis/FibreSeparation.lean`). Values in a subfield `F` of series with coefficients in `F`, and so the points of a fibre through `0`, move along isometric embeddings over `F` (`PBasis/FibreConjugate.lean`). The Taylor map of a closed extension with the same orthonormal `p`-basis extends that of the base field, and the two compose along a displacement (`PBasis/TaylorAdjoin.lean`). A point of the fibre of the base map through `0` generates a finite separable closed extension on which the `p`-basis stays orthonormal (`PBasis/FirstBreak.lean`). The series `X + T_H(b)` built from its Taylor map is a polydisc automorphism moving `0` to that point and fixing the base map (`PBasis/FirstBreakMap.lean`). For `1 < p` the orthonormal `p`-bases are the almost orthonormal ones with constant `1`, and for a normed field these predicates and spherical completeness have norm forms (`PBasis/NormForm.lean`).
The monomials `∏_i τ_i ^ I_i` of a `p`-basis, with their norms, are in `PBasis/Monomial.lean`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/
