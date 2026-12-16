/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Algebraic.Homogenization
import Singularity.Flows.Proof.Algebraic.MonomialSpan
import Singularity.Flows.Proof.Algebraic.SeparableRange
import Singularity.Flows.Proof.Algebraic.UnipotentFinite
import Singularity.Flows.Proof.Algebraic.WeightedDegree

/-!
# Noether normalization with degree bounds

Weighted degree bounds for monic polynomials over a polynomial ring, weighted integral elements,
and the total degree bound on their traces (`Proof/Algebraic/WeightedDegree.lean`). The
homogenization map, weighted integrality as integrality of `a X^N`, and products of weighted
integral elements (`Proof/Algebraic/Homogenization.lean`). Nonzero fixed vectors of
automorphism groups that are triangular on generators (`Proof/Algebraic/MonomialSpan.lean`). Criteria for
separable elements and elements of the base field, and coefficients over a closure
(`Proof/Algebraic/SeparableRange.lean`). Integrality multipliers, and the finiteness of an
algebra over a subalgebra preserved by a triangular group whose fixed elements are scalars
(`Proof/Algebraic/UnipotentFinite.lean`).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/
