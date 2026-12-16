/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Algebraic.AdjoinNormalization
import Singularity.Flows.Proof.Algebraic.FirstVariable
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
(`Proof/Algebraic/UnipotentFinite.lean`). The second embedding of a polynomial ring in a field
that inverts the first variable, the reflection linking it to the first, and the degree
bounds and integrality they give (`Proof/Algebraic/FirstVariable.lean`).
Maximal independent subsets up to scalar multiples, finite spanning subsets over a Noetherian
ring, and Noether normalization inside a subalgebra (`Proof/Algebraic/AdjoinNormalization.lean`).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/
