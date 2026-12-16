/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Level.DenseOrbit.OrthonormalSpan
import Singularity.Flows.Proof.Level.DenseOrbit.SupAttained

/-!
# The dense orbit at radius one

Item L4 of the plan for Statement F (issue #1434): the pieces of the dense orbit at radius `1`.
Orthonormal bases with pivots of a span of bounded series whose combinations attain their sup
norms, and the unimodular matrices that keep the max norm, are in `DenseOrbit/OrthonormalSpan.lean`.
The product of a series with all coefficients below `1` and an integral series, and the
coefficient of absolute value `1` of an integral series `f` with `Q(y, f)` below `1`, the last
step towards attained sup norms of series algebraically dependent on integral series, are in
`DenseOrbit/SupAttained.lean`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/
