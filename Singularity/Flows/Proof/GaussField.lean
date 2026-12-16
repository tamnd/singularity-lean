/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.GaussField.AlmostBasis
import Singularity.Flows.Proof.GaussField.Completion
import Singularity.Flows.Proof.GaussField.CompletionBasis
import Singularity.Flows.Proof.GaussField.PowerSums
import Singularity.Flows.Proof.GaussField.Reexpand
import Singularity.Flows.Proof.GaussField.Weighted

/-!
# Fields of bounded series in the proof of Statement F

In characteristic `p`, a bounded series is a sum `∑_I ∑_J u^I T^J f_{I,J}^p` over an orthonormal
`p`-basis `u` of the coefficients, with `|f_{I,J}|^p` at most its sup norm
(`GaussField/PowerSums.lean`). Re-expanding a product of powers of shifted variables `u_s + β_s^p` in the
monomials `u^K` gives coefficients `C_{I,K}^p` whose matrix can be inverted without losing norm
when `‖β_s‖ ≤ 1` (`GaussField/Reexpand.lean`). A ring map from the bounded series with norm the weighted sup norm
`|f|_r` sends the shifted variables `a_s + X_s` to an almost orthonormal `p`-basis
(`GaussField/AlmostBasis.lean`). Over an algebraically closed field such a map into a normed field exists, and the
constant of the `p`-basis is `r^(-n p)` (`GaussField/Weighted.lean`).
The completion of the fraction field of the bounded series is a complete ultrametric field in which
the images of the `p`-basis of the coefficients and of the variables keep norm one and the lower
bound of a `p`-basis on finite sums (`GaussField/Completion.lean`).
Every element of that field is then a sum `∑_I a_I^p gen^I` in these images, which therefore form an
orthonormal `p`-basis of it (`GaussField/CompletionBasis.lean`).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/
