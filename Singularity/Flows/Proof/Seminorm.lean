/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Seminorm.Bounded
import Singularity.Flows.Proof.Seminorm.Functional
import Singularity.Flows.Proof.Seminorm.Tensor

/-!
# Ring seminorms in the proof of Statement F

Below every nonarchimedean ring seminorm with value `1` at `1`, and more generally below every
unital ultrametric minorant of a function, there is a multiplicative one, obtained from a minimal
unital ultrametric minorant (`Seminorm/Bounded.lean`). On an ultrametric normed space over a
complete normed field, for a vector `e` of norm `1`, finitely many vectors and `C > 1`, there is
a linear functional with value `1` at `e` and bounded by `C` at those vectors
(`Seminorm/Functional.lean`). On the tensor product of two normed fields over a commutative ring,
the infimum over the ways of writing `x` as `∑ a_i ⊗ b_i` of the largest `‖a_i‖ * ‖b_i‖` is a
nonarchimedean ring seminorm, with value `1` at `1` when the base field is complete and sits
isometrically in both factors (`Seminorm/Tensor.lean`).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/
