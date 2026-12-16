/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Seminorm.Bounded
import Singularity.Flows.Proof.Seminorm.Functional

/-!
# Ring seminorms in the proof of Statement F

Below every nonarchimedean ring seminorm with value `1` at `1`, and more generally below every
unital ultrametric minorant of a function, there is a multiplicative one, obtained from a minimal
unital ultrametric minorant (`Seminorm/Bounded.lean`). On an ultrametric normed space over a
complete normed field, for a vector `e` of norm `1`, finitely many vectors and `C > 1`, there is
a linear functional with value `1` at `e` and bounded by `C` at those vectors
(`Seminorm/Functional.lean`).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/
