/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Surface.Regular.SurfacePoint
import Singularity.Surface.Regular.RationalPoint
import Singularity.Surface.Regular.AnSurface
import Singularity.Surface.Regular.Examples

/-!
# The regular points of surfaces

This module collects the files on the regular points of surfaces of Volume 4 of the handbook (Section 2.3, the criterion of Lemma 2.3.1 and its uses), with the examples of Volume 1, Example 1.2.11.

## Files

* `Singularity.Surface.Regular.SurfacePoint`: Volume 4, Lemma 2.3.1, the first two claims, for `n` variables. The local ring `O` of `V(F)` at a closed point has `dim O + 1 = n`, and `O` is regular if and only if `F ∉ M²`.
* `Singularity.Surface.Regular.RationalPoint`: Volume 4, Lemma 2.3.1 at a rational point, Lemma 2.3.4 and the rational points of Example 2.3.5. At a rational point, `O` is regular if and only if some partial derivative of `F` does not vanish.
* `Singularity.Surface.Regular.AnSurface`: Volume 4, Proposition 2.3.2, part 1, at the rational points. The surface `xy = z^n` is regular at a rational point `(a, b, c)` if and only if `a ≠ 0`, `b ≠ 0` or `n = 1`.
* `Singularity.Surface.Regular.Examples`: Volume 1, Example 1.2.11 in part. The surface `A_m` given by `xy - z^(m+1)` is not regular at the origin for `m ≥ 1` and is regular for `m = 0`, and `ℤ[x]_(p, x) / (x^2 - p)` is a discrete valuation ring.

The closed points with a residue field larger than the base field are not covered by the criterion with partial derivatives, so the claims on these points are not in this module.
-/
