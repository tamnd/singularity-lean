/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Threefold.Moh.PurelyInseparableOrder
import Singularity.Threefold.Moh.Bound
import Singularity.Threefold.Moh.Series

/-!
# The bound of Moh

This module collects the files on the purely inseparable equations `z^p + g` and on the bound of Moh. They prove the algebraic part of Volume 6, Lemma 2.3.2 of the handbook, the order of `z^p + G`, and Volume 7, Theorem 1.4.1, the bound of Moh on the residual order under a point blowup (node SG00000015). Volume 6, Sections 3.2 and 4.2 use this bound.

## Files

* `Singularity.Threefold.Moh.PurelyInseparableOrder`: the derivatives, the translations and the order of `z^p + G`, the algebraic part of Volume 6, Lemma 2.3.2.
* `Singularity.Threefold.Moh.Bound`: the bound of Moh, the residual order goes up by at most `p^(e-1)` under a point blowup, and it does not go up if `q ∤ ord F`. This is Volume 7, Theorem 1.4.1.
* `Singularity.Threefold.Moh.Series`: the residual order of a power series and the bound of Moh
  for power series, Volume 10, Definition 1.4.4 and Proposition 1.4.6, by truncation to the
  polynomial bound.
-/
