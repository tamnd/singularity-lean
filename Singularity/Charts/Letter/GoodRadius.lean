/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Letter.GoodRadius.Assembly
import Singularity.Charts.Letter.GoodRadius.Disc
import Singularity.Charts.Letter.GoodRadius.Near
import Singularity.Charts.Letter.GoodRadius.Slack
import Singularity.Charts.Letter.GoodRadius.Transport

/-!
# The good radius of a coordinate

Part B3.1b of block B3 of round R1 of Statement C (issue #1435): every non-monomial coordinate of a monomial chart of a full function field with local monomialization has a good radius.

* `Singularity.Charts.Letter.GoodRadius.Disc`: the flow of the good radius, its bounds, the strict move of the points on the closed disc and its extension to the field.
* `Singularity.Charts.Letter.GoodRadius.Transport`: points as restrictions of isometric automorphisms, part (i) of the good radius and the Gauss bound of the move.
* `Singularity.Charts.Letter.GoodRadius.Near`: the extension of injective maps of the ring of a chart to the field.
* `Singularity.Charts.Letter.GoodRadius.Slack`: a uniform slack at the radius makes the translation norm-nonincreasing at a larger radius.
* `Singularity.Charts.Letter.GoodRadius.Assembly`: part (iii) of the good radius and the statement `Charts.Letter.ExistsGoodRadius` of item B3.1b, proved under the standing hypotheses.
-/
