/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Terminal.Bridge
import Singularity.Flows.Terminal.Ranks

/-!
# From Statement F to Statement T

The files of `Singularity/Flows/Terminal/` work towards Question 25.2.2 of Volume 10 of the handbook: over a perfect field, Statement F implies Statement T.

* `Singularity.Flows.Terminal.Bridge`: a function field `L` in `Ω` over a perfect field, with positive corank and bounded derivations, satisfies the hypotheses of Statement F, which then gives an approximate additive flow of `L` over `k`.
* `Singularity.Flows.Terminal.Ranks`: a finite set of elements of a function field `L` whose approximations in a subfield `l ⊆ L^h` force `l` to have the rational rank and the residue transcendence degree of `L`.
-/
