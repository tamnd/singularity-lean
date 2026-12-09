/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Known.CorankOneTame
import Singularity.Flows.Known.Discrete
import Singularity.Flows.Known.FrobeniusDefect
import Singularity.Flows.Known.Shape
import Singularity.Flows.Known.Shift
import Singularity.Flows.Known.Tame
import Singularity.Flows.Known.TameClosure
import Singularity.Flows.Known.TameCoordinate
import Singularity.Flows.Known.TameRestrict
import Singularity.Flows.Known.TrdegOne

/-!
# The known cases of the flow theorem

Section 19.2 of Volume 10 of the handbook: transcendence degree one, Proposition 19.2.1 (`Known/TrdegOne.lean`), discrete value groups, Proposition 19.2.2 (`Known/Discrete.lean`), the Frobenius defect, Definition 19.2.3 and Proposition 19.2.4 (`Known/FrobeniusDefect.lean`), the dimension shift of Statement F, Theorem 19.2.5 (`Known/Shift.lean`), the tame coordinate theorem for `K = M(y)`, Theorem 19.2.6 (`Known/Tame.lean`), the extension of the translation to the closure of `C(y)` in its proof (`Known/TameClosure.lean`) its restriction to `K` (`Known/TameRestrict.lean`) and the theorem in the form of the book, with `ρ = dist(y, C)` for the closure `C` of `M̄` (`Known/TameCoordinate.lean`), the corank one point as a tame coordinate, Example 19.2.7 (`Known/CorankOneTame.lean`), and the shape of its hypotheses in transcendence degree at most four, Proposition 19.2.9 (`Known/Shape.lean`).
-/
