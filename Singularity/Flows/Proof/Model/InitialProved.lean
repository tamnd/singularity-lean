/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Model.ChartCoordinates
import Singularity.Flows.Proof.Model.Initial
import Singularity.Flows.Proof.Model.LimitLinear
import Singularity.Flows.Proof.Model.LimitSubst
import Singularity.Flows.Proof.Model.StateFrame
import Singularity.Flows.Proof.Model.TaylorChart

/-!
# The initial model

Item F19 of the plan for Statement F (issue #1434). This file proves
`Singularity.Model.InitialModel k p`, the first input of the descent, by putting its proved
steps into `Singularity.Model.initialModel_of_steps`: the state frame
(`Singularity.Model.existsInitialStateFrame`), the Taylor charts
(`Singularity.Model.existsTaylorCharts`), the virtual coordinates from charts
(`Singularity.Model.virtualCoordinatesOfCharts`) and the limit substitution, which follows from
the limit linear part (`Singularity.Model.existsLimitSubstitution_of_linearPart` and
`Singularity.Model.existsLimitLinearPart`).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

universe u

namespace Singularity

namespace Model

/-- **The initial model** (item F19): `Singularity.Model.InitialModel k p` holds. -/
theorem initialModel (k : Type u) [Field k] (p : ℕ) : InitialModel k p :=
  initialModel_of_steps (existsInitialStateFrame k p) (existsTaylorCharts k p)
    (virtualCoordinatesOfCharts k p) (existsLimitSubstitution_of_linearPart existsLimitLinearPart)

end Model

end Singularity
