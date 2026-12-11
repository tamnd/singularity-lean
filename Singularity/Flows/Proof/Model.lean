/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Model.ChartCoordinates
import Singularity.Flows.Proof.Model.Contraction
import Singularity.Flows.Proof.Model.Defs
import Singularity.Flows.Proof.Model.Initial
import Singularity.Flows.Proof.Model.InitialDefs
import Singularity.Flows.Proof.Model.LimitLinear
import Singularity.Flows.Proof.Model.LimitSubst
import Singularity.Flows.Proof.Model.PDegree
import Singularity.Flows.Proof.Model.StateFrame
import Singularity.Flows.Proof.Model.TaylorChart
import Singularity.Flows.Proof.Model.VirtualBase
import Singularity.Flows.Proof.Model.VirtualUnique

/-!
# Power series models

Part E of the proof of Statement F: virtual coordinates, the state frame of the descent and power series models at a level (`Model/Defs.lean`), the steps of the initial model (`Model/InitialDefs.lean`), step 1 of it (`Model/StateFrame.lean`), step 2 of it (`Model/TaylorChart.lean`), step 3 of it (`Model/ChartCoordinates.lean`), step 4 of it (`Model/LimitLinear.lean`), step 5 of it (`Model/LimitSubst.lean`), the initial model from its steps (`Model/Initial.lean`), the uniqueness of virtual coordinates up to substitution (`Model/VirtualUnique.lean`), the independence of the linear parts of the base members of a model (`Model/VirtualBase.lean`), the relative `p`-degree bound for the subfield of a model that it needs (`Model/PDegree.lean`), and the strict contraction of virtual coordinates in the fibre directions, which rules out the bound `1` in `exists_sum` (`Model/Contraction.lean`).
-/
