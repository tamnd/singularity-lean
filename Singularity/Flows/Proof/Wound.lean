/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Wound.LineFlow
import Singularity.Flows.Proof.Wound.PthRootChart

/-!
# Wound frames in the proof of Statement F

Part of the plan for Statement F (issue #1434) on wound frames and line flows. The `p`-th root chart of item F35 (a), which turns a series whose linear coefficient bounds its partial derivatives into a `p`-th power after a unimodular coordinate change and the substitution `X_i ↦ X_i^p`, is in `Proof/Wound/PthRootChart.lean`. Line flows of item F35 (b), flows that move a point along a line in given coordinates, with their restrictions to lines through the origin and the orbit of the origin, are in `Proof/Wound/LineFlow.lean`.
-/
