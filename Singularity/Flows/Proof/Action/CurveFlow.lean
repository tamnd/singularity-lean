/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Action.AxSenTateLarge
import Singularity.Flows.Proof.Action.Lift
import Singularity.Flows.Proof.Action.LimitIsometry
import Singularity.Flows.Proof.Action.PreArc

/-!
# The separating flow of a curve setting

This file is part A of item F36 of the plan for Statement F (issue #1434). A valued curve setting
of `(K, v)` (`Singularity.Arc.CurveSetting`) gives a separating flow of `(K, v)` when `k` is
perfect, `K` is essentially of finite type over `k` and `v` is thick. The invisible branch of the
wound dichotomy ends here (Section 19.3, subsection "The descent on levels", the italic paragraphs
on winding).

## Main results

* `Singularity.Arc.hasSeparatingFlow_of_curveSetting`: a curve setting gives
  `HasSeparatingFlow k v`.

## Proof

A curve setting gives a pre-arc with large residue field
(`Singularity.Arc.preArcWithLargeResidueField_of_curveSetting`). The limit isometry
(`Singularity.Arc.existsLimitIsometry`) and Theorem 5.3.7 in a large field
(`Singularity.Arc.axSenTateInLargeField`) are proved, so `Singularity.Arc.hasSeparatingFlow_of_preArc`
gives the flow.
-/

open NNReal

universe u

namespace Singularity

namespace Arc

/-- **A curve setting gives a separating flow.** Let `K` be essentially of finite type over a
perfect field `k` of characteristic `p`, with a thick valuation `v`. A valued curve setting of
`(K, v)` gives `HasSeparatingFlow k v`. -/
theorem hasSeparatingFlow_of_curveSetting {k : Type u} [Field k] {p : ℕ} [Fact p.Prime]
    {K : Type u} [Field K] [Algebra k K] {v : Valuation K ℝ≥0} [CharP K p] [PerfectField k]
    [Algebra.EssFiniteType k K] (hv : IsThick k v) (hS : Nonempty (CurveSetting k p v)) :
    HasSeparatingFlow k v :=
  hasSeparatingFlow_of_preArc hv (existsLimitIsometry k p) (axSenTateInLargeField k p)
    (preArcWithLargeResidueField_of_curveSetting hS)

end Arc

end Singularity
