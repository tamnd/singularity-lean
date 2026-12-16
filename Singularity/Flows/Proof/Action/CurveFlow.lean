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
of `(K, v)` (`Singularity.Arc.CurveSetting`) with a restricted series lift that is not uniformly
small on `η(K)`, and whose arc is moved by less than `1` by every isometry fixing `η(K)`
(`Singularity.Arc.CurveSetting.LiftArcMovedLe`), gives a separating flow of `(K, v)` when `k` is
perfect, `K` is essentially of finite type over `k` and `v` is thick. The invisible branch of the
wound dichotomy ends here (Section 19.3, subsection "The descent on levels", the italic paragraphs
on winding).

## Main results

* `Singularity.Arc.hasSeparatingFlow_of_curveSetting`: a curve setting with such a lift gives
  `HasSeparatingFlow k v`.

## Proof

The curve setting and the lift give a pre-arc with large residue field
(`Singularity.Arc.preArcWithLargeResidueField_of_lift`). The limit isometry
(`Singularity.Arc.existsLimitIsometry`) and Theorem 5.3.7 in a large field
(`Singularity.Arc.axSenTateInLargeField`) are proved, so `Singularity.Arc.hasSeparatingFlow_of_preArc`
gives the flow.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

universe u

namespace Singularity

namespace Arc

/-- **A curve setting gives a separating flow.** Let `K` be essentially of finite type over a
perfect field `k` of characteristic `p`, with a thick valuation `v`. A valued curve setting of
`(K, v)` with a restricted series lift `φ₀` that is not uniformly small on `η(K)`, and whose arc
is moved by less than `1` by every isometry fixing `η(K)`, gives `HasSeparatingFlow k v`. -/
theorem hasSeparatingFlow_of_curveSetting {k : Type u} [Field k] {p : ℕ} [Fact p.Prime]
    {K : Type u} [Field K] [Algebra k K] {v : Valuation K ℝ≥0} [CharP K p] [PerfectField k]
    [Algebra.EssFiniteType k K] (hv : IsThick k v) (S : CurveSetting k p v)
    {φ₀ : S.A →+* PowerSeries S.P} (hφ₀ : IsRestrictedSeriesLift S.w S.K' S.N S.A S.D φ₀)
    (hnu : S.LiftNotUniformlySmall φ₀) (hmv : S.LiftArcMovedLe hφ₀) :
    HasSeparatingFlow k v :=
  hasSeparatingFlow_of_preArc hv (existsLimitIsometry k p) (axSenTateInLargeField k p)
    (preArcWithLargeResidueField_of_lift S hφ₀ hnu hmv)

end Arc

end Singularity
