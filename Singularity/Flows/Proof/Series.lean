/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Series.AdditiveCurve
import Singularity.Flows.Proof.Series.Binomial

/-!
# Algebra of power series and polynomials in characteristic `p` for the proof of Statement F

Binomial coefficients modulo a prime `p`, and families `ψ` with
`ψ i * ψ j = C(i + j, i) • ψ (i + j)`, whose members commute and, in characteristic `p`, have
vanishing `p`-th powers (`Series/Binomial.lean`). Over an algebraically closed field, the Zariski
closure of an infinite additive subgroup of `σ → κ` contains a nonzero additive curve
(`Series/AdditiveCurve.lean`).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/
