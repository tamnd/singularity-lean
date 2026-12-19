/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Polydisc.AdmissibleSubst
import Singularity.Flows.Proof.Polydisc.AlgHomExt
import Singularity.Flows.Proof.Polydisc.CoeffBound
import Singularity.Flows.Proof.Polydisc.ContractionOrder
import Singularity.Flows.Proof.Polydisc.DeckRigidity
import Singularity.Flows.Proof.Polydisc.Eval
import Singularity.Flows.Proof.Polydisc.FibreTranslate
import Singularity.Flows.Proof.Polydisc.IntegralInjective
import Singularity.Flows.Proof.Polydisc.IntegralInverse
import Singularity.Flows.Proof.Polydisc.IntegralPow
import Singularity.Flows.Proof.Polydisc.IntegralSeries
import Singularity.Flows.Proof.Polydisc.Inverse
import Singularity.Flows.Proof.Polydisc.LineInverse
import Singularity.Flows.Proof.Polydisc.LinearIndependence
import Singularity.Flows.Proof.Polydisc.NormEval
import Singularity.Flows.Proof.Polydisc.NormSeries
import Singularity.Flows.Proof.Polydisc.NormValuation
import Singularity.Flows.Proof.Polydisc.PartialDeriv
import Singularity.Flows.Proof.Polydisc.Reduction
import Singularity.Flows.Proof.Polydisc.RescaleUnique
import Singularity.Flows.Proof.Polydisc.SeparableZero
import Singularity.Flows.Proof.Polydisc.SmoothZeroFinite
import Singularity.Flows.Proof.Polydisc.SmoothZeroSeparable
import Singularity.Flows.Proof.Polydisc.SubringNewton
import Singularity.Flows.Proof.Polydisc.Subst
import Singularity.Flows.Proof.Polydisc.SubstAlgHom
import Singularity.Flows.Proof.Polydisc.SupNorm
import Singularity.Flows.Proof.Polydisc.SupNormValues
import Singularity.Flows.Proof.Polydisc.ZeroFinite

/-!
# Polydisc analysis for the proof of Statement F

Part B of the plan for Statement F: power series in several variables over a complete ultrametric
field, on closed polydiscs. The sup norm and the bounded and restricted series are in
`Polydisc/SupNorm.lean` (item F5), the evaluation of restricted series at the points of the polydisc
is in `Polydisc/Eval.lean` (item F6), the substitution of bounded series into bounded series is in
`Polydisc/Subst.lean` (item F7), the formal inverse function theorem with the norm bound of the
inverse is in `Polydisc/Inverse.lean` (item F8), and the reduction of restricted series of norm at
most `1` to polynomials over the residue field, with the Tate algebra a domain, is in
`Polydisc/Reduction.lean` (item F9). The uniqueness of algebra maps from a field into power series
with given constant terms and given values on a separating transcendence basis is in
`Polydisc/AlgHomExt.lean` (step F26-3c).
Newton's method for a family of bounded series with a Jacobian of constant absolute value, inside
a closed subring of a spherically complete field, is in `Polydisc/SubringNewton.lean`.
The inverse of a polydisc map along the largest line through the origin on which it converges,
used for the line flows of item F36, is in `Polydisc/LineInverse.lean`.
The integral bound for the formal inverse of item F25, `|s_u| |J|^(2|u|) ≤ |J|` for the inverse `s`
of an integral family with constant terms `0` whose linear part has determinant `J ≠ 0`, is in
`Polydisc/IntegralInverse.lean`, and the injectivity of such a family on the polydisc `|z_i| < |J|`
is in `Polydisc/IntegralInjective.lean`. The Jacobian criterion that a smooth zero of a polynomial
system generates a finite separable extension is in `Polydisc/SmoothZeroSeparable.lean`. Rescaled
Jacobians and the local uniqueness of zeros of a family with a Jacobian of constant absolute value
are in `Polydisc/RescaleUnique.lean`. A square polynomial system over a field has only finitely
many zeros with nonzero Jacobian determinant, by `Polydisc/SmoothZeroFinite.lean` (item F23).
Two polydisc automorphisms commuting with an integral family whose Jacobian has constant absolute
value and agreeing at one point are equal, by `Polydisc/DeckRigidity.lean` (item F23).
A zero of an integral family with a Jacobian of constant absolute value generates a finite
separable closed extension, in `Polydisc/SeparableZero.lean`, and such a family has only finitely
many zeros on each closed polydisc of radius less than `1`, in `Polydisc/ZeroFinite.lean` (item F23).
A finite group acting by unit polydisc automorphisms in characteristic `p`, faithfully and with
every displacement below `1`, is a `p`-group, by `Polydisc/ContractionOrder.lean` (item F25).
Over an ultrametric normed field, the sup norm `sup_t ‖a_t‖`, the weighted sup norm
`sup_t ‖a_t‖ r^|t|` and the rings of bounded and of restricted series, as the cases of the Gauss norm
with the norm of the field and constant radii, are in `Polydisc/NormSeries.lean`.
Over an ultrametric normed field, valued sums for the norm valuation are sums, so the values and
compositions of the level files are `tsum`s, and bounded series are evaluated on the open unit
polydisc, in `Polydisc/NormEval.lean`. The norm forms of the other valuation-form hypotheses
(values at points, closed sets, series of constant absolute value and unit polydisc
automorphisms) are in `Polydisc/NormValuation.lean`.
The coefficient bounds `‖a_u‖ ≤ C ρ^(n - |u|)` with their sums, products and powers, and the
vanishing of a series with such a bound for every `n` when `ρ < 1`, are in `Polydisc/CoeffBound.lean`.
Composition with a family of series with coefficients of norm at most `1` and constant terms of
norm at most `ρ < 1` keeps these bounds and is additive and multiplicative on bounded series over a
complete field, by `Polydisc/AdmissibleSubst.lean`.
Such a composition is a `K`-algebra map of bounded series, commutes with evaluating polynomials and
is associative, by `Polydisc/SubstAlgHom.lean`.
Formal partial derivatives do not raise the norms of coefficients, so they keep the bounded and
the restricted series and lower the exponent of the coefficient bounds by one, by
`Polydisc/PartialDeriv.lean`.
Over a large valued field the sup norm is the supremum of the norms of the values on the open
unit polydisc, and units of the restricted series have values of constant norm on the closed unit
polydisc, by `Polydisc/SupNormValues.lean`.
Integral series over an ultrametric normed field in the language of norms, the integrality of
the Jacobian, and the inverse for composition of an integral family whose linear part has a
determinant of norm `1` are in `Polydisc/IntegralSeries.lean`.
In characteristic `p` a series has integral coefficients when its `p`-th power has, and
substituting an integral family without constant terms bounds each coefficient by a coefficient
of the original series, by `Polydisc/IntegralPow.lean`.
Elements of a field whose images under a ring map into power series, constant on an intermediate
field, have a linear part with nonzero determinant are algebraically independent over it, by
`Polydisc/LinearIndependence.lean`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/
