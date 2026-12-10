/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.AdditivePolynomial
import Singularity.Charts.Proof.Bridges
import Singularity.Charts.Proof.Configuration
import Singularity.Charts.Proof.CorankStep
import Singularity.Charts.Proof.CorankZeroStable
import Singularity.Charts.Proof.FormalFlow
import Singularity.Charts.Proof.FormalFlowExtension
import Singularity.Charts.Proof.HenselRoots
import Singularity.Charts.Proof.RadiusProperties
import Singularity.Charts.Proof.Visibility

/-!
# The proof of Statement C

The files of `Singularity/Charts/Proof/` prove Statement C of Chapter 21 of Volume 10 by induction on the corank.

* `Singularity.Charts.Proof.AdditivePolynomial`: additive polynomials in characteristic `p`. The root set of a separable `p`-polynomial is a finite subgroup, each finite subgroup `W` is the root set of exactly one monic separable `p`-polynomial `P_W`, such polynomials are surjective over an algebraically closed field, and the absolute values of `P_W` and of the roots.
* `Singularity.Charts.Proof.Bridges`: equivalent forms of the definitions of fullness, group laws and the ring `H(C, a)` of a chart.
* `Singularity.Charts.Proof.Configuration`: configurations, the data of Statement C with formal flows in place of coordinate translations, their conclusions and their corank, the reduction of Statement C to configurations, and the strong induction on the corank.
* `Singularity.Charts.Proof.CorankStep`: the corank step `Charts.PushStep` as a named hypothesis, the induction on the corank from it, its split into existence of pushes and descent, and the perfect and F-finite forms of Statement C from positive radii, corank `0` and the step.
* `Singularity.Charts.Proof.CorankZeroStable`: the fourth step of the corank `0` case. For a monomial chart with `c = 0`, a Gauss tuple of radius `1` and finitely many isometric automorphisms that fix `k` and preserve the henselization of `L(a)`, a toric refinement of the chart at which all of them are stable.
* `Singularity.Charts.Proof.FormalFlow`: formal flows, the class of maps `L → L⟦X⟧` that the induction carries in place of coordinate translations, and their radius.
* `Singularity.Charts.Proof.FormalFlowExtension`: the unique extension of a formal flow of `L` to `L(a)` that fixes an algebraically independent tuple `a`, with the radius of the flow along a Gauss tuple, and the transport of formal flows along isometric isomorphisms.
* `Singularity.Charts.Proof.HenselRoots`: Hensel closed rings contain the roots of absolute value at most `1` of polynomials with a simple root over them, each element of the henselization of a field `F` lies in the Hensel closure of finitely many elements of `F ∩ O`, and the Hensel closure of `F ∩ O` is `F^h ∩ O`.
* `Singularity.Charts.Proof.RadiusProperties`: the radius of a formal flow as a maximum, its invariance under isometric transport, its semicontinuity under transport that keeps finitely many absolute values, and its behaviour under a Gauss extension.
* `Singularity.Charts.Proof.Visibility`: clause (3c) of a solution of Statement C from a witness of tightness in the chart ring of absolute value `1` or among the monomial coordinates, the reduction of an arbitrary witness to one of these for a monomial chart with no non-monomial coordinates, and the passage of tightness to the extension that fixes the new variables.
-/
