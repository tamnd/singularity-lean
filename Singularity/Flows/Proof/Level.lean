/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Level.AffineChange
import Singularity.Flows.Proof.Level.DeckDefs
import Singularity.Flows.Proof.Level.DeckDisplacement
import Singularity.Flows.Proof.Level.DeckFiniteTop
import Singularity.Flows.Proof.Level.InvTerminal
import Singularity.Flows.Proof.Level.DeckGroup
import Singularity.Flows.Proof.Level.DeckOrderP
import Singularity.Flows.Proof.Level.DeckZero
import Singularity.Flows.Proof.Level.Evaluation
import Singularity.Flows.Proof.Level.CompMul
import Singularity.Flows.Proof.Level.DeckComp
import Singularity.Flows.Proof.Level.OrderPOperator
import Singularity.Flows.Proof.Level.OrderPNilpotent
import Singularity.Flows.Proof.Level.OrderPSlice
import Singularity.Flows.Proof.Level.OrderPRising
import Singularity.Flows.Proof.Level.OrderPCoords
import Singularity.Flows.Proof.Level.OrderPCoordsAt
import Singularity.Flows.Proof.Level.OrderPInvariants
import Singularity.Flows.Proof.Level.OrderPSeparate
import Singularity.Flows.Proof.Level.OrderPDescent
import Singularity.Flows.Proof.Level.PerfectBase
import Singularity.Flows.Proof.Level.SupValue
import Singularity.Flows.Proof.Level.SeriesChainRule
import Singularity.Flows.Proof.Level.TowerQuotient
import Singularity.Flows.Proof.Level.ArtinSchreierQuotient
import Singularity.Flows.Proof.Level.OrderPTower
import Singularity.Flows.Proof.Level.TowerDescent
import Singularity.Flows.Proof.Level.TowerStep
import Singularity.Flows.Proof.Level.TowerChoice
import Singularity.Flows.Proof.Level.TowerExists
import Singularity.Flows.Proof.Level.InvQuotient
import Singularity.Flows.Proof.Level.DeckPointSup
import Singularity.Flows.Proof.Level.PointTransport
import Singularity.Flows.Proof.Level.DisplacementTransport
import Singularity.Flows.Proof.Level.DeckDisplacementMax
import Singularity.Flows.Proof.Level.FibreValue
import Singularity.Flows.Proof.Level.UnitFibreHull
import Singularity.Flows.Proof.Level.FibreHull
import Singularity.Flows.Proof.Level.FibreInvariant
import Singularity.Flows.Proof.Level.FibreEquiv
import Singularity.Flows.Proof.Level.FlatInjective
import Singularity.Flows.Proof.Level.GenericBase
import Singularity.Flows.Proof.Level.BaseJacobian
import Singularity.Flows.Proof.Level.BaseGap
import Singularity.Flows.Proof.Level.Hull
import Singularity.Flows.Proof.Level.HullOfModel
import Singularity.Flows.Proof.Level.HullDefs
import Singularity.Flows.Proof.Level.HullFreeness
import Singularity.Flows.Proof.Level.IsometricDefs
import Singularity.Flows.Proof.Level.Isometric
import Singularity.Flows.Proof.Level.LevelData
import Singularity.Flows.Proof.Level.Terminal
import Singularity.Flows.Proof.Level.BaseTranslate
import Singularity.Flows.Proof.Level.BaseTranslateValue
import Singularity.Flows.Proof.Level.BaseHomogeneous
import Singularity.Flows.Proof.Level.ModelTranslate
import Singularity.Flows.Proof.Level.DenseOrbit
import Singularity.Flows.Proof.Level.NullValues
import Singularity.Flows.Proof.Level.HullPoints

/-!
# Levels of the descent

Part F of the proof of Statement F: big isometric extensions, polydisc hulls, tangent and hull settings, and orthonormal flag frames at a level of the descent (`Level/HullDefs.lean`), the homogeneity of polydisc hulls (`Level/Hull.lean`), the fibre hull data of a power series model (`Level/FibreHull.lean`), the invariance of their expansion (`Level/FibreInvariant.lean`) and its homogeneity at every point of the closed unit polydisc (`Level/FibreEquiv.lean`), the hulls of a model (`Level/HullOfModel.lean`), deck transformations and quotient coordinates of power series models (`Level/DeckDefs.lean`) and the deck properties at level `0` (`Level/DeckZero.lean`), the countability of the deck transformations of a model with the deck properties and their displacements, which tend to `1` (`Level/DeckDisplacement.lean`), the uniqueness of the deck transformation at the top level `j = n`, where points with the same fibre norms are equal (`Level/DeckFiniteTop.lean`), values of bounded series at points of the open unit polydisc (`Level/Evaluation.lean`), the multiplicativity of composition of power series (`Level/CompMul.lean`), its associativity and the composition of deck transformations (`Level/DeckComp.lean`), the difference operator `(f ∘ τ - f) / π` of a unit polydisc automorphism (`Level/OrderPOperator.lean`), its twisted Leibniz rule and the vanishing of its `p`-th power for an automorphism of order `p` (`Level/OrderPNilpotent.lean`), an integral slice `h` with `D h = 1` (`Level/OrderPSlice.lean`), the rising factors of the slice and the operator `Π` onto series fixed by the automorphism (`Level/OrderPRising.lean`), Artin-Schreier coordinates for an automorphism of order `p` (`Level/OrderPCoords.lean`) and the same coordinates with the displacement measured at a point of the open unit polydisc (`Level/OrderPCoordsAt.lean`), the series fixed by an automorphism of order `p` in Artin-Schreier coordinates (`Level/OrderPInvariants.lean`), the separation of its orbits by these coordinates (`Level/OrderPSeparate.lean`), the descent of automorphisms commuting with it through the Artin-Schreier coordinates (`Level/OrderPDescent.lean`), the group of deck transformations of a model with the deck properties (`Level/DeckGroup.lean`), the fact that in characteristic `p` this group is a `p`-group (`Level/DeckOrderP.lean`), sup norms as sups of values over a large valued field (`Level/SupValue.lean`), the chain rule for the partial derivatives of a substitution of power series (`Level/SeriesChainRule.lean`), the constant absolute value of the Jacobian of an Artin-Schreier tower (`Level/TowerQuotient.lean`), the quotient polydisc property of an Artin-Schreier tower over a spherically complete field (`Level/ArtinSchreierQuotient.lean`), the stages of the quotient by the deck transformations, given by towers of invariants (`Level/OrderPTower.lean`), descents of automorphisms through an Artin-Schreier tower and the invariants of a step of these towers (`Level/TowerDescent.lean`), stages of the quotient by a set of automorphisms of the closed unit polydisc and the step from one stage to the next (`Level/TowerStep.lean`), the next member of a tower of invariants of a free homogeneous action of a finite `p`-group and the deck group of a model with the deck properties as such an action (`Level/TowerChoice.lean`), the full stage of the quotient by a free homogeneous action of a finite `p`-group (`Level/TowerExists.lean`), quotient coordinates of the kind `inv` for a model with finitely many deck transformations, which settle the input `InvLevelOfDeckFiniteLt` (`Level/InvQuotient.lean`), the Lipschitz bound for values of series with integral coefficients on the open unit polydisc and the isometry of automorphisms of the closed unit polydisc (`Level/DeckPointSup.lean`), pulling series back along automorphisms of the closed unit polydisc and the identity of integral series with the same values (`Level/PointTransport.lean`), the displacement measured by series fixed by a set of automorphisms and its transport by conjugation (`Level/DisplacementTransport.lean`), a point of the open unit polydisc where a deck transformation moves the most, measured by the series fixed by a set of deck transformations (`Level/DeckDisplacementMax.lean`), affine changes of variables `f ↦ f(z + u X)` of the closed unit polydisc and the sup norms they keep (`Level/AffineChange.lean`), values of a series on the fibre over a point of the base polydisc and the sup norm of its restriction to the fibre (`Level/FibreValue.lean`), unit fibre hulls of level data (`Level/UnitFibreHull.lean`), the data at a level of the descent (`Level/LevelData.lean`), the freeness of the hull variables over the base field `K'` at level data (`Level/HullFreeness.lean`), top quotient coordinates (`Level/Terminal.lean`), quotient coordinates of the kind `inv` at the last level (`Level/InvTerminal.lean`), the injectivity of the flat base factor on the open unit polydisc (`Level/FlatInjective.lean`), the steps of isometric level data (`Level/IsometricDefs.lean`), and the proofs of these steps (`Level/Isometric.lean`). The `p`-basis of the field `K'` at a level formed by the images of the parameters, with its invertible matrix of linear Taylor coefficients, is in `Level/GenericBase.lean`, and the translates of a Taylor map by a point of the open unit polydisc, with their isometry and the Taylor map they come from, are in `Level/BaseTranslate.lean`. The constant absolute value of the Jacobian of the base map of level data over a state frame, from the derivatives of Taylor series, is in `Level/BaseJacobian.lean`. The automorphisms of a big extension that extend these translates, and the homogeneity of the factorisation of the base map at every point of the open unit polydisc, are in `Level/BaseHomogeneous.lean`. The translates of the Taylor map of the closed field by a point `(a, 0)` of the open unit polydisc, the automorphisms of a big extension that extend them, and the translation of a series in the base variables, are in `Level/ModelTranslate.lean`. The perfect field `P₀` of level data is spherically complete, with the empty orthonormal `p`-basis and every value at an element with all its `p ^ m`-th roots, also inside the base field `K'` (`Level/PerfectBase.lean`). The pieces of the dense orbit at radius `1`, starting with orthonormal bases of spans of series whose combinations attain their sup norms, are in `Level/DenseOrbit.lean`. Values of series whose coefficients tend to `0` at points of the closed unit polydisc of a spherically complete field, and the product rule for these values, are in `Level/NullValues.lean`. The values of the expansion of a polydisc hull at a point of a big isometric extension, and an automorphism of that extension carrying the hull to these values, are in `Level/HullPoints.lean`.

The translated Taylor map is the Taylor map followed by its value at the point, so the value of `tay'` at `b + δ` is the sum of the values at `b` of its Hasse derivatives times the powers of `δ` (`Level/BaseTranslateValue.lean`).

The gap series of the base members, their Taylor series minus their constant terms, and the absolute value `|π|^j |d|` of the Jacobian of the gap series rescaled by `π` on the closed unit polydisc are in `Level/BaseGap.lean`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/
