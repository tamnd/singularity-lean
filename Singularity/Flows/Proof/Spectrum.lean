/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Spectrum.Amalgamation
import Singularity.Flows.Proof.Spectrum.Basic
import Singularity.Flows.Proof.Spectrum.Bijective
import Singularity.Flows.Proof.Spectrum.Closure
import Singularity.Flows.Proof.Spectrum.Connected
import Singularity.Flows.Proof.Spectrum.Dense
import Singularity.Flows.Proof.Spectrum.Evaluation
import Singularity.Flows.Proof.Spectrum.FibreMatrix
import Singularity.Flows.Proof.Spectrum.FibreRoots
import Singularity.Flows.Proof.Spectrum.FiniteAdjoin
import Singularity.Flows.Proof.Spectrum.Immediate
import Singularity.Flows.Proof.Spectrum.ImmediateClosed
import Singularity.Flows.Proof.Spectrum.Inseparable
import Singularity.Flows.Proof.Spectrum.LeftMap
import Singularity.Flows.Proof.Spectrum.LiftRoots
import Singularity.Flows.Proof.Spectrum.PathLifting
import Singularity.Flows.Proof.Spectrum.Orthonormal
import Singularity.Flows.Proof.Spectrum.OpenRestriction
import Singularity.Flows.Proof.Spectrum.PointField
import Singularity.Flows.Proof.Spectrum.ProjectiveNorm
import Singularity.Flows.Proof.Spectrum.ProjectiveNormMul
import Singularity.Flows.Proof.Spectrum.RootApproximation
import Singularity.Flows.Proof.Spectrum.RootCoefficients
import Singularity.Flows.Proof.Spectrum.Tower
import Singularity.Flows.Proof.Spectrum.Transitivity
import Singularity.Flows.Proof.Spectrum.TypeFour
import Singularity.Flows.Proof.Spectrum.TypeTwo
import Singularity.Flows.Proof.Spectrum.TypeTwoPath

/-!
# Tensor spectra of valued fields

The tensor spectrum of two valued fields over a common subfield, for input (f) of step ET of item
F33 of the plan for the proof of Statement F (issue #1434): the spectrum, its points as
valuations and its compactness (`Spectrum/Basic.lean`), the case of a field equal to the base
(`Spectrum/Bijective.lean`), the values of points on sums of pure tensors and a comparison of
multiplicative functions over an integral ring map (`Spectrum/Evaluation.lean`), two
connectedness criteria for compact sets, for directed intersections and through fibres
(`Spectrum/Connected.lean`), the valued field of a point
(`Spectrum/PointField.lean`), the spectrum along an isometric map of the left factor, with
connectedness passing down it under amalgamation of valued fields (`Spectrum/LeftMap.lean`),
connectedness from finitely generated subfields (`Spectrum/FiniteAdjoin.lean`) and up a purely
inseparable map (`Spectrum/Inseparable.lean`), connected spectra of an immediate extension
algebraic over a simple one, from a hypothesis on intermediate fields (`Spectrum/Immediate.lean`),
an intermediate field with a dense transcendental element, from the theorem of Temkin on fields
of type four (`Spectrum/TypeFour.lean`), and connectedness up an isometric map with dense image,
which meets the hypothesis on intermediate fields from the transcendental case
(`Spectrum/Dense.lean`). The relative algebraic closure and the field of limits of an
intermediate field are algebraically closed, the limits form a complete field, and connected
spectra pass to the limits (`Spectrum/Closure.lean`). Connected spectra compose along a tower of
valued fields, as the fibres of the map of spectra are spectra (`Spectrum/Transitivity.lean`).
A root of value at most one of a polynomial over an immediate extension of an algebraically
closed field lies near that field (`Spectrum/RootApproximation.lean`). An algebraically closed
field has connected spectra once the fields algebraic over one generator have them, along a
tower of such fields and their limits (`Spectrum/Tower.lean`).
An immediate spherically complete extension of an algebraically closed field, with a valuation
that takes every value, is algebraically closed (`Spectrum/ImmediateClosed.lean`).
Multiplication by a tensor over the generator of a finite extension (`Spectrum/FibreMatrix.lean`)
and the values of the coefficients of a split polynomial (`Spectrum/RootCoefficients.lean`).
They describe the fibre of the spectrum over a finite separable extension with a power basis
(`Spectrum/FibreRoots.lean`).
Restriction to a complete subfield is open for a finite separable extension, under
amalgamation of valued fields (`Spectrum/OpenRestriction.lean`).
For a simple extension, the spectrum is not empty under amalgamation, tensors have base
denominators, and the distance to the base is a limit of distances (`Spectrum/TypeTwo.lean`).
Under amalgamation of valued fields, each point of the spectrum of a simple transcendental
extension is joined by a path of Gauss valuations to a point that does not depend on it, so the
spectrum is connected (`Spectrum/TypeTwoPath.lean`).
Valued fields amalgamate, through a point of the tensor spectrum of complete fields over the
completion of the base (`Spectrum/Amalgamation.lean`).
A compact set is connected when the paths in its image that end at one point lift to it, and
a continuous map injective on a compact set sends the points outside an open set away from the
image of a point inside (`Spectrum/PathLifting.lean`).
Over a spherically complete field, an orthonormal family extends to one whose span holds a
given finite set (`Spectrum/Orthonormal.lean`). The projective norm on a tensor product
of valued fields is ultrametric, submultiplicative and definite, with value `wE x * wN n` on a
pure tensor (`Spectrum/ProjectiveNorm.lean`).
A ring map on an extension of `ρ(F)` that undoes `ρ` sends each element `l` to an element whose
minimal polynomial over `F`, mapped by `ρ`, has `l` as a root (`Spectrum/LiftRoots.lean`).
Over an algebraically closed base it is multiplicative, so the tensor product is a domain and the
projective norm extends to a valued field (`Spectrum/ProjectiveNormMul.lean`).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/
