/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Action
import Singularity.Flows.Proof.Algebraic
import Singularity.Flows.Proof.Descent
import Singularity.Flows.Proof.DeckTransitive
import Singularity.Flows.Proof.Frame
import Singularity.Flows.Proof.GaussField
import Singularity.Flows.Proof.Hensel
import Singularity.Flows.Proof.Inputs
import Singularity.Flows.Proof.Large
import Singularity.Flows.Proof.Level
import Singularity.Flows.Proof.Model
import Singularity.Flows.Proof.NamedInputs
import Singularity.Flows.Proof.NormField
import Singularity.Flows.Proof.PBasis
import Singularity.Flows.Proof.Polydisc
import Singularity.Flows.Proof.RankBounds
import Singularity.Flows.Proof.Reduction
import Singularity.Flows.Proof.Seminorm
import Singularity.Flows.Proof.Series
import Singularity.Flows.Proof.Spectrum
import Singularity.Flows.Proof.Tate
import Singularity.Flows.Proof.ThickDistance
import Singularity.Flows.Proof.Unwind
import Singularity.Flows.Proof.Wound

/-!
# The proof of Statement F

The proof of Statement F (`Singularity.ApproximateAdditiveFlowOver`), in progress under issue #1434: the Ax-Sen-Tate bound in the large field, arcs of lifts and the Taylor perturbation bound (`Proof/Action.lean`), weighted degree bounds, weighted integral elements, their products, the degree of their traces and fixed vectors of triangular automorphism groups and the finiteness of algebras under them, the embedding inverting the first variable and Noether normalization inside a subalgebra, for Noether normalization, and criteria for separable and rational elements (`Proof/Algebraic.lean`), the descent over the levels of power series models from its three inputs (`Proof/Descent.lean`), the transitivity of deck transformations from the origin (`Proof/DeckTransitive.lean`), the inputs of the descent at one level and the assembly of its step and end (`Proof/Inputs.lean`), Statement F over perfect fields from the named open hypotheses (`Proof/NamedInputs.lean`), large valued fields (`Proof/Large.lean`), big extensions, polydisc hulls, tangent and hull settings and orthonormal flag frames, deck transformations, quotient coordinates and the data at a level of the descent (`Proof/Level.lean`), virtual coordinates, the state frame of the descent and power series models (`Proof/Model.lean`), the sup norm on polydiscs (`Proof/Polydisc.lean`), binomial coefficients modulo a prime, families with binomial products and additive curves in the closure of an infinite vector subgroup (`Proof/Series.lean`), division with sup-norm bounds among restricted series over a complete field (`Proof/Tate.lean`), norm-one retractions onto spherically complete subfields and the closure of an algebraically closed subfield (`Proof/NormField.lean`), sums of monomials times `p`-th powers of bounded series and the weighted Gauss field of bounded series (`Proof/GaussField.lean`), wound spaces of polynomials for the frames (`Proof/Frame.lean`), separable limits, henselization, distance and conjugate isometric subfields inside an algebraically closed valued field, terminal presentations, the completion and an algebraically closed extension of a valued field, and power approximation (`Proof/Hensel.lean`), orthogonal and orthonormal `p`-bases of spherically complete fields and the count of a graded `p`-basis (`Proof/PBasis.lean`), the counting bounds for the two parts of a graded `p`-basis by the rational rank and the residue transcendence degree (`Proof/RankBounds.lean`), the reduction of Statement F over perfect fields to the internal statement (`Proof/Reduction.lean`), multiplicative seminorms below an ultrametric ring seminorm and linear functionals of almost norm one on ultrametric normed spaces (`Proof/Seminorm.lean`), the tensor spectrum of two valued fields over a common subfield, its compactness, the case of a field equal to the base, connectedness criteria for compact sets, the valued field of a point, connectedness along an isometric map, from finitely generated subfields and up a purely inseparable map, for immediate extensions, and a dense transcendental element from the theorem of Temkin (`Proof/Spectrum.lean`), positive distance from `y` to the closure of the algebraic closure of `M` over thick fields, Question 19.3.4 (`Proof/ThickDistance.lean`), the independence of truncated monomials in additive maps for the additive unwinding (`Proof/Unwind.lean`), and the `p`-th root chart, line flows, Artin-Schreier equations on discs and the bound on wound transporters for wound frames (`Proof/Wound.lean`).
-/
