/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Statements.Basic
import Singularity.Statements.Main
import Singularity.Statements.Core
import Singularity.Statements.Embedded
import Singularity.Statements.Blowup
import Singularity.Statements.FFinite
import Singularity.Statements.StrongResolution
import Singularity.Statements.FunctionField
import Singularity.Statements.Monomialization
import Singularity.Statements.Flow
import Singularity.Statements.LocalUniformization
import Singularity.Statements.Fundamental
import Singularity.Statements.Principalization
import Singularity.Statements.PrincipalizationQP
import Singularity.Statements.StableChart
import Singularity.Statements.LinkInputs
import Singularity.Statements.PatchedKernels
import Singularity.Statements.Patching
import Singularity.Statements.Link
import Singularity.Statements.Control
import Singularity.Statements.Frame
import Singularity.Statements.GlobalR
import Singularity.Statements.OneBlowup
import Singularity.Statements.ToricStep
import Singularity.Statements.CubeFrame
import Singularity.Statements.Codim
import Singularity.Statements.PropertyR
import Singularity.Statements.Toric
import Singularity.Statements.LinkPatching
import Singularity.Statements.Reduction
import Singularity.Statements.FramePatching
import Singularity.Scheme.OneBlowup
import Singularity.Scheme.NormalizedBlowupIso
import Singularity.Scheme.NowhereDenseImage
import Singularity.Scheme.ValuationPullback
import Singularity.Scheme.GenericPoints
import Singularity.Scheme.NormalizedBlowupGeneric
import Singularity.Scheme.NormalIsoCriterion
import Singularity.Scheme.NormalizedBlowupUniversal
import Singularity.Scheme.NormalizedBlowupLift
import Singularity.Scheme.IdealIntegralClosure
import Singularity.Scheme.BlowupComposite
import Singularity.Scheme.BlowupCompositeBound
import Singularity.Scheme.FFiniteResolution
import Singularity.Scheme.PatchedResolution
import Singularity.Scheme.ConductorResolution
import Singularity.Scheme.GradedQuotient
import Singularity.Scheme.ProjBaseChange
import Singularity.Scheme.ProjChart
import Singularity.Scheme.ProjSmooth
import Singularity.Scheme.Projective
import Singularity.Scheme.NormalizedBlowupProjective
import Singularity.Scheme.HypersurfaceSmooth
import Singularity.Patching
import Singularity.Control
import Singularity.Frames.Lex
import Singularity.Frames.GlobalR
import Singularity.Frames.StableIdeals
import Singularity.Frames.CubeLink
import Singularity.Frames.CubeMaps
import Singularity.Frames.CubeVariety
import Singularity.Frames.CubeField
import Singularity.Frames.CubeFlow
import Singularity.Frames.CubeFlowBound
import Singularity.Frames.CubeFlowWeight
import Singularity.Frames.CubeFrameExists
import Singularity.Frames.FrameLogFns
import Singularity.Frames.FrameCoords
import Singularity.Frames.FrameGauss
import Singularity.Frames.FrameVis
import Singularity.Frames.CubeGraded
import Singularity.Frames.CubeWeight
import Singularity.Frames.CubeRestrict
import Singularity.Frames.CubeTransport
import Singularity.Frames.SelfCube
import Singularity.Frames.OneBlowup
import Singularity.Frames.LinkPatching
import Singularity.Frames.Reduction
import Singularity.Frames.FramePatching
import Singularity.Frames.RationalRank
import Singularity.Frames.GradedPair
import Singularity.Frames.PBasis
import Singularity.Frames.Conductor
import Singularity.Frames.ConductorDescent
import Singularity.Frames.ConductorSheaf
import Singularity.Frames.ConductorSupport
import Singularity.Frames.Twist
import Singularity.Frames.BlowupTwist
import Singularity.Frames.Descent
import Singularity.Frames.Veronese
import Singularity.Frames.Principalization
import Singularity.Frames.OneBlowupUnit
import Singularity.Frames.Integral
import Singularity.Frames.OneBlowupMain
import Singularity.Frames.ReductionMain
import Singularity.Frames.PropertyRCases
import Singularity.Frames.TorusReduction
import Singularity.Frames.TrivialFrames
import Singularity.Frames.LogRegularModel
import Singularity.Frames.NormalModel
import Singularity.Frames.TrivialFrameIso
import Singularity.Frames.ComponentGlue
import Singularity.Frames.ComponentNormalization
import Singularity.Frames.RegularModel
import Singularity.Frames.OneNormalizedBlowup
import Singularity.Frames.OneBlowupGlue
import Singularity.Frames.ToricModel
import Singularity.Frames.Toric
import Singularity.Reduction.StrongResolution
import Singularity.Reduction.Principalization
import Singularity.Reduction.BoundaryPair
import Singularity.Reduction.LinkCentre
import Singularity.Link.Gauss
import Singularity.Link.GaussRestricted
import Singularity.Scheme.StalkIdeal
import Singularity.Scheme.LocallyPrincipal
import Singularity.Scheme.LiftGlue
import Singularity.Scheme.IdealComap
import Singularity.Link.IdealNorm
import Singularity.Link.IdealNormIntegral
import Singularity.Link.Seminorms
import Singularity.Link.Compact
import Singularity.Link.Separation
import Singularity.Link.AffineLink
import Singularity.Link.Tubes
import Singularity.Link.Restrict
import Singularity.Link.Models
import Singularity.Link.ModelIndependence
import Singularity.Link.Orbits
import Singularity.Link.BoundaryCentres
import Singularity.Link.ValuationRing
import Singularity.Link.DominatingDVR
import Singularity.Link.SeminormKernel
import Singularity.Link.Analytification
import Singularity.Link.BethAn
import Singularity.Link.BethAnTopology
import Singularity.Link.BethAnSeparated
import Singularity.Link.WeakTopology
import Singularity.Link.BasicOpen
import Singularity.Link.Monomial
import Singularity.Link.MonomialMax
import Singularity.Link.MonomialValuation
import Singularity.Link.Skeleton
import Singularity.Link.SncLink
import Singularity.Link.ToricCone
import Singularity.Link.ToricLink
import Singularity.Link.ToricVariety
import Singularity.Link.Divisorial
import Singularity.Link.Blowup
import Singularity.Link.Subdivision
import Singularity.Link.IntegralClosure
import Singularity.Link.AnalytificationTopology
import Singularity.Link.RankOne
import Singularity.Link.CentreCriterion
import Singularity.Link.CentreStalk
import Singularity.Link.CentreBijection
import Singularity.Link.CentreOpen
import Singularity.Link.AnOrbits
import Singularity.General.G11Arcs.PthPower
import Singularity.Threefold.Moh.Bound
import Singularity.Monomialization.PBasis
import Singularity.Monomialization.Valuation
import Singularity.Monomialization.Basic
import Singularity.Monomialization.Chart
import Singularity.Monomialization.Abhyankar
import Singularity.Monomialization.Induction
import Singularity.Monomialization.OneVariable
import Singularity.Monomialization.Thick
import Singularity.Monomialization.Statements
import Singularity.Monomialization.Main
import Singularity.Flows.GaussNorm
import Singularity.Flows.Radius
import Singularity.Flows.Taylor
import Singularity.Flows.Twist
import Singularity.Flows.GroupLaw
import Singularity.Flows.Leading
import Singularity.Flows.Thick
import Singularity.Flows.Bridge
import Singularity.Flows.ArtinSchreier
import Singularity.Flows.ArtinSchreierRadius
import Singularity.Flows.Additive
import Singularity.Flows.AdditiveSeries
import Singularity.Flows.AdditiveDiscs
import Singularity.Flows.AdditiveSeriesDiscs
import Singularity.Flows.Translation
import Singularity.Flows.TranslationPBasis
import Singularity.Flows.CorankOne
import Singularity.Flows.CorankOneInvariants
import Singularity.Flows.CorankOneFrobenius
import Singularity.Flows.Questions
import Singularity.Flows.Known
import Singularity.Charts.Large
import Singularity.Charts.GaussTuple
import Singularity.Charts.GaussExtension
import Singularity.Charts.GaussTower
import Singularity.Charts.Stable
import Singularity.Charts.GaussFlow
import Singularity.Charts.Rescaled
import Singularity.Charts.Questions
import Singularity.Charts.HahnField
import Singularity.Charts.HahnComplete
import Singularity.Charts.HahnModel
import Singularity.Charts.Correction
import Singularity.Charts.GaussEmbedding
import Singularity.Charts.LargeModel
import Singularity.Charts.LargeKaplansky
import Singularity.Charts.LargeClosure
import Singularity.Charts.LargeExtension
import Singularity.Charts.ModelLarge
import Singularity.Charts.HahnResidue
import Singularity.Charts.RadiusPos
import Singularity.Charts.GaussRadius
import Singularity.Charts.MonomialChart
import Singularity.Charts.Regularity
import Singularity.Charts.ChartPBasis
import Singularity.Charts.Translation
import Singularity.Charts.HensClosure
import Singularity.Charts.Henselization
import Singularity.Charts.GenericFlow
import Singularity.Charts.ToricRefinement
import Singularity.Charts.Ascent
import Singularity.Charts.CorankZero
import Singularity.Charts.GaussShape
import Singularity.Charts.Known
import Singularity.Charts.Examples
import Singularity.MainTheorem
import Singularity.AllFields.ResolutionOver
import Singularity.AllFields.BaseChange
import Singularity.AllFields.ClosureIntersection
import Singularity.AllFields.FFiniteToAllFields
import Singularity.AllFields.FU
import Singularity.AllFields.FUExamples
import Singularity.AllFields.FieldOfDefinition
import Singularity.AllFields.FiniteType
import Singularity.AllFields.NoDescent
import Singularity.AllFields.WeierstrassProj
import Singularity.AllFields.OutsideFU
import Singularity.AllFields.PClosure
import Singularity.AllFields.Questions
import Singularity.AllFields.RegularMap
import Singularity.AllFields.SeparableDescent

/-!
# The main line

This file is the root of the library `SingularityMain`, the only default target of the package. Its import closure is the main line: the code that the main theorem `resolutionInDim_of_patchedKernelsInDim` uses, the developments that feed its inputs, and the statement files of `Singularity/Statements`. A plain `lake build` builds this closure and nothing else.

A file of the main line goes in one folder for each part of the book (see `docs/layout.md`), and this file imports it, directly or through another file of the main line. The check `scripts/layout.py` fails when a file of `Singularity/Statements` is outside this closure, and when the closure reaches a module of the archive.

## Contents

* The statements: each file of `Singularity/Statements`.
* The bridges of `Singularity/Scheme`: a strong resolution is a resolution (`Singularity/Scheme/OneBlowup.lean`), and the integral strong form over F-finite fields gives resolution over F-finite and over perfect fields (`Singularity/Scheme/FFiniteResolution.lean`), and the assembly of resolution in every dimension from the patched kernels, `resolutionInDim_of_patchedKernelsInDim` (`Singularity/Scheme/PatchedResolution.lean`).
* The abstract patching theorem of Chapter 10, `abstractPatchingTheorem` (`Singularity/Patching`).
* Frames and property (R) on the link (`Singularity/Frames`).
* The Frobenius, absolute `p`-bases, the `p`-degree, absolute derivations and F-finite rings of Chapter 3 (`Singularity/Monomialization/PBasis`).
* Valuations, extensions, the henselization and immediate extensions of Chapter 4, as definitions (`Singularity/Monomialization/Valuation`).
* The big field `Ω` of Proposition 14.1.1 and function fields in it, Definition 13.1.1 (`Singularity/Monomialization/Basic`), the condition `LM_d(Ω)` of Definition 13.1.7 and the units of a chart, Lemma 13.1.8(b), trivially valued fields, Proposition 13.1.9, and the bookkeeping for toric charts, Lemma 13.2.1, the lattice part of toric refinement, Proposition 13.2.2(a), toric refinement, Proposition 13.2.2(b), the kernel and the residue of toric adjunction, Proposition 13.2.3(a) and (b), one model suffices, Lemma 13.2.5, and the first steps of Proposition 13.2.4 on Gauss extensions, with the transcendence degree, rational rank and residue transcendence degree of `F(a)`, and Hensel roots and unit Hensel data, Definition 13.3.1, with Proposition 13.3.2 (H8) (`Singularity/Monomialization/Chart`), the Gauss formulas of Proposition 13.4.2(c), the values and the trivially valued subfield of the normal form, Proposition 13.4.2(a) and (b), Abhyankar's inequality in `Ω` and Abhyankar subfields, Definition 13.4.1 (`Singularity/Monomialization/Abhyankar`), Lemma 14.1.2, Krasner's lemma, Proposition 14.1.4 (H4), Newton's lemma, Proposition 14.1.4 (H6), continuity of roots, Proposition 14.1.4 (H9), Gauss norms, Proposition 14.1.4 (H10), the inertia group and the inertia field, Proposition 14.1.4 (H11), terminal pairs, one variable states and the one variable property, Definitions 14.2.1 to 14.3.2, the relative statement, Proposition 14.3.5(b), and the induction on transcendence degree, Theorem 14.4.1 and Corollary 14.4.2 (`Singularity/Monomialization/Induction`), the disc, the potential, resolving charts, power approximants and Krasner pairs of Chapter 15, and Artin-Schreier defect and the `q`-adic expansion and MacLane degree, Definitions 16.1.1 and 16.3.1 (`Singularity/Monomialization/OneVariable`), thick valuations, Definition 16.4.1, the forms of thickness, Theorem 16.4.2, Gauss extensions of thick valuations, Proposition 16.4.5, the `p`-th power criterion, Theorem 16.4.6, and bounded derivations, Definition 17.1.1 (`Singularity/Monomialization/Thick`), and the open Statements O, X and T, Statements 16.5.6, 16.6.4 and 17.2.9 (`Singularity/Monomialization/Statements`), and Theorem 17.5.1, Statements O, X and T give Statement M over a perfect field, Corollary 17.5.2(a), local uniformization of rank one valuations, and its extension to fields finitely generated over a perfect field, Theorem 17.6.3 and Corollary 17.6.4 (`Singularity/Monomialization/Main`).
* The reduction to local statements of Chapter 8: strong resolutions of a pair, monomial principalization and boundary pairs (`Singularity/Reduction`).
* The Hahn field of Chapter 5, the vocabulary of stable charts of Chapters 20 and 21 beyond Statement C, the radius of a coordinate translation of Lemma 20.1.9, the Hensel closure of Lemma 20.2.6(a) to (c), the group laws of torus flows and near flows of Lemma 20.2.8, toric refinements of monomial charts of Lemma 20.3.3(a), stability under inverses and toric refinements of Lemma 20.3.3(b) to (d), LM of trivially valued fields of Proposition 20.4.2, images of fields with LM at all embeddings of Proposition 20.4.3, and Corollary 21.1.5, positive radii from Statement C (`Singularity/Charts`).
* The main theorem of Chapter 22 and the questions of Section 25.2 (`Singularity/MainTheorem`).
* The arcs of `z ^ p = f` over a perfect field, Proposition 24.4.2, `arc_lift_iff` (`Singularity/General/G11Arcs/PthPower.lean`). This file imports only Mathlib, and the main line imports it so that the record of each build has this theorem.
* Definition 24.2.1, the residual order along a divisor, `residualOrderAlong` (`Singularity/Invariant/Residual.lean`), and Moh's bound, Theorem 24.2.2, `residualOrderAlong_pointChart_le` and `residualOrderAlong_pointChart_le_of_not_dvd` (`Singularity/Threefold/Moh/Bound.lean`). Proposition 1.4.6 at a point with translations in an extension field of `k`, after base change to that field, is `residualOrderAlong_pointChart_map_le`. These files import `Singularity/Invariant/Order.lean` and `Singularity/Invariant/OrderBlowup.lean`, and the main line imports them so that the record of each build has these theorems.
-/
