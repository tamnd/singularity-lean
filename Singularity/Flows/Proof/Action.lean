/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Action.ActionCore
import Singularity.Flows.Proof.Action.ApproxHomLift
import Singularity.Flows.Proof.Action.ArcMoved
import Singularity.Flows.Proof.Action.ArcFlow
import Singularity.Flows.Proof.Action.ArcGroupLaw
import Singularity.Flows.Proof.Action.AxSenTate
import Singularity.Flows.Proof.Action.AxSenTateLarge
import Singularity.Flows.Proof.Action.BranchMap
import Singularity.Flows.Proof.Action.BranchPoint
import Singularity.Flows.Proof.Action.BranchResidues
import Singularity.Flows.Proof.Action.CanonicalLift
import Singularity.Flows.Proof.Action.Closeness
import Singularity.Flows.Proof.Action.CurveFlow
import Singularity.Flows.Proof.Action.Fibre
import Singularity.Flows.Proof.Action.FlagTwist
import Singularity.Flows.Proof.Action.FlowOfGen
import Singularity.Flows.Proof.Action.FrameAction
import Singularity.Flows.Proof.Action.FrameOfTangent
import Singularity.Flows.Proof.Action.GapLift
import Singularity.Flows.Proof.Action.GapZeros
import Singularity.Flows.Proof.Action.GaussReduce
import Singularity.Flows.Proof.Action.GaussRelations
import Singularity.Flows.Proof.Action.GaussCarries
import Singularity.Flows.Proof.Action.GaussTwist
import Singularity.Flows.Proof.Action.GaussResidue
import Singularity.Flows.Proof.Action.GenericFrame
import Singularity.Flows.Proof.Action.GenericPBasis
import Singularity.Flows.Proof.Action.GoodPointGap
import Singularity.Flows.Proof.Action.GroupLaw
import Singularity.Flows.Proof.Action.LevelCurve
import Singularity.Flows.Proof.Action.LevelApprox
import Singularity.Flows.Proof.Action.Lift
import Singularity.Flows.Proof.Action.LiftCompare
import Singularity.Flows.Proof.Action.LiftPoint
import Singularity.Flows.Proof.Action.LimitIsometry
import Singularity.Flows.Proof.Action.OrthonormalLocalization
import Singularity.Flows.Proof.Action.PBasisLocalization
import Singularity.Flows.Proof.Action.PCombination
import Singularity.Flows.Proof.Action.PreArc
import Singularity.Flows.Proof.Action.Rename
import Singularity.Flows.Proof.Action.Rigidity
import Singularity.Flows.Proof.Action.ResidueAction
import Singularity.Flows.Proof.Action.ResidueConstant
import Singularity.Flows.Proof.Action.ResidueEval
import Singularity.Flows.Proof.Action.ResidueLift
import Singularity.Flows.Proof.Action.RestrictedLift
import Singularity.Flows.Proof.Action.RestrictedLiftDefs
import Singularity.Flows.Proof.Action.SmallLift
import Singularity.Flows.Proof.Action.SmallSet
import Singularity.Flows.Proof.Action.StabiliseDefs
import Singularity.Flows.Proof.Action.TateDivision
import Singularity.Flows.Proof.Action.TateDivisionModule
import Singularity.Flows.Proof.Action.TaylorArc
import Singularity.Flows.Proof.Action.TaylorCurve
import Singularity.Flows.Proof.Action.TaylorCurveBound
import Singularity.Flows.Proof.Action.TaylorPoints
import Singularity.Flows.Proof.Action.TaylorSubstIdentity
import Singularity.Flows.Proof.Action.TeichmullerLift
import Singularity.Flows.Proof.Action.CanonicalAction
import Singularity.Flows.Proof.Action.Transport
import Singularity.Flows.Proof.Action.TransportBound
import Singularity.Flows.Proof.Action.TransportPoint
import Singularity.Flows.Proof.Action.TransportEval
import Singularity.Flows.Proof.Action.TransportRing
import Singularity.Flows.Proof.Action.TransportClosure
import Singularity.Flows.Proof.Action.ActionAssembly
import Singularity.Flows.Proof.Action.TaylorSubst
import Singularity.Flows.Proof.Action.CanonicalTransition
import Singularity.Flows.Proof.Action.FrameSetting
import Singularity.Flows.Proof.Action.ApproxSubring

/-!
# From a polynomial action to a flow

Part I of the proof of Statement F: the bound of Ax, Sen and Tate in the large field (`Action/AxSenTate.lean`), curve settings, restricted series lifts and the arc of a lift (`Action/Fibre.lean`), the points of a lift and the non-null arc (`Action/LiftPoint.lean`), the open hypothesis that lifts small on the base are small on the unit ball, with lifts not uniformly small from it (`Action/SmallLift.lean`), closeness of points and composition of flows (`Action/Closeness.lean`), the value of a flow from its values on the generators of an affinoid presentation (`Action/FlowOfGen.lean`), the group law of the arc of a lift (`Action/GroupLaw.lean`), the isometry bound and the pre-arc of a curve setting (`Action/PreArc.lean`), the steps of the existence of restricted series lifts (`Action/RestrictedLiftDefs.lean`), the existence of restricted series lifts from these steps (`Action/RestrictedLift.lean`), the sums of `z^I c_I^p` (`Action/PCombination.lean`), the reduction of an affinoid presentation and a lifted action to the residue field (`Action/ResidueAction.lean`), step 2, an orthonormal p-basis of the closure of an invariant localization (`Action/OrthonormalLocalization.lean`), a generic p-basis of a domain of finite type (`Action/GenericPBasis.lean`) and step 1, a p-basis of an invariant localization (`Action/PBasisLocalization.lean`), one round of division with bounds in restricted series (`Action/TateDivision.lean`), normalized leading generators of restricted submodules of tuples of restricted series (`Action/TateDivisionModule.lean`), step 3, a map into restricted series that lifts an action and is a ring map up to a fixed bound below 1 (`Action/ApproxHomLift.lean`), the Taylor perturbation bound for ring maps into power series along a p-basis (`Action/TaylorArc.lean`), the Taylor substitution on the start field of a line flow, with its bound (`Action/TaylorSubstIdentity.lean`), the Taylor curves of a tangent setting and their uniqueness (`Action/TaylorCurve.lean`), Theorem G, Taylor curves that are small on the model of a level are small on `KK` (`Action/TaylorCurveBound.lean`), the Teichmüller lift along an orthonormal p-basis, step 4 of the existence of restricted series lifts (`Action/TeichmullerLift.lean`), the flow near an arc with coefficients near the field (`Action/ArcFlow.lean`), the bound on the moved coefficients of an arc whose coefficients lie near the field, Lemmas N, H and T (`Action/ArcMoved.lean`), almost additivity from the group law with the separating flow of an arc (`Action/ArcGroupLaw.lean`), the large field steps of the uniform stabilisation (`Action/StabiliseDefs.lean`), the limit isometry along an ultrafilter (`Action/LimitIsometry.lean`), the theorem of Ax, Sen and Tate in a large field (`Action/AxSenTateLarge.lean`), the uniform stabilisation with the separating flow of a pre-arc with large residue field (`Action/Lift.lean`), the separating flow of a curve setting (`Action/CurveFlow.lean`), the generic frames of a curve setting, with induced pairs, transports and orthonormal spans in the ring of the curve (`Action/GenericFrame.lean`), the series identities behind transports (`Action/Transport.lean`), the renaming of the variables of power series along a bijection (`Action/Rename.lean`), the bound on the twist of a Taylor series by the distance to `η(K)`, Lemma SB (`Action/TransportBound.lean`), the generic frame setting of a tangent setting (`Action/FrameOfTangent.lean`), the curve setting of a level with its generic frame setting (`Action/LevelCurve.lean`), the approximation condition of a level from the tensor norm condition of its model (`Action/LevelApprox.lean`), the twist of flag vectors by a ring map and quotients of lower triangular matrices (`Action/FlagTwist.lean`), the action of isometries on points from transports and the residue transition, with the action core at frame settings (`Action/ActionCore.lean`), the Taylor series of `K'` at the points of the curve and on the perfect field `P₀` (`Action/TaylorPoints.lean`), the twist matrix of a flag frame, Lemma TW (`Action/Rigidity.lean`), the reduction of series with integral coefficients to the residue field (`Action/GaussReduce.lean`), the uniform closeness of two restricted series lifts of the same action, Lemma U (`Action/LiftCompare.lean`), the residues of the twist and of the Taylor map (`Action/GaussResidue.lean`), the reduction of series relations into the span of the reduced relations of a flag frame, steps 1 to 3 of Lemma RS (`Action/GaussRelations.lean`), the residue of the twist matrix carrying the reduced relations, step 4 of Lemma RS (`Action/GaussTwist.lean`), the twist matrix carrying the reduced relations on the Gauss residue (`Action/GaussCarries.lean`), the lift on the closure of `K'[η(K)]` moved to the ring of a curve setting and the pivot ratio of a flag frame (`Action/CanonicalLift.lean`), the Gauss points and the extension of isometries for small sets (`Action/SmallSet.lean`), Frobenius-stable elements and lifts of residue polynomials (`Action/ResidueLift.lean`), the residue constants of a tangent setting (`Action/ResidueConstant.lean`), the displacement of a transport and its point on `K'` (`Action/TransportPoint.lean`), the residue evaluation of an orthonormal flag frame (`Action/ResidueEval.lean`), the lift of an additive curve to the closure of `K'[η(K)]` as a lift of an action of the additive group (`Action/FrameAction.lean`), the lift of the action on the canonical curve of a frame that is not wound and the canonical scale as a nonzero element of `P₀` (`Action/CanonicalAction.lean`), the inverse point of a transport and the evaluation bound (`Action/TransportEval.lean`), the transport on the subring generated by `K'` and `η(K)` (`Action/TransportRing.lean`), the extension by continuity of the transport to the ring of the curve, by which transports exist (`Action/TransportClosure.lean`), the action of isometries and the moved bound at frame settings and at levels from the action core (`Action/ActionAssembly.lean`), the Frobenius root of an arc with the bound for substitutions near the constant term (`Action/TaylorSubst.lean`), and the residue transition of the canonical lift, which proves the action core at frame settings (`Action/CanonicalTransition.lean`).

The common zeros on the closed unit polydisc of a smooth family of series over a closed subfield
of a large valued field, finite and separable, and the zeros of the rescaled gap series of the base
members of a level over `KK` are in `Action/GapZeros.lean`.

The field `E' = ρ_z(KK)` at the point of the tangent polydisc over a good point, which is closed,
the point `a = δ/π` of the gap shift, whose coordinates are separable over `E'`, and a lift
`L = E'(a) → P` of the inverse of `ρ_z` are in `Action/GapLift.lean`.

The lift `τ : E'(a) → P` of the inverse of `ρ_z` keeps absolute values, and the branch point
`γ = τ(a)` lies in the closed unit polydisc and is a common zero of the rescaled gap series; both
are in `Action/BranchPoint.lean`.

The field `E'(a)` is closed and contains the image of the good point `y`, and `τ ∘ y` is the
branch map `σ_{π,γ}`, which depends only on `π` and the branch point `γ`; both are in
`Action/BranchMap.lean`.

The values of the good points at the flag vectors lie within less than `1` of a countable set of
residue tuples, built from the roots of the minimal polynomials over `KK` of the branch maps at
the flag vectors; this is in `Action/BranchResidues.lean`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/
