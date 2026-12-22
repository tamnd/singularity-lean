/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Wound.AdditiveSystemApprox
import Singularity.Flows.Proof.Wound.AmalgamationOrthonormal
import Singularity.Flows.Proof.Wound.AnisotropicNorm
import Singularity.Flows.Proof.Wound.AnnulusNewton
import Singularity.Flows.Proof.Wound.ArcDisplacement
import Singularity.Flows.Proof.Wound.ArcExpansion
import Singularity.Flows.Proof.Wound.ArcLine
import Singularity.Flows.Proof.Wound.ArcBound
import Singularity.Flows.Proof.Wound.ArtinSchreierDisc
import Singularity.Flows.Proof.Wound.BaseBound
import Singularity.Flows.Proof.Wound.Canonical
import Singularity.Flows.Proof.Wound.CanonicalDescent
import Singularity.Flows.Proof.Wound.CarriedDegree
import Singularity.Flows.Proof.Wound.CarriedFibre
import Singularity.Flows.Proof.Wound.ClassFractions
import Singularity.Flows.Proof.Wound.BoundedCurve
import Singularity.Flows.Proof.Wound.BoundedResidue
import Singularity.Flows.Proof.Wound.Cocycle
import Singularity.Flows.Proof.Wound.Cramer
import Singularity.Flows.Proof.Wound.CurveCoeff
import Singularity.Flows.Proof.Wound.CurveLevel
import Singularity.Flows.Proof.Wound.CurveOfInvisibleAct
import Singularity.Flows.Proof.Wound.CurveSpecialize
import Singularity.Flows.Proof.Wound.CurveSubst
import Singularity.Flows.Proof.Wound.Defs
import Singularity.Flows.Proof.Wound.DichotomySplit
import Singularity.Flows.Proof.Wound.EndSplit
import Singularity.Flows.Proof.Wound.EtaleDefs
import Singularity.Flows.Proof.Wound.FibreSplit
import Singularity.Flows.Proof.Wound.FiniteOrbits
import Singularity.Flows.Proof.Wound.FlowKernel
import Singularity.Flows.Proof.Wound.FlowMap
import Singularity.Flows.Proof.Wound.FlowPoint
import Singularity.Flows.Proof.Wound.FrobeniusBound
import Singularity.Flows.Proof.Wound.FrobeniusDecomposition
import Singularity.Flows.Proof.Wound.GenericPoint
import Singularity.Flows.Proof.Wound.GenericTransporter
import Singularity.Flows.Proof.Wound.KernelPowLift
import Singularity.Flows.Proof.Wound.LimitFrame
import Singularity.Flows.Proof.Wound.OrbitResidue
import Singularity.Flows.Proof.Wound.OrbitLift
import Singularity.Flows.Proof.Wound.OrbitTransport
import Singularity.Flows.Proof.Wound.FiniteOrbitsPBasis
import Singularity.Flows.Proof.Wound.GoodBasis
import Singularity.Flows.Proof.Wound.GoodCoordinate
import Singularity.Flows.Proof.Wound.GoodFlow
import Singularity.Flows.Proof.Wound.GoodTransport
import Singularity.Flows.Proof.Wound.HasseKernel
import Singularity.Flows.Proof.Wound.HasseKernelChain
import Singularity.Flows.Proof.Wound.HasseKernelSetting
import Singularity.Flows.Proof.Wound.HasseKernelSubst
import Singularity.Flows.Proof.Wound.FlowOfAction
import Singularity.Flows.Proof.Wound.HomogeneousPderiv
import Singularity.Flows.Proof.Wound.ImmediateTransfer
import Singularity.Flows.Proof.Wound.InitialTransition
import Singularity.Flows.Proof.Wound.IntegralDisplacement
import Singularity.Flows.Proof.Wound.IntegralNormalBasis
import Singularity.Flows.Proof.Wound.InvarianceNear
import Singularity.Flows.Proof.Wound.Kernel
import Singularity.Flows.Proof.Wound.KernelChartDefs
import Singularity.Flows.Proof.Wound.KernelCoordinates
import Singularity.Flows.Proof.Wound.KernelLayer
import Singularity.Flows.Proof.Wound.KernelSplit
import Singularity.Flows.Proof.Wound.KernelSplitNorm
import Singularity.Flows.Proof.Wound.LeafAssembly
import Singularity.Flows.Proof.Wound.LeafBasis
import Singularity.Flows.Proof.Wound.LeafCompose
import Singularity.Flows.Proof.Wound.LeafDisc
import Singularity.Flows.Proof.Wound.LeafFactor
import Singularity.Flows.Proof.Wound.LeafFibre
import Singularity.Flows.Proof.Wound.LeafFibreExists
import Singularity.Flows.Proof.Wound.LeafRoute
import Singularity.Flows.Proof.Wound.LeafFibreLinear
import Singularity.Flows.Proof.Wound.LeafFibreUniversal
import Singularity.Flows.Proof.Wound.LeafEverywhere
import Singularity.Flows.Proof.Wound.ArtinSchreierShape
import Singularity.Flows.Proof.Wound.ArtinSchreierCriteria
import Singularity.Flows.Proof.Wound.ArtinSchreierRadii
import Singularity.Flows.Proof.Wound.ArtinSchreierDominant
import Singularity.Flows.Proof.Wound.ArtinSchreierConstruction
import Singularity.Flows.Proof.Wound.ArtinSchreierUniversal
import Singularity.Flows.Proof.Wound.LeafHomogeneous
import Singularity.Flows.Proof.Wound.LeafSteps
import Singularity.Flows.Proof.Wound.LeafEverywhereSteps
import Singularity.Flows.Proof.Wound.LeafDescent
import Singularity.Flows.Proof.Wound.LeafTower
import Singularity.Flows.Proof.Wound.LeafTransfer
import Singularity.Flows.Proof.Wound.Levels
import Singularity.Flows.Proof.Wound.LimitBasis
import Singularity.Flows.Proof.Wound.LimitTransition
import Singularity.Flows.Proof.Wound.LineFlow
import Singularity.Flows.Proof.Wound.LinearPartUpdate
import Singularity.Flows.Proof.Wound.MatrixDistance
import Singularity.Flows.Proof.Wound.MaxPivot
import Singularity.Flows.Proof.Wound.MaximalImmediate
import Singularity.Flows.Proof.Wound.LineFlowExists
import Singularity.Flows.Proof.Wound.MonicBasis
import Singularity.Flows.Proof.Wound.NoJump
import Singularity.Flows.Proof.Wound.NormalForm
import Singularity.Flows.Proof.Wound.OrbitTransfer
import Singularity.Flows.Proof.Wound.PBasisOrthogonal
import Singularity.Flows.Proof.Wound.PIndepAlgebraic
import Singularity.Flows.Proof.Wound.PowRootField
import Singularity.Flows.Proof.Wound.PowVarExpansion
import Singularity.Flows.Proof.Wound.PowVarDecomposition
import Singularity.Flows.Proof.Wound.PowVarLinearPart
import Singularity.Flows.Proof.Wound.PowVarSubst
import Singularity.Flows.Proof.Wound.PthPowerCancel
import Singularity.Flows.Proof.Wound.RadicialFibre
import Singularity.Flows.Proof.Wound.PthPowerSpan
import Singularity.Flows.Proof.Wound.PthPowerNormalForm
import Singularity.Flows.Proof.Wound.PthRootChart
import Singularity.Flows.Proof.Wound.PthRootRemainder
import Singularity.Flows.Proof.Wound.RadiusSubst
import Singularity.Flows.Proof.Wound.RadiusTransfer
import Singularity.Flows.Proof.Wound.RadiusLift
import Singularity.Flows.Proof.Wound.RadiusSymm
import Singularity.Flows.Proof.Wound.RadiusFinite
import Singularity.Flows.Proof.Wound.LevelConj
import Singularity.Flows.Proof.Wound.LevelInverse
import Singularity.Flows.Proof.Wound.LevelPrefix
import Singularity.Flows.Proof.Wound.RecentreValue
import Singularity.Flows.Proof.Wound.RecentreTranslate
import Singularity.Flows.Proof.Wound.RecentreChain
import Singularity.Flows.Proof.Wound.RecentreBounded
import Singularity.Flows.Proof.Wound.RecentredFibre
import Singularity.Flows.Proof.Wound.FibreHomogeneity
import Singularity.Flows.Proof.Wound.FibrePermuteRecentre
import Singularity.Flows.Proof.Wound.FibrePermuteBase
import Singularity.Flows.Proof.Wound.FibrePermuteNorm
import Singularity.Flows.Proof.Wound.ReducedCoeff
import Singularity.Flows.Proof.Wound.ResidueTaylor
import Singularity.Flows.Proof.Wound.RootStabilizer
import Singularity.Flows.Proof.Wound.Sections
import Singularity.Flows.Proof.Wound.SeparableClosureLift
import Singularity.Flows.Proof.Wound.SeparableHom
import Singularity.Flows.Proof.Wound.SeparableLocus
import Singularity.Flows.Proof.Wound.SeparableTransfer
import Singularity.Flows.Proof.Wound.SeriesPBasis
import Singularity.Flows.Proof.Wound.SpanEquations
import Singularity.Flows.Proof.Wound.Specialize
import Singularity.Flows.Proof.Wound.Splitting
import Singularity.Flows.Proof.Wound.TangentAction
import Singularity.Flows.Proof.Wound.TangentFix
import Singularity.Flows.Proof.Wound.TangentIsometry
import Singularity.Flows.Proof.Wound.TangentResidue
import Singularity.Flows.Proof.Wound.SplittingCore
import Singularity.Flows.Proof.Wound.SplittingRadii
import Singularity.Flows.Proof.Wound.Stabilizer
import Singularity.Flows.Proof.Wound.StabilizerDescent
import Singularity.Flows.Proof.Wound.StartArcs
import Singularity.Flows.Proof.Wound.StartArcsMv
import Singularity.Flows.Proof.Wound.StartDataExists
import Singularity.Flows.Proof.Wound.StartPin
import Singularity.Flows.Proof.Wound.TaylorDeterminant
import Singularity.Flows.Proof.Wound.TaylorExpansion
import Singularity.Flows.Proof.Wound.TensorMonomial
import Singularity.Flows.Proof.Wound.TowerOrbitPairs
import Singularity.Flows.Proof.Wound.TowerOrbitLevels
import Singularity.Flows.Proof.Wound.TowerOrbitFields
import Singularity.Flows.Proof.Wound.TowerFiniteOrbits
import Singularity.Flows.Proof.Wound.Towers
import Singularity.Flows.Proof.Wound.UnitGaussPoint
import Singularity.Flows.Proof.Wound.UnitSubstitution
import Singularity.Flows.Proof.Wound.VirtualFibre
import Singularity.Flows.Proof.Wound.VirtualPBasis

/-!
# Wound frames in the proof of Statement F

Part of the plan for Statement F (issue #1434) on wound frames and line flows. The `p`-th root chart of item F35 (a), which turns a series whose linear coefficient bounds its partial derivatives into a `p`-th power after a unimodular coordinate change and the substitution `X_i ↦ X_i^p`, is in `Proof/Wound/PthRootChart.lean`. The `p`-th powers along a field generated by a `p`-th root, the linear part of `X_i ↦ X_i^p`, and the transfer of a contractive fibre along such a field by an integral substitution are in `Proof/Wound/PowVarLinearPart.lean`. The expansion of a series in the powers of `r X_i + V` with bounded coefficients, and the integral substitution that takes a `p`-th root `W` under an isometric embedding after `X_i ↦ X_i^p`, are in `Proof/Wound/PowVarExpansion.lean`. The `p`-th power normal form `f(c) = a X_i + G^p`, reached from the same hypotheses on `f` by an integral coordinate change with an integral inverse and a linear part of determinant `1`, is in `Proof/Wound/PthPowerNormalForm.lean`. The hypothesis of that chart for a homogeneous series, that every coefficient of every partial derivative is bounded by the largest linear coefficient, is proved in `Proof/Wound/HomogeneousPderiv.lean`. The splitting of a bounded series along an integral coordinate change followed by `X_i ↦ X_i^p`, into `p` bounded pieces times the powers `X_i^a` with `a < p`, and the bound of each coefficient of a series by a coefficient of its image, are in `Proof/Wound/PowVarDecomposition.lean`. The degree one coefficients of a ring map to power series as derivations along its constant term, and the invertibility of the linear part after one member of a separating family is replaced by a `p`-th root, are in `Proof/Wound/LinearPartUpdate.lean`. The degree one coefficients of a ring map to power series as derivations along its constant term, and the invertibility of the linear part after one member of a separating family is replaced by a `p`-th root, are in `Proof/Wound/LinearPartUpdate.lean`. The extension of a universal fibre along a `p`-th root, with a separating basis, an integral substitution without constant terms relating the two fibres, and coefficient domination under that substitution, is in `Proof/Wound/RadicialFibre.lean`. Line flows of item F35 (b), flows that move a point along a line in given coordinates, with their restrictions to lines through the origin and the orbit of the origin, are in `Proof/Wound/LineFlow.lean`. The split of the wound dichotomy (item F36) into line flows of the base field, a model from a visible flow and a separating flow from a flow that is not visible, with fibre systems, start data and the three assembly theorems, is in `Proof/Wound/DichotomySplit.lean`, and the line flows (LF) of the first part are constructed in `Proof/Wound/LineFlowExists.lean`. The split of item F41, frames that are not wound, by whether `(K, v)` has a good coordinate, with the flows from a good coordinate and the assembly theorem, is in `Proof/Wound/GoodCoordinate.lean`. The transport of a separating flow back along an isometric ring isomorphism, used for the flows from a good coordinate, is in `Proof/Wound/GoodTransport.lean`. The flows from a good coordinate are proved in `Proof/Wound/GoodFlow.lean`, so item F41 now reduces to `FlowOfNotWoundNoGood`. The split of item F33, that frames at the end of the descent are not wound, into an integral class from a wound frame, finitely many residue classes on the orbits of the values of that class, and a generic point reached by an automorphism preserving tangent norms, with the assembly theorem, is in `Proof/Wound/EndSplit.lean`. The separating transcendence basis through a good coordinate, a finite set `S` in a finitely generated `M` such that `{y} ∪ S` is a transcendence basis of `K` over a perfect `k` and `K` is separable over `k(y, S)`, is in `Proof/Wound/GoodBasis.lean`. The bound on wound transporters, that a lower unitriangular matrix carrying the span of one embedding of a wound set of polynomials onto the span of another has integral entries, is stated with its inputs in `Proof/Wound/Defs.lean`, which proves the bound from the inputs. The inputs that an anisotropic additive polynomial has only the zero kernel on polynomials without constant term and that its cocycles are coboundaries (item F32b-B) are proved in `Proof/Wound/Kernel.lean` and `Proof/Wound/Cocycle.lean`. The input that a nonzero additive polynomial becomes, after an invertible additive change of variables, an additive polynomial with anisotropic principal part in some of the new variables (item F32b-B) is proved in `Proof/Wound/NormalForm.lean`. The sections of characters of a unipotent tower used to split a character into an additive polynomial in other characters (item F32b-B), with the additive one variable polynomials and the tower assembled from a section and a kernel tower, are in `Proof/Wound/Sections.lean`. The first steps of the input that splits a character into an additive polynomial with anisotropic principal part in other characters (item F32b-C), the normal form step from a section of characters and a kernel tower and the case of a character vanishing where the first coordinate vanishes, are proved in `Proof/Wound/SplittingCore.lean`. The second case, where the character does not vanish on the subtower and its splitting there extends to the whole tower, the induction on the length that proves the input, and the bound on wound transporters from the four proved inputs, are in `Proof/Wound/Splitting.lean`. The input that an anisotropic principal part keeps the size of its arguments when a `p`-basis stays orthonormal (item F32b-B) is proved in `Proof/Wound/AnisotropicNorm.lean`. The generic point used for the finite orbits of wound stabilisers (item F32c), a point over an algebraically closed field with a transcendental coordinate at which every polynomial identity of an infinite family of points holds, is in `Proof/Wound/GenericPoint.lean`. The Artin-Schreier equations on discs of item F35 (c), with the splitting criterion and the obstruction for `y^p - π^(p-1) y = H(e₀ + T)` on a disc of radius `r`, are in `Proof/Wound/ArtinSchreierDisc.lean`. The exact splitting criterion of item F35d (a) for `p`-reduced series, the invariance of splitting under `y ↦ y + g`, and the fact that the splitting radii form an interval are in `Proof/Wound/SplittingRadii.lean`. The equations of the span of a set of polynomials over every algebra, which carry membership in the span to the generic point and back by slices, are in `Proof/Wound/SpanEquations.lean`. The input that gives a character of a unipotent tower vanishing on the stabilizer of a wound span, built from a reduced echelon basis of the span, is proved in `Proof/Wound/Stabilizer.lean`. The finite orbits of wound stabilisers over an algebraically closed field (item F32c), derived from the bound on wound transporters, are in `Proof/Wound/FiniteOrbits.lean`. The first parts of the finite orbits over a field with a finite `p`-basis (item D3-a of the split of item F33) are in three files. `Proof/Wound/OrbitTransfer.lean` has generic points avoiding a hypersurface and the transfer of polynomial identities to a larger field of coefficients, also through a division. `Proof/Wound/BaseBound.lean` has the bound on wound transporters over the Hahn field of a field with a finite `p`-basis. `Proof/Wound/Cramer.lean` writes the matrix of an automorphism on generators of a subfield as a rational function of its matrix on generators of the field. `Proof/Wound/GenericTransporter.lean` takes a generic point of a family of such rational matrices that are lower unitriangular and stabilize a wound span, and bounds the entries of the matrix at that point by `1`. `Proof/Wound/OrbitResidue.lean` has the residue steps that bound an orbit once such a point is found: polynomials over `k₁` at elements of absolute value at most `1` and their residues, roots of polynomials with a unit leading coefficient, and the fact that a lower unitriangular matrix stabilizing the relations of `x` keeps the nonvanishing at `x`. `Proof/Wound/OrbitLift.lean` lifts the polynomial relations that hold at `(A(s) x, s e)` for every member `s` of the family to the generic point, and computes the residue of the lifted point. `Proof/Wound/FiniteOrbitsPBasis.lean` proves item D3-a: over a field `k₁` with a finite absolute `p`-basis, maps acting on wound generators `x` by lower unitriangular matrices over `k₁` and on generators `e` by matrices over an algebraically closed `κ` have finite orbits on the `e_i`. The generic Galois theory of the θ step of item F33, the subgroup of all lifts of a group of automorphisms of a field to an algebraic closure, the finite index of the stabilizer of a root of a polynomial whose coefficients the group fixes, and the passage from finite orbits of that stabilizer to finite orbits of the group, is in `Proof/Wound/RootStabilizer.lean`. The input on towers and monic triangular bases, with monomial orders increasing on the variables, the tower of all lower unitriangular matrices and its subtowers, is proved in `Proof/Wound/Towers.lean` and `Proof/Wound/MonicBasis.lean`.

The `p`-basis pin of start data (re-cut item R6), that the images of an orthonormal `p`-basis of the tangent field, or of the base field, together with the start point form an orthonormal `p`-basis of the start field, or of the closure of the values on series over the base field, is in `Proof/Wound/StartPin.lean`. The existence of start data (`ExistsStartData`), built on the closure of the values of an isometric evaluation of series over a large valued field, with the `p`-basis of the pin and its Taylor map, is proved in `Proof/Wound/StartDataExists.lean`. Unit substitutions of universal fibres (item R4 step E), integral substitutions without constant terms with an integral inverse, which keep a universal fibre universal and, over an algebraically closed field, place a value at most a coefficient in absolute value into a coefficient through a shear, are in `Proof/Wound/UnitSubstitution.lean`. Base change of universal fibres along isometric maps, the volume inequality and equality for contractive fibres, and the values, translates and recentring automorphisms of contractive fibres at points of the open unit polydisc are in `Proof/Wound/RecentredFibre.lean`. The homogeneity of universal fibres (`UniversalFibreIsHomogeneous`) over a large valued field, that the Jacobian of the linear part has constant absolute value and that every translate by a point of the open unit polydisc is a universal fibre reached by a unit polydisc automorphism, is proved in `Proof/Wound/FibreHomogeneity.lean`. The reduction of the existence of fibre systems (`ExistsFibreSystem`) to universal fibres, the displacement bound and integral displacement is in `Proof/Wound/FibreSplit.lean`. The inputs of the leaf route to universal fibres and the displacement bound, leaf discs of the quotient coordinates over the orbit of a line flow, integral displacement on the model field and the extension of universal fibres from the model field to the field, are stated in `Proof/Wound/LeafDisc.lean`. The steps of the leaf route that turn a leaf disc into a universal fibre of the model field and carry it to the field, the leaf substitution of the virtual coordinates, its values on the base members, its universality for a leaf basis and the displacement of the carried fibre, are stated in `Proof/Wound/LeafFibre.lean`. That the leaf substitution of the virtual coordinates is a map of `k`-algebras on the model field, and that it sends each base member `t_m`, `m < j`, to the constant `η(t_m)`, is proved in `Proof/Wound/LeafFibreExists.lean`. That this map sends the last base member `t_j` to `η(t_j) + λ A(Z_0)` (`LeafFibreMovesLastBase`), that it is a contractive fibre over the base field at level `j`, and that its linear part on a leaf basis is invertible, is proved in `Proof/Wound/LeafFibreLinear.lean`. That the leaf fibre is a universal fibre under integral displacement on the model (`LeafFibreUniversal`), because every contractive fibre that moves `t_j` by at most the speed factors through it, is proved in `Proof/Wound/LeafFibreUniversal.lean`. That a fibre of the field which carries the leaf fibre by an integral substitution that does not shrink coefficients moves the last base member by at least the speed is proved in `Proof/Wound/CarriedFibre.lean`. The assembly of the leaf route, which turns leaf discs, integral displacement on the model or arcs that force overconvergence, the statements on leaf fibres and the extension of fibres to the field into fibre systems, universal fibres and the displacement bound, is in `Proof/Wound/LeafAssembly.lean`. That a fibre of the field which carries the leaf fibre by an integral substitution that does not shrink coefficients moves the last base member by at least the speed is proved in `Proof/Wound/CarriedFibre.lean`. The assembly of the leaf route, which turns leaf discs, integral displacement on the model or arcs that force overconvergence, the statements on leaf fibres and the extension of fibres to the field into fibre systems, universal fibres and the displacement bound, is in `Proof/Wound/LeafAssembly.lean`. The same route with the proved leaf fibre steps discharged, which leaves leaf discs, integral displacement on the model or arcs that force overconvergence, the extension of fibres to the field, `LeafFibreMovesLastBase` and `LeafFibreUniversal` as inputs, is in `Proof/Wound/LeafRoute.lean`. The reduction of integral displacement on the model to arcs that force overconvergence, an integral disc on which the factorisation of the base map moves the last base member by more than the speed making the line flow overconvergent, is in `Proof/Wound/ArcDisplacement.lean`. That integral displacement on the model field gives integral displacement, because a contractive fibre of the field restricts to one of the model field, which contains the last base member, is proved in `Proof/Wound/IntegralDisplacement.lean`. The inputs from which leaf discs are built along the Artin-Schreier tower of the quotient coordinates, the universal Artin-Schreier solution after recentring when only finitely many sets of splitting radii occur, finite orbits of the flat tower and the homogeneity of the base map at every level, are stated in `Proof/Wound/LeafTower.lean`. The homogeneity of the base map at every level (`BaseMapHomogeneousAtLevels`), from the translates of the expansion of the model by a point of the open unit polydisc, is proved in `Proof/Wound/LeafHomogeneous.lean`. The tower of the quotient coordinates with nonzero Artin-Schreier parameters and the translation pairs `(g, c)` used for finite orbits of the flat tower, whose pullbacks `g⁻¹(f(X + c))` compose as pairs, take values at translated points and fix the base map for homogeneity pairs, are in `Proof/Wound/TowerOrbitPairs.lean`. That a pair whose pullback fixes the base map sends each quotient coordinate to a series in the quotient coordinates, and that a pair and its inverse with this property descend through the tower to a unit polydisc automorphism, the level clause of `PreservesTower`, are in `Proof/Wound/TowerOrbitLevels.lean`. The fields `K(Z)` of the levels of an admissible tower inside the field of fractions `K` of the bounded series, with `K` a finite separable extension of the field of the composite and a bounded series whose image lies in the field of a level being a series in that level, are in `Proof/Wound/TowerOrbitFields.lean`. Finite orbits of the flat tower (`TowerFiniteOrbits`), from the pullbacks of translation pairs extended to the field of fractions and the finitely many intermediate fields over the field of the quotient coordinates, are proved in `Proof/Wound/TowerFiniteOrbits.lean`. The formal part of leaf discs, that the Artin-Schreier substitution is injective on series without constant terms and that a leaf disc follows from the formal data and the integrality of the solution `θ = B(f)`, is in `Proof/Wound/LeafFactor.lean`. That the composition of integral series without constant terms that have coefficients of absolute value `1` has one, the linear coefficient of a composition, and the leaf discs of the identity family and of a unit polydisc automorphism with an integral inverse, are in `Proof/Wound/LeafCompose.lean`. That leaf discs compose, and that an Artin-Schreier leaf of one coordinate of a curve gives the leaf disc of the Artin-Schreier step on that coordinate, are in `Proof/Wound/LeafSteps.lean`. The coordinates `β_m` of a disc on the orbit of the origin under a line flow, and the fact that over a state frame two families without constant terms on which every `β_m` of a level takes the same value are equal, are in `Proof/Wound/LeafTransfer.lean`. That an Artin-Schreier leaf follows from an integral series `q` with `q(e) = T^p - γ T`, `|γ| ≤ 1`, and a solution of the form `y = π (g(e) + ρ T)` with `g` bounded, the shape used for the universal Artin-Schreier solution, is in `Proof/Wound/ArtinSchreierShape.lean`. The coefficient criteria for `Z^p - Z = b`, a solution with `|Z_m| r^m → 0` when every `|b_n| r^n` with `n ≥ 1` is below `1` and none when `D = |b_1| r ≥ 1` and `|b_(p^i)| r^(p^i) < D^(p^i)`, and the reduction `F = g^p - g + G` of a bounded series with `|G_(pn)| ≤ B`, are in `Proof/Wound/ArtinSchreierCriteria.lean`. That after a reduction `H = π^p (g^p - g + G)` the equation `y^p - π^(p-1) y = H(c + T)` splits on a disc exactly when `Z^p - Z = G(c + T)` does, and that the splitting radii at a point `c` where one exponent `m` dominates `|G_n| |c|^n` are the `r` with `0 < r < |c| / M` for `M = |G_m| |c|^m`, is in `Proof/Wound/ArtinSchreierRadii.lean`. That when only finitely many sets of splitting radii occur on the open unit disc and the equation does not split at `0`, the linear coefficient of the reduction is larger than `B` and than every other `|G_n|`, is in `Proof/Wound/ArtinSchreierDominant.lean`. The integral inverse of an integral series with linear coefficient `1`, and the construction from a dominant linear coefficient of the data `q`, `e`, `y`, `γ` and `ρ` of the shape in `Proof/Wound/ArtinSchreierShape.lean`, are in `Proof/Wound/ArtinSchreierConstruction.lean`. The proof of the universal Artin-Schreier solution `Singularity.Model.ArtinSchreierUniversal`, an integral solution with `e = X` when the equation splits at the origin on every disc of radius below `1` and a leaf of the constructed shape at every point otherwise, is in `Proof/Wound/ArtinSchreierUniversal.lean`. That integral substitutions and isometric automorphisms keep the radius of convergence of a series, that solutions of `y^p - π^(p-1) y = G` on a disc of radius `r < 1` have norm below `1` there, and that isometric automorphisms keep the splitting radii, is in `Proof/Wound/RadiusSubst.lean`. That substituting the composite of an admissible tower is injective on bounded series, and that a pair preserving a tower conjugates each step and the factor of the base map by the automorphisms of the levels, is in `Proof/Wound/LevelConj.lean`. The automorphisms of all levels of a preserved tower, which conjugate the levels, the steps, the prefixes of the tower and the factor of the base map, are in `Proof/Wound/LevelPrefix.lean`. Pointed inverses and inverse families of automorphisms of the closed unit polydisc, their injectivity on the open unit polydisc, and the rescaled series `f(ρT)` of series in one variable that converge on a smaller disc, used to compare splitting radii at two points, are in `Proof/Wound/LevelInverse.lean`. The transport of a leaf at every point between two points `c₀` and `c` along an isometric automorphism `g` and automorphisms of the closed unit polydisc that conjugate the family and fix `β` up to `g`, which writes the moved disc `τᵢ(g(u(c₀ + g⁻¹(z)))) - u(c)` as the leaf recentred at `c` applied to an integral series `θ`, is in `Proof/Wound/RadiusTransfer.lean`. That every splitting radius of the coordinate `u_a` of such a leaf at `c` is a splitting radius at `c₀` when the `i`-th step of the tower is Artin-Schreier in the coordinate `a`, with the bound `|y| < 1` for roots of `y^p - π^(p-1) y = x` with `|π| < 1` and `|x| < 1`, is in `Proof/Wound/RadiusLift.lean`. That the splitting radii of such a leaf at `c` and at `c₀` are equal, by inverting the conjugation, is in `Proof/Wound/RadiusSymm.lean`. That over an algebraically closed spherically complete field the composite of an admissible tower maps the open unit polydisc onto itself, and that with finitely many orbits of the pairs preserving the tower the splitting radii of such a leaf take finitely many values over the open unit disc, is in `Proof/Wound/RadiusFinite.lean`. The values of the recentred series `H(c + T)` on the open unit disc, and the values of a series `f` at `τ(g(x))` when `f ∘ τ = g(f)` for an isometric automorphism `g`, are in `Proof/Wound/RecentreValue.lean`. That the recentred series `H(c + T)` is the translate of `H` at `c`, and the translates `F_m(x + X) - F_m(x)` of a family of series at a point of the open unit polydisc, are in `Proof/Wound/RecentreTranslate.lean`. The chain rules for recentring and translating, `(Z(u))_c = Z_(u(c))(u_c)`, `(A(B))_c = A_(B(c))(B_c)` and `(Z(S))_x = Z_(S(x))(S_x)`, are in `Proof/Wound/RecentreChain.lean`. Recentring of bounded series, which is additive, commutes with constant factors and fixes `T`, is multiplicative on integral series, commutes with `f ↦ f^p - a f` in characteristic `p` and satisfies the chain rule `(A(B))_c = A_(B(c))(B_c)` for `A` bounded, is in `Proof/Wound/RecentreBounded.lean`. The transport of the orbit `U` of the origin under a line flow of flat level data by a pair `(g, τ)` with `β ∘ τ = g(β)`, that `τ(g(U(s₀ + z))) = U(s + ε g(z))` with `ε = g(λ) / λ`, on points and for the recentred orbit as series, is in `Proof/Wound/OrbitTransport.lean`. That virtual coordinates are a universal fibre over `k` for a separating transcendence basis, and that every contractive fibre factors through them, is in `Proof/Wound/VirtualFibre.lean`. That the linear parts of virtual coordinates span, and that an invertible linear part gives a `p`-basis, is in `Proof/Wound/VirtualPBasis.lean`. That the subfield of a model at level `j + 1` is finitely generated and has a separating leaf basis `t_j, y_1, ..., y_{n-j-1}` over the base field, with an invertible fibre matrix, is in `Proof/Wound/LeafBasis.lean`. The base bound, that a flow of the base field whose coefficients on its orthonormal `p`-basis are at most `c ≤ 1` has all coefficients at most `c` times the absolute value, and the expansion lemma, that a ring map close to an isometric map `κ` of the base field is the value of the Taylor map pushed along `κ`, are in `Proof/Wound/ArcExpansion.lean`. Unit Gauss points for row 3 of the overconvergence step (O'), points at distance `1` from the closed unit disc where a polynomial takes its Gauss norm of radius `1` about every centre of the disc, with the continuity of Gauss norms in the radius and generic points on circles where finitely many polynomials reach their centred Gauss norms, are in `Proof/Wound/UnitGaussPoint.lean`. The Frobenius bound, that coefficients of a contractive fibre at exponents not divisible by `p^N` are at most the distance to `B ⊔ k(K^(p^N))`, and that the speed of a line flow is at most the distance from the last base member to the field generated by `K'^p` and the base field, is in `Proof/Wound/FrobeniusBound.lean`.

That each kind of step of the tower keeps a leaf at every point of the open unit disc, the identity, a composition of two steps, an automorphism with an integral inverse and an Artin-Schreier step with a leaf at every point, is in `Proof/Wound/LeafEverywhereSteps.lean`. That the universal Artin-Schreier solution gives a leaf disc of the quotient coordinates (`existsLeafDisc_of_tower`), by induction along the tower with finitely many sets of splitting radii at each Artin-Schreier step, is in `Proof/Wound/LeafDescent.lean`.

The partial fractions over the residue classes of the closed unit disc used for the removal of the poles in (O'), with the orthogonality of the principal part in the Gauss norm and the decomposition of a polynomial along all residue classes of its roots at once, are in `Proof/Wound/ClassFractions.lean`. Lemma R of the plan, that for an iterative flow of a valued field of characteristic `p` with coefficients bounded by the absolute value the reduced coefficients `Q_m = ∑_(k ≤ N) (ψ_(p^k m) G)^(p^(N - k))` with `m` prime to `p` satisfy `|Q_m| ≤ |Q_1|`, for every such flow and for line flows, is in `Proof/Wound/ReducedCoeff.lean`. The flow map of a line flow (item A3), the Hasse-Schmidt map `f ↦ f(φ)` of the series in the base variables, with its coefficients, its iterativity and the intertwining with the flow of the base field, is in `Proof/Wound/FlowMap.lean`. The kernel layers of a line flow (item A3), the series killed by the coefficients `θ_m` of the flow map for `0 < m < p^k`, with the derivation `θ_(p^k)` of the kernel of level `k` and its vanishing `p`-th power, are in `Proof/Wound/FlowKernel.lean`. The facts on the closed unit polydisc for one layer of the kernel coordinates of a line flow (item A3), the substitution `X_a ↦ X_a^p` with its partial derivative and its sup norm, the automorphisms `(X_0, Φ)` whose linear part is lower unitriangular, the chain rule for `θ_(p^k)` on the kernel of level `k` and the projection `Σ_(i<p) (-y)^i E^i f / i!` killed by `θ_(p^k)`, are in `Proof/Wound/KernelLayer.lean`. The kernel coordinates of a line flow (item A3), the kernel field `M_k` of the `x ∈ K'` with `ψ_m(x) = 0` for `0 < m < p^k` and the layers, orthonormal `p`-bases of `M_k` whose Taylor series give coordinates of the kernel of level `k` of the flow map, are in `Proof/Wound/KernelCoordinates.lean`.

The generic form of the kernel layers (item F36, rule R1a), for an iterative Hasse-Schmidt map `θ` of the series in `d` variables in the layer setting, where `θ` fixes the constants, is iterative and lowers orders by at most `m` under `θ_m`, is in four files, and `Proof/Wound/FlowKernel.lean` and `Proof/Wound/KernelLayer.lean` take its results for the flow map of a line flow. The substitution `X_a ↦ X_a^p` on the closed unit polydisc with its partial derivative, the automorphisms `(X_0, Φ)` whose linear part is lower unitriangular, and the projection `Σ_(i<p) (-y)^i E^i f / i!` killed by a derivation `E` with `E^p = 0` and `E y = 1` are in `Proof/Wound/HasseKernelSubst.lean`. The layer setting, the kernel of level `k`, the derivation `θ_(p^k)` of that kernel and its vanishing `p`-th power are in `Proof/Wound/HasseKernelSetting.lean`. The Leibniz rule and the chain rule for `θ_(p^k)` on the kernel of level `k`, and the projection killed by `θ_(p^k)`, are in `Proof/Wound/HasseKernelChain.lean`. The integral bounds on the closed unit polydisc and one layer of the kernel coordinates, from coordinates of the kernel of level `k` to coordinates of the kernel of level `k + 1`, are in `Proof/Wound/HasseKernel.lean`.

The flow of a line flow from a point of the open unit polydisc, and the truncations in each variable with cleared denominators with their values and their distance to the value of the series, used for the removal of the poles in (O'), are in `Proof/Wound/FlowPoint.lean`. The solutions on an annulus near a unit Gauss point, obtained from the cleared truncations by continuity of the Gauss norm in the radius and Newton's method at a generic point of a circle, are in `Proof/Wound/AnnulusNewton.lean`.

The matrix calculus of the canonical subgroup of item F41 (S9), with bands and levels of unipotent matrices, the key order on positions and the spans carried by linear substitutions, is in `Proof/Wound/Levels.lean`. The members of bounded total degree of an ideal, whose spans after a change of coefficients are the members of bounded degree of the extended ideal, so that a matrix carrying the ideal carries them, are in `Proof/Wound/CarriedDegree.lean`.

The separable ring maps of fields used to compare the canonical subgroup of item F41 (S9) across extensions of the residue field, with the separable algebraic and surjective cases and the infinitude of separably closed fields, are in `Proof/Wound/SeparableHom.lean`.

The extension of a ring map `T : κ → E` that carries a finite absolute `p`-basis to a finite absolute `p`-basis to a separable ring map of the separable closures, with the stability of absolute `p`-bases under separable algebraic extensions, is in `Proof/Wound/SeparableClosureLift.lean`.

Woundness along a ring map of fields that carries a finite absolute `p`-basis into a finite absolute `p`-basis (item D3-b of the split of item F33), from the bound on wound transporters over the Hahn field of a separable closure, is in `Proof/Wound/SeparableTransfer.lean`.

The algebraic independence over a perfect subfield of a finite family whose monomials with exponents below `p` are linearly independent over the `p`-th powers, input SEP-AI of item F33, is in `Proof/Wound/PIndepAlgebraic.lean`.

The coefficient matrices of curves used for the canonical subgroup of item F41 (S9), with the coefficient of `t` of products and inverses, rescaling, conjugation by constant matrices, additive curves and the Frobenius lemma, are in `Proof/Wound/CurveCoeff.lean`.

The descent of stabilizers of the canonical subgroup of item F41 (S9) along injective ring maps, with the inverses of lower unitriangular stabilizers over a domain and the inverse of an invertible carrying matrix, is in `Proof/Wound/StabilizerDescent.lean`.

The roots of separable polynomials under specialisation used for the canonical subgroup of item F41 (S9), an extension of a ring map into a separably closed field to polynomials that kills the relations of a primitive element, is in `Proof/Wound/Specialize.lean`. The same file specialises a point with coordinates in a separable extension of a separably closed field `κ` to a point of `κ` that keeps its relations and a given nonvanishing.

The specialisation of stabilizing curves for the canonical subgroup of item F41 (S9), from a curve over `E[t]` stabilizing the image of `J` under a separable map of a separably closed field `κ` to a curve over `κ[t]` stabilizing `J` that keeps a nonzero coefficient, the zero coefficients, the constant term `1`, the level and the degree bounds, is in `Proof/Wound/CurveSpecialize.lean`.

The level data of the stabilizing curves for the canonical subgroup of item F41 (S9), the largest level `r` of a nontrivial curve over a separably closed field `κ` and the least degree `d` of the `r`-th subdiagonal at that level, with the bounds that a curve of level `r + 1`, or of level `r` with smaller degree, over any separable map is `1`, are in `Proof/Wound/CurveLevel.lean`.

The additivity of bounded curves for the canonical subgroup of item F41 (S9), that a curve over a separable map to an infinite field bounded by the level data satisfies `c(t + y) = c(y) c(t)`, so is additive, and is `1` when its coefficient of `t` vanishes, is in `Proof/Wound/BoundedCurve.lean`.

The curve of maximal pivot of the canonical subgroup of item F41 (S9), a bounded curve over a separably closed field whose first nonzero coefficient of `t` below the diagonal comes last in the key order, normalised to `1` there, with the maximality over every separable map, is in `Proof/Wound/MaxPivot.lean`.

The `p`-basis of the residue of a Gauss frame in item F41 (S9), that over a perfect field `κ` of characteristic `p` the variables are a `p`-basis of `κ[[X]]` and the elements `c_i + X_i` are a `p`-basis of its fraction field, is in `Proof/Wound/SeriesPBasis.lean`.

The residue `res(K') → κ[[Y]]` of the Taylor map of an orthonormal `p`-basis `z` of a subfield `K'` in item F33, which sends `z̄_i` to `z̄_i + Y_i` and over a perfect residue field keeps a `p`-basis, with the passage of a `p`-basis to a subfield generated by a perfect field and the image of a field with a `p`-basis, is in `Proof/Wound/ResidueTaylor.lean`.

The residue `res(K') → κ[[X]]` of the Taylor map of the base field of a tangent setting in item F33, step E2 (ii), with its constant terms and its values on the `p`-basis, is in `Proof/Wound/TangentResidue.lean`.

The tangent action of item F33, step E2 (i): an automorphism of `P` that preserves tangent norms acts on the combinations `∑_a c_a Φ(h_a)` by `∑_a g(c_a) Φ(h_a)` and keeps their sup norm, through the map `P ⊗_k K → P[[X]]`, is in `Proof/Wound/TangentAction.lean`.

For item F33, an isometric automorphism of `P` over `k` that fixes `η(K)` pointwise preserves tangent norms, an ingredient of the tangent-norm adapter, in `Proof/Wound/TangentIsometry.lean`.

Orthogonality over `P₀` for step TRF-a of item F33, that the value of a polynomial over `P₀` in an orthonormal `p`-basis of `K'` is the largest value of a coefficient, and near fixed points of ring maps, that a ring map moving the constants by less than `B` and elements of value at most `1` by less than `1` moves polynomials in them by less than `B`, are in `Proof/Wound/PBasisOrthogonal.lean`.

Step TRF-a of item F33: for an orthonormal `p`-basis `z` of `K'` with `z_i = η(h_i)/c_i - 1` and `c_i ∈ P₀`, the Taylor series of a polynomial `f(z)` over `P₀` is a combination `∑_a c_a Φ(h_a)` that the tangent action of an automorphism trivial on the graded ring moves by less than `|f(z)|`, is in `Proof/Wound/TangentFix.lean`.

The substitution of a curve used for the lift of an additive curve in item F41, the ring map `X_a ↦ ∑_l δ_{al}(t) X_l` whose coefficients are the Hasse maps of the curve, with the ideals preserved by the Hasse maps of a stabilizing curve and the iteration rule of an additive curve, is in `Proof/Wound/CurveSubst.lean`.

The criterion of step SEP-Z of item F33 that the linear parts of a Taylor map detect orthonormal `p`-bases, that is, a family `z` with `|z_a| ≤ 1` whose matrix of coefficients of `Y_b` in `tay(z_a)` has a determinant of absolute value `1` is an orthonormal `p`-basis, with `p`-independence from derivations with an invertible matrix and the fact that a Taylor map is constant on a perfect subfield, is in `Proof/Wound/TaylorDeterminant.lean`.

The residues in `E_Y` of bounded series in item F33, step SEP-Z2a, with the orthogonality of the variables for the sup norm, the residue map on series of sup norm at most `1`, the `p`-independence of the residues of the variables over `E_Y^p` and the fact that adding `p`-th powers keeps `p`-independence, is in `Proof/Wound/BoundedResidue.lean`.

The lower bounds for `p`-th power combinations from the tensor norm in item F33, step ZC-1, that a family orthogonal over `A` stays orthogonal against `N` when `A`, `B` and `N` satisfy the tensor norm condition, the bound for the quotient monomials `(τ/θ)^I` and the binomial change from `u^I` to `(u - 1)^I`, is in `Proof/Wound/TensorMonomial.lean`.

The canonical curves of item F41 (S9), one-parameter subgroups of the stabilizer of `J` with a pivot below the diagonal that are normalised by lower triangular twists carrying the image of `J` under one map to its image under another, with the twist on coefficients and as polynomials, are in `Proof/Wound/Canonical.lean`.

The descent of canonical curves of item F41 (S9), that a non-wound set of polynomials of bounded degree over a field of characteristic p has a canonical curve over the field itself, found over the separable closure and descended by Galois invariance, normalised along every map that lifts to a separable map of separable closures and along every map that keeps an absolute p-basis absolute, is in `Proof/Wound/CanonicalDescent.lean`.

The integral normal bases of step L5 of track T-B of item F33, normal bases whose members have coefficients of absolute value at most `1`, which exist for every finitely generated subspace and whose reductions form a normal basis of the initial reductions of a matrix and a set of polynomials, are in `Proof/Wound/IntegralNormalBasis.lean`.

The transition between two embeddings of a frame in step L5 of track T-B of item F33, that the substitution of `T₁(M) T₂(M)⁻¹` carries the image under `T₁` of the polynomials sent into the span of `I` by `M` into their image under `T₂` when `T₁` and `T₂` agree on the coefficients of `I`, with the base change of that subspace, is in `Proof/Wound/InitialTransition.lean`.

The limit of that transition in step L5 of track T-B of item F33, that for sequences of embeddings `T₁ n` and `T₂ n` with bounded transitions the limit transition in the rescaled ultralimit carries the image of the initial reductions under the first residue lift into the span of their image under the second, with the pivot identity over the growth subring, is in `Proof/Wound/LimitTransition.lean`.

The frame over an étale extension of item F33 (step ET), that a wound triangular frame is approximated to within distance `1` over an unramified extension `Kc (θ)`, is stated with the inputs of its proof in `Proof/Wound/EtaleDefs.lean`. The input on clopen sets of the tensor spectrum containing a separable locus, used only by the tensor norm step, is stated in `Proof/Wound/SeparableLocus.lean`. Its input on limit frames, that in a spherically complete field a sequence of lower triangular matrices with a fixed diagonal that is Cauchy for the normalized distance has a limit, is proved in `Proof/Wound/LimitFrame.lean`. Its input ET3 on maximal immediate extensions, that a valued field of characteristic `p` has a spherically complete isometric immediate extension, is proved in `Proof/Wound/MaximalImmediate.lean` through an isometric embedding into a Hahn field. For its input ET2, that a wound frame has a linear distance bound, the limit values of the rescaled ultralimit and the orthonormal `p`-bases obtained as limits of almost orthonormal `p`-bases are in `Proof/Wound/LimitBasis.lean`.

The distance of triangular matrices and the last step of the descent of a triangular frame from an immediate extension in track T-B of item F33, which turns a lower unitriangular correction over a subfield `K` that brings an approximation within less than `1` of the frame matrix into a lower triangular matrix over `K` with the same diagonal at distance at most `1`, are in `Proof/Wound/MatrixDistance.lean`.

The invariance of woundness under a change of frame at distance at most `1` of item ET4 of item F33, that lower triangular matrices with the same nonzero diagonal at distance at most `1` have initial reductions that are wound together, since the initial reductions of one are the image of those of the other under a lower unitriangular substitution over the residue field, is in `Proof/Wound/InvarianceNear.lean`.

The field generated by an intermediate field `B` and the `p`-th powers, whose elements are the finite sums `∑ bᵢ xᵢ ^ p` with `bᵢ ∈ B`, and the derivation that vanishes on a field containing every `p`-th power and sends a given element outside it to `1`, are in `Proof/Wound/PthPowerSpan.lean`.

When an extension keeps linear independence over the `p`-th powers, a relation `∑ bᵢ xᵢ ^ p = 0` divided by `p` gives `∑ μ(bᵢ) xᵢ = 0` for an additive `p`-th root `μ` of a linear form over the `p`-th powers, and an element whose `p`-th power is `∑ bᵢ xᵢ ^ p` with each `xᵢ` in an intermediate field `S ⊇ B` lies in `S`; these are in `Proof/Wound/PthPowerCancel.lean`.

The invariant of the construction of leaf discs along the tower, a leaf at every point of the open unit disc after recentring, with the leaf disc at the origin and the factor clause for discs in one variable, is in `Proof/Wound/LeafEverywhere.lean`.
Lines through an arc and injectivity on flat level data are in `Proof/Wound/ArcLine.lean`. Overconvergence of a line flow from a moving arc, through the coefficient bound on the Tate algebra side, is in `Proof/Wound/ArcBound.lean`.

The algebraic part of the Taylor map in base coordinates for item F36 (Vis), that substitution into a tuple of series with an invertible linear part can be cancelled and that a ring map into series over a ring `K = K^p[x]` is fixed by its constant terms and its values on elements whose divided derivatives of order one have a unit determinant, is in `Proof/Wound/FrobeniusDecomposition.lean`.

Taylor maps in base coordinates for item F36 (Vis), with their existence for bounded and integral base coordinates and their uniqueness over a perfect field, are in `Proof/Wound/TaylorExpansion.lean`.

The reduction of item F41 without a good coordinate (`FlowOfNotWoundNoGood`) to two open hypotheses on the curve setting of a level, small lifts on the unit ball (`SmallLiftsAtLevel`) and the approximation condition (`ApproxAtLevel`), through the canonical lift of the frame, the moved bound of the action at frame settings and restricted series lifts, is in `Proof/Wound/FlowOfAction.lean`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/
