/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Tower.Defs
import Singularity.Charts.Tower.Coeffs
import Singularity.Charts.Tower.HensCharts
import Singularity.Charts.Tower.Point
import Singularity.Charts.Tower.Maps
import Singularity.Charts.Tower.ValueBetween
import Singularity.Charts.Tower.GaussCalculus
import Singularity.Charts.Tower.ActionLift
import Singularity.Charts.Tower.ActionLiftSeries
import Singularity.Charts.Tower.LiftInputs
import Singularity.Charts.Tower.LiftNearOne
import Singularity.Charts.Tower.LiftData
import Singularity.Charts.Tower.LiftAction
import Singularity.Charts.Tower.ExistsActionLift
import Singularity.Charts.Tower.HenselMapTest
import Singularity.Charts.Tower.HenselMapInverse
import Singularity.Charts.Tower.HenselMapCalculus
import Singularity.Charts.Tower.Overconvergent
import Singularity.Charts.Tower.LogJacInf
import Singularity.Charts.Tower.LogJacTransfer
import Singularity.Charts.Tower.IsometricBall
import Singularity.Charts.Tower.PushAxioms
import Singularity.Charts.Tower.PushMoves
import Singularity.Charts.Tower.GaussFiberNear
import Singularity.Charts.Tower.OverChartBase
import Singularity.Charts.Tower.OverChartLifts
import Singularity.Charts.Tower.RestrictPt
import Singularity.Charts.Tower.PointContraction
import Singularity.Charts.Tower.LiftMove
import Singularity.Charts.Tower.LiftMoveCore
import Singularity.Charts.Tower.LiftMoveEq
import Singularity.Charts.Tower.ExistsPush
import Singularity.Charts.Tower.TowerData
import Singularity.Charts.Tower.TowerOfChartTower
import Singularity.Charts.Tower.ChartTower
import Singularity.Charts.Tower.ChartTowerA
import Singularity.Charts.Tower.CentredExtend
import Singularity.Charts.Tower.MonicRelation
import Singularity.Charts.Tower.TowerLevels
import Singularity.Charts.Tower.StableTower
import Singularity.Charts.Tower.InclusionEval
import Singularity.Charts.Tower.ThetaStage
import Singularity.Charts.Tower.ChartTowerUp
import Singularity.Charts.Tower.InclusionAgree
import Singularity.Charts.Tower.ChartTowerEq
import Singularity.Charts.Tower.ChartTowerTop
import Singularity.Charts.Tower.ThetaError
import Singularity.Charts.Tower.GroupLawPick
import Singularity.Charts.Tower.OverChartEventual
import Singularity.Charts.Tower.CorankDense
import Singularity.Charts.Tower.LevelChain
import Singularity.Charts.Tower.ChartTowerOf
import Singularity.Charts.Tower.MovedPt
import Singularity.Charts.Tower.TwistCoeff
import Singularity.Charts.Tower.TwistWordGauss
import Singularity.Charts.Tower.CloseWords
import Singularity.Charts.Tower.LevelData
import Singularity.Charts.Tower.LevelTop
import Singularity.Charts.Tower.LevelInv
import Singularity.Charts.Tower.LevelStep
import Singularity.Charts.Tower.LevelDataOf
import Singularity.Charts.Tower.LevelTwistWord
import Singularity.Charts.Tower.TowerOverChartOf

/-!
# The tower over monomial charts

This file imports the tower part of the proof of Statement C in `Singularity/Charts/Tower`.

* `Singularity.Charts.Tower.Defs`: transitivity of domination, properties of charts far enough up, chart subrings, centred points, and the evaluation of polynomial systems.
* `Singularity.Charts.Tower.Coeffs`: an element of `K(a)` of absolute value at most `1` lies in the ring of the product chart far enough up, and finite conjunctions of properties that hold far enough up.
* `Singularity.Charts.Tower.HensCharts`: an element of absolute value at most `1` of the henselization of `K(b)` lies in `H(C', b)` for every monomial chart far enough up.
* `Singularity.Charts.Tower.Point`: points of product charts, their centring tuple, their restriction to smaller charts, and the inclusion into `H(C, a)`.
* `Singularity.Charts.Tower.Maps`: inclusions of chart subrings, restriction of points of `K` to them, and the entries of `a` and the chart coordinates in the ring of a product chart.
* `Singularity.Charts.Tower.ValueBetween`: a subfield of rational rank at least `2` has the absolute value of one of its elements between any two radii.
* `Singularity.Charts.Tower.GaussCalculus`: for a Gauss pair `(a', a'')` of radius `1` over `K` and `c` in the ring of a monomial chart of `K`, the tuple `a' + a'' + c a' a''` is a Gauss tuple of radius `1` over `K`, and `a''` is one over `K(a')`.
* `Singularity.Charts.Tower.ActionLift`: lifts of Henselian point actions of `K` to chart rings along a monomial.
* `Singularity.Charts.Tower.ActionLiftSeries`: an action lift is, at the inclusion of `K`, a power series in the parameters on the closed unit polydisc, with coefficients in the closure of `K` tending to `0` and constant term the action at `0`; two lifts of the same action agree at the inclusion wherever both scaled points lie in the polydisc.
* `Singularity.Charts.Tower.LiftInputs`: overconvergent evaluation as a statement, the polynomial ring over a chart subring as a setting for the identity principle, injectivity of scaled Gauss points, and finitely many generators of a chart subring.
* `Singularity.Charts.Tower.LiftNearOne`: the value of a Henselian point action on an element is that element times a unit near `1` plus a Henselian function with residue `0` in scaled variables.
* `Singularity.Charts.Tower.LiftData`: generator data for the lift of a Henselian point action from a chart to a dominating chart, relations among the generators at admissible points, and the lift as a ring hom at each admissible point.
* `Singularity.Charts.Tower.LiftAction`: the lift from generator data is an action lift, with its value at scaled points, its residues and the unit field on monomials.
* `Singularity.Charts.Tower.ExistsActionLift`: a Henselian point action that keeps the graded data lifts from a monomial chart to every monomial chart far enough up along an adapted element of absolute value close to `1`.
* `Singularity.Charts.Tower.HenselMapTest`: the test points of a lift determine Henselian functions, a lift is a Henselian family, and two lifts of one action along a monomial ratio agree.
* `Singularity.Charts.Tower.HenselMapInverse`: a lift of a point action followed by a lift of an inverse action is the identity at admissible points.
* `Singularity.Charts.Tower.HenselMapCalculus`: Henselian maps on product charts, the statement of item B4.5a (identity at test points, lifts along a monomial ratio, inverse lifts) and its proof.
* `Singularity.Charts.Tower.Overconvergent`: overconvergent evaluation of Henselian functions on the closed unit polydisc, as a theorem.
* `Singularity.Charts.Tower.LogJacInf`: the chart constant of a monomial chart grows along domination, is positive for a full field, and comes arbitrarily close to `1` on dominating monomial charts.
* `Singularity.Charts.Tower.LogJacTransfer`: an isometric isomorphism of subfields keeps domination, logarithmic Jacobian matrices and the chart constant, and transferring a chart there and back gives it back.
* `Singularity.Charts.Tower.IsometricBall`: a point near an isometric embedding lifts from a regular local chart to a dominating monomial chart, with the bound given by the chart constant and the log Jacobian determinant (item BL).
* `Singularity.Charts.Tower.PushAxioms`: the pushed-action data and clauses for a list of isometric families, and the twist polynomials as an `addSysEval`.
* `Singularity.Charts.Tower.PushMoves`: the moves of the isometric families at the pushed points are unique, and exist at a twist zero.
* `Singularity.Charts.Tower.GaussFiberNear`: the Gauss-fiber bounds, one constant below `1` for the moves at the zeros of the twist systems and for the moves along an axis.
* `Singularity.Charts.Tower.OverChartBase`: monomials and monomial denominators along domination, the bottom chart of the tower over a chart, and the ceiling for the radius of the extra letters.
* `Singularity.Charts.Tower.OverChartLifts`: common dominating monomial charts, adapted charts far enough up, lifts of finitely many point actions along one element, and the next and upper charts of the tower over a chart.
* `Singularity.Charts.Tower.RestrictPt`: restriction of centred points of a product chart along monomial denominators is injective, and points close on generators are close.
* `Singularity.Charts.Tower.PointContraction`: nearness of two local contractions of a Hensel closure, and centred points of a product chart as local contractions that keep the absolute value of monomials.
* `Singularity.Charts.Tower.LiftMove`: the move of a Henselian point action at a point of a product chart, read through a lift, the statement that at centred points every lift gives the move, and the admissibility and restriction of centred points.
* `Singularity.Charts.Tower.LiftMoveCore`: two lifts of a Henselian point action into one chart agree after scaling, and agree at a centred base.
* `Singularity.Charts.Tower.LiftMoveEq`: on a level, the moves are the lifts (`Tower.LevelMovesMatchLifts`), and the move at a centred point is the move at its restriction.
* `Singularity.Charts.Tower.ExistsPush`: the pushed-action data with the fixing clause, from the equivariant flow letter.
* `Singularity.Charts.Tower.TowerData`: the tower record, and the extension of a point of a product chart to `H(C, a)` that it reads.
* `Singularity.Charts.Tower.TowerOfChartTower`: the tower record of a chart tower with extra letters, its second chart and two upper charts.
* `Singularity.Charts.Tower.ChartTower`: the chart tower over a chart, before the upper charts and the extra letters are chosen.
* `Singularity.Charts.Tower.CentredExtend`: a centred point of a product chart extends uniquely to a local contraction of `H(C, a)`.
* `Singularity.Charts.Tower.MonicRelation`: powers and finite sums of Henselian functions, the monic relation of a Henselian function at a scaled Gauss point with coefficients of small absolute value, and its spread to every admissible point.
* `Singularity.Charts.Tower.StableTower`: the tower over a chart and the stable tower statements, and the assembly of the stable tower.
* `Singularity.Charts.Tower.InclusionEval`: evaluations of a henselized chart ring over the inclusion at the parameters of a closed polydisc, as ball points that fix `a`.
* `Singularity.Charts.Tower.ThetaStage`: the flow and Θ stages of a twist word as maps of points of `H(C, a)`, and their Henselian families.
* `Singularity.Charts.Tower.ChartTowerUp`: lifts to the second chart read on a higher chart, and the chart tower at a smaller radius.
* `Singularity.Charts.Tower.InclusionAgree`: the chart tower over the inclusion is the restriction of the level-2 evaluation of `H(C₂, a)`.
* `Singularity.Charts.Tower.ChartTowerEq`: the points and the flows for the clauses of a chart tower on a higher chart.
* `Singularity.Charts.Tower.ChartTowerTop`: the clauses of a chart tower and the matching of its moves with lifts, on a higher chart.
* `Singularity.Charts.Tower.ThetaError`: tools for the closeness clauses of a chart tower: moves by a tuple with one entry replaced, closeness from bounds on generators and coordinates, and the bound of a free word on a product chart.
* `Singularity.Charts.Tower.GroupLawPick`: the group-law data of an isometric family: a Gauss pair, the three moves of the group law, their nearness and their values in a henselization.
* `Singularity.Charts.Tower.OverChartEventual`: the group-law clauses of the tower over a chart far enough up: the images of a chart ring and the coordinate quotients in Hensel rings, and the compatibility of a tower record with the group laws.
* `Singularity.Charts.Tower.CorankDense`: a full field with local monomialization and positive corank has a non-cyclic order group, so its values are dense.
* `Singularity.Charts.Tower.LevelChain`: a chain of dominating monomial charts over a chart, its levels of restricted centred points, and the top level of a point.
* `Singularity.Charts.Tower.ChartTowerOf`: the chart tower over a chart with its eventual clauses, from the chart tower with a lift of the extra letters to its second chart.
* `Singularity.Charts.Tower.MovedPt`: the Θ stage of a lift at a local contraction, and the moved point of a lift, centred, `T` on the ring of `C` and `π'` on `a`.
* `Singularity.Charts.Tower.TwistCoeff`: the flows of an isometric family keep the henselization of `K(a)`, an element of `K(a)` of absolute value at most `1` and its flow far enough up, and the twist coefficients of the chart tower with the clauses that hold far enough up.
* `Singularity.Charts.Tower.TwistWordGauss`: the twist word at the inclusion of the Hensel ring of the top chart is the action of the inverse at the moved point, and the top points, the extensions of points of the product chart ring, form a Henselian family.
* `Singularity.Charts.Tower.CloseWords`: the words of the clauses `close_add` and `close_A`, read through lifts to charts and Henselian in their base point and parameters, and one Gauss pair, Gauss element and constant `ϑ < 1` for their bounds.
* `Singularity.Charts.Tower.LevelData`: level data over a chart, the flow point of an isometric family, and the moves at the working level of a point, which map level `m + 1` into level `m` and keep the values at `a`.
* `Singularity.Charts.Tower.LevelTop`: the level moves at any level that holds the point, and on the top chart the moves of a restricted point as the lifts of the last step.
* `Singularity.Charts.Tower.LevelInv`: on level 2, the moves in the two directions of Θ and of a flow are inverse to each other.
* `Singularity.Charts.Tower.LevelStep`: the inverse of an isometric family, both flows far enough up, the zero and not-null clauses of the tower, and one step of the level data, with one `ν` for all the letters.
* `Singularity.Charts.Tower.LevelDataOf`: one step of the level data as a record, seven charts followed by a chain of steps, the level data of a sequence of steps, and a chain of steps over a monomial chart.
* `Singularity.Charts.Tower.LevelTwistWord`: the chosen extensions of the flow point and of the moved point as the flow stage and the Θ stage, the pushed twist relation and the `psi_def` field at `D 7`, and four consecutive level steps as a twist word.
* `Singularity.Charts.Tower.TowerOverChartOf`: the tower over a chart, from the chart tower over a chart with its eventual clauses.
-/
