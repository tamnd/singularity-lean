/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.Wild.AlmostOrthogonal
import Singularity.Monomialization.Wild.AscentDataOut
import Singularity.Monomialization.Wild.BasisFieldOut
import Singularity.Monomialization.Wild.DualDerivation
import Singularity.Monomialization.Wild.EtaleGenerator
import Singularity.Monomialization.Wild.EtaleNormal
import Singularity.Monomialization.Wild.ReducedFactorization
import Singularity.Monomialization.Wild.ChartOneModel
import Singularity.Monomialization.Wild.ChartDescentOut
import Singularity.Monomialization.Wild.ChartDescentSmall
import Singularity.Monomialization.Wild.ChartTransferOut
import Singularity.Monomialization.Wild.ChartsUpDownValue
import Singularity.Monomialization.Wild.ChartAscentOut
import Singularity.Monomialization.Wild.ChartUpDownIn
import Singularity.Monomialization.Wild.HenselDatumOut
import Singularity.Monomialization.Wild.ExchangePoint
import Singularity.Monomialization.Wild.ExchangePrimitive
import Singularity.Monomialization.Wild.ExchangedFieldOut
import Singularity.Monomialization.Wild.ExchangedState
import Singularity.Monomialization.Wild.NewtonSquare
import Singularity.Monomialization.Wild.OutsideBetaSmall
import Singularity.Monomialization.Wild.ChartsUpDownOut
import Singularity.Monomialization.Wild.UnimodularExchangeOut
import Singularity.Monomialization.Wild.OutsideNewState
import Singularity.Monomialization.Wild.InsideCentre
import Singularity.Monomialization.Wild.InsideDescent
import Singularity.Monomialization.Wild.InsideExchange
import Singularity.Monomialization.Wild.InsideLiftedCoord
import Singularity.Monomialization.Wild.InsideMinpoly
import Singularity.Monomialization.Wild.InsideRemainder
import Singularity.Monomialization.Wild.Normalize
import Singularity.Monomialization.Wild.NormalModel
import Singularity.Monomialization.Wild.NormalizedTransfer
import Singularity.Monomialization.Wild.PacketCount
import Singularity.Monomialization.Wild.PacketDegree
import Singularity.Monomialization.Wild.PowerDenominator
import Singularity.Monomialization.Wild.PRootExpansion
import Singularity.Monomialization.Wild.ReducedPoly
import Singularity.Monomialization.Wild.ReducedPolyIdeal
import Singularity.Monomialization.Wild.ResidueSection
import Singularity.Monomialization.Wild.ResidueSectionIdeal
import Singularity.Monomialization.Wild.ScaledSystem
import Singularity.Monomialization.Wild.SeparatingPoly
import Singularity.Monomialization.Wild.SeparatingResidue
import Singularity.Monomialization.Wild.StatementOProof
import Singularity.Monomialization.Wild.StatementXNormalized
import Singularity.Monomialization.Wild.StatementXProof
import Singularity.Monomialization.Wild.TaylorMap
import Singularity.Monomialization.Wild.TaylorRemainder
import Singularity.Monomialization.Wild.ToricUnit
import Singularity.Monomialization.Wild.Truncation
import Singularity.Monomialization.Wild.UnimodularExchange

/-!
# The wild cases of the one variable step

Steps towards Statements O and X of Sections 16.5 and 16.6 of Volume 10 of the handbook in every transcendence degree over a perfect field: the residue section of a chart (`Wild/ResidueSection.lean`), with the error of the expansion in the ideal `(x_1, ..., x_r)^N` (`Wild/ResidueSectionIdeal.lean`), the unit monomial in toric coordinates (`Wild/ToricUnit.lean`) with the unimodular exchange from a lattice basis (`Wild/UnimodularExchange.lean`) and the exchanged field (`Wild/ExchangedFieldOut.lean`) the reduced polynomial (`Wild/ReducedPoly.lean`), with the exact identity of order `N` (`Wild/ReducedPolyIdeal.lean`), and good charts for the new state (`Wild/OutsideNewState.lean`) the reduced factorization up to a unit with its monomial step (`Wild/ReducedFactorization.lean`) one model sufficing for resolving charts (`Wild/ChartOneModel.lean`), the descent of resolving charts along a Hensel root (`Wild/ChartDescentOut.lean`), also from a quotient `g / β_0` that is only small for the chart (`Wild/ChartDescentSmall.lean`), with its monomial denominators across the exchange (`Wild/ChartTransferOut.lean`) the ascent of a chart along the étale generator (`Wild/ChartAscentOut.lean`) with the field `l(U)(θ_1) = l'(ζ)(θ)` and the Hensel constant `m(θ) ∈ (x_1, ..., x_r) R` (`Wild/AscentDataOut.lean`) and the unit Hensel datum of the descent from the minimal polynomial of the residue section (`Wild/HenselDatumOut.lean`) and the smallness of `U^q - a` from the property `RC` over `l'` (`Wild/OutsideBetaSmall.lean`), and the per-chart assembly of the charts up and down from these inputs, with the exchange by a basis of the exponent lattice (`Wild/UnimodularExchangeOut.lean`, `Wild/ChartsUpDownOut.lean`) and the reduced polynomial, the exchanged field and good charts for the new state for that exchange (`Wild/BasisFieldOut.lean`), and the value transcendental branch, where `U - c_0` is a new monomial coordinate (`Wild/ChartsUpDownValue.lean`), for the outside case, with the proof of Statement O from these pieces (`Wild/StatementOProof.lean`), and for the inside case the normalization `T = (U - c)/b` (`Wild/Normalize.lean`), with the passage of resolving charts back from `T` to `U` (`Wild/NormalizedTransfer.lean`), the packet count of zeros at the radius `σ^{1/q}` (`Wild/PacketCount.lean`), with its degree under a ring map into power series (`Wild/PacketDegree.lean`), Newton's method for a square system over a henselian field (`Wild/NewtonSquare.lean`), separating polynomials (`Wild/SeparatingPoly.lean`) with the residue level facts for a finite field (`Wild/SeparatingResidue.lean`), and almost orthogonal Taylor expansions in a degree `p` step (`Wild/AlmostOrthogonal.lean`, `Wild/PRootExpansion.lean`), with the bound `dist(a, l^p) ≤ max_j |d_j(a)|` by the log-dual derivations of a chart (`Wild/DualDerivation.lean`), and the exchange point of the inside case by Newton's method on a chart (`Wild/ExchangePoint.lean`), with its primitive element from a separating polynomial (`Wild/ExchangePrimitive.lean`), and the exchanged field `l'` with the new state `(l', U')` (`Wild/ExchangedState.lean`), with the Taylor map along the `z_i` line and the Gauss norm of `T^q - a` under it (`Wild/TaylorMap.lean`), and the truncation `ψ(T) = ψ'(U') + U'^N s` in the new state (`Wild/Truncation.lean`), and the charts up and down of the inside case, with the remainder and descent data as named hypotheses (`Wild/ChartUpDownIn.lean`), with the remainder of the Taylor map in a ring (`Wild/TaylorRemainder.lean`) and the remainder datum with `ϖ = a_1` (`Wild/InsideRemainder.lean`), and the étale ascent of normality for the descent datum (`Wild/EtaleNormal.lean`) and the normal affine model (`Wild/NormalModel.lean`), and the integral closedness of `R[1/J]` (`Wild/PowerDenominator.lean`), and the centre of the lifted ring, generated by `U'` and generators of the centre ideal of `A''` (`Wild/InsideCentre.lean`), and the minimal polynomial of a root of a monic `f` with `|f'(Z)| = 1` and `|Z| < 1` over an integrally closed ring as a unit Hensel datum (`Wild/InsideMinpoly.lean`), and the scaled square system `G(p + J adj(M) Y) / J^2` with its root and its Jacobian determinant (`Wild/ScaledSystem.lean`), and the standard étale generator of the descent, a root `Z` of a monic `f` with `|f'(Z)| = 1` and `|Z| < 1` generating the same local ring as a root of a square system with unit Jacobian (`Wild/EtaleGenerator.lean`), and the assembly of the descent datum from a base ring and a square system over it (`Wild/InsideDescent.lean`), with its inputs from the exchange point, the Taylor expansion of the system at the exchange point and the normal base ring (`Wild/InsideExchange.lean`) and the monomial coordinates of the chart as lifted monomials (`Wild/InsideLiftedCoord.lean`), with the inside step below the normalization, from which Statement X follows (`Wild/StatementXNormalized.lean`), and its proof, with Statement X over perfect fields (`Wild/StatementXProof.lean`).
-/
