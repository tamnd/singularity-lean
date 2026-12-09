/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.OneVariable.AdjoinAlgebraic
import Singularity.Monomialization.OneVariable.Approximant
import Singularity.Monomialization.OneVariable.BaseChange
import Singularity.Monomialization.OneVariable.Barycentre
import Singularity.Monomialization.OneVariable.Cases
import Singularity.Monomialization.OneVariable.Conjugates
import Singularity.Monomialization.OneVariable.Defect
import Singularity.Monomialization.OneVariable.DependentDefectDependence
import Singularity.Monomialization.OneVariable.DependentDefectExample
import Singularity.Monomialization.OneVariable.DependentDefectGenerator
import Singularity.Monomialization.OneVariable.DependentDefectImmediate
import Singularity.Monomialization.OneVariable.Descent
import Singularity.Monomialization.OneVariable.Disc
import Singularity.Monomialization.OneVariable.Exchange
import Singularity.Monomialization.OneVariable.Henselian
import Singularity.Monomialization.OneVariable.Independent
import Singularity.Monomialization.OneVariable.Inside
import Singularity.Monomialization.OneVariable.InsideDefect
import Singularity.Monomialization.OneVariable.InsideDefectCount
import Singularity.Monomialization.OneVariable.InsideDefectDirection
import Singularity.Monomialization.OneVariable.InsideDefectExchangePoint
import Singularity.Monomialization.OneVariable.InsideDefectExchanged
import Singularity.Monomialization.OneVariable.InsideDefectChi
import Singularity.Monomialization.OneVariable.InsideDefectHenselization
import Singularity.Monomialization.OneVariable.InsideDefectIrreducible
import Singularity.Monomialization.OneVariable.InsideDefectNormalize
import Singularity.Monomialization.OneVariable.InsideDefectRoots
import Singularity.Monomialization.OneVariable.InsideDefectState
import Singularity.Monomialization.OneVariable.Krasner
import Singularity.Monomialization.OneVariable.KrasnerValues
import Singularity.Monomialization.OneVariable.LevelZero
import Singularity.Monomialization.OneVariable.Measure
import Singularity.Monomialization.OneVariable.Outside
import Singularity.Monomialization.OneVariable.OutsideArtinSchreier
import Singularity.Monomialization.OneVariable.OutsideArtinSchreierChart
import Singularity.Monomialization.OneVariable.OutsideArtinSchreierCount
import Singularity.Monomialization.OneVariable.OutsideArtinSchreierDegree
import Singularity.Monomialization.OneVariable.OutsideArtinSchreierMacLane
import Singularity.Monomialization.OneVariable.OutsideArtinSchreierReduced
import Singularity.Monomialization.OneVariable.OutsideArtinSchreierResolving
import Singularity.Monomialization.OneVariable.OutsideArtinSchreierState
import Singularity.Monomialization.OneVariable.OutsideRoot
import Singularity.Monomialization.OneVariable.OutsideRootChart
import Singularity.Monomialization.OneVariable.OutsideRootCount
import Singularity.Monomialization.OneVariable.OutsideRootResolving
import Singularity.Monomialization.OneVariable.OutsideRootState
import Singularity.Monomialization.OneVariable.PotentialZero
import Singularity.Monomialization.OneVariable.Progress
import Singularity.Monomialization.OneVariable.QAdic
import Singularity.Monomialization.OneVariable.QAdicCount
import Singularity.Monomialization.OneVariable.QAdicExample
import Singularity.Monomialization.OneVariable.Recentre
import Singularity.Monomialization.OneVariable.Regimes
import Singularity.Monomialization.OneVariable.ResidualCount
import Singularity.Monomialization.OneVariable.ResolvingChart
import Singularity.Monomialization.OneVariable.RootExample
import Singularity.Monomialization.OneVariable.RootExampleState
import Singularity.Monomialization.OneVariable.RootExampleMeasure
import Singularity.Monomialization.OneVariable.Smallness
import Singularity.Monomialization.OneVariable.TameStep
import Singularity.Monomialization.OneVariable.UnitStart
import Singularity.Monomialization.OneVariable.Witness

/-!
# The one variable step

Chapters 15 and 16 of Volume 10 of the handbook: the disc of a state and Lemma 15.1.3 (`OneVariable/Disc.lean`), the potential, the root degree sum and the measure, with Lemma 15.1.4 (`OneVariable/Measure.lean`), the fact (H3) of Proposition 13.3.2, conjugates over the henselization have the same absolute value (`OneVariable/Conjugates.lean`), the facts (H2) and (H5) of Proposition 13.3.2, henselian subfields of `Ω` and `F(a)^h = F^h(a)` (`OneVariable/Henselian.lean`), approximants, Lemma 14.1.3, and progress, Lemma 15.4.4(a) (`OneVariable/Approximant.lean`), progress, Lemma 15.4.4(b) (`OneVariable/Progress.lean`), base change by algebraic elements, Proposition 15.1.5 (`OneVariable/AdjoinAlgebraic.lean` for parts (a) to (c), `OneVariable/BaseChange.lean` for parts (d) and (e)), resolving charts and the property RC (`OneVariable/ResolvingChart.lean`), recentring, Lemma 15.2.4 (`OneVariable/Recentre.lean`), potential zero, Theorem 15.2.3 (`OneVariable/PotentialZero.lean`), open disc witnesses and power approximants (`OneVariable/Witness.lean`), the Frobenius barycentre, Proposition 15.3.4, Theorem 15.3.5 and Corollary 15.3.6(a) (`OneVariable/Barycentre.lean`), the `p`-th root example, Example 15.3.8 (`OneVariable/RootExample.lean`, with the state in `OneVariable/RootExampleState.lean` and the degree of the zero and the measure in `OneVariable/RootExampleMeasure.lean`), Krasner pairs with the three cases T, W-out and W-in (`OneVariable/Cases.lean`), Krasner approximation, Theorem 15.4.5 (`OneVariable/Krasner.lean`), the unit start, Proposition 15.4.6 (`OneVariable/UnitStart.lean`), Krasner pairs and values, Proposition 15.4.7 (`OneVariable/KrasnerValues.lean`), small resolving charts, Lemma 15.5.1 (`OneVariable/Smallness.lean`), descent from `l(a)`, Lemma 15.5.2 (`OneVariable/Descent.lean`), the tame step, Theorem 15.5.3 (`OneVariable/TameStep.lean`), dependent and independent Artin-Schreier defect, Definition 16.1.1 (`OneVariable/Defect.lean`), independent defect is tame, Proposition 16.1.3 (`OneVariable/Independent.lean`), the three regimes of an Artin-Schreier packet, Example 16.1.4 and Figure 16.1.1 (`OneVariable/Regimes.lean`), a dependent Artin-Schreier defect extension, Example 16.1.5, steps 1 to 3 (`OneVariable/DependentDefectExample.lean`), the separability, immediacy and defect `p` of step 3 (`OneVariable/DependentDefectImmediate.lean`), the Artin-Schreier generator `ϑ = s/λ` of step 4 and the defect `p` of `F(ϑ)/F` (`OneVariable/DependentDefectGenerator.lean`), the dependence of `F(ϑ)/F` in step 5 (`OneVariable/DependentDefectDependence.lean`), open disc witnesses and level-zero dependence, Theorem 16.2.1 and Corollary 16.2.3 (`OneVariable/LevelZero.lean`), the `q`-adic expansion and the MacLane degree, Definition 16.3.1 (`OneVariable/QAdic.lean`), the `q`-adic count, Theorem 16.3.2 and Corollary 16.3.3, with Proposition 15.3.7(1) (`OneVariable/QAdicCount.lean`), the worked example of the `q`-adic count and Figure 16.3.1 (`OneVariable/QAdicExample.lean`), the outside case, Lemmas 16.5.1 and 16.5.2 and Definition 16.5.3 (`OneVariable/Outside.lean`), the residual count after it (`OneVariable/ResidualCount.lean`), the `p`-th root example, Example 16.5.4 (`OneVariable/OutsideRoot.lean`, with the residual polynomial and the residual count in `OneVariable/OutsideRootCount.lean` the new state in `OneVariable/OutsideRootState.lean` the monomial chart in `OneVariable/OutsideRootChart.lean` and the resolving chart in `OneVariable/OutsideRootResolving.lean`), the ramified Artin-Schreier example, Example 16.5.5 (`OneVariable/OutsideArtinSchreier.lean`, with the state, the potential and the Krasner pair of steps 1 to 3 in `OneVariable/OutsideArtinSchreierState.lean`, the Frobenius barycentre of step 3 and the count of step 4 in `OneVariable/OutsideArtinSchreierMacLane.lean`, the degrees of the zeros, the root degree sum and the measure of step 2 in `OneVariable/OutsideArtinSchreierDegree.lean` and the residual polynomial and the residual count of step 7 in `OneVariable/OutsideArtinSchreierCount.lean` the reduced polynomial of step 7 and the new state of step 10 in `OneVariable/OutsideArtinSchreierReduced.lean` the monomial chart of step 9 in `OneVariable/OutsideArtinSchreierChart.lean` and the resolving chart of step 9 in `OneVariable/OutsideArtinSchreierResolving.lean`), and the inside case, Definitions 16.6.1 and 16.6.2(a) and Proposition 16.6.3 (`OneVariable/Inside.lean`) and Definition 16.6.2(b) to (d) (`OneVariable/Exchange.lean`), and the identities of the dependent defect example, Example 16.6.5 (`OneVariable/InsideDefect.lean`, with the state, the potential and the Krasner pair of steps 1 to 4 in `OneVariable/InsideDefectState.lean`, the better approximants and the count of steps 5 and 6 in `OneVariable/InsideDefectCount.lean`, the zeros of the exchange polynomial and the potential of steps 10 and 11 in `OneVariable/InsideDefectRoots.lean`, the irreducibility, the root degree sum and the measure of step 3 in `OneVariable/InsideDefectIrreducible.lean` and the values of step 7 in `OneVariable/InsideDefectNormalize.lean`, the exchange direction `u` of step 7, in the monomial chart `(k[u, w]_{(u, w)}; u; w; )` of `E_0`, in `OneVariable/InsideDefectDirection.lean`, and the exchanged field and the new state of step 8 in `OneVariable/InsideDefectExchanged.lean`, and the exchange point of step 12 in `OneVariable/InsideDefectExchangePoint.lean`, and the new potential `0` for `p = 2` of step 13 in `OneVariable/InsideDefectHenselization.lean`, and the existence of the series `χ` in `OneVariable/InsideDefectChi.lean`).
-/
