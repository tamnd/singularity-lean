/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.Main.Bookkeeping
import Singularity.Monomialization.Main.ChartTerminalPair
import Singularity.Monomialization.Main.ClosureExtension
import Singularity.Monomialization.Main.CoefficientBound
import Singularity.Monomialization.Main.DerivationExtension
import Singularity.Monomialization.Main.Density
import Singularity.Monomialization.Main.Dichotomy
import Singularity.Monomialization.Main.FFinite
import Singularity.Monomialization.Main.FFiniteCurve
import Singularity.Monomialization.Main.LocalUniformization
import Singularity.Monomialization.Main.LogDerivative
import Singularity.Monomialization.Main.MeasureInduction
import Singularity.Monomialization.Main.Monomialization
import Singularity.Monomialization.Main.OneVariableStep
import Singularity.Monomialization.Main.PartialDerivatives
import Singularity.Monomialization.Main.PositiveDistance
import Singularity.Monomialization.Main.SeparableDescent
import Singularity.Monomialization.Main.StatementF
import Singularity.Monomialization.Main.StatementsFromLM
import Singularity.Monomialization.Main.ZeroDistance

/-!
# Local monomialization over a perfect field

Chapter 17 of Volume 10 of the handbook: the fact (D1) of Section 17.1, extension of derivations along separable algebraic extensions (`Main/DerivationExtension.lean`), Lemma 17.1.2, reduction to partial derivatives (`Main/PartialDerivatives.lean`), Lemma 17.1.4, the logarithmic derivative bound (`Main/LogDerivative.lean`), Lemma 17.1.5, the coefficient bound over a henselian field (`Main/CoefficientBound.lean`), Step 2 of Theorem 17.1.6, bounded derivations extend to the closure (`Main/ClosureExtension.lean`), separating transcendence bases and coordinate distances (`Main/Dichotomy.lean`), (H7), density of separable elements, and A.5.3 for single elements (`Main/Density.lean`), Lemma 17.2.1, separable descent of henselizations (`Main/SeparableDescent.lean`), Theorem 17.1.6, positive distances give bounded derivations (`Main/PositiveDistance.lean`), Proposition 17.2.2, a zero distance gives a terminal pair, and Theorem 17.2.3, unbounded derivations give a terminal pair (`Main/ZeroDistance.lean`), Proposition 17.2.12, a monomial chart gives a terminal pair (`Main/ChartTerminalPair.lean`), Lemma 17.3.1(a) and (b), bookkeeping for the measure induction (`Main/Bookkeeping.lean`), Theorem 17.3.2, the measure induction (`Main/MeasureInduction.lean`), Proposition 17.3.4 and Corollary 17.3.5, Statements O and X from local monomialization one dimension up (`Main/StatementsFromLM.lean`), Corollary 17.4.2, local monomialization in one big field (`Main/OneVariableStep.lean`), Theorem 17.5.1, Statements O, X and T give Statement M over a perfect field (`Main/Monomialization.lean`), and Theorem 17.6.3 and Corollary 17.6.4, Statement M over a field finitely generated over a perfect field (`Main/FFinite.lean`), Statement M from Statement F, item M2 of issue #1433 (`Main/StatementF.lean`), and Proposition 17.6.2(b), absolute thickness in transcendence degree one (`Main/FFiniteCurve.lean`).
-/
