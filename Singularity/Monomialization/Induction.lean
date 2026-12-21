/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.Induction.BigField
import Singularity.Monomialization.Induction.BigFieldInvariants
import Singularity.Monomialization.Induction.ContinuityOfRoots
import Singularity.Monomialization.Induction.GaussNorm
import Singularity.Monomialization.Induction.GaussValuation
import Singularity.Monomialization.Induction.InertiaField
import Singularity.Monomialization.Induction.Krasner
import Singularity.Monomialization.Induction.Main
import Singularity.Monomialization.Induction.Newton
import Singularity.Monomialization.Induction.NewtonHenselization
import Singularity.Monomialization.Induction.NewtonPolygon
import Singularity.Monomialization.Induction.Relative
import Singularity.Monomialization.Induction.RelativeStatement
import Singularity.Monomialization.Induction.RootNumbering
import Singularity.Monomialization.Induction.State
import Singularity.Monomialization.Induction.TerminalPair
import Singularity.Monomialization.Induction.TerminalPairInvariants
import Singularity.Monomialization.Induction.TranscendentalSeries

/-!
# Induction on transcendence degree

Chapter 14 of Volume 10 of the handbook: Lemma 14.1.2 on function fields in the big field (`Induction/BigField.lean`), the last sentence of Proposition 14.1.1(b), the invariants of the image of an isometric embedding (`Induction/BigFieldInvariants.lean`), Remark 14.1.7, independence of series survives a change of coefficients and countability gives series algebraically independent over `𝔽_p` (`Induction/TranscendentalSeries.lean`), item (H4) of Proposition 14.1.4, Krasner's lemma (`Induction/Krasner.lean`), item (H6) of Proposition 14.1.4, Newton's lemma in several variables (`Induction/Newton.lean`) and the Newton zero in the henselization (`Induction/NewtonHenselization.lean`), item (H9) of Proposition 14.1.4, continuity of roots (`Induction/ContinuityOfRoots.lean`), item (H10) of Proposition 14.1.4 on Gauss norms (`Induction/GaussNorm.lean`) and the Gauss valuation of a radius (`Induction/GaussValuation.lean`), Theorem 5.3.3 on Newton polygons and the zero count (`Induction/NewtonPolygon.lean`), Theorem 5.3.5 on continuity of roots and the closure of an algebraically closed subfield (`Induction/RootNumbering.lean`), item (H11) of Proposition 14.1.4 on the inertia group and the inertia field of a henselian field (`Induction/InertiaField.lean`), terminal pairs, Definition 14.2.1 (`Induction/TerminalPair.lean`), one variable states and the one variable property, Definitions 14.3.1 and 14.3.2 (`Induction/State.lean`), Lemmas 14.2.3, 14.2.4 and 14.3.4 (`Induction/Relative.lean`), Lemma 14.2.3 in full, the value groups, residue fields and invariants of `l(T)`, `K` and `K^h` (`Induction/TerminalPairInvariants.lean`), Proposition 14.3.5, the relative statement (`Induction/RelativeStatement.lean`), and Theorem 14.4.1 and Corollary 14.4.2, the induction on transcendence degree (`Induction/Main.lean`).
-/
