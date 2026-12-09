/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.Valuation.Abhyankar
import Singularity.Monomialization.Valuation.AbhyankarLocal
import Singularity.Monomialization.Valuation.AffineCenter
import Singularity.Monomialization.Valuation.AlgClosed
import Singularity.Monomialization.Valuation.AlgebraicMaximal
import Singularity.Monomialization.Valuation.ArtinSchreierDefect
import Singularity.Monomialization.Valuation.Basic
import Singularity.Monomialization.Valuation.BlowupCenter
import Singularity.Monomialization.Valuation.BlowupFunctionField
import Singularity.Monomialization.Valuation.CenterBlowup
import Singularity.Monomialization.Valuation.Chevalley
import Singularity.Monomialization.Valuation.Distance
import Singularity.Monomialization.Valuation.Extension
import Singularity.Monomialization.Valuation.Fundamental
import Singularity.Monomialization.Valuation.FundamentalEquality
import Singularity.Monomialization.Valuation.Henselization
import Singularity.Monomialization.Valuation.Kaplansky
import Singularity.Monomialization.Valuation.KaplanskyDominant
import Singularity.Monomialization.Valuation.KaplanskyExtension
import Singularity.Monomialization.Valuation.KaplanskyHypothesisA
import Singularity.Monomialization.Valuation.KaplanskyImprove
import Singularity.Monomialization.Valuation.KaplanskyLift
import Singularity.Monomialization.Valuation.KaplanskyRoot
import Singularity.Monomialization.Valuation.KaplanskyStep
import Singularity.Monomialization.Valuation.KaplanskyUnique
import Singularity.Monomialization.Valuation.MaximalImmediate
import Singularity.Monomialization.Valuation.ModelLimit
import Singularity.Monomialization.Valuation.Multiplicativity
import Singularity.Monomialization.Valuation.NotHausdorff
import Singularity.Monomialization.Valuation.Ostrowski
import Singularity.Monomialization.Valuation.PerfectHullDefect
import Singularity.Monomialization.Valuation.PerfectHullExample
import Singularity.Monomialization.Valuation.Ramification
import Singularity.Monomialization.Valuation.RamificationCharacter
import Singularity.Monomialization.Valuation.RamificationInertiaField
import Singularity.Monomialization.Valuation.RamificationNorm
import Singularity.Monomialization.Valuation.RamificationNormal
import Singularity.Monomialization.Valuation.RamificationResidueCharacter
import Singularity.Monomialization.Valuation.RamificationResidueAut
import Singularity.Monomialization.Valuation.RamificationResidueCount
import Singularity.Monomialization.Valuation.RamificationTameQuotient
import Singularity.Monomialization.Valuation.RamificationTheorem
import Singularity.Monomialization.Valuation.SchemeModel
import Singularity.Monomialization.Valuation.Structure
import Singularity.Monomialization.Valuation.Tame
import Singularity.Monomialization.Valuation.ValuationBasis
import Singularity.Monomialization.Valuation.ValuativeCriterion
import Singularity.Monomialization.Valuation.ZariskiModel

/-!
# Valuations

Chapter 4 of Volume 10 of the handbook, as definitions: valuation rings, rank, rational rank, residue transcendence degree and corank (`Valuation/Basic.lean`), and extensions, ramification index, inertia degree, defect, henselian fields, the henselization inside a fixed big field, pseudo-Cauchy sequences and maximal fields (`Valuation/Extension.lean`). It also proves Proposition 4.1.4, the structure of a valuation ring (`Valuation/Structure.lean`), Theorem 4.1.5, Chevalley's extension theorem (`Valuation/Chevalley.lean`), Theorem 4.2.3, the valuative criteria, centres on separated and proper models (`Valuation/ValuativeCriterion.lean`), Proposition 4.2.4, centres under blowups (`Valuation/CenterBlowup.lean`), Proposition 4.2.5, the Zariski-Riemann space as the limit of the proper models, for models in `K` in the sense of Zariski and Samuel (`Valuation/ModelLimit.lean`), the centres on the spectra of affine charts, the prime `m_V ∩ A` and the local ring `centerLocalRing V A` (`Valuation/AffineCenter.lean`), the blowup of an affine model along a nonzero ideal is integral with function field `K` (`Valuation/BlowupFunctionField.lean`), the centre of a valuation ring on that blowup scheme, its chart and its local ring (`Valuation/BlowupCenter.lean`), the charts of the affine open sets of an integral scheme, proper over `k`, with function field `K`, form a proper model of `K/k` in the sense of Zariski and Samuel, for Proposition 4.2.5 (`Valuation/SchemeModel.lean`), a model of Zariski dominates itself and the trivial valuation of a function field has local uniformization (`Valuation/ZariskiModel.lean`), Theorem 4.3.2, Abhyankar's inequality for function fields (`Valuation/Abhyankar.lean`) and in the local form, by Step 3 of the book (`Valuation/AbhyankarLocal.lean`), Theorem 4.4.3, the fundamental inequality (`Valuation/Fundamental.lean`) and its case of equality for a discrete valuation ring with finite integral closure (`Valuation/FundamentalEquality.lean`), Lemma 4.4.7, valuation bases, and Corollary 4.4.8, best approximation over a defectless extension (`Valuation/ValuationBasis.lean`), the monotonicity of the henselization inside a big field from Proposition 13.3.2 (`Valuation/Henselization.lean`), Proposition 4.4.5, the multiplicativity of `e`, `f` and `d` in towers and the uniqueness of extensions in towers (`Valuation/Multiplicativity.lean`), the ramification group and field of Definition 4.5.2 (`Valuation/Ramification.lean`), Ostrowski's lemma 4.4.4, by Corollary 4.5.5 from Theorem 4.5.3 (`Valuation/Ostrowski.lean`), Corollary 4.5.4, tame extensions are defectless, from Theorem 4.5.3 (`Valuation/Tame.lean`), Theorem 4.6.4(a) of Kaplansky on immediate extensions (`Valuation/Kaplansky.lean`), Theorem 4.6.4(b) to (d) and Corollary 4.6.5(a) and (b) on pseudo-Cauchy sequences and maximal fields (`Valuation/KaplanskyExtension.lean`), Corollary 4.6.5(c), the existence of a maximal immediate extension (`Valuation/MaximalImmediate.lean`), the first lemmas of the proof of A.4.15, Kaplansky's uniqueness theorem: in characteristic `p` the dominant term of the minimal polynomial of a pseudo-Cauchy sequence of algebraic type has a power of `p` as index (`Valuation/KaplanskyDominant.lean`), Lemma 4(i) to (iii) of that proof, the radius of a value of the minimal polynomial at a limit, the estimate within the breadth, and the infinite residue field under hypothesis A (`Valuation/KaplanskyStep.lean`), Lemma 4(iv), the step that moves a limit to a better one by solving an additive residue equation (`Valuation/KaplanskyImprove.lean`), Lemma 5, in a maximal field under hypothesis A the minimal polynomial has a root that is a limit, by Zorn's lemma over the good sets of limits (`Valuation/KaplanskyRoot.lean`), Step 1 of that proof, hypothesis A passes to an immediate extension (`Valuation/KaplanskyHypothesisA.lean`), Steps 2 and 3, an intermediate field of one maximal immediate extension embeds into the other compatibly with the valuations (`Valuation/KaplanskyLift.lean`), Steps 4 and 5 and the theorem itself, by Zorn's lemma over the embeddings of intermediate fields that pull one valuation back to the other, and the second statement of Theorem 5.2.4, the embedding of immediate extensions (`Valuation/KaplanskyUnique.lean`), Proposition 4.6.7, algebraically maximal, henselian and defectless fields, with part (a) from the properties of the henselization (`Valuation/AlgebraicMaximal.lean`), Definitions 4.7.1 and 4.7.2, the distance and Artin-Schreier defect extensions, and Theorem 4.7.3(a) (`Valuation/Distance.lean`), Theorem 4.7.3(b) and (c) of Kuhlmann, the classification of Artin-Schreier defect extensions as dependent or independent, and Proposition 4.7.4, a perfect field has only independent defect (`Valuation/ArtinSchreierDefect.lean`), Proposition 4.7.5, the example E3: from the hypotheses `IsE3Datum` (`Valuation/PerfectHullDefect.lean`), which hold for the perfect hull of `k(x)` and its henselization inside the algebraic closure (`Valuation/PerfectHullExample.lean`), Proposition 2.2.1, the Zariski-Riemann space is not Hausdorff (`Valuation/NotHausdorff.lean`), and the remark after Theorem 5.1.6, a maximal field with divisible value group and algebraically closed residue field is algebraically closed (`Valuation/AlgClosed.lean`).
-/
