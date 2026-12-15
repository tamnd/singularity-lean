/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.MainTheorem.CenterBlowups
import Singularity.MainTheorem.CenterChart
import Singularity.MainTheorem.CenterLift
import Singularity.MainTheorem.CenterRing
import Singularity.MainTheorem.Compactification
import Singularity.MainTheorem.Conditional
import Singularity.MainTheorem.ConditionalCodim
import Singularity.MainTheorem.ConditionalCodimFlat
import Singularity.MainTheorem.ConditionalPerfect
import Singularity.MainTheorem.Corollaries
import Singularity.MainTheorem.Inputs
import Singularity.MainTheorem.LMFromFlow
import Singularity.MainTheorem.LocalUniformization
import Singularity.MainTheorem.MonomialChart
import Singularity.MainTheorem.MonomialChartFromResolution
import Singularity.MainTheorem.MonomialFromResolution
import Singularity.MainTheorem.Questions
import Singularity.MainTheorem.SmallDim
import Singularity.MainTheorem.SmallDimMain
import Singularity.MainTheorem.SmallDimTwo
import Singularity.MainTheorem.SmallDimTwoChart
import Singularity.MainTheorem.SmallDimTwoLM
import Singularity.MainTheorem.SmallDimTwoOmega
import Singularity.MainTheorem.SmallDimTwoRatRank
import Singularity.MainTheorem.SmallDimTwoStatements
import Singularity.MainTheorem.TerminalPairLowDim

/-!
# The main theorem

This folder holds Chapters 22 and 25 of Volume 10: the main theorem over F-finite fields from Statements M, F, C and P and Question 8.4.3, and the questions on its reach. It also holds Corollary 17.2.14, which uses the resolution theorems that Chapter 22 cites.

## Main definitions

* `MainInputsOver`: the hypotheses of Theorem 22.1.1 for one field.
* `ResolutionConclusionsOver`: the conclusions of Theorem 22.1.1 for one field.
* `NagataCompactification`: Nagata's compactification theorem over a field, Appendix A.2.7. Corollaries 25.1.1 and 25.1.2 use it only for a regular scheme, which `exists_compactification_of_isRegularScheme` proves.
* `QuestionEmbedded`, `QuestionNonSeparated`: Questions 25.2.6 and 25.2.11.
* `ThreefoldResolution`, `EmbeddedResolutionOfDivisors`: [CP08, CP09] and [CJS20, Corollary 0.4], Appendix A.7.3 and A.7.2(b), cited inputs.

## Main results

* `resolution_charP`: Theorem 22.1.1, which is Theorem 1.6.4.
* `resolution_of_perfect_of_statements_charP`: Theorem 22.1.3, over perfect fields with Statements O and X proved (`Monomialization.statementO_of_perfect`, `Monomialization.statementX_of_perfect`) in place of Statement M, with Statement T from Statement F (Question 25.2.2).
* `resolution_of_finiteType_over_perfect_charP`: Theorem 22.1.4, over fields finitely generated over a perfect field.
* `logResolution_of_statements`, `monomialPrincipalization_of_statements`: Corollaries 22.2.1 and 22.2.2.
* `resolution_of_perfect_charP`: Corollary 22.2.3, which is Corollary 1.6.5.
* `resolution_of_FU_charP` (in `Singularity/AllFields/FU.lean`): Theorem 1.6.6, which is Theorem 23.2.2(b). This theorem and the ones above take only the open Statements and Question 8.4.3 as hypotheses, since the results of Kato that Theorem 12.3.1 uses are proved in characteristic `p`.
* `exists_valuationSubring_lift_spec`: the center of a valuation of any rank on a modification of `Spec A`, Step 4 of the proof of Corollary 22.2.5.
* `exists_stalk_equiv_centerLocalRing`: the stalk at the center is the local ring of an affine model `B ⊆ V` at the center of `V`, Step 4 of the proof of Corollary 22.2.5.
* `IsBlowupSequence.exists_affineOpen_dvdPow`: along blowups of closed points, the sections near the center of `V` have denominators that divide powers of a given element, Step 4 of the proof of Proposition 22.3.4.
* `localUniformization_of_statements_charP`: Corollary 22.2.5, local uniformization for valuations of any rank.
* `statementM_one_and_statementF_one`: Proposition 22.3.1, Statements `M_1(k)` and `F_1(k)` for every field `k`.
* `rankOneMonomializationOver_two`: Proposition 22.3.2 in the weak form, Statement `M_2(k)` for every field `k`, from local uniformization in transcendence degree two (`LocalUniformizationTrdegTwo`, cited) and [CJS20, Theorem 0.3], which is proved (`embeddedResolutionOfCurves`).
* `rankOneMonomializationRatRankOver_two`: Proposition 22.3.2, Statement `M_2(k)` in the book's form with `rr(V)` parameters, for every field `k`, from the same theorems.
* `exists_isRegularScheme_affineModel`, `exists_unitsMulZPowers_of_isRegularScheme`: Steps 2 to 6 of the proof of Proposition 22.3.4, a regular affine model in `V` and a model over it whose local ring at the center has a parameter `z` making a finite set units times powers of `z`, with denominators of the same form.
* `exists_isRegularScheme_affineModel_of_localUniformizationTrdegTwo`: Step 2 of the proofs of Propositions 22.3.2 and 22.3.4 from local uniformization in transcendence degree two, in place of [Lip78]. The resolution of surfaces [Lip78] gives this hypothesis (`localUniformizationTrdegTwo_of_lipmanSurfaceResolution`).
* `lmInDim_two`: Proposition 22.3.4, `LM_2(Ω)` over perfect fields, from local uniformization in transcendence degree two for the hard rest of the valuations (`LocalUniformizationTrdegTwoHard`), [CJS20, Theorem 0.3] and Theorem 13.4.5, given Theorem 13.4.3.
* `Monomialization.exists_monomial_of_resolves`: Steps 2 and 3 of the proof of Proposition 17.2.13, a regular local ring at the centre of a valuation of any rank on an affine model, with a regular system of parameters making a finite set units times Laurent monomials.
* `Monomialization.exists_isMonomialChart_of_resolves`: Proposition 17.2.13, a monomial chart in `Ω` of a function field of transcendence degree `n` from properties (a) and (b) in dimension `n`, or from (a) alone when the rational rank is `1`.
* `Monomialization.exists_isTerminalPair_of_trdeg_le_two`, `Monomialization.exists_isTerminalPair_of_trdeg_le_three`, `Monomialization.statementT_two`, `Monomialization.statementT_three`: Corollary 17.2.14, terminal pairs with no bounded derivations, and Statements `T_2` and `T_3`, from Propositions 17.2.12 and 17.2.13 and the cited resolution theorems.
* `resolvingChartsExist_of_trdeg_eq_one`, `statementO_one`, `statementX_one`: Corollary 22.3.5, `RC(l, U, ψ)` for states of transcendence degree one and Statements O and X in transcendence degree one over perfect fields.
* `exists_hasLM_of_lmInDim`, `exists_hasLM_of_trdeg_le_one`: the last sentence of Theorem 14.4.1, LM for function fields outside `Ω` from `LM_m(Ω)` through an isometric embedding into `Ω`, and Corollary 14.4.3 for fields outside `Ω` of transcendence degree at most one.
* `Charts.hasLMAtAllEmbeddings_of_flow`, `Charts.ValuedField.hasLM_of_flow`: Proposition 20.4.5 from Statement F, LM at all embeddings in `Ω` for subfields finitely generated over a perfect `k`, and LM for function fields outside `Ω` with a real absolute value, read back through an isometric embedding (Proposition 13.1.10(b), `Charts.ValuedField.hasLM_of_hasLM_fieldRange`).
* `hasLMAtAllEmbeddings_of_trdeg_le_two`: Proposition 20.4.5 for `n = 2` with no open hypothesis, from Corollary 14.4.3 (`lmInDim_one`) and Proposition 22.3.4.
* `exists_hasLM_of_trdeg_le_two`: Step 9 of the proof of Proposition 22.3.4, LM for function fields of transcendence degree at most two outside `Ω`, through an isometric embedding into `Ω`.
* `lmInDim_le_three_of_statementOIn_two`, `monomialization_three_of_statementO_two`: Corollary 17.4.2 and Theorem 17.5.1 in transcendence degree three, with Statements O and X in transcendence degree two from Statements 16.5.6 and 16.6.4.
* `resolution_two_of_statements_charP`, `resolution_two_of_perfect_charP`, `resolution_three_of_perfect_charP`: Theorems 22.1.1 and 22.1.3 in dimension two, with Statements `F_2(k)`, `C_2(k)`, `P_2(k)` and Question 8.4.3 as the only open hypotheses, and Theorem 22.1.3 in dimension three, with the same open hypotheses for `n = 3`.
* `resolution_of_finiteType_over_perfect_two_charP`, `resolution_of_finiteType_over_perfect_three_charP`: Theorem 22.1.4 for `n + r ≤ 2`, with no hypothesis of Part IV, and for `n + r ≤ 3`, also with no hypothesis of Part IV.
* `exists_compactification_of_isRegularScheme`: Nagata's compactification theorem for a regular scheme, Appendix A.2.7 in the case that Chapter 25 uses.
* `regularCompactification_of_statements_charP`: Corollary 25.1.1, regular compactification.
* `smoothCompactification_of_statements_charP`: Corollary 25.1.2(b), smooth compactification over perfect fields.
* `smoothProperModel_of_statements_charP`: Corollary 25.1.2(a), smooth proper models of function fields over perfect fields.
-/
